/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RoughPath.LinearRDEStability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Driver Equivalence for Linear Rough Differential Equations

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines
the canonical step-two rough path lift `PaperLib.RoughPath.smoothRoughPathLift` of a $C^1$ path,
proves the Bochner integral representation of Gubinelli's rough integral for $C^1$ drivers, and
establishes full equivalence between linear rough differential equation solutions
`RoughPath.linearRDESolution` and classical $C^1$ ordinary differential equations
$y'(t) = L(y(t))(x'(t))$ on $[a, b]$ ($1/3 < \alpha \le 1$).

## Main definitions

Inside `namespace PaperLib.RoughPath`:

- `smoothRoughPathLift`: canonical step-two $\alpha$-Hölder rough-path lift of a $C^1$ path
  $x : \mathbb{R} \to V$ on $[a, b]$.

## Main results

Inside `namespace PaperLib.RoughPath`:

- `roughIntegral_eq_intervalIntegral_of_contDiff`: identification of `RoughPath.roughIntegral`
  with the Bochner interval integral against $x'$.
- `isLinearRDESolution_of_contDiff_ode`, `linearRDESolution_path_eq_of_contDiff_ode`,
  `linearRDESolution_path_eq_add_intervalIntegral`,
  `exists_contDiff_ode_extension_linearRDESolution`: full equivalence between
  `RoughPath.IsLinearRDESolution` / `RoughPath.linearRDESolution` and classical $C^1$ ODEs.

## References

- P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Universitext, Springer, 2020
  (Chapter 8; 1st ed. 2014, doi:10.1007/978-3-319-08332-2).
- T. J. Lyons, M. Caruana, and T. Lévy, *Differential Equations Driven by Rough Paths*,
  Lecture Notes in Mathematics **1908**, Springer, 2007, doi:10.1007/978-3-540-71285-5.
- A. M. Davie, *Differential equations driven by rough paths: an approach via discrete
  approximation*, Appl. Math. Res. Express **2008** (2008), doi:10.1093/amrx/abm009.
- I. Bailleul, *Flows driven by rough paths*, Rev. Mat. Iberoam. **31** (2015), no. 3, 901–934,
  doi:10.4171/rmi/858.
* Francesco Cellarosi, Zachary Selk, *Rough Paths above Weierstrass Functions*, arXiv:2304.11646
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal
open RoughPath

namespace PaperLib.RoughPath
universe u v w x

/-! ### Smooth $C^1$ drivers and classical ODE equivalence -/

section SmoothDriver
variable {V : Type u} {W : Type v} {E : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} {a b : ℝ}

private lemma dist_Icc_of_le {u v : ℝ} {s t : Set.Icc u v} (h : (s : ℝ) ≤ t) :
    dist s t = (t : ℝ) - s := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma dist_Icc_le_rpow_of_le_one (hab : a ≤ b) (hα : (α : ℝ) ≤ 1) (s t : Set.Icc a b) :
    dist s t ≤ max (b - a) 1 ^ (1 - (α : ℝ)) * dist s t ^ (α : ℝ) := by
  have hd : dist s t ≤ max (b - a) 1 :=
    ((Subtype.dist_eq s t).trans_le ((Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b)
      s.property t.property).trans_eq (Real.diam_Icc hab))).trans (le_max_left _ _)
  rcases eq_or_lt_of_le (dist_nonneg (x := s) (y := t)) with h0 | hpos
  · rw [← h0]; positivity
  · exact (show dist s t = dist s t ^ (1 - (α : ℝ)) * dist s t ^ (α : ℝ) by
      rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]).le.trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hd (sub_nonneg.mpr hα))
        (Real.rpow_nonneg dist_nonneg _))

private lemma dist_Icc_sq_le_rpow_two_mul (hab : a ≤ b) (hα : (α : ℝ) ≤ 1) (s t : Set.Icc a b) :
    dist s t ^ 2 ≤ (max (b - a) 1 ^ (1 - (α : ℝ))) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
  have h1 := dist_Icc_le_rpow_of_le_one (α := α) hab hα s t
  rw [sq]
  exact (mul_le_mul h1 h1 dist_nonneg (by positivity)).trans_eq (by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_comm (2 : ℝ), Real.rpow_mul dist_nonneg,
      Real.rpow_two]; ring)

private lemma contDiff_one_lipschitz_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hab : a ≤ b) {f : ℝ → G} (hf : ContDiff ℝ 1 f) :
    ∃ M ≥ 0, (∀ r ∈ Set.Icc a b, ‖deriv f r‖ ≤ M) ∧
      ∀ s t : Set.Icc a b, ‖f t - f s‖ ≤ M * dist s t := by
  obtain ⟨r₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    hf.continuous_deriv_one.norm.continuousOn
  refine ⟨‖deriv f r₀‖, norm_nonneg _, fun r hr ↦ hmax hr, fun s t ↦ ?_⟩
  simpa only [Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ hf.differentiable_one r) (fun r hr ↦ hmax hr) s.property t.property

private lemma dist_le_of_mem_uIcc {s t : Set.Icc a b} {r : ℝ} (hr : r ∈ Set.uIcc (s : ℝ) t) :
    dist s (⟨r, Set.uIcc_subset_Icc s.property t.property hr⟩ : Set.Icc a b) ≤ dist s t := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm (s : ℝ),
    abs_sub_comm (s : ℝ)]
  rw [Set.mem_uIcc] at hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith

private lemma smoothRoughPathLift_fst_mem (hab : a ≤ b) (hα : (α : ℝ) ≤ 1) {x : ℝ → V}
    (hx : ContDiff ℝ 1 x) :
    MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦ x st.2 - x st.1) := by
  obtain ⟨M, hM0, _, hlip⟩ := contDiff_one_lipschitz_Icc hab hx
  refine ⟨⟨M * max (b - a) 1 ^ (1 - (α : ℝ)), by positivity⟩, fun s t ↦ (hlip s t).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (dist_Icc_le_rpow_of_le_one hab hα s t) hM0).trans_eq
    (show _ = (M * max (b - a) 1 ^ (1 - (α : ℝ))) * dist s t ^ (α : ℝ) by ring)

private lemma smoothRoughPathLift_snd_mem (hab : a ≤ b) (hα : (α : ℝ) ≤ 1)
    (B : V →L[ℝ] V →L[ℝ] W) {x : ℝ → V} (hx : ContDiff ℝ 1 x) :
    MemTwoParamHolder (2 * α) (fun st : Set.Icc a b × Set.Icc a b ↦
      ∫ r in (st.1 : ℝ)..(st.2 : ℝ), B (x r - x st.1) (deriv x r)) := by
  obtain ⟨M, hM0, hder, hlip⟩ := contDiff_one_lipschitz_Icc hab hx
  refine ⟨⟨‖B‖ * M ^ 2 * (max (b - a) 1 ^ (1 - (α : ℝ))) ^ 2, by positivity⟩, fun s t ↦ ?_⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r ↦
      B (x r - x s) (deriv x r)) (C := ‖B‖ * M ^ 2 * dist s t) fun r hr ↦ by
    have hr_u := Set.uIoc_subset_uIcc hr
    have hr_I := Set.uIcc_subset_Icc s.property t.property hr_u
    exact (((B (x r - x s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul_of_nonneg_left ((hlip s ⟨r, hr_I⟩).trans
      (mul_le_mul_of_nonneg_left (dist_le_of_mem_uIcc hr_u) hM0)) (norm_nonneg B))
      (hder r hr_I) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [show |(t : ℝ) - (s : ℝ)| = dist s t by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]] at hint
  exact ((hint.trans_eq (show ‖B‖ * M ^ 2 * dist s t * dist s t = ‖B‖ * M ^ 2 * dist s t ^ 2
    by ring)).trans (mul_le_mul_of_nonneg_left (dist_Icc_sq_le_rpow_two_mul hab hα s t)
    (by positivity))).trans_eq (show _ = (‖B‖ * M ^ 2 * (max (b - a) 1 ^ (1 - (α : ℝ))) ^ 2) *
      dist s t ^ ((2 * α : ℝ≥0) : ℝ) by ring)

private lemma smoothRoughPathLift_chen [CompleteSpace W] (B : V →L[ℝ] V →L[ℝ] W) {x : ℝ → V}
    (hx : ContDiff ℝ 1 x) (s u t : Set.Icc a b) :
    (∫ r in (s : ℝ)..(t : ℝ), B (x r - x s) (deriv x r)) =
      (∫ r in (s : ℝ)..(u : ℝ), B (x r - x s) (deriv x r)) +
        (∫ r in (u : ℝ)..(t : ℝ), B (x r - x u) (deriv x r)) +
        B (x u - x s) (x t - x u) := by
  have hc : ∀ p : Set.Icc a b, Continuous (fun r ↦ B (x r - x p) (deriv x r)) := fun p ↦
    (B.continuous.comp (hx.continuous.sub continuous_const)).clm_apply hx.continuous_deriv_one
  have hcc : Continuous (fun r ↦ B (x u - x s) (deriv x r)) :=
    (B (x u - x s)).continuous.comp hx.continuous_deriv_one
  have hftc : (∫ r in (u : ℝ)..(t : ℝ), B (x u - x s) (deriv x r)) = B (x u - x s) (x t - x u) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦
      (B (x u - x s)).hasFDerivAt.comp_hasDerivAt r (hx.differentiable_one r).hasDerivAt)
      (hcc.intervalIntegrable _ _)).trans (map_sub _ _ _).symm
  have hright : (∫ r in (u : ℝ)..(t : ℝ), B (x r - x s) (deriv x r)) =
      (∫ r in (u : ℝ)..(t : ℝ), B (x r - x u) (deriv x r)) + B (x u - x s) (x t - x u) := by
    rw [show (fun r ↦ B (x r - x s) (deriv x r)) =
      fun r ↦ B (x r - x u) (deriv x r) + B (x u - x s) (deriv x r) from funext fun r ↦ by
        rw [show x r - x s = (x r - x u) + (x u - x s) by abel, map_add, add_apply],
      intervalIntegral.integral_add ((hc u).intervalIntegrable _ _)
        (hcc.intervalIntegrable _ _), hftc]
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hc s).intervalIntegrable _ _)
    ((hc s).intervalIntegrable _ _), hright]
  abel

/-- Canonical step-two $\alpha$-Hölder rough path lift of a $C^1$ path $x : \mathbb{R} \to V$
on $[a, b]$ ($\alpha \le 1$). -/
@[expose] noncomputable def smoothRoughPathLift [CompleteSpace W] (hab : a ≤ b) (hα : (α : ℝ) ≤ 1)
    (B : V →L[ℝ] V →L[ℝ] W) {x : ℝ → V} (hx : ContDiff ℝ 1 x) :
    HolderRoughPath B α (Set.Icc a b) :=
  let X₁ : TwoParamHolderSpace α (Set.Icc a b) V :=
    TwoParamHolderSpace.ofMem (fun st : Set.Icc a b × Set.Icc a b ↦ x st.2 - x st.1)
      (by exact smoothRoughPathLift_fst_mem hab hα hx)
  let X₂ : TwoParamHolderSpace (2 * α) (Set.Icc a b) W :=
    TwoParamHolderSpace.ofMem (fun st : Set.Icc a b × Set.Icc a b ↦
      ∫ r in (st.1 : ℝ)..(st.2 : ℝ), B (x r - x st.1) (deriv x r))
      (by exact smoothRoughPathLift_snd_mem hab hα B hx)
  ⟨(X₁, X₂), fun s u t ↦ by
    refine Prod.ext (by dsimp only [chenMul, X₁, TwoParamHolderSpace.ofMem_apply]; abel) ?_
    dsimp only [chenMul, X₁, X₂, TwoParamHolderSpace.ofMem_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply]
    exact smoothRoughPathLift_chen B hx s u t⟩

/-- Definitional expansion of `PaperLib.RoughPath.smoothRoughPathLift`. -/
theorem smoothRoughPathLift_def [CompleteSpace W] (hab : a ≤ b) (hα : (α : ℝ) ≤ 1)
    (B : V →L[ℝ] V →L[ℝ] W) {x : ℝ → V} (hx : ContDiff ℝ 1 x) :
    smoothRoughPathLift hab hα B hx =
      ⟨(TwoParamHolderSpace.ofMem (fun st : Set.Icc a b × Set.Icc a b ↦ x st.2 - x st.1)
          (smoothRoughPathLift hab hα B hx).val.1.memTwoParamHolder,
        TwoParamHolderSpace.ofMem
          (fun st : Set.Icc a b × Set.Icc a b ↦
            ∫ r in (st.1 : ℝ)..(st.2 : ℝ), B (x r - x st.1) (deriv x r))
          (smoothRoughPathLift hab hα B hx).val.2.memTwoParamHolder),
        (smoothRoughPathLift hab hα B hx).property⟩ := rfl

/-- First-level evaluation of `PaperLib.RoughPath.smoothRoughPathLift`. -/
@[simp, grind =] theorem fst_smoothRoughPathLift_apply [CompleteSpace W] (hab : a ≤ b)
    (hα : (α : ℝ) ≤ 1) (B : V →L[ℝ] V →L[ℝ] W) {x : ℝ → V} (hx : ContDiff ℝ 1 x)
    (s t : Set.Icc a b) : (smoothRoughPathLift hab hα B hx).val.1 (s, t) = x t - x s := rfl

/-- Second-level evaluation of `PaperLib.RoughPath.smoothRoughPathLift`. -/
@[simp, grind =] theorem snd_smoothRoughPathLift_apply [CompleteSpace W] (hab : a ≤ b)
    (hα : (α : ℝ) ≤ 1) (B : V →L[ℝ] V →L[ℝ] W) {x : ℝ → V} (hx : ContDiff ℝ 1 x)
    (s t : Set.Icc a b) : (smoothRoughPathLift hab hα B hx).val.2 (s, t) =
      ∫ r in (s : ℝ)..(t : ℝ), B (x r - x s) (deriv x r) := rfl

private lemma norm_intervalIntegral_sub_roughGerm_le {F : Type x} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace W] [CompleteSpace F]
    (hab : a ≤ b) (hα : (0 : ℝ) < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (X : HolderRoughPath B α (Set.Icc a b)) {x : ℝ → V} (hx : ContDiff ℝ 1 x)
    (hX1 : ∀ s t : Set.Icc a b, X.val.1 (s, t) = x t - x s)
    (hX2 : ∀ s t : Set.Icc a b, X.val.2 (s, t) = ∫ r in (s : ℝ)..(t : ℝ), B (x r - x s) (deriv x r))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    {M : ℝ} (hM0 : 0 ≤ M) (hder : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ M)
    (hg_cont : Continuous (fun r : ℝ ↦ Y.path (Set.projIcc a b hab r) (deriv x r)))
    {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hpq : p ≤ q) :
    ‖(∫ r in p..q, Y.path (Set.projIcc a b hab r) (deriv x r)) -
        roughGerm hab X Λ Y (p, q)‖ ≤
      ‖Y.remainder‖ * M * max (b - a) 1 ^ (1 - (α : ℝ)) *
        (timeControl (p, q) : ℝ) ^ (3 * (α : ℝ)) := by
  let p' : Set.Icc a b := ⟨p, hp⟩
  let q' : Set.Icc a b := ⟨q, hq⟩
  -- Step 1: Rewrite the two terms of `roughGerm` as Bochner interval integrals.
  have hc1 : Continuous (fun r ↦ Y.path p' (deriv x r)) :=
    (Y.path p').continuous.comp hx.continuous_deriv_one
  have hc2 : Continuous (fun r ↦ B (x r - x p) (deriv x r)) :=
    (B.continuous.comp (hx.continuous.sub continuous_const)).clm_apply hx.continuous_deriv_one
  have hc3 : Continuous (fun r ↦ Y.deriv p' (x r - x p) (deriv x r)) :=
    ((Y.deriv p').continuous.comp (hx.continuous.sub continuous_const)).clm_apply
      hx.continuous_deriv_one
  have ht1 : Y.path p' (X.val.1 (p', q')) = ∫ r in p..q, Y.path p' (deriv x r) := by
    rw [hX1 p' q', map_sub]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ (Y.path p').hasFDerivAt.comp_hasDerivAt r (hx.differentiable_one r).hasDerivAt)
      (hc1.intervalIntegrable p q)).symm
  have ht2 :
      Λ (Y.deriv p') (X.val.2 (p', q')) = ∫ r in p..q, Y.deriv p' (x r - x p) (deriv x r) := by
    rw [hX2 p' q', ← (Λ (Y.deriv p')).intervalIntegral_comp_comm (hc2.intervalIntegrable p q)]
    simp only [hΛ]
  -- Step 2: Combine into the integral of `Y.remainder (p', r') (deriv x r)`.
  have hdiff : (∫ r in p..q, Y.path (Set.projIcc a b hab r) (deriv x r)) -
        roughGerm hab X Λ Y (p, q) =
      ∫ r in p..q, (Y.path (Set.projIcc a b hab r) (deriv x r) -
        (Y.path p' (deriv x r) + Y.deriv p' (x r - x p) (deriv x r))) := by
    rw [show (p, q) = ((p' : ℝ), (q' : ℝ)) from rfl, roughGerm_coe, ht1, ht2,
      ← intervalIntegral.integral_add (hc1.intervalIntegrable p q) (hc3.intervalIntegrable p q)]
    exact (intervalIntegral.integral_sub (hg_cont.intervalIntegrable p q)
      ((hc1.add hc3).intervalIntegrable p q)).symm
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖Y.remainder‖ * M *
      (q - p) ^ ((2 * α : ℝ≥0) : ℝ)) (f := fun r ↦ Y.path (Set.projIcc a b hab r) (deriv x r) -
        (Y.path p' (deriv x r) + Y.deriv p' (x r - x p) (deriv x r))) fun r hr ↦ by
    have hr_u := Set.uIoc_subset_uIcc hr
    have hr_I := Set.uIcc_subset_Icc hp hq hr_u
    let r' : Set.Icc a b := ⟨r, hr_I⟩
    rw [show Y.path (Set.projIcc a b hab r) (deriv x r) -
          (Y.path p' (deriv x r) + Y.deriv p' (x r - x p) (deriv x r)) =
        Y.remainder (p', r') (deriv x r) by
      rw [Set.projIcc_of_mem hab hr_I, ControlledPath.remainder_apply, hX1 p' r', sub_apply,
        sub_apply]; abel]
    have hdist : dist p' r' ≤ q - p :=
      (dist_le_of_mem_uIcc (s := p') (t := q') hr_u).trans_eq (dist_Icc_of_le hpq)
    exact (((Y.remainder (p', r')).le_opNorm _).trans (mul_le_mul
      (Y.remainder.norm_apply_le p' r') (hder r hr_I) (norm_nonneg _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
        hdist (2 * α).coe_nonneg) (norm_nonneg _)) hM0).trans_eq (by ring))
  -- Step 3: Upgrade `(q - p) ^ (2 * α + 1)` to `(q - p) ^ (3 * α)` via `α ≤ 1`.
  rw [← hdiff, abs_of_nonneg (sub_nonneg.mpr hpq)] at hint
  rw [timeControl_of_le hpq]
  have hne : ((2 * α : ℝ≥0) : ℝ) + (α : ℝ) ≠ 0 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith
  have hpow : (q - p) ^ ((2 * α : ℝ≥0) : ℝ) * (q - p) ≤
      max (b - a) 1 ^ (1 - (α : ℝ)) * (q - p) ^ (3 * (α : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (dist_Icc_le_rpow_of_le_one hab hα1 p' q')
      (Real.rpow_nonneg (dist_nonneg (x := p') (y := q')) ((2 * α : ℝ≥0) : ℝ))
    rw [dist_Icc_of_le hpq] at h1
    exact h1.trans_eq (by
      rw [show (q - p) ^ ((2 * α : ℝ≥0) : ℝ) * (max (b - a) 1 ^ (1 - (α : ℝ)) *
          (q - p) ^ (α : ℝ)) = max (b - a) 1 ^ (1 - (α : ℝ)) *
          ((q - p) ^ ((2 * α : ℝ≥0) : ℝ) * (q - p) ^ (α : ℝ)) by ring,
        ← Real.rpow_add' (sub_nonneg.mpr hpq) hne, NNReal.coe_mul, NNReal.coe_ofNat]
      congr 2; ring)
  exact ((hint.trans_eq (show ‖Y.remainder‖ * M * (q - p) ^ ((2 * α : ℝ≥0) : ℝ) * (q - p) =
    (‖Y.remainder‖ * M) * ((q - p) ^ ((2 * α : ℝ≥0) : ℝ) * (q - p)) by ring)).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))).trans_eq (by ring)

/-- Bochner Riemann–Stieltjes integral representation of `RoughPath.roughIntegral` for a $C^1$
driver ($1/3 < \alpha \le 1$). -/
theorem roughIntegral_eq_intervalIntegral_of_contDiff {F : Type x} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace W] [CompleteSpace F]
    (hab : a ≤ b) (hα : (1 / 3 : ℝ) < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (X : HolderRoughPath B α (Set.Icc a b)) {x : ℝ → V} (hx : ContDiff ℝ 1 x)
    (hX1 : ∀ s t : Set.Icc a b, X.val.1 (s, t) = x t - x s)
    (hX2 : ∀ s t : Set.Icc a b, X.val.2 (s, t) = ∫ r in (s : ℝ)..(t : ℝ), B (x r - x s) (deriv x r))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s t : Set.Icc a b) :
    roughIntegral hab X Λ Y (s, t) =
      ∫ r in (s : ℝ)..(t : ℝ), Y.path (Set.projIcc a b hab r) (deriv x r) := by
  have hα_pos : (0 : ℝ≥0) < α := by exact_mod_cast (by linarith : (0 : ℝ) < (α : ℝ))
  have hg_cont : Continuous (fun r : ℝ ↦ Y.path (Set.projIcc a b hab r) (deriv x r)) :=
    ((Y.continuous_path hα_pos).comp continuous_projIcc).clm_apply hx.continuous_deriv_one
  let I : ℝ × ℝ → F := fun pq ↦ ∫ r in pq.1..pq.2, Y.path (Set.projIcc a b hab r) (deriv x r)
  obtain ⟨M, hM0, hder, _⟩ := contDiff_one_lipschitz_Icc hab hx
  -- Step 1: Verify the rough-germ coboundary bound with respect to `timeControl`.
  have hcob_tc : ∀ ⦃p u q : ℝ⦄, p ∈ Set.Icc a b → u ∈ Set.Icc a b → q ∈ Set.Icc a b →
      p ≤ u → u ≤ q → ‖germCoboundary (roughGerm hab X Λ Y) (p, u, q)‖ ≤
        roughCoboundaryConst X Λ Y * (timeControl (p, q) : ℝ) ^ (3 * (α : ℝ)) :=
    fun _ _ _ hp hu hq hpu huq ↦ by
      rw [timeControl_of_le (hpu.trans huq)]
      exact norm_germCoboundary_roughGerm_le X Λ hΛ Y hp hu hq hpu huq
  -- Step 2: Match `I` with `sewingMap (roughGerm hab X Λ Y)` on ordered pairs `p ≤ q`.
  have hord_eq : ∀ ⦃p q : ℝ⦄, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      I (p, q) = sewingMap (roughGerm hab X Λ Y) (p, q) :=
    eq_sewingMap_of_isOrderedAdditiveOn_of_continuousOn_control
      (C := ‖Y.remainder‖ * M * max (b - a) 1 ^ (1 - (α : ℝ)))
      (isControlOn_timeControl (Set.Icc a b)) continuous_timeControl.continuousOn
      (by linarith : (1 : ℝ) < 3 * (α : ℝ)) (roughCoboundaryConst_nonneg X Λ Y) hcob_tc
      (fun p u q _ _ _ _ _ ↦ (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable p u) (hg_cont.intervalIntegrable u q)).symm)
      fun p q hp hq hpq ↦
        norm_intervalIntegral_sub_roughGerm_le hab (by linarith) hα1 X hx hX1 hX2 Λ hΛ Y
          hM0 hder hg_cont hp hq hpq
  -- Step 3: Conclude for arbitrary `s, t ∈ [a, b]` using antisymmetry of `sewingMap` and `I`.
  rw [roughIntegral_apply]
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact (hord_eq s.property t.property hst).symm
  · rw [sewingMap_swap (isControlOn_timeControl (Set.Icc a b)) continuous_timeControl.continuousOn
      (by linarith : (1 : ℝ) < 3 * (α : ℝ))
          (roughCoboundaryConst_nonneg X Λ Y) hcob_tc t.property s.property,
      ← hord_eq t.property s.property hts, show I ((t : ℝ), (s : ℝ)) =
        ∫ r in (t : ℝ)..(s : ℝ), Y.path (Set.projIcc a b hab r) (deriv x r) from rfl,
      intervalIntegral.integral_symm (s : ℝ) (t : ℝ), neg_neg]

private lemma isControlledPath_of_contDiff_ode (hab : a ≤ b) (hα1 : (α : ℝ) ≤ 1)
    {X : HolderRoughPath B α (Set.Icc a b)} {x : ℝ → V} (hx : ContDiff ℝ 1 x)
    (hX1 : ∀ s t : Set.Icc a b, X.val.1 (s, t) = x t - x s) (L : E →L[ℝ] (V →L[ℝ] E))
    {y : ℝ → E} (hy : ContDiff ℝ 1 y)
    (hode : ∀ t ∈ Set.Icc a b, deriv y t = L (y t) (deriv x t)) :
    IsControlledPath α (X.val.1 : Set.Icc a b × Set.Icc a b → V)
      (fun t : Set.Icc a b ↦ y t) (fun t : Set.Icc a b ↦ L (y t)) := by
  obtain ⟨Mx, hMx0, hderx, _⟩ := contDiff_one_lipschitz_Icc hab hx
  obtain ⟨My, hMy0, _, hlipy⟩ := contDiff_one_lipschitz_Icc hab hy
  refine ⟨⟨⟨‖L‖ * My * max (b - a) 1 ^ (1 - (α : ℝ)), by positivity⟩, fun s t ↦ ?_⟩,
    ⟨⟨‖L‖ * My * Mx * (max (b - a) 1 ^ (1 - (α : ℝ))) ^ 2, by positivity⟩, fun s t ↦ ?_⟩⟩
  · dsimp only
    rw [← map_sub L]
    exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hlipy s t).trans
      (mul_le_mul_of_nonneg_left (dist_Icc_le_rpow_of_le_one hab hα1 s t) hMy0))
      (norm_nonneg L))).trans_eq
      (show _ = (‖L‖ * My * max (b - a) 1 ^ (1 - (α : ℝ))) * dist s t ^ (α : ℝ) by ring)
  · rw [controlledRemainder_apply, hX1 s t]
    let g : ℝ → E := fun r ↦ y r - L (y s) (x r)
    have hdg : ∀ r : ℝ, HasDerivAt g (deriv y r - L (y s) (deriv x r)) r := fun r ↦
      (hy.differentiable_one r).hasDerivAt.sub
        ((L (y s)).hasFDerivAt.comp_hasDerivAt r (hx.differentiable_one r).hasDerivAt)
    have hmv := (convex_uIcc (s : ℝ) (t : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ (hdg r).differentiableAt) (C := ‖L‖ * My * Mx * dist s t) (fun r hr ↦ by
        have hr_I := Set.uIcc_subset_Icc s.property t.property hr
        rw [(hdg r).deriv, hode r hr_I, ← sub_apply, ← map_sub L]
        exact (((L (y r - y s)).le_opNorm _).trans (mul_le_mul ((L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hlipy s ⟨r, hr_I⟩).trans (mul_le_mul_of_nonneg_left
            (dist_le_of_mem_uIcc hr) hMy0)) (norm_nonneg L))) (hderx r hr_I) (norm_nonneg _)
          (by positivity))).trans_eq (by ring)) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show g t - g s = y t - y s - L (y s) (x t - x s) by dsimp only [g]; rw [map_sub]; abel,
      Real.norm_eq_abs, show |(t : ℝ) - (s : ℝ)| = dist s t by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]] at hmv
    exact ((hmv.trans_eq (show ‖L‖ * My * Mx * dist s t * dist s t =
      ‖L‖ * My * Mx * dist s t ^ 2 by ring)).trans (mul_le_mul_of_nonneg_left
      (dist_Icc_sq_le_rpow_two_mul hab hα1 s t) (by positivity))).trans_eq
      (show _ = (‖L‖ * My * Mx * (max (b - a) 1 ^ (1 - (α : ℝ))) ^ 2) *
        dist s t ^ ((2 * α : ℝ≥0) : ℝ) by ring)

section SmoothODE
variable [CompleteSpace W] [CompleteSpace E] (hab : a ≤ b) (hα : (1 / 3 : ℝ) < (α : ℝ))
  (hα1 : (α : ℝ) ≤ 1) (X : HolderRoughPath B α (Set.Icc a b)) {x : ℝ → V} (hx : ContDiff ℝ 1 x)
  (hX1 : ∀ s t : Set.Icc a b, X.val.1 (s, t) = x t - x s)
  (hX2 : ∀ s t : Set.Icc a b, X.val.2 (s, t) = ∫ r in (s : ℝ)..(t : ℝ), B (x r - x s) (deriv x r))
  (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
  (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (L : E →L[ℝ] (V →L[ℝ] E))
include hα hα1 hx hX1 hX2 hΛ

/-- Every classical $C^1$ ODE solution $y'(t) = L(y(t))(x'(t))$ on $[a, b]$ with $y(a) = y_0$
defines a controlled solution of `RoughPath.IsLinearRDESolution` ($1/3 < \alpha \le 1$). -/
theorem isLinearRDESolution_of_contDiff_ode {y₀ : E} {y : ℝ → E} (hy : ContDiff ℝ 1 y)
    (hya : y a = y₀) (hode : ∀ t ∈ Set.Icc a b, deriv y t = L (y t) (deriv x t)) :
    ∃ Y : ControlledPath α a b hab X.val.1 E,
      (∀ t : Set.Icc a b, Y.path t = y t) ∧ IsLinearRDESolution hab X Λ L y₀ Y := by
  -- Step 1: Package `(y|_{[a, b]}, L ∘ y|_{[a, b]})` as a controlled path over `X`.
  have hctrl := isControlledPath_of_contDiff_ode hab hα1 hx hX1 L hy hode
  let Y := ControlledPath.ofIsControlledPath (hab := hab) (X := X.val.1)
    (fun t : Set.Icc a b ↦ y t) (fun t : Set.Icc a b ↦ L (y t)) hctrl
  -- Step 2: Identify its rough integral with `y t - y₀` via the Bochner integral representation.
  refine ⟨Y, fun _ ↦ rfl, rfl, fun t ↦ ?_⟩
  rw [roughIntegral_eq_intervalIntegral_of_contDiff hab hα hα1 X hx hX1 hX2 Λ hΛ (Y.mapCLM L),
    coe_controlledBasepoint, intervalIntegral.integral_congr (g := deriv y) fun r hr ↦ by
      have hr_I := Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab) t.property hr
      rw [ControlledPath.mapCLM_path, Set.projIcc_of_mem hab hr_I, hode r hr_I]; rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ (hy.differentiable_one r).hasDerivAt)
      (hy.continuous_deriv_one.intervalIntegrable _ _), hya]
  change y t = y₀ + (y t - y₀)
  abel

/-- For a $C^1$ driver, `RoughPath.linearRDESolution` coincides pointwise on $[a, b]$ with any
classical $C^1$ ODE solution $y'(t) = L(y(t))(x'(t))$ with $y(a) = y_0$ ($1/3 < \alpha \le 1$). -/
theorem linearRDESolution_path_eq_of_contDiff_ode {y₀ : E} {y : ℝ → E} (hy : ContDiff ℝ 1 y)
    (hya : y a = y₀) (hode : ∀ t ∈ Set.Icc a b, deriv y t = L (y t) (deriv x t))
    (t : Set.Icc a b) : (linearRDESolution hab X Λ hΛ hα L y₀).path t = y t := by
  obtain ⟨Y, hYp, hY⟩ := isLinearRDESolution_of_contDiff_ode hab hα hα1 X hx hX1 hX2 Λ hΛ L hy hya
    hode
  rw [← eq_linearRDESolution_of_isLinearRDESolution hΛ hα hY, hYp t]

/-- Integral-equation form of `RoughPath.linearRDESolution` for a $C^1$ driver. -/
theorem linearRDESolution_path_eq_add_intervalIntegral (y₀ : E) (t : Set.Icc a b) :
    (linearRDESolution hab X Λ hΛ hα L y₀).path t = y₀ + ∫ r in a..(t : ℝ),
      L ((linearRDESolution hab X Λ hΛ hα L y₀).path (Set.projIcc a b hab r)) (deriv x r) := by
  have hspec := (linearRDESolution_spec hab X Λ hΛ hα L y₀).2 t
  rw [roughIntegral_eq_intervalIntegral_of_contDiff hab hα hα1 X hx hX1 hX2 Λ hΛ] at hspec
  simpa only [coe_controlledBasepoint, ControlledPath.mapCLM_path] using hspec

/-- Converse smooth-driver equivalence: `RoughPath.linearRDESolution` extends to a global
$y \in C^1(\mathbb{R}, E)$ solving $y(a) = y_0$ and $y'(t) = L(y(t))(x'(t))$ on $[a, b]$. -/
theorem exists_contDiff_ode_extension_linearRDESolution (y₀ : E) :
    ∃ y : ℝ → E, ContDiff ℝ 1 y ∧ y a = y₀ ∧
      (∀ t : Set.Icc a b, y t = (linearRDESolution hab X Λ hΛ hα L y₀).path t) ∧
      (∀ t ∈ Set.Icc a b, deriv y t = L (y t) (deriv x t)) := by
  let Y := linearRDESolution hab X Λ hΛ hα L y₀
  let f : ℝ → E := fun r ↦ L (Y.path (Set.projIcc a b hab r)) (deriv x r)
  let y : ℝ → E := fun u ↦ y₀ + ∫ r in a..u, f r
  have hα_pos : (0 : ℝ≥0) < α := by exact_mod_cast (by linarith : (0 : ℝ) < (α : ℝ))
  have hf_cont : Continuous f :=
    (L.continuous.comp ((Y.continuous_path hα_pos).comp continuous_projIcc)).clm_apply
      hx.continuous_deriv_one
  have hderiv : ∀ u : ℝ, HasDerivAt y (f u) u := fun u ↦
    (hf_cont.integral_hasStrictDerivAt a u).hasDerivAt.const_add y₀
  have hyeq : ∀ t : Set.Icc a b, y t = Y.path t := fun t ↦
    (linearRDESolution_path_eq_add_intervalIntegral hab hα hα1 X hx hX1 hX2 Λ hΛ L y₀ t).symm
  refine ⟨y, contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hderiv u).differentiableAt,
    by simpa only [show deriv y = f from funext fun u ↦ (hderiv u).deriv] using hf_cont⟩,
    by simp [y], hyeq, fun t ht ↦ ?_⟩
  rw [(hderiv t).deriv]
  dsimp only [f]
  rw [Set.projIcc_of_mem hab ht, ← hyeq ⟨t, ht⟩]

end SmoothODE
end SmoothDriver

section SanityCheck

example :
    Nonempty (HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1)) :=
  ⟨smoothRoughPathLift (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num)
    (ContinuousLinearMap.mul ℝ ℝ) contDiff_id⟩

end SanityCheck

end PaperLib.RoughPath

end
