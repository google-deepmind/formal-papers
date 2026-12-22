/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HalfSpaceReflection
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.PDE.Regularity.Hessian.MeanOscillation
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Boundary Schauder Estimates on the Upper Half-Space

This module establishes the boundary `C^{2,α}` Schauder estimates on the upper half-space
`ℝ₊^{n+1} = {x : x 0 > 0}` for classical solutions vanishing on the flat boundary `{x 0 = 0}`,
building directly on the `W^{2,2}` odd-reflection construction in `HalfSpaceReflection.lean`.

## Main declarations

* `TauCeti.PDE.boundary_campanato_decay`: Campanato decay and average-convergence bounds for the
  reflected Hessian `oddReflHess n H z` at boundary points `z ∈ {x 0 = 0}`.
* `TauCeti.PDE.exists_holderOnWith_halfSpace_laplacian`: scale-invariant boundary `C^{2,α}`
  Schauder estimate on `closedUpperHalfSpace n ∩ closedBall 0 (R / 2)` for the Laplacian.
* `TauCeti.PDE.exists_holderOnWith_halfSpace_constCoeff`: constant-coefficient uniformly elliptic
  boundary `C^{2,α}` Schauder estimate on `closedUpperHalfSpace n ∩ closedBall 0 (R / 2)`,
  reduced to the Laplacian via symmetric positive-definite factorization preserving the normal.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.1 and Theorem 6.6.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Chapters 4–5.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section HalfSpaceSchauderHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem volume_ball_unit_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne

private theorem volume_ball_toReal_eq (z : E) {r : ℝ} (hr : 0 < r) :
    (volume (ball z r)).toReal = (volume (ball (0 : E) 1)).toReal * r ^ (n + 1) := by
  rw [Measure.addHaar_ball_of_pos volume z hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, mul_comm]

private theorem restrict_closedBall_eq_ball (z : E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).restrict (closedBall z r) = volume.restrict (ball z r) :=
  Measure.restrict_congr_set (Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume z r hr.ne')

private theorem isFiniteMeasure_restrict_ball (z : E) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball z r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private theorem norm_sub_coord0_single_le (x : E) :
    ‖x - (x 0) • EuclideanSpace.single (0 : Fin (n + 1)) 1‖ ≤ ‖x‖ := by
  have hsq : ‖x - (x 0) • EuclideanSpace.single (0 : Fin (n + 1)) 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; simp [sq_nonneg]
    · simp [hi]
  nlinarith [norm_nonneg (x - (x 0) • EuclideanSpace.single (0 : Fin (n + 1)) 1), norm_nonneg x]

/-- Cauchy–Schwarz for averages on a ball: `(⨍_{B_r} ‖f‖)² ≤ ⨍_{B_r} ‖f‖²`. -/
private theorem sq_setAverage_norm_le_setAverage_norm_sq {F : Type*} [NormedAddCommGroup F]
    {z : E} {r : ℝ} (hr : 0 < r) {f : E → F}
    (hf : IntegrableOn (fun x => ‖f x‖) (ball z r) volume)
    (hf2 : IntegrableOn (fun x => ‖f x‖ ^ 2) (ball z r) volume) :
    (⨍ x in ball z r, ‖f x‖) ^ 2 ≤ ⨍ x in ball z r, ‖f x‖ ^ 2 := by
  set a : ℝ := ⨍ x in ball z r, ‖f x‖
  set m : ℝ := (volume (ball z r)).toReal
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict_ball _ _
  have ha_int : ∫ x in ball z r, ‖f x‖ = a * m := by
    rw [show a = ⨍ x in ball z r, ‖f x‖ from rfl, setAverage_eq, smul_eq_mul, inv_mul_eq_div,
      Measure.real, div_mul_cancel₀ _ hm.ne']
  have h1 : IntegrableOn (fun x => ‖f x‖ ^ 2 - (2 * a) * ‖f x‖) (ball z r) volume :=
    hf2.sub (hf.const_mul (2 * a))
  have h0 : 0 ≤ ∫ x in ball z r, (‖f x‖ - a) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x => (‖f x‖ - a) ^ 2) = fun x => (‖f x‖ ^ 2 - (2 * a) * ‖f x‖) + a ^ 2 :=
    funext fun x => by ring
  rw [hexp, integral_add h1 integrableOn_const, integral_sub hf2 (hf.const_mul (2 * a)),
    integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, ha_int] at h0
  have havg2 : ⨍ x in ball z r, ‖f x‖ ^ 2 = (∫ x in ball z r, ‖f x‖ ^ 2) / m := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real]
  rw [havg2, le_div_iff₀ hm]
  nlinarith

private theorem opNorm_innerSL_comp (A : E →L[ℝ] E) :
    ‖(innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).comp A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
    change ‖innerSL ℝ (A v)‖ ≤ ‖A‖ * ‖v‖
    rw [innerSL_apply_norm]
    exact A.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have h1 := ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).comp A).le_opNorm v
    change ‖innerSL ℝ (A v)‖ ≤ _ at h1
    rwa [innerSL_apply_norm] at h1

private theorem contDiffOn_two_of_hasFDerivAt {U : Set E} {u : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hU : IsOpen U) (hH_cont : ContinuousOn H U)
    (hu_diff : ∀ x ∈ U, HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ U, HasFDerivAt g (H x) x) :
    ContDiffOn ℝ 2 u U := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y => innerSL ℝ (g y), ⟨U, hU.mem_nhds hx, hu_diff⟩, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y => (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).comp (H y),
    ⟨U, hU.mem_nhds hx, fun y hy =>
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).hasFDerivAt.comp y (hg_diff y hy)⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨U, hU.mem_nhds hx,
    ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ))).continuous.comp_continuousOn hH_cont⟩

private theorem fderiv_fderiv_eq_innerSL_comp {U : Set E} {u : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hU : IsOpen U)
    (hu_diff : ∀ x ∈ U, HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ U, HasFDerivAt g (H x) x) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ u) x = (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).comp (H x) := by
  have heq : fderiv ℝ u =ᶠ[𝓝 x] fun y => innerSL ℝ (g y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hu_diff y hy).fderiv
  rw [heq.fderiv_eq]
  exact ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).hasFDerivAt.comp x (hg_diff x hx)).fderiv

private theorem norm_iteratedFDeriv_two_eq_of_hasFDerivAt {U : Set E} {u : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hU : IsOpen U)
    (hu_diff : ∀ x ∈ U, HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ U, HasFDerivAt g (H x) x) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖H x‖ := by
  rw [← (continuousMultilinearCurryFin2 ℝ E ℝ).norm_map (iteratedFDeriv ℝ 2 u x),
    continuousMultilinearCurryFin2_iteratedFDeriv_two,
    fderiv_fderiv_eq_innerSL_comp hU hu_diff hg_diff hx, opNorm_innerSL_comp]

private theorem norm_iteratedFDeriv_two_sub_eq {U : Set E} {u : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hU : IsOpen U)
    (hu_diff : ∀ x ∈ U, HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ U, HasFDerivAt g (H x) x) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ = ‖H x - H y‖ := by
  rw [← norm_fderiv_fderiv_sub,
    fderiv_fderiv_eq_innerSL_comp hU hu_diff hg_diff hx,
    fderiv_fderiv_eq_innerSL_comp hU hu_diff hg_diff hy,
    ← ContinuousLinearMap.comp_sub, opNorm_innerSL_comp]

private theorem laplacian_eq_traceCLM_of_hasFDerivAt {U : Set E} {u : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hU : IsOpen U)
    (hu_diff : ∀ x ∈ U, HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ U, HasFDerivAt g (H x) x) {x : E} (hx : x ∈ U) :
    Δ u x = traceCLM ℝ E (H x) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) x,
    traceCLM_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_fderiv_eq_innerSL_comp hU hu_diff hg_diff hx,
    real_inner_comm]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem adjoint_eq_self_of_hasFDerivAt {U : Set E} {u : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hU : IsOpen U) (hH_cont : ContinuousOn H U)
    (hu_diff : ∀ x ∈ U, HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ U, HasFDerivAt g (H x) x) {x : E} (hx : x ∈ U) :
    (H x).adjoint = H x := by
  have hcd := (contDiffOn_two_of_hasFDerivAt hU hH_cont hu_diff hg_diff).contDiffAt
    (hU.mem_nhds hx)
  have hsymm := hcd.isSymmSndFDerivAt (by simp)
  have hff := fderiv_fderiv_eq_innerSL_comp hU hu_diff hg_diff hx
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have h1 := hsymm w v
  rw [hff] at h1
  simpa using h1

private theorem hasFDerivAt_half_coord0_sq (c : ℝ) (q : E) :
    HasFDerivAt (fun y : E => (2⁻¹ : ℝ) * c * (y 0) ^ 2)
      (innerSL ℝ ((c * q 0) • EuclideanSpace.single (0 : Fin (n + 1)) 1)) q := by
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hproj : HasFDerivAt (fun y : E => y 0) (innerSL ℝ e0) q := by
    have hEq : (fun y : E => y 0) = (innerSL ℝ e0 : E → ℝ) := by funext y; simp [e0]
    rw [hEq]; exact (innerSL ℝ e0).hasFDerivAt
  have hsq : HasFDerivAt (fun y : E => (y 0) ^ 2)
      ((q 0) • innerSL ℝ e0 + (q 0) • innerSL ℝ e0) q := by
    simpa only [Pi.mul_def, sq] using hproj.mul hproj
  have hmul := hsq.const_mul ((2⁻¹ : ℝ) * c)
  convert hmul using 1
  ext w
  simp only [innerSL_apply_apply, real_inner_smul_left, e0, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_one, one_mul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_half_inner_quad (A : E →L[ℝ] E) (p y : E) :
    HasFDerivAt (fun x : E => (2⁻¹ : ℝ) * ⟪A (x - p), x - p⟫_ℝ)
      (innerSL ℝ (((2⁻¹ : ℝ) • (A + A.adjoint)) (y - p))) y := by
  have hsub : HasFDerivAt (fun x : E => x - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  have hA : HasFDerivAt (fun x : E => A (x - p)) A y := by
    have h1 := A.hasFDerivAt.comp y hsub
    rwa [ContinuousLinearMap.comp_id] at h1
  have hmul := (hA.inner ℝ hsub).const_mul (2⁻¹ : ℝ)
  convert hmul using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [innerSL_apply_apply, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, RCLike.conj_to_real,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [real_inner_comm (y - p) (A v)]

private theorem norm_sub_symmetrize_le {B A : E →L[ℝ] E} (hB : B.adjoint = B) :
    ‖B - (2⁻¹ : ℝ) • (A + A.adjoint)‖ ≤ ‖B - A‖ := by
  have hEq : B - (2⁻¹ : ℝ) • (A + A.adjoint) = (2⁻¹ : ℝ) • ((B - A) + (B - A).adjoint) := by
    rw [map_sub, hB]; refine ContinuousLinearMap.ext fun v => ?_
    simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply]; module
  rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc (2⁻¹ : ℝ) * ‖(B - A) + (B - A).adjoint‖
      ≤ (2⁻¹ : ℝ) * (‖B - A‖ + ‖(B - A).adjoint‖) := by gcongr; exact norm_add_le _ _
    _ = (2⁻¹ : ℝ) * (‖B - A‖ + ‖B - A‖) := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖B - A‖ := by ring

private theorem holderOnWith_closedUpperHalfSpace_inter_closedBall {F : Type*}
    [PseudoMetricSpace F] {f : E → F} {C α : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (closedUpperHalfSpace n ∩ closedBall (0 : E) r))
    (hhol : HolderOnWith C α f (upperHalfSpace n ∩ closedBall (0 : E) r)) :
    HolderOnWith C α f (closedUpperHalfSpace n ∩ closedBall (0 : E) r) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 0 = 1 := by simp [e0]
  let pt : E → ℝ → E := fun w t => (1 - t) • w + (t * (r / 2)) • e0
  have hmem : ∀ w ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) r,
      ∀ t ∈ Ioo (0 : ℝ) (1 / 2), pt w t ∈ upperHalfSpace n ∩ closedBall (0 : E) r :=
      fun w hw t ht => by
    have hw_norm : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw.2
    refine ⟨?_, ?_⟩
    · change 0 < (pt w t) 0
      simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_zero, mul_one]
      have hw0 : 0 ≤ w 0 := hw.1
      nlinarith [ht.1, ht.2]
    · rw [mem_closedBall, dist_zero_right]
      calc ‖pt w t‖ ≤ ‖(1 - t) • w‖ + ‖(t * (r / 2)) • e0‖ := norm_add_le _ _
        _ = (1 - t) * ‖w‖ + t * (r / 2) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg (mul_nonneg ht.1.le (by positivity)), he0_norm, mul_one]
        _ ≤ (1 - t) * r + t * (r / 2) := by gcongr; linarith [ht.2]
        _ ≤ r := by nlinarith [ht.1]
  have htend : ∀ w ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) r,
      Tendsto (pt w) (𝓝[>] 0) (𝓝[closedUpperHalfSpace n ∩ closedBall (0 : E) r] w) :=
      fun w hw => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (pt w) (𝓝 0) (𝓝 (pt w 0)) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          ((continuous_id.mul continuous_const).smul continuous_const) |>.tendsto 0
      simpa [pt] using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have hm := hmem w hw t ht
      exact ⟨show (0 : ℝ) ≤ (pt w t) 0 from le_of_lt hm.1, hm.2⟩
  have hlim_l :
      Tendsto (fun t => dist (f (pt x t)) (f (pt y t))) (𝓝[>] 0) (𝓝 (dist (f x) (f y))) :=
    ((hcont x hx).tendsto.comp (htend x hx)).dist ((hcont y hy).tendsto.comp (htend y hy))
  have hlim_r : Tendsto (fun t => (C : ℝ) * dist (pt x t) (pt y t) ^ (α : ℝ)) (𝓝[>] 0)
      (𝓝 ((C : ℝ) * dist x y ^ (α : ℝ))) :=
    tendsto_const_nhds.mul ((Real.continuous_rpow_const α.coe_nonneg).continuousAt.tendsto.comp
      (((htend x hx).mono_right nhdsWithin_le_nhds).dist
        ((htend y hy).mono_right nhdsWithin_le_nhds)))
  refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  exact hhol.dist_le (hmem x hx t ht) (hmem y hy t ht)

end HalfSpaceSchauderHelpers

/-! ### Section 4: Boundary Campanato Decay -/

section HalfSpaceCampanatoDecay

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Boundary Campanato decay for the reflected Hessian.** Let `0 < α < 1`. There is a constant
`C ≥ 0` depending only on `n` and `α` such that for any `u, g, H` on
`closedUpperHalfSpace n ∩ ball 0 (4 * R)` vanishing on `{x 0 = 0}` with `‖H‖ ≤ M_H` and
`α`-Hölder Laplacian constant `K`, at every `z ∈ boundaryHyperplane n ∩ closedBall 0 R` and
every `0 < r ≤ R`, `H̃ = oddReflHess n H z` satisfies both the quadratic mean-oscillation bound
and the ball-average convergence bound at rate `r^α`. -/
theorem boundary_campanato_decay {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R M_H : ℝ} {K : ℝ≥0} {u : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E}
        {z : E},
        0 < R → z ∈ boundaryHyperplane n ∩ closedBall (0 : E) R →
        ContinuousOn u (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ContinuousOn g (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ContinuousOn H (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        (∀ x ∈ boundaryHyperplane n ∩ ball (0 : E) (4 * R), u x = 0) →
        (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R),
          HasFDerivAt u (innerSL ℝ (g x)) x) →
        (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R), HasFDerivAt g (H x) x) →
        (∀ x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R), ‖H x‖ ≤ M_H) →
        HolderOnWith K α (fun x => traceCLM ℝ E (H x))
          (upperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ∀ {r : ℝ}, 0 < r → r ≤ R →
          (⨍ x in ball z r,
            ‖oddReflHess n H z x - ⨍ y in ball z r, oddReflHess n H z y‖ ^ 2 ≤
            (C * (K + R ^ (-(α : ℝ)) * M_H) * r ^ (α : ℝ)) ^ 2) ∧
          ‖(⨍ y in ball z r, oddReflHess n H z y) - oddReflHess n H z z‖ ≤
            C * (K + R ^ (-(α : ℝ)) * M_H) * r ^ (α : ℝ) := by
  set D_n : ℝ := 2 ^ (3 * n + 13) * ((n : ℝ) + 2) ^ 2
  set A_n : ℝ := ((n : ℝ) + 1) ^ 2 * (4 * D_n)
  set C_f : ℝ := ((n : ℝ) + 1) ^ 2 * (4 * D_n + 2)
  have hA_n : 0 ≤ A_n := by positivity
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  have hα_lt : (α : ℝ) < 1 := hα1
  set exp_α : ℝ := (n : ℝ) + 3
  set exp_β : ℝ := (n : ℝ) + 1 + 2 * (α : ℝ)
  have hβα : exp_β < exp_α := by simp only [exp_α, exp_β]; linarith
  obtain ⟨ε₀, C_dec, hε₀, hC_dec, hiter⟩ :=
    exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA_n hβα hβα
  set C₁ : ℝ := √(C_dec * (4 * ((n : ℝ) + 2) ^ 2 + C_f))
  have hC₁_nonneg : 0 ≤ C₁ := Real.sqrt_nonneg _
  set campConst : ℝ := 2 ^ (n + 1) / (1 - 2 ^ (-(α : ℝ)))
  have h2neg : (2 : ℝ) ^ (-(α : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcamp_nonneg : 0 ≤ campConst := div_nonneg (by positivity) (by linarith)
  set C : ℝ := max C₁ (campConst * C₁)
  refine ⟨C, le_trans hC₁_nonneg (le_max_left _ _), ?_⟩
  intro R M_H K u g H z hR hz hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK
  obtain ⟨W, hW_hess, hHT_contAt_z, hHT_norm, htr_bound, hW_pde⟩ :=
    exists_oddRefl_W22_at_boundary hR hz hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK
  set HTilde : E → E →L[ℝ] E := oddReflHess n H z
  have hz_cl : z ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R) := by
    refine ⟨show (0 : ℝ) ≤ z 0 from le_of_eq hz.1.symm, ?_⟩
    rw [mem_ball, dist_zero_right]
    have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz.2
    linarith
  have hM_H0 : 0 ≤ M_H := (norm_nonneg (H z)).trans (hM_H z hz_cl)
  have hHT_meas : AEStronglyMeasurable HTilde (volume.restrict (ball z (2 * R))) :=
    (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 W)).congr hW_hess
  have hHT_int_ball : ∀ {t : ℝ}, 0 < t → t ≤ R →
      IntegrableOn HTilde (ball z t) volume := by
    intro t ht htR
    have hsub : ball z t ⊆ ball z (2 * R) := ball_subset_ball (by linarith)
    have : IsFiniteMeasure (volume.restrict (ball z t)) := isFiniteMeasure_restrict_ball _ _
    refine MemLp.integrable one_le_two (MemLp.of_bound (hHT_meas.mono_measure
      (Measure.restrict_mono hsub le_rfl)) (((n : ℝ) + 2) * M_H) ?_)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hHT_norm x (hsub hx)
  -- Uniform pointwise oscillation bound and `L²` integrability on `ball z t` (`0 < t ≤ R`).
  have hHT_osc_pw : ∀ {t : ℝ}, 0 < t → t ≤ R → ∀ᵐ x ∂volume.restrict (ball z t),
      ‖HTilde x - ⨍ y in ball z t, HTilde y‖ ^ 2 ≤ 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 := by
    intro t ht htR
    have hsub : ball z t ⊆ ball z (2 * R) := ball_subset_ball (by linarith)
    have : IsFiniteMeasure (volume.restrict (ball z t)) := isFiniteMeasure_restrict_ball _ _
    have havg_le : ‖⨍ y in ball z t, HTilde y‖ ≤ ((n : ℝ) + 2) * M_H := by
      calc ‖⨍ y in ball z t, HTilde y‖
          ≤ ⨍ y in ball z t, ‖HTilde y‖ := norm_integral_le_integral_norm _
        _ ≤ ⨍ _ in ball z t, (((n : ℝ) + 2) * M_H) := by
            rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
            refine mul_le_mul_of_nonneg_left
              (integral_mono_ae (hHT_int_ball ht htR).norm integrableOn_const ?_)
              (inv_nonneg.2 ENNReal.toReal_nonneg)
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            exact hHT_norm y (hsub hy)
        _ = ((n : ℝ) + 2) * M_H :=
            setAverage_const (measure_ball_pos volume z ht).ne' measure_ball_lt_top.ne _
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have h1 : ‖HTilde x - ⨍ y in ball z t, HTilde y‖ ≤ 2 * (((n : ℝ) + 2) * M_H) :=
      (norm_sub_le _ _).trans (by linarith [hHT_norm x (hsub hx), havg_le])
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have hHT_osc_int : ∀ {t : ℝ}, 0 < t → t ≤ R →
      IntegrableOn (fun x => ‖HTilde x - ⨍ y in ball z t, HTilde y‖ ^ 2)
        (ball z t) volume := by
    intro t ht htR
    have hsub : ball z t ⊆ ball z (2 * R) := ball_subset_ball (by linarith)
    have : IsFiniteMeasure (volume.restrict (ball z t)) := isFiniteMeasure_restrict_ball _ _
    refine Integrable.mono' (integrableOn_const (C := 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2)) ?_ ?_
    · exact ((hHT_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
        aestronglyMeasurable_const).norm.pow 2
    · filter_upwards [hHT_osc_pw ht htR] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  -- Define quadratic mean oscillation `φ(t)` and its monotone envelope `Φ(r)`.
  let φ : ℝ → ℝ :=
    fun t => ∫ x in ball z t, ‖HTilde x - ⨍ y in ball z t, HTilde y‖ ^ 2
  have hφ_nonneg (t : ℝ) : 0 ≤ φ t := integral_nonneg fun _ => sq_nonneg _
  have hφ_bound (t : ℝ) (ht : 0 < t) (htR : t ≤ R) :
      φ t ≤ 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * (volume (ball z t)).toReal := by
    have : IsFiniteMeasure (volume.restrict (ball z t)) := isFiniteMeasure_restrict_ball _ _
    calc φ t ≤ ∫ _ in ball z t, (4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2) :=
          integral_mono_ae (hHT_osc_int ht htR) integrableOn_const (hHT_osc_pw ht htR)
      _ = 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * (volume (ball z t)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have hφ_bdd (r : ℝ) (hrR : r ≤ R) : BddAbove (φ '' Ioc 0 r) := by
    refine ⟨4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * (volume (ball z R)).toReal, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hφ_bound t ht.1 (ht.2.trans hrR)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono measure_ball_lt_top.ne
        (measure_mono (ball_subset_ball (ht.2.trans hrR)))) (by positivity))
  let Φ : ℝ → ℝ := fun r => sSup (φ '' Ioc 0 r)
  have hφ_le_Φ (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : φ r ≤ Φ r :=
    le_csSup (hφ_bdd r hrR) ⟨r, ⟨hr, le_rfl⟩, rfl⟩
  have hΦ_nonneg : ∀ r ∈ Ioc 0 R, 0 ≤ Φ r := fun r hr =>
    (hφ_nonneg r).trans (hφ_le_Φ r hr.1 hr.2)
  have hΦ_mono : MonotoneOn Φ (Ioc 0 R) := fun r₁ hr₁ r₂ hr₂ hle =>
    csSup_le_csSup (hφ_bdd r₂ hr₂.2) ⟨φ r₁, ⟨r₁, ⟨hr₁.1, le_rfl⟩, rfl⟩⟩
      (Set.image_mono (Ioc_subset_Ioc_right hle))
  have hΦ_R : Φ R ≤ 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * (volume (ball z R)).toReal := by
    refine csSup_le ⟨φ R, ⟨R, ⟨hR, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hφ_bound t ht.1 ht.2).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono measure_ball_lt_top.ne
        (measure_mono (ball_subset_ball ht.2))) (by positivity))
  -- One-step decay for `Φ` via `MeanOscillation`.
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal
  have hω_pos : 0 < ω := volume_ball_unit_pos
  set B_val : ℝ := C_f * ω * (K : ℝ) ^ 2
  have hB_nonneg : 0 ≤ B_val := by positivity
  have hΦ_step : ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R →
      Φ ρ ≤ A_n * ((ρ / r) ^ exp_α + 0) * Φ r + B_val * r ^ exp_β := by
    intro ρ r hρ hρr hrR
    have hr : 0 < r := hρ.trans_le hρr
    refine csSup_le ⟨φ ρ, ⟨ρ, ⟨hρ, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht_pos : 0 < t := ht.1
    have ht_r : t ≤ r := ht.2.trans hρr
    have hr_2R : r ≤ 2 * R := by linarith
    have hball_sub : ball z r ⊆ ball z (2 * R) := ball_subset_ball hr_2R
    have hball_t_sub : ball z t ⊆ ball z (2 * R) := ball_subset_ball (ht_r.trans hr_2R)
    have hW_r := ae_restrict_of_ae_restrict_of_subset hball_sub hW_hess
    have hW_t := ae_restrict_of_ae_restrict_of_subset hball_t_sub hW_hess
    have heq_r : ∀ᵐ x ∂volume.restrict (ball z r),
        ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = traceCLM ℝ E (HTilde x) :=
      ae_restrict_of_ae_restrict_of_subset hball_sub hW_pde
    have hmo := setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq
      (x₀ := z) (r := r) (ρ := t) (lam := 1) (Lam := 1)
      (uniformlyEllipticOn_const_one_one (ball z r)) W hball_sub heq_r ht_pos ht_r
    rw [average_congr hW_t, integral_congr_ae (hW_t.mono fun x hx => by rw [hx]),
      average_congr hW_r, integral_congr_ae (hW_r.mono fun x hx => by rw [hx])] at hmo
    simp only [div_one, Real.sqrt_one, one_pow, mul_one] at hmo
    have htr_ae : ∀ᵐ x ∂volume.restrict (ball z r),
        (traceCLM ℝ E (HTilde x)) ^ 2 ≤ (K : ℝ) ^ 2 * r ^ (2 * (α : ℝ)) := by
      have hzero : volume.restrict (ball z r) (boundaryHyperplane n) = 0 :=
        le_antisymm
          ((Measure.restrict_apply_le _ _).trans (le_of_eq volume_boundaryHyperplane_eq_zero))
          bot_le
      have hne0 : ∀ᵐ x ∂volume.restrict (ball z r), x 0 ≠ 0 := by
        rw [ae_iff]
        have hEq : {x : E | ¬x 0 ≠ 0} = boundaryHyperplane n := by
          ext x; exact not_not
        rwa [hEq]
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne0] with x hx hx0
      have hbd := htr_bound x (hball_sub hx) hx0
      have hdist_le : ‖x - z‖ ≤ r := (dist_eq_norm x z ▸ mem_ball.1 hx).le
      have h1 : |traceCLM ℝ E (HTilde x)| ≤ (K : ℝ) * r ^ (α : ℝ) :=
        hbd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hdist_le α.coe_nonneg) K.coe_nonneg)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (r ^ (α : ℝ)) 2, ← Real.rpow_mul hr.le] at h2
      simpa [mul_comm] using h2
    have : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict_ball _ _
    have htr_int : IntegrableOn (fun x => (traceCLM ℝ E (HTilde x)) ^ 2) (ball z r) volume := by
      refine Integrable.mono' (integrableOn_const (C := (K : ℝ) ^ 2 * r ^ (2 * (α : ℝ)))) ?_ ?_
      · exact ((traceCLM ℝ E).continuous.comp_aestronglyMeasurable
          (hHT_meas.mono_measure (Measure.restrict_mono hball_sub le_rfl))).pow 2
      · filter_upwards [htr_ae] with x hx
        rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hint_tr : ∫ x in ball z r, (traceCLM ℝ E (HTilde x)) ^ 2 ≤
        ω * (K : ℝ) ^ 2 * r ^ exp_β := by
      calc ∫ x in ball z r, (traceCLM ℝ E (HTilde x)) ^ 2
          ≤ ∫ _ in ball z r, ((K : ℝ) ^ 2 * r ^ (2 * (α : ℝ))) :=
            integral_mono_ae htr_int integrableOn_const htr_ae
        _ = (K : ℝ) ^ 2 * r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ = ω * (K : ℝ) ^ 2 * (r ^ (n + 1) * r ^ (2 * (α : ℝ))) := by
            rw [volume_ball_toReal_eq z hr]; ring
        _ = ω * (K : ℝ) ^ 2 * r ^ exp_β := by
            rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_add hr, Nat.cast_add, Nat.cast_one]
    have hpow_le : (t / r) ^ (n + 3) ≤ (ρ / r) ^ exp_α := by
      rw [← Real.rpow_natCast (t / r) (n + 3), Nat.cast_add, Nat.cast_ofNat]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ht.2 hr.le)
        (by positivity)
    have hφr_le : φ r ≤ Φ r := hφ_le_Φ r hr hrR
    calc φ t ≤ ((n : ℝ) + 1) ^ 2 * (4 * D_n * (t / r) ^ (n + 3) * φ r +
            (4 * D_n + 2) * ∫ x in ball z r, (traceCLM ℝ E (HTilde x)) ^ 2) := by
          simpa only [D_n, φ] using hmo
      _ = A_n * (t / r) ^ (n + 3) * φ r +
          C_f * ∫ x in ball z r, (traceCLM ℝ E (HTilde x)) ^ 2 := by
          simp only [A_n, C_f]; ring
      _ ≤ A_n * (ρ / r) ^ exp_α * Φ r + C_f * (ω * (K : ℝ) ^ 2 * r ^ exp_β) := by gcongr
      _ = A_n * ((ρ / r) ^ exp_α + 0) * Φ r + B_val * r ^ exp_β := by
          simp only [B_val]; ring
  have hΦ_decay : ∀ {r : ℝ}, 0 < r → r ≤ R →
      Φ r ≤ C_dec * ((r / R) ^ exp_β * Φ R + B_val * r ^ exp_β) := fun {r} hr hrR =>
    hiter hB_nonneg hε₀.le hΦ_mono hΦ_nonneg hΦ_step r R hr hrR le_rfl
  set M : ℝ := (K : ℝ) + R ^ (-(α : ℝ)) * M_H
  have hM_nonneg : 0 ≤ M := by positivity
  have hL2_osc : ∀ {r : ℝ}, 0 < r → r ≤ R →
      ⨍ x in ball z r, ‖HTilde x - ⨍ y in ball z r, HTilde y‖ ^ 2 ≤
        (C₁ * M * r ^ (α : ℝ)) ^ 2 := by
    intro r hr hrR
    have hvol_r : 0 < (volume (ball z r)).toReal := by
      rw [volume_ball_toReal_eq z hr]; positivity
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real, div_le_iff₀ hvol_r]
    have h1 := (hφ_le_Φ r hr hrR).trans (hΦ_decay hr hrR)
    have hr_exp : r ^ exp_β = r ^ (2 * (α : ℝ)) * r ^ ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hr]; congr 1; simp only [exp_β, Nat.cast_add, Nat.cast_one]; ring
    have h2 : (r / R) ^ exp_β * Φ R ≤
        4 * ((n : ℝ) + 2) ^ 2 * (R ^ (-(α : ℝ)) * M_H) ^ 2 *
          (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal) := by
      have hR_exp : R ^ ((n + 1 : ℕ) : ℝ) / R ^ exp_β = R ^ (-(α : ℝ) * 2) := by
        rw [← Real.rpow_sub hR]; congr 1; simp only [exp_β, Nat.cast_add, Nat.cast_one]; ring
      calc (r / R) ^ exp_β * Φ R
          ≤ (r / R) ^ exp_β *
              (4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * (volume (ball z R)).toReal) := by gcongr
        _ = 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * ω * ((r / R) ^ exp_β * R ^ (n + 1)) := by
            rw [volume_ball_toReal_eq z hR]; ring
        _ = 4 * ((n : ℝ) + 2) ^ 2 * (R ^ (-(α : ℝ)) * M_H) ^ 2 *
            (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal) := by
            rw [volume_ball_toReal_eq z hr, Real.div_rpow hr.le hR.le, hr_exp,
              ← Real.rpow_natCast R (n + 1), ← Real.rpow_natCast r (n + 1),
              mul_pow, ← Real.rpow_natCast (R ^ (-(α : ℝ))) 2, ← Real.rpow_mul hR.le,
              Nat.cast_ofNat]
            calc 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * ω *
                  (r ^ (2 * (α : ℝ)) * r ^ ((n + 1 : ℕ) : ℝ) / R ^ exp_β *
                    R ^ ((n + 1 : ℕ) : ℝ))
                = 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * ω *
                    (r ^ (2 * (α : ℝ)) * r ^ ((n + 1 : ℕ) : ℝ)) *
                    (R ^ ((n + 1 : ℕ) : ℝ) / R ^ exp_β) := by ring
              _ = 4 * ((n : ℝ) + 2) ^ 2 * M_H ^ 2 * ω *
                    (r ^ (2 * (α : ℝ)) * r ^ ((n + 1 : ℕ) : ℝ)) *
                    R ^ (-(α : ℝ) * 2) := by rw [hR_exp]
              _ = _ := by simp only [ω]; ring
    have h3 : B_val * r ^ exp_β =
        C_f * (K : ℝ) ^ 2 * (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal) := by
      rw [volume_ball_toReal_eq z hr, ← Real.rpow_natCast r (n + 1), hr_exp]
      simp only [B_val]; ring
    have hC1_sq : C₁ ^ 2 = C_dec * (4 * ((n : ℝ) + 2) ^ 2 + C_f) :=
      Real.sq_sqrt (by positivity)
    have hr_sq : (r ^ (α : ℝ)) ^ 2 = r ^ (2 * (α : ℝ)) := by
      rw [← Real.rpow_natCast (r ^ (α : ℝ)) 2, ← Real.rpow_mul hr.le]
      simp [mul_comm]
    calc φ r ≤ C_dec * ((r / R) ^ exp_β * Φ R + B_val * r ^ exp_β) := h1
      _ ≤ C_dec * (4 * ((n : ℝ) + 2) ^ 2 * (R ^ (-(α : ℝ)) * M_H) ^ 2 *
            (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal) +
            C_f * (K : ℝ) ^ 2 * (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal)) := by
          rw [h3]; gcongr
      _ ≤ C_dec * (4 * ((n : ℝ) + 2) ^ 2 * M ^ 2 *
            (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal) +
            C_f * M ^ 2 * (r ^ (2 * (α : ℝ)) * (volume (ball z r)).toReal)) := by
          gcongr
          · exact le_add_of_nonneg_left K.coe_nonneg
          · exact le_add_of_nonneg_right (by positivity)
      _ = (C₁ * M * r ^ (α : ℝ)) ^ 2 * (volume (ball z r)).toReal := by
          rw [mul_pow, mul_pow, hC1_sq, hr_sq]; ring
  have hL1_osc : ∀ r, 0 < r → r ≤ R →
      ⨍ x in closedBall z r, ‖HTilde x - ⨍ y in closedBall z r, HTilde y‖ ≤
        (C₁ * M) * r ^ (α : ℝ) := by
    intro r hr hrR
    rw [restrict_closedBall_eq_ball z hr]
    have : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict_ball _ _
    have hf_int : IntegrableOn (fun x => ‖HTilde x - ⨍ y in ball z r, HTilde y‖)
        (ball z r) volume := (hHT_int_ball hr hrR).sub integrableOn_const |>.norm
    have hsq := (sq_setAverage_norm_le_setAverage_norm_sq hr hf_int (hHT_osc_int hr hrR)).trans
      (hL2_osc hr hrR)
    have hnn : 0 ≤ ⨍ x in ball z r, ‖HTilde x - ⨍ y in ball z r, HTilde y‖ :=
      integral_nonneg fun _ => norm_nonneg _
    simpa [abs_of_nonneg hnn] using abs_le_of_sq_le_sq hsq
      (mul_nonneg (mul_nonneg hC₁_nonneg hM_nonneg) (Real.rpow_nonneg hr.le (α : ℝ)))
  have hHT_int_clR : IntegrableOn HTilde (closedBall z R) volume := by
    rw [IntegrableOn, restrict_closedBall_eq_ball z hR]
    exact hHT_int_ball hR le_rfl
  have hprec : TauCeti.MeasureTheory.preciseRepresentative volume HTilde z = HTilde z :=
    TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt (ball_mem_nhds z hR)
      ⟨ball z R, ball_mem_nhds z hR, hHT_int_ball hR le_rfl⟩
      (ae_of_all _ fun _ => rfl) hHT_contAt_z
  intro r hr hrR
  constructor
  · refine (hL2_osc hr hrR).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have hC_ge : C₁ ≤ C := le_max_left _ _
    gcongr
  · have hcamp :=
      TauCeti.MeasureTheory.norm_setAverage_closedBall_sub_preciseRepresentative_le (μ := volume)
      hα_pos hHT_int_clR hL1_osc hr hrR
    rw [restrict_closedBall_eq_ball z hr, hprec, finrank_euclideanSpace_fin] at hcamp
    refine hcamp.trans ?_
    have hC_ge : campConst * C₁ ≤ C := le_max_right _ _
    calc campConst * (C₁ * M * r ^ (α : ℝ))
        = (campConst * C₁) * M * r ^ (α : ℝ) := by ring
      _ ≤ C * M * r ^ (α : ℝ) := by gcongr

end HalfSpaceCampanatoDecay

/-! ### Section 5: Boundary Schauder Estimate for the Laplacian -/

section HalfSpaceLaplacianSchauder

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Deduce the pointwise boundary jump `‖H p - H z‖ ≤ C_pt * M * r^α` from interior Hölder
regularity on `closedBall p (r / 4)` and Campanato decay on `ball z (2 * r)`. -/
private theorem halfSpace_laplacian_boundary_jump_of_holder {α : ℝ≥0} {H : E → E →L[ℝ] E}
    {p z : E} {r C_int C_bd M : ℝ} (hr : 0 < r) (hz0 : z 0 = 0)
    (hC_int : 0 ≤ C_int) (hC_bd : 0 ≤ C_bd) (hM : 0 ≤ M)
    (hBp_sub : ball p (r / 4) ⊆ ball z (2 * r))
    (hBp_pos : ∀ q ∈ ball p (r / 4), 0 < q 0)
    (hH_hol_S : HolderOnWith (C_int * M).toNNReal α H (closedBall p (r / 4)))
    (hosc_2r : ⨍ x in ball z (2 * r),
        ‖oddReflHess n H z x - ⨍ y in ball z (2 * r), oddReflHess n H z y‖ ^ 2 ≤
      (C_bd * M * (2 * r) ^ (α : ℝ)) ^ 2)
    (havg_2r : ‖(⨍ y in ball z (2 * r), oddReflHess n H z y) - oddReflHess n H z z‖ ≤
      C_bd * M * (2 * r) ^ (α : ℝ))
    (hHT_int_2r : IntegrableOn
      (fun q => ‖oddReflHess n H z q - ⨍ y in ball z (2 * r), oddReflHess n H z y‖ ^ 2)
      (ball z (2 * r)) volume)
    (hHT_int1_2r : IntegrableOn
      (fun q => ‖oddReflHess n H z q - ⨍ y in ball z (2 * r), oddReflHess n H z y‖)
      (ball z (2 * r)) volume) :
    ‖H p - H z‖ ≤
      (C_int * (4⁻¹ : ℝ) ^ (α : ℝ) + (8 ^ (n + 1) + 1) * (2 : ℝ) ^ (α : ℝ) * C_bd) *
        M * r ^ (α : ℝ) := by
  set HTilde : E → E →L[ℝ] E := oddReflHess n H z
  set A₀ : E →L[ℝ] E := ⨍ y in ball z (2 * r), HTilde y
  set c : ℝ := traceCLM ℝ E (H z)
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal
  have hω_pos : 0 < ω := volume_ball_unit_pos
  have hCM : 0 ≤ C_int * M := mul_nonneg hC_int hM
  have havg_Bp : ⨍ q in ball p (r / 4), ‖HTilde q - A₀‖ ≤
      8 ^ (n + 1) * (C_bd * M * (2 * r) ^ (α : ℝ)) := by
    have hvol_p : (volume (ball p (r / 4))).toReal = ω * (r / 4) ^ (n + 1) :=
      volume_ball_toReal_eq p (by positivity)
    have hvol_z : (volume (ball z (2 * r))).toReal = ω * (2 * r) ^ (n + 1) :=
      volume_ball_toReal_eq z (by positivity)
    have hvol_p_pos : 0 < (volume (ball p (r / 4))).toReal := by rw [hvol_p]; positivity
    have hvol_z_pos : 0 < (volume (ball z (2 * r))).toReal := by rw [hvol_z]; positivity
    have hCS : ⨍ q in ball z (2 * r), ‖HTilde q - A₀‖ ≤ C_bd * M * (2 * r) ^ (α : ℝ) := by
      have hsq : (⨍ q in ball z (2 * r), ‖HTilde q - A₀‖) ^ 2 ≤
          (C_bd * M * (2 * r) ^ (α : ℝ)) ^ 2 :=
        (sq_setAverage_norm_le_setAverage_norm_sq (by positivity) hHT_int1_2r
          hHT_int_2r).trans hosc_2r
      have hnn : 0 ≤ ⨍ q in ball z (2 * r), ‖HTilde q - A₀‖ :=
        integral_nonneg fun _ => norm_nonneg _
      have hrhs : 0 ≤ C_bd * M * (2 * r) ^ (α : ℝ) :=
        mul_nonneg (mul_nonneg hC_bd hM) (Real.rpow_nonneg (by positivity) _)
      simpa [abs_of_nonneg hnn] using abs_le_of_sq_le_sq hsq hrhs
    have hint_mono : ∫ q in ball p (r / 4), ‖HTilde q - A₀‖ ≤
        ∫ q in ball z (2 * r), ‖HTilde q - A₀‖ :=
      setIntegral_mono_set hHT_int1_2r (ae_of_all _ fun _ => norm_nonneg _) hBp_sub.eventuallySubset
    have hratio : (volume (ball z (2 * r))).toReal / (volume (ball p (r / 4))).toReal =
        8 ^ (n + 1) := by
      rw [hvol_z, hvol_p, mul_div_mul_left _ _ hω_pos.ne', ← div_pow]
      congr 1; field_simp; ring
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real]
    calc (∫ q in ball p (r / 4), ‖HTilde q - A₀‖) / (volume (ball p (r / 4))).toReal
        ≤ (∫ q in ball z (2 * r), ‖HTilde q - A₀‖) / (volume (ball p (r / 4))).toReal := by gcongr
      _ = ((volume (ball z (2 * r))).toReal / (volume (ball p (r / 4))).toReal) *
            ((∫ q in ball z (2 * r), ‖HTilde q - A₀‖) / (volume (ball z (2 * r))).toReal) := by
          field_simp
      _ = 8 ^ (n + 1) * ⨍ q in ball z (2 * r), ‖HTilde q - A₀‖ := by
          rw [hratio, setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real]
      _ ≤ 8 ^ (n + 1) * (C_bd * M * (2 * r) ^ (α : ℝ)) := by gcongr
  have hconst_le : ‖H p - H z‖ ≤
      (C_int * M) * (r / 4) ^ (α : ℝ) + (⨍ q in ball p (r / 4), ‖HTilde q - A₀‖) +
        ‖A₀ - HTilde z‖ := by
    have : IsFiniteMeasure (volume.restrict (ball p (r / 4))) := isFiniteMeasure_restrict_ball _ _
    have hHT_int_p : IntegrableOn (fun q => ‖HTilde q - A₀‖) (ball p (r / 4)) volume :=
      hHT_int1_2r.mono_set hBp_sub
    have hpw_tri : ∀ᵐ q ∂volume.restrict (ball p (r / 4)),
        ‖H p - H z‖ ≤
          (C_int * M) * (r / 4) ^ (α : ℝ) + ‖HTilde q - A₀‖ + ‖A₀ - HTilde z‖ := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with q hq
      have hHT_q : HTilde q = H q - c • rankOneCoord0 n := oddReflHess_of_nonneg (hBp_pos q hq).le
      have hHT_z : HTilde z = H z - c • rankOneCoord0 n :=
        oddReflHess_of_nonneg (le_of_eq hz0.symm)
      have hEq : H p - H z = (H p - H q) + (HTilde q - A₀) + (A₀ - HTilde z) := by
        rw [hHT_q, hHT_z]; abel
      have hHpq : ‖H p - H q‖ ≤ (C_int * M) * (r / 4) ^ (α : ℝ) := by
        have h1 := hH_hol_S.dist_le (mem_closedBall_self (by positivity))
          (ball_subset_closedBall hq)
        rw [dist_eq_norm, Real.coe_toNNReal _ hCM] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (by rw [dist_comm]; exact (mem_ball.1 hq).le)
            α.coe_nonneg) hCM)
      calc ‖H p - H z‖
          = ‖(H p - H q) + (HTilde q - A₀) + (A₀ - HTilde z)‖ := by rw [hEq]
        _ ≤ ‖(H p - H q) + (HTilde q - A₀)‖ + ‖A₀ - HTilde z‖ := norm_add_le _ _
        _ ≤ (‖H p - H q‖ + ‖HTilde q - A₀‖) + ‖A₀ - HTilde z‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (C_int * M) * (r / 4) ^ (α : ℝ) + ‖HTilde q - A₀‖ + ‖A₀ - HTilde z‖ := by linarith
    have hpos_m : volume (ball p (r / 4)) ≠ 0 := (measure_ball_pos volume p (by positivity)).ne'
    have hfin_m : volume (ball p (r / 4)) ≠ ⊤ := measure_ball_lt_top.ne
    have hinv_nn : 0 ≤ (volume.real (ball p (r / 4)))⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    have hc1 : Integrable (fun _ : E => (C_int * M) * (r / 4) ^ (α : ℝ))
        (volume.restrict (ball p (r / 4))) := integrable_const _
    have hc2 : Integrable (fun _ : E => ‖A₀ - HTilde z‖)
        (volume.restrict (ball p (r / 4))) := integrable_const _
    have havg_le := mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrable_const _) ((hc1.fun_add hHT_int_p).fun_add hc2) hpw_tri) hinv_nn
    rw [integral_add (hc1.fun_add hHT_int_p) hc2, integral_add hc1 hHT_int_p, mul_add, mul_add]
      at havg_le
    simpa only [← smul_eq_mul, ← setAverage_eq, setAverage_const hpos_m hfin_m] using havg_le
  have hr4 : (r / 4) ^ (α : ℝ) = (4⁻¹ : ℝ) ^ (α : ℝ) * r ^ (α : ℝ) := by
    rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hr.le]
  have h2r_pow : (2 * r) ^ (α : ℝ) = (2 : ℝ) ^ (α : ℝ) * r ^ (α : ℝ) :=
    Real.mul_rpow (by positivity) hr.le
  calc ‖H p - H z‖
      ≤ (C_int * M) * (r / 4) ^ (α : ℝ) + 8 ^ (n + 1) * (C_bd * M * (2 * r) ^ (α : ℝ)) +
          C_bd * M * (2 * r) ^ (α : ℝ) :=
        hconst_le.trans (add_le_add (add_le_add le_rfl havg_Bp) havg_2r)
    _ = (C_int * (4⁻¹ : ℝ) ^ (α : ℝ) + (8 ^ (n + 1) + 1) * (2 : ℝ) ^ (α : ℝ) * C_bd) *
          M * r ^ (α : ℝ) := by
        rw [hr4, h2r_pow]; ring

/-- Combined interior ball Hölder estimate and pointwise boundary decay near `{x 0 = 0}`. -/
private theorem halfSpace_laplacian_interior_and_boundary_bound {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C_int C_pt : ℝ, 0 ≤ C_int ∧ 0 ≤ C_pt ∧
      ∀ {R M_H : ℝ} {K : ℝ≥0} {u : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E},
        0 < R →
        ContinuousOn u (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ContinuousOn g (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ContinuousOn H (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        (∀ x ∈ boundaryHyperplane n ∩ ball (0 : E) (4 * R), u x = 0) →
        (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R),
          HasFDerivAt u (innerSL ℝ (g x)) x) →
        (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R), HasFDerivAt g (H x) x) →
        (∀ x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R), ‖H x‖ ≤ M_H) →
        HolderOnWith K α (fun x => traceCLM ℝ E (H x))
          (upperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ∀ {p : E}, p ∈ upperHalfSpace n ∩ closedBall (0 : E) (3 * R / 4) → p 0 ≤ R / 2 →
          HolderOnWith (C_int * (K + R ^ (-(α : ℝ)) * M_H)).toNNReal α H
            (closedBall p (p 0 / 4)) ∧
          ‖H p - H (p - (p 0) • EuclideanSpace.single (0 : Fin (n + 1)) 1)‖ ≤
            C_pt * (K + R ^ (-(α : ℝ)) * M_H) * (p 0) ^ (α : ℝ) := by
  obtain ⟨C_bd, hC_bd, hcamp⟩ := boundary_campanato_decay (n := n) hα hα1
  obtain ⟨C_sch, hC_sch, hsch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_laplacian (n := n) hα hα1
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal
  have hω_pos : 0 < ω := volume_ball_unit_pos
  set C_int : ℝ := C_sch * (1 + 8 ^ (((n : ℝ) + 1) / 2 + (α : ℝ)) * √ω * C_bd)
  set C_pt : ℝ :=
    C_int * (4⁻¹ : ℝ) ^ (α : ℝ) + (8 ^ (n + 1) + 1) * (2 : ℝ) ^ (α : ℝ) * C_bd
  have hC_int : 0 ≤ C_int := by positivity
  refine ⟨C_int, C_pt, hC_int, by positivity, ?_⟩
  intro R M_H K u g H hR hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK p hp hp0_le
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  set r : ℝ := p 0
  have hr : 0 < r := hp.1
  have h2r_le : 2 * r ≤ R := by linarith
  set z : E := p - r • e0
  have hz0 : z 0 = 0 := by simp [z, e0, r]
  have hp_norm : ‖p‖ ≤ 3 * R / 4 := by simpa [mem_closedBall, dist_zero_right] using hp.2
  have hz_mem : z ∈ boundaryHyperplane n ∩ closedBall (0 : E) R := by
    refine ⟨hz0, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (norm_sub_coord0_single_le p).trans (by linarith)
  set M : ℝ := (K : ℝ) + R ^ (-(α : ℝ)) * M_H
  have hz_cl : z ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R) :=
    ⟨show (0 : ℝ) ≤ z 0 from le_of_eq hz0.symm, by
      rw [mem_ball, dist_zero_right]; linarith [norm_sub_coord0_single_le p]⟩
  have hM_H0 : 0 ≤ M_H := (norm_nonneg (H z)).trans (hM_H z hz_cl)
  have hM_nonneg : 0 ≤ M := add_nonneg K.coe_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hM_H0)
  obtain ⟨hosc_2r, havg_2r⟩ :=
    hcamp hR hz_mem hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK (r := 2 * r)
      (by positivity) h2r_le
  obtain ⟨W, hW_hess, _, hHT_norm, _, _⟩ :=
    exists_oddRefl_W22_at_boundary hR hz_mem hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK
  set HTilde : E → E →L[ℝ] E := oddReflHess n H z
  set A₀ : E →L[ℝ] E := ⨍ y in ball z (2 * r), HTilde y
  set A_sym : E →L[ℝ] E := (2⁻¹ : ℝ) • (A₀ + A₀.adjoint)
  set c : ℝ := traceCLM ℝ E (H z)
  let U_op : Set E := upperHalfSpace n ∩ ball (0 : E) (4 * R)
  have hU_op : IsOpen U_op := isOpen_upperHalfSpace.inter isOpen_ball
  let v : E → ℝ :=
    fun q => u q - (2⁻¹ : ℝ) * c * (q 0) ^ 2 - (2⁻¹ : ℝ) * ⟪A₀ (q - p), q - p⟫_ℝ
  let gv : E → E := fun q => g q - (c * q 0) • e0 - A_sym (q - p)
  let Hv : E → E →L[ℝ] E := fun q => H q - c • rankOneCoord0 n - A_sym
  have hv_diff : ∀ q ∈ U_op, HasFDerivAt v (innerSL ℝ (gv q)) q := fun q hq => by
    have h1 := ((hu_diff q hq).sub (hasFDerivAt_half_coord0_sq c q)).sub
      (hasFDerivAt_half_inner_quad A₀ p q)
    convert h1 using 1
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [gv, A_sym, e0, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, innerSL_apply_apply, map_sub, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
  have hgv_diff : ∀ q ∈ U_op, HasFDerivAt gv (Hv q) q := fun q hq => by
    have hqg0 : HasFDerivAt (fun y : E => (c * y 0) • e0) (c • rankOneCoord0 n) q := by
      have hEq : (fun y : E => (c * y 0) • e0) = (c • rankOneCoord0 n : E → E) :=
        funext fun y => by simp [rankOneCoord0_apply, mul_smul, e0]
      rw [hEq]; exact (c • rankOneCoord0 n).hasFDerivAt
    have hA_diff : HasFDerivAt (fun y : E => A_sym (y - p)) A_sym q := by
      have h1 := A_sym.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)
      rwa [ContinuousLinearMap.comp_id] at h1
    exact ((hg_diff q hq).sub hqg0).sub hA_diff
  have hHv_cont : ContinuousOn Hv U_op :=
    ((hH_cont.mono (inter_subset_inter_left _ fun x h =>
      show (0 : ℝ) ≤ x 0 from le_of_lt h)).sub continuousOn_const).sub continuousOn_const
  have hv_cd : ContDiffOn ℝ 2 v U_op :=
    contDiffOn_two_of_hasFDerivAt hU_op hHv_cont hv_diff hgv_diff
  set S : Set E := closedBall p (r / 4)
  have hcthick_sub_cl : cthickening (r / 4) S ⊆ closedBall p (r / 2) := by
    rw [(isCompact_closedBall p (r / 4)).cthickening_eq_biUnion_closedBall (by positivity)]
    intro q hq
    rcases mem_iUnion₂.1 hq with ⟨y, hy, hqy⟩
    rw [mem_closedBall] at hy hqy ⊢; linarith [dist_triangle q y p]
  have hcl_sub_U : closedBall p (r / 2) ⊆ U_op := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq
    refine ⟨?_, ?_⟩
    · change 0 < q 0
      have hcoord : |q 0 - p 0| ≤ ‖q - p‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (q - p) (0 : Fin (n + 1))
      linarith [(le_abs_self (p 0 - q 0)).trans (by simpa [abs_sub_comm] using hcoord)]
    · rw [mem_ball, dist_zero_right]
      linarith [show ‖q‖ ≤ ‖q - p‖ + ‖p‖ by simpa using norm_add_le (q - p) p]
  have hcthick_sub_U : cthickening (r / 4) S ⊆ U_op := hcthick_sub_cl.trans hcl_sub_U
  have hthick_sub_ball : thickening (r / 4) S ⊆ ball z (2 * r) := by
    intro q hq
    rcases Metric.mem_thickening_iff.1 hq with ⟨y, hy, hqy⟩
    rw [mem_closedBall] at hy; rw [mem_ball]
    have hpz : dist p z = r := by
      have he0_n : ‖e0‖ = 1 := by simp [e0]
      rw [dist_eq_norm, show p - z = r • e0 by simp [z], norm_smul,
        Real.norm_of_nonneg hr.le, he0_n, mul_one]
    linarith [dist_triangle q y p, dist_triangle q p z]
  have hΔv_hol : HolderOnWith K α (Δ v) (thickening (r / 4) S) := by
    refine HolderOnWith.of_dist_le fun q₁ hq₁ q₂ hq₂ => ?_
    have hq₁U : q₁ ∈ U_op := hcthick_sub_U (thickening_subset_cthickening _ _ hq₁)
    have hq₂U : q₂ ∈ U_op := hcthick_sub_U (thickening_subset_cthickening _ _ hq₂)
    rw [laplacian_eq_traceCLM_of_hasFDerivAt hU_op hv_diff hgv_diff hq₁U,
      laplacian_eq_traceCLM_of_hasFDerivAt hU_op hv_diff hgv_diff hq₂U]
    have hshift : ∀ q, traceCLM ℝ E (Hv q) =
        traceCLM ℝ E (H q) - (c + traceCLM ℝ E A_sym) := fun q => by
      simp only [Hv, map_sub, map_smul, smul_eq_mul, traceCLM_rankOneCoord0, mul_one]; ring
    rw [hshift q₁, hshift q₂, dist_sub_right]
    exact hK.dist_le hq₁U hq₂U
  have hsub2r : ball z (2 * r) ⊆ ball z (2 * R) := ball_subset_ball (by linarith)
  have hHT_meas_2r : AEStronglyMeasurable HTilde (volume.restrict (ball z (2 * r))) :=
    ((Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 W)).congr hW_hess).mono_measure
      (Measure.restrict_mono hsub2r le_rfl)
  have hHT_int_2r : IntegrableOn (fun q => ‖HTilde q - A₀‖ ^ 2) (ball z (2 * r)) volume := by
    have : IsFiniteMeasure (volume.restrict (ball z (2 * r))) := isFiniteMeasure_restrict_ball _ _
    refine Integrable.mono'
      (integrableOn_const (C := (((n : ℝ) + 2) * M_H + ‖A₀‖) ^ 2))
      ((hHT_meas_2r.sub aestronglyMeasurable_const).norm.pow 2) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left (hHT_norm q (hsub2r hq)) _)) 2
  have hHT_int1_2r : IntegrableOn (fun q => ‖HTilde q - A₀‖) (ball z (2 * r)) volume := by
    have : IsFiniteMeasure (volume.restrict (ball z (2 * r))) := isFiniteMeasure_restrict_ball _ _
    have hmem2 : MemLp (fun q => ‖HTilde q - A₀‖) 2 (volume.restrict (ball z (2 * r))) := by
      rw [memLp_two_iff_integrable_sq_norm]
      · exact hHT_int_2r.congr (ae_of_all _ fun q => by simp)
      · exact (hHT_meas_2r.sub aestronglyMeasurable_const).norm
    exact hmem2.integrable one_le_two
  have hL2_v : (eLpNorm (iteratedFDeriv ℝ 2 v) 2
      (volume.restrict (thickening (r / 4) S))).toReal ≤
        √(∫ q in ball z (2 * r), ‖HTilde q - A₀‖ ^ 2) := by
    have hpw : ∀ᵐ q ∂volume.restrict (thickening (r / 4) S),
        ‖iteratedFDeriv ℝ 2 v q‖ ≤ ‖HTilde q - A₀‖ := by
      filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with q hq
      have hqU : q ∈ U_op := hcthick_sub_U (thickening_subset_cthickening _ _ hq)
      rw [norm_iteratedFDeriv_two_eq_of_hasFDerivAt hU_op hv_diff hgv_diff hqU]
      have hHq_sym : (H q).adjoint = H q :=
        adjoint_eq_self_of_hasFDerivAt hU_op
          (hH_cont.mono (inter_subset_inter_left _ fun x h => show (0 : ℝ) ≤ x 0 from le_of_lt h))
          hu_diff hg_diff hqU
      have hr1_sym : (rankOneCoord0 n).adjoint = rankOneCoord0 n :=
        ContinuousLinearMap.ext fun w₁ => ext_inner_right ℝ fun w₂ => by
          rw [ContinuousLinearMap.adjoint_inner_left, rankOneCoord0_apply, rankOneCoord0_apply,
            real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_right]; simp [mul_comm]
      have hHw_sym : (H q - c • rankOneCoord0 n).adjoint = H q - c • rankOneCoord0 n := by
        rw [map_sub, map_smul, hHq_sym, hr1_sym]
      simp only [HTilde, Hv]
      rw [oddReflHess_of_nonneg (le_of_lt hqU.1)]
      exact norm_sub_symmetrize_le hHw_sym
    have hD2v_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 2 v)
        (volume.restrict (thickening (r / 4) S)) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv hv_cd hU_op le_rfl).mono
        ((thickening_subset_cthickening _ _).trans hcthick_sub_U)).aestronglyMeasurable
        isOpen_thickening.measurableSet
    have h1 : eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (thickening (r / 4) S)) ≤
        eLpNorm (fun q => ‖HTilde q - A₀‖) 2 (volume.restrict (ball z (2 * r))) := by
      refine (eLpNorm_mono_ae hD2v_meas ?_).trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hthick_sub_ball le_rfl))
      filter_upwards [hpw] with q hq
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hq
    have h2 : eLpNorm (fun q => ‖HTilde q - A₀‖) 2 (volume.restrict (ball z (2 * r))) =
        ENNReal.ofReal (√(∫ q in ball z (2 * r), ‖HTilde q - A₀‖ ^ 2)) := by
      have hnm : AEStronglyMeasurable (fun q => ‖HTilde q - A₀‖)
          (volume.restrict (ball z (2 * r))) :=
        (hHT_meas_2r.sub aestronglyMeasurable_const).norm
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hnm]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [Real.sqrt_eq_rpow, one_div,
        ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal hHT_int_2r (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    have hle := ENNReal.toReal_mono (h2 ▸ ENNReal.ofReal_ne_top) h1
    rwa [h2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle
  have hsqrt_le : √(∫ q in ball z (2 * r), ‖HTilde q - A₀‖ ^ 2) ≤
      √ω * (2 * r) ^ (((n : ℝ) + 1) / 2) * (C_bd * M * (2 * r) ^ (α : ℝ)) := by
    have hvol : (volume (ball z (2 * r))).toReal = ω * (2 * r) ^ (n + 1) :=
      volume_ball_toReal_eq z (by positivity)
    have hvol_pos : 0 < (volume (ball z (2 * r))).toReal := by rw [hvol]; positivity
    have hint_le : ∫ q in ball z (2 * r), ‖HTilde q - A₀‖ ^ 2 ≤
        (ω * (2 * r) ^ (n + 1)) * (C_bd * M * (2 * r) ^ (α : ℝ)) ^ 2 := by
      rw [← hvol]
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real,
        div_le_iff₀ hvol_pos] at hosc_2r
      linarith
    have hpow_eq : (2 * r) ^ (n + 1) = ((2 * r) ^ (((n : ℝ) + 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (2 * r) (n + 1), ← Real.rpow_natCast ((2 * r) ^ _) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      congr 1; ring
    calc √(∫ q in ball z (2 * r), ‖HTilde q - A₀‖ ^ 2)
        ≤ √((ω * (2 * r) ^ (n + 1)) * (C_bd * M * (2 * r) ^ (α : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hint_le
      _ = √((√ω * (2 * r) ^ (((n : ℝ) + 1) / 2) * (C_bd * M * (2 * r) ^ (α : ℝ))) ^ 2) := by
          congr 1; conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt hω_pos.le, ← hpow_eq]
      _ = √ω * (2 * r) ^ (((n : ℝ) + 1) / 2) * (C_bd * M * (2 * r) ^ (α : ℝ)) :=
          Real.sqrt_sq (by positivity)
  have hsch_v := hsch hU_op hv_cd isBounded_closedBall (by positivity : 0 < r / 4)
    hcthick_sub_U hΔv_hol
  have hS_sub_U : S ⊆ U_op := (closedBall_subset_closedBall (by linarith)).trans hcl_sub_U
  have hscale_cancel :
      (r / 4) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) *
        (√ω * (2 * r) ^ (((n : ℝ) + 1) / 2) * (C_bd * M * (2 * r) ^ (α : ℝ))) =
      8 ^ (((n : ℝ) + 1) / 2 + (α : ℝ)) * √ω * C_bd * M := by
    set s : ℝ := ((n : ℝ) + 1) / 2 + (α : ℝ)
    have h2r : (2 * r) ^ (((n : ℝ) + 1) / 2) * (2 * r) ^ (α : ℝ) = (2 * r) ^ s :=
      (Real.rpow_add (by positivity : 0 < 2 * r) _ _).symm
    have hratio : (r / 4) ^ (-s) * (2 * r) ^ s = 8 ^ s := by
      rw [Real.rpow_neg (by positivity), inv_mul_eq_div, ← Real.div_rpow (by positivity)
        (by positivity)]
      congr 1; field_simp; ring
    calc (r / 4) ^ (-s) *
          (√ω * (2 * r) ^ (((n : ℝ) + 1) / 2) * (C_bd * M * (2 * r) ^ (α : ℝ)))
        = ((r / 4) ^ (-s) * ((2 * r) ^ (((n : ℝ) + 1) / 2) * (2 * r) ^ (α : ℝ))) *
            (√ω * C_bd * M) := by ring
      _ = ((r / 4) ^ (-s) * (2 * r) ^ s) * (√ω * C_bd * M) := by rw [h2r]
      _ = 8 ^ s * √ω * C_bd * M := by rw [hratio]; ring
  have hH_hol_S : HolderOnWith (C_int * M).toNNReal α H S := by
    refine HolderOnWith.of_dist_le fun q₁ hq₁ q₂ hq₂ => ?_
    have h1 := hsch_v.dist_le hq₁ hq₂
    rw [dist_eq_norm, norm_iteratedFDeriv_two_sub_eq hU_op hv_diff hgv_diff
      (hS_sub_U hq₁) (hS_sub_U hq₂)] at h1
    have hsub_Hv : Hv q₁ - Hv q₂ = H q₁ - H q₂ := by simp only [Hv]; abel
    rw [hsub_Hv, ← dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h1
    rw [Real.coe_toNNReal _ (mul_nonneg hC_int hM_nonneg)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    have hK_le_M : (K : ℝ) ≤ M := le_add_of_nonneg_right (by positivity)
    calc C_sch * ((K : ℝ) + (r / 4) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) *
            (eLpNorm (iteratedFDeriv ℝ 2 v) 2
              (volume.restrict (thickening (r / 4) S))).toReal)
        ≤ C_sch * (M + (r / 4) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) *
            (√ω * (2 * r) ^ (((n : ℝ) + 1) / 2) * (C_bd * M * (2 * r) ^ (α : ℝ)))) := by
          gcongr; exact hL2_v.trans hsqrt_le
      _ = C_sch * (M + 8 ^ (((n : ℝ) + 1) / 2 + (α : ℝ)) * √ω * C_bd * M) := by
          rw [hscale_cancel]
      _ = C_int * M := by simp only [C_int]; ring
  have hBp_sub : ball p (r / 4) ⊆ ball z (2 * r) :=
    (ball_subset_closedBall.trans (self_subset_thickening (by positivity) S)).trans hthick_sub_ball
  exact ⟨hH_hol_S, halfSpace_laplacian_boundary_jump_of_holder hr hz0 hC_int hC_bd hM_nonneg
    hBp_sub (fun q hq => (hS_sub_U (ball_subset_closedBall hq)).1) hH_hol_S hosc_2r havg_2r
    hHT_int_2r hHT_int1_2r⟩

/-- **Boundary `C^{2,α}` Schauder estimate on the upper half-space for the Laplacian.** Let
`0 < α < 1`. There is `C ≥ 0` depending only on `n` and `α` such that if `(u, g, H)` is a
classical `C²` solution on `closedUpperHalfSpace n ∩ ball 0 (4 * R)` vanishing on `{x 0 = 0}`
with `‖H‖ ≤ M_H` and `α`-Hölder Laplacian constant `K`, then `H` is `α`-Hölder on
`closedUpperHalfSpace n ∩ closedBall 0 (R / 2)` with constant `C (K + R^{-α} M_H)`. -/
theorem exists_holderOnWith_halfSpace_laplacian {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R M_H : ℝ} {K : ℝ≥0} {u : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E},
        0 < R →
        ContinuousOn u (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ContinuousOn g (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        ContinuousOn H (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        (∀ x ∈ boundaryHyperplane n ∩ ball (0 : E) (4 * R), u x = 0) →
        (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R),
          HasFDerivAt u (innerSL ℝ (g x)) x) →
        (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R), HasFDerivAt g (H x) x) →
        (∀ x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R), ‖H x‖ ≤ M_H) →
        HolderOnWith K α (fun x => traceCLM ℝ E (H x))
          (upperHalfSpace n ∩ ball (0 : E) (4 * R)) →
        HolderOnWith (C * (K + R ^ (-(α : ℝ)) * M_H)).toNNReal α H
          (closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2)) := by
  obtain ⟨C_int, C_pt, hC_int, hC_pt, hcore⟩ :=
    halfSpace_laplacian_interior_and_boundary_bound (n := n) hα hα1
  set C : ℝ := max (2 * (16 : ℝ) ^ (α : ℝ)) (4 * (4 : ℝ) ^ (α : ℝ) * C_pt + C_int)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro R M_H K u g H hR hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK
  set M : ℝ := (K : ℝ) + R ^ (-(α : ℝ)) * M_H
  have hM_H0 : 0 ≤ M_H :=
    (norm_nonneg (H 0)).trans
      (hM_H 0 ⟨show (0 : ℝ) ≤ (0 : E) 0 by simp, mem_ball_self (by positivity)⟩)
  have hM_nonneg : 0 ≤ M := by positivity
  have hsub_cl : closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2) ⊆
      closedUpperHalfSpace n ∩ ball (0 : E) (4 * R) :=
    inter_subset_inter_right _ (closedBall_subset_ball (by linarith))
  refine holderOnWith_closedUpperHalfSpace_inter_closedBall (by positivity)
    (hH_cont.mono hsub_cl) ?_
  have hpair : ∀ x ∈ upperHalfSpace n ∩ closedBall (0 : E) (R / 2),
      ∀ y ∈ upperHalfSpace n ∩ closedBall (0 : E) (R / 2), x 0 ≤ y 0 →
      dist (H x) (H y) ≤ (C * M) * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy0
    set d : ℝ := dist x y
    have hx_norm : ‖x‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using hx.2
    have hy_norm : ‖y‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using hy.2
    have hx_cl : x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R) :=
      hsub_cl ⟨show (0 : ℝ) ≤ x 0 from le_of_lt hx.1, hx.2⟩
    have hy_cl : y ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R) :=
      hsub_cl ⟨show (0 : ℝ) ≤ y 0 from le_of_lt hy.1, hy.2⟩
    have hx0_le : x 0 ≤ R / 2 :=
      ((le_abs_self (x 0)).trans (PiLp.norm_apply_le x (0 : Fin (n + 1)))).trans hx_norm
    have hy0_le : y 0 ≤ R / 2 :=
      ((le_abs_self (y 0)).trans (PiLp.norm_apply_le y (0 : Fin (n + 1)))).trans hy_norm
    by_cases hd_big : R / 16 ≤ d
    · have h1 : dist (H x) (H y) ≤ 2 * M_H := by
        rw [dist_eq_norm]
        linarith [norm_sub_le (H x) (H y), hM_H x hx_cl, hM_H y hy_cl]
      have hpow : R ^ (α : ℝ) ≤ (16 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ) := by
        rw [← Real.mul_rpow (by positivity) dist_nonneg]
        exact Real.rpow_le_rpow hR.le (by linarith) α.coe_nonneg
      have hR_cancel : R ^ (-(α : ℝ)) * R ^ (α : ℝ) = 1 := by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      have hM_H_le : M_H ≤ (16 : ℝ) ^ (α : ℝ) * (R ^ (-(α : ℝ)) * M_H) * d ^ (α : ℝ) := by
        calc M_H = (R ^ (-(α : ℝ)) * M_H) * R ^ (α : ℝ) := by
              rw [mul_right_comm, hR_cancel, one_mul]
          _ ≤ (R ^ (-(α : ℝ)) * M_H) * ((16 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ)) := by gcongr
          _ = (16 : ℝ) ^ (α : ℝ) * (R ^ (-(α : ℝ)) * M_H) * d ^ (α : ℝ) := by ring
      have hC_ge : 2 * (16 : ℝ) ^ (α : ℝ) ≤ C := le_max_left _ _
      have hterm_le : R ^ (-(α : ℝ)) * M_H ≤ M := le_add_of_nonneg_left K.coe_nonneg
      calc dist (H x) (H y) ≤ (2 * (16 : ℝ) ^ (α : ℝ)) * (R ^ (-(α : ℝ)) * M_H) * d ^ (α : ℝ) := by
            linarith
        _ ≤ C * M * d ^ (α : ℝ) := by gcongr
    · have hd_lt : d < R / 16 := not_le.1 hd_big
      by_cases hd_int : d ≤ y 0 / 4
      · obtain ⟨hy_hol, _⟩ := hcore hR hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK
          ⟨hy.1, closedBall_subset_closedBall (by linarith) hy.2⟩ hy0_le
        have h1 := hy_hol.dist_le (show x ∈ closedBall y (y 0 / 4) by rwa [mem_closedBall])
          (mem_closedBall_self (by have hy0 : 0 < y 0 := hy.1; positivity))
        rw [Real.coe_toNNReal _ (by positivity)] at h1
        have hC_ge : C_int ≤ C :=
          (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
        exact h1.trans (by gcongr)
      · have hd_gt : y 0 / 4 < d := not_le.1 hd_int
        have hd_pos : 0 < d := lt_trans (by have hy0 : 0 < y 0 := hy.1; positivity) hd_gt
        set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
        set zx : E := x - (x 0) • e0
        set zy : E := y - (y 0) • e0
        set px : E := zx + (4 * d) • e0
        set py : E := zy + (4 * d) • e0
        have hmem_lift : ∀ {q : E}, ‖q‖ ≤ R / 2 →
            q - (q 0) • e0 + (4 * d) • e0 ∈
              upperHalfSpace n ∩ closedBall (0 : E) (3 * R / 4) := fun {q} hqn => by
          refine ⟨show 0 < (q - (q 0) • e0 + (4 * d) • e0) 0 by
            have h0 : (q - (q 0) • e0 + (4 * d) • e0) 0 = 4 * d := by simp [e0]
            linarith, ?_⟩
          rw [mem_closedBall, dist_zero_right]
          have he0_n : ‖e0‖ = 1 := by simp [e0]
          have hsm : ‖(4 * d) • e0‖ = 4 * d := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_n, mul_one]
          linarith [norm_add_le (q - (q 0) • e0) ((4 * d) • e0), norm_sub_coord0_single_le q]
        have hpx0 : px 0 = 4 * d := by simp [px, zx, e0]
        have hpy0 : py 0 = 4 * d := by simp [py, zy, e0]
        have hpx_proj : px - (px 0) • e0 = zx := by rw [hpx0]; simp [px]
        have hpy_proj : py - (py 0) • e0 = zy := by rw [hpy0]; simp [py]
        have hdist_p : dist px py ≤ d := by
          have hsub : px - py = (x - y) - ((x - y) 0) • e0 := by
            simp only [px, py, zx, zy, PiLp.sub_apply]; module
          rw [dist_eq_norm, hsub]
          simpa [d, dist_eq_norm] using norm_sub_coord0_single_le (x - y)
        have hcore' := fun {q} hq hq0 =>
          hcore hR hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff hM_H hK (p := q) hq hq0
        obtain ⟨_, hx_pt⟩ :=
          hcore' ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩ hx0_le
        obtain ⟨_, hy_pt⟩ :=
          hcore' ⟨hy.1, closedBall_subset_closedBall (by linarith) hy.2⟩ hy0_le
        obtain ⟨hpx_hol, hpx_pt⟩ := hcore' (hmem_lift hx_norm) (by rw [hpx0]; linarith)
        obtain ⟨_, hpy_pt⟩ := hcore' (hmem_lift hy_norm) (by rw [hpy0]; linarith)
        have hpy_in : py ∈ closedBall px (px 0 / 4) := by
          rw [mem_closedBall, dist_comm, hpx0]; linarith
        have hpxpy : ‖H px - H py‖ ≤ C_int * M * d ^ (α : ℝ) := by
          have h1 := hpx_hol.dist_le (mem_closedBall_self (by rw [hpx0]; positivity)) hpy_in
          rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hdist_p α.coe_nonneg) (by positivity))
        have h4d : (4 * d) ^ (α : ℝ) = (4 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ) :=
          Real.mul_rpow (by positivity) hd_pos.le
        have hx_bd : ‖H x - H zx‖ ≤ C_pt * M * ((4 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ)) := by
          rw [← h4d]
          exact hx_pt.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hx.1.le (by linarith) α.coe_nonneg) (by positivity))
        have hy_bd : ‖H y - H zy‖ ≤ C_pt * M * ((4 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ)) := by
          rw [← h4d]
          exact hy_pt.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hy.1.le (by linarith) α.coe_nonneg) (by positivity))
        rw [hpx_proj, hpx0, h4d] at hpx_pt
        rw [hpy_proj, hpy0, h4d] at hpy_pt
        have htri : dist (H x) (H y) ≤
            (‖H x - H zx‖ + ‖H px - H zx‖) + ‖H px - H py‖ +
              (‖H py - H zy‖ + ‖H y - H zy‖) := by
          have h1 := dist_triangle (H x) (H zx) (H y)
          have h2 := dist_comm (H zx) (H px) ▸ dist_triangle (H zx) (H px) (H y)
          have h3 := dist_triangle (H px) (H py) (H y)
          have h4 := dist_comm (H zy) (H y) ▸ dist_triangle (H py) (H zy) (H y)
          simp only [dist_eq_norm] at h1 h2 h3 h4 ⊢; linarith
        have hC_ge : 4 * (4 : ℝ) ^ (α : ℝ) * C_pt + C_int ≤ C := le_max_right _ _
        calc dist (H x) (H y) ≤ (4 * (4 : ℝ) ^ (α : ℝ) * C_pt + C_int) * M * d ^ (α : ℝ) := by
              linarith
          _ ≤ C * M * d ^ (α : ℝ) := by gcongr
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases le_total (x 0) (y 0) with hle | hle
  · exact hpair x hx y hy hle
  · rw [dist_comm, dist_comm x y]; exact hpair y hy x hx hle

end HalfSpaceLaplacianSchauder

/-! ### Section 6: Constant-Coefficient Boundary Schauder Estimate -/

section HalfSpaceConstCoeffSchauder

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Constant-coefficient boundary `C^{2,α}` Schauder estimate on the upper half-space.**
Let `0 < α < 1`. There is `C ≥ 0` depending only on `n` and `α` such that for any constant
matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` (`0 < λ`) and classical `C²` solution `(u, g, H)` on
`closedUpperHalfSpace n ∩ ball 0 (4 * √(Λ / λ) * R)` vanishing on `{x 0 = 0}` with `‖H‖ ≤ M_H` and
`α`-Hölder constant `K` for `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ u`, the Hessian `H` is `α`-Hölder on
`closedUpperHalfSpace n ∩ closedBall 0 (R / 2)` with constant
`C (Λ / λ)^(1 + α / 2) (K / λ + R^{-α} M_H)`. -/
theorem exists_holderOnWith_halfSpace_constCoeff {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
        0 < lam →
        (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        (∀ ξ : E, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        ∀ {R M_H : ℝ} {K : ℝ≥0} {u : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E},
          0 < R →
          ContinuousOn u (closedUpperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) →
          ContinuousOn g (closedUpperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) →
          ContinuousOn H (closedUpperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) →
          (∀ x ∈ boundaryHyperplane n ∩ ball (0 : E) (4 * √(Lam / lam) * R), u x = 0) →
          (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R),
            HasFDerivAt u (innerSL ℝ (g x)) x) →
          (∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R),
            HasFDerivAt g (H x) x) →
          (∀ x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R),
            ‖H x‖ ≤ M_H) →
          HolderOnWith K α
            (fun x => ∑ i, ∑ j, A i j *
              ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
            (upperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) →
          HolderOnWith
            (C * (Lam / lam) ^ (1 + (α : ℝ) / 2) * (K / lam + R ^ (-(α : ℝ)) * M_H)).toNNReal
            α H (closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2)) := by
  obtain ⟨C, hC, hlap⟩ := exists_holderOnWith_halfSpace_laplacian (n := n) hα hα1
  refine ⟨C, hC, ?_⟩
  intro A lam Lam hlam hA hA' R M_H K u g H hR hu_cont hg_cont hH_cont hu_bd hu_diff hg_diff
    hM_H hK
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hlamLam : lam ≤ Lam := by simpa [e0] using (hA e0).trans (hA' e0)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hratio_ge1 : 1 ≤ Lam / lam := (one_le_div hlam).2 hlamLam
  set S_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := coefficientSymmetricPart A
  set S : E →L[ℝ] E := (Matrix.toEuclideanLin S_mat).toContinuousLinearMap
  have hS_inner : ∀ v w : E, ⟪S v, w⟫_ℝ = ∑ i, ∑ j, S_mat j i * v i * w j := fun v w => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial]
    have hmul : ∀ j, (S v) j = ∑ i, S_mat j i * v i := fun j => by
      change (Matrix.mulVec S_mat v.ofLp) j = _; simp [Matrix.mulVec, dotProduct]
    calc ∑ j, w j * (S v) j
        = ∑ j, w j * ∑ i, S_mat j i * v i := Finset.sum_congr rfl fun j _ => by rw [hmul j]
      _ = ∑ j, ∑ i, S_mat j i * v i * w j := Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, S_mat j i * v i * w j := Finset.sum_comm
  have hS_sym : (S : E →ₗ[ℝ] E).IsSymmetric := fun v w => by
    change ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ
    rw [real_inner_comm (S w) v, hS_inner v w, hS_inner w v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : S_mat j i = S_mat i j := congrFun (congrFun (coefficientSymmetricPart_isSymm A) i) j
    rw [hij]; ring
  have hS_quad : ∀ ξ : E, ⟪S ξ, ξ⟫_ℝ = A.toQuadraticForm' ξ := fun ξ => by
    rw [← toQuadraticForm'_coefficientSymmetricPart A ξ, Matrix.toQuadraticForm'_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (star ξ.ofLp) (Matrix.mulVec S_mat ξ.ofLp) =
      dotProduct ξ.ofLp (Matrix.mulVec S_mat ξ.ofLp)
    simp
  have hS_pos : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ⟪S ξ, ξ⟫_ℝ := fun ξ => (hS_quad ξ).symm ▸ hA ξ
  have hS_upper : ∀ ξ : E, ⟪S ξ, ξ⟫_ℝ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ => (hS_quad ξ).symm ▸ hA' ξ
  obtain ⟨e, he_comp, ⟨c, hc_pos, he_adj_e0⟩, he_symm_bound⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric (ν := e0)
      S hS_sym hlam hS_pos
  set eL : E →L[ℝ] E := (e : E →L[ℝ] E)
  set eAdj : E →L[ℝ] E := eL.adjoint
  set eInv : E →L[ℝ] E := (e.symm : E →L[ℝ] E)
  set eInvAdj : E →L[ℝ] E := eInv.adjoint
  have heAdj_norm : ‖eAdj‖ ≤ √Lam := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hsq : ‖eAdj x‖ ^ 2 ≤ (√Lam * ‖x‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, he_comp, mul_pow, Real.sq_sqrt hLam.le]
      exact hS_upper x
    nlinarith [norm_nonneg (eAdj x), mul_nonneg (Real.sqrt_nonneg Lam) (norm_nonneg x)]
  have heL_norm : ‖eL‖ ≤ √Lam := by
    simpa [eAdj, LinearIsometryEquiv.norm_map] using heAdj_norm
  have heInv_norm : ‖eInv‖ ≤ (√lam)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) he_symm_bound
  have heInvAdj_norm : ‖eInvAdj‖ ≤ (√lam)⁻¹ := by
    simpa [eInvAdj, LinearIsometryEquiv.norm_map] using heInv_norm
  have he_coord0 : ∀ y : E, (e y) 0 = c * y 0 := fun y => by
    have h1 : (e y) 0 = ⟪eL y, e0⟫_ℝ := by simp [e0, eL]
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right, he_adj_e0, real_inner_smul_right]
    simp [e0]
  have he_symm_coord0 : ∀ x : E, (e.symm x) 0 = c⁻¹ * x 0 := fun x => by
    have h := he_coord0 (e.symm x)
    rw [e.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left₀ hc_pos.ne']
  -- Transform `(u, g, H)` via `e` on `closedUpperHalfSpace n ∩ ball 0 (4 * R')`.
  set R' : ℝ := R / √lam
  have hR' : 0 < R' := by positivity
  have hball_map : ∀ y ∈ ball (0 : E) (4 * R'),
      e y ∈ ball (0 : E) (4 * √(Lam / lam) * R) := by
    intro y hy
    rw [mem_ball, dist_zero_right] at hy ⊢
    calc ‖e y‖ ≤ ‖eL‖ * ‖y‖ := eL.le_opNorm y
      _ ≤ √Lam * ‖y‖ := by gcongr
      _ < √Lam * (4 * (R / √lam)) := mul_lt_mul_of_pos_left hy (Real.sqrt_pos.2 hLam)
      _ = 4 * √(Lam / lam) * R := by rw [Real.sqrt_div hLam.le]; ring
  have hcl_map : MapsTo e (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R'))
      (closedUpperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) := fun y hy =>
    ⟨show 0 ≤ (e y) 0 by rw [he_coord0]; exact mul_nonneg hc_pos.le hy.1, hball_map y hy.2⟩
  have hop_map : MapsTo e (upperHalfSpace n ∩ ball (0 : E) (4 * R'))
      (upperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) := fun y hy =>
    ⟨show 0 < (e y) 0 by rw [he_coord0]; exact mul_pos hc_pos hy.1, hball_map y hy.2⟩
  let u' : E → ℝ := u ∘ e
  let g' : E → E := fun y => eAdj (g (e y))
  let H' : E → E →L[ℝ] E := fun y => eAdj.comp ((H (e y)).comp eL)
  have hu'_cont : ContinuousOn u' (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R')) :=
    hu_cont.comp e.continuous.continuousOn hcl_map
  have hg'_cont : ContinuousOn g' (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R')) :=
    eAdj.continuous.comp_continuousOn (hg_cont.comp e.continuous.continuousOn hcl_map)
  have hH'_cont : ContinuousOn H' (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R')) := by
    have hcomp_cont : Continuous (fun T : E →L[ℝ] E => eAdj.comp (T.comp eL)) :=
      ((ContinuousLinearMap.compL ℝ E E E) eAdj).continuous.comp
        (((ContinuousLinearMap.compL ℝ E E E).flip eL).continuous)
    exact hcomp_cont.comp_continuousOn (hH_cont.comp e.continuous.continuousOn hcl_map)
  have hu'_bd : ∀ y ∈ boundaryHyperplane n ∩ ball (0 : E) (4 * R'), u' y = 0 := fun y hy =>
    hu_bd (e y) ⟨by change (e y) 0 = 0; rw [he_coord0, hy.1, mul_zero], hball_map y hy.2⟩
  have hu'_diff : ∀ y ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R'),
      HasFDerivAt u' (innerSL ℝ (g' y)) y := fun y hy => by
    have h1 := (hu_diff (e y) (hop_map hy)).comp y eL.hasFDerivAt
    convert h1 using 1
    ext v
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, g', eAdj,
      ContinuousLinearMap.adjoint_inner_left]
  have hg'_diff : ∀ y ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R'), HasFDerivAt g' (H' y) y :=
    fun y hy => (eAdj.hasFDerivAt.comp _ (hg_diff (e y) (hop_map hy))).comp y eL.hasFDerivAt
  have hM_H0 : 0 ≤ M_H :=
    (norm_nonneg (H 0)).trans
      (hM_H 0 ⟨show (0 : ℝ) ≤ (0 : E) 0 by simp, mem_ball_self (by positivity)⟩)
  have hH'_norm : ∀ y ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R'),
      ‖H' y‖ ≤ Lam * M_H := fun y hy => by
    calc ‖eAdj.comp ((H (e y)).comp eL)‖
        ≤ ‖eAdj‖ * (‖H (e y)‖ * ‖eL‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ √Lam * (M_H * √Lam) := by gcongr; exact hM_H (e y) (hcl_map hy)
      _ = Lam * M_H := by rw [mul_comm M_H (√Lam), ← mul_assoc, Real.mul_self_sqrt hLam.le]
  have hU_big : IsOpen (upperHalfSpace n ∩ ball (0 : E) (4 * √(Lam / lam) * R)) :=
    isOpen_upperHalfSpace.inter isOpen_ball
  have htr_H' : ∀ y ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R'),
      traceCLM ℝ E (H' y) = ∑ i, ∑ j, A i j *
        ⟪H (e y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
    intro y hy
    have hHy_sym : (H (e y)).adjoint = H (e y) :=
      adjoint_eq_self_of_hasFDerivAt hU_big
        (hH_cont.mono (inter_subset_inter_left _ fun x h => show (0 : ℝ) ≤ x 0 from le_of_lt h))
        hu_diff hg_diff (hop_map hy)
    have hHy_inner_sym : ∀ v w : E,
        ⟪H (e y) v, w⟫_ℝ = ⟪H (e y) w, v⟫_ℝ := fun v w => by
      rw [← ContinuousLinearMap.adjoint_inner_right, hHy_sym, real_inner_comm]
    have hcyc : traceCLM ℝ E (H' y) = traceCLM ℝ E ((H (e y)).comp S) := by
      rw [show H' y = eAdj.comp ((H (e y)).comp eL) from rfl,
        ContinuousLinearMap.traceCLM_comp_comm, ContinuousLinearMap.comp_assoc, he_comp]
    rw [hcyc, traceCLM_apply,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
    have hSe : ∀ i : Fin (n + 1),
        S (EuclideanSpace.single i 1) = ∑ j, S_mat j i • EuclideanSpace.single j 1 := by
      intro i
      rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (S (EuclideanSpace.single i 1))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      congr 1
      change (Matrix.mulVec S_mat (EuclideanSpace.single i 1).ofLp) j = S_mat j i
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
    calc ∑ i, ⟪(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i,
            ((H (e y)).comp S) ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i)⟫_ℝ
        = ∑ i, ∑ j, S_mat j i *
            ⟪H (e y) (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply,
            hSe i, map_sum, map_smul, inner_sum, real_inner_smul_right]
          refine Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
      _ = ∑ i, ∑ j, (2⁻¹ * (A i j + A j i)) *
            ⟪H (e y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hHy_inner_sym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
          simp only [S_mat, coefficientSymmetricPart_apply]
          ring
      _ = ∑ i, ∑ j, A i j *
            ⟪H (e y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
          simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
          have hswap :
              (∑ i, ∑ j, (2⁻¹ * A j i) *
                ⟪H (e y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) =
              ∑ i, ∑ j, (2⁻¹ * A i j) *
                ⟪H (e y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hHy_inner_sym]
          rw [hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  set K' : ℝ≥0 := K * (√Lam).toNNReal ^ (α : ℝ)
  have hK' : HolderOnWith K' α (fun y => traceCLM ℝ E (H' y))
      (upperHalfSpace n ∩ ball (0 : E) (4 * R')) := by
    refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => ?_
    rw [htr_H' y₁ hy₁, htr_H' y₂ hy₂]
    have h1 := hK.dist_le (hop_map hy₁) (hop_map hy₂)
    have hdist : dist (e y₁) (e y₂) ≤ √Lam * dist y₁ y₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (eL.le_opNorm (y₁ - y₂)).trans (mul_le_mul_of_nonneg_right heL_norm (norm_nonneg _))
    refine h1.trans ?_
    rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_assoc,
      ← Real.mul_rpow (Real.sqrt_nonneg _) dist_nonneg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg) K.coe_nonneg
  have hH'_hol := hlap hR' hu'_cont hg'_cont hH'_cont hu'_bd hu'_diff hg'_diff hH'_norm hK'
  -- Pull back the Hölder estimate from `H'` to `H` on `closedBall 0 (R / 2)`.
  have hpull : ∀ x : E, H x = eInvAdj.comp ((H' (e.symm x)).comp eInv) := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : eL (eInv v) = v := e.apply_symm_apply v
    have h2 : eInvAdj (eAdj (H x v)) = H x v := by
      have heid : eL.comp eInv = ContinuousLinearMap.id ℝ E :=
        ContinuousLinearMap.ext fun w => e.apply_symm_apply w
      have hcomp : eInvAdj.comp eAdj = ContinuousLinearMap.id ℝ E := by
        rw [← ContinuousLinearMap.adjoint_comp, heid, ContinuousLinearMap.adjoint_id]
      exact congrArg (fun T : E →L[ℝ] E => T (H x v)) hcomp
    simp only [H', ContinuousLinearMap.comp_apply, e.apply_symm_apply, h1, h2]
  refine HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ => ?_
  have hy_mem : ∀ {x : E}, x ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2) →
      e.symm x ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) (R' / 2) := fun {x} hx => by
    refine ⟨show 0 ≤ (e.symm x) 0 by
      rw [he_symm_coord0]; exact mul_nonneg (inv_nonneg.2 hc_pos.le) hx.1, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hx_n : ‖x‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using hx.2
    calc ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖ := he_symm_bound x
      _ ≤ (√lam)⁻¹ * (R / 2) := by gcongr
      _ = R' / 2 := by simp only [R']; ring
  have hH_sub : ‖H x₁ - H x₂‖ ≤ lam⁻¹ * ‖H' (e.symm x₁) - H' (e.symm x₂)‖ := by
    have hEq :
        H x₁ - H x₂ = eInvAdj.comp (((H' (e.symm x₁) - H' (e.symm x₂)).comp eInv)) := by
      rw [hpull x₁, hpull x₂]; refine ContinuousLinearMap.ext fun v => by simp
    rw [hEq]
    calc ‖eInvAdj.comp ((H' (e.symm x₁) - H' (e.symm x₂)).comp eInv)‖
        ≤ ‖eInvAdj‖ * (‖H' (e.symm x₁) - H' (e.symm x₂)‖ * ‖eInv‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (√lam)⁻¹ * (‖H' (e.symm x₁) - H' (e.symm x₂)‖ * (√lam)⁻¹) := by gcongr
      _ = lam⁻¹ * ‖H' (e.symm x₁) - H' (e.symm x₂)‖ := by
          rw [mul_comm ‖_‖ (√lam)⁻¹, ← mul_assoc, ← mul_inv,
            Real.mul_self_sqrt hlam.le]
  have h1 := hH'_hol.dist_le (hy_mem hx₁) (hy_mem hx₂)
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h1
  have hdy : dist (e.symm x₁) (e.symm x₂) ^ (α : ℝ) ≤
      (√lam)⁻¹ ^ (α : ℝ) * dist x₁ x₂ ^ (α : ℝ) := by
    rw [← Real.mul_rpow (by positivity) dist_nonneg]
    refine Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact he_symm_bound (x₁ - x₂)
  -- Simplify the constant factor algebraically.
  have hfac :
      lam⁻¹ * (√lam)⁻¹ ^ (α : ℝ) *
        (C * ((K' : ℝ) + R' ^ (-(α : ℝ)) * (Lam * M_H))) ≤
      C * (Lam / lam) ^ (1 + (α : ℝ) / 2) * ((K : ℝ) / lam + R ^ (-(α : ℝ)) * M_H) := by
    simp only [K', NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have hsqrt_lam : (√lam) ^ (α : ℝ) = lam ^ ((α : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; ring_nf
    have hsqrt_Lam : (√Lam) ^ (α : ℝ) = Lam ^ ((α : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLam.le]; ring_nf
    have hinv_lam : (√lam)⁻¹ ^ (α : ℝ) = lam ^ (-((α : ℝ) / 2)) := by
      rw [Real.inv_rpow (Real.sqrt_nonneg _), hsqrt_lam, ← Real.rpow_neg hlam.le]
    have hR'_pow : R' ^ (-(α : ℝ)) = R ^ (-(α : ℝ)) * lam ^ ((α : ℝ) / 2) := by
      rw [show R' = R / √lam from rfl, Real.div_rpow hR.le (Real.sqrt_nonneg _),
        Real.rpow_neg (Real.sqrt_nonneg _), div_inv_eq_mul, hsqrt_lam]
    have hpow_ratio1 : (Lam / lam) ^ ((α : ℝ) / 2) ≤ (Lam / lam) ^ (1 + (α : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hratio_ge1 (by linarith)
    have hpow_ratio2 : Lam / lam ≤ (Lam / lam) ^ (1 + (α : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one (Lam / lam)]
      exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 (by linarith [α.coe_nonneg])
    rw [hsqrt_Lam, hinv_lam, hR'_pow]
    have hterm1 : lam⁻¹ * lam ^ (-((α : ℝ) / 2)) * ((K : ℝ) * Lam ^ ((α : ℝ) / 2)) =
        (Lam / lam) ^ ((α : ℝ) / 2) * ((K : ℝ) / lam) := by
      rw [Real.div_rpow hLam.le hlam.le, Real.rpow_neg hlam.le]
      field_simp
    have hterm2 : lam⁻¹ * lam ^ (-((α : ℝ) / 2)) *
        (R ^ (-(α : ℝ)) * lam ^ ((α : ℝ) / 2) * (Lam * M_H)) =
        (Lam / lam) * (R ^ (-(α : ℝ)) * M_H) := by
      have hcan : lam ^ (-((α : ℝ) / 2)) * lam ^ ((α : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
      calc lam⁻¹ * lam ^ (-((α : ℝ) / 2)) *
            (R ^ (-(α : ℝ)) * lam ^ ((α : ℝ) / 2) * (Lam * M_H))
          = (lam ^ (-((α : ℝ) / 2)) * lam ^ ((α : ℝ) / 2)) *
              (Lam * lam⁻¹ * (R ^ (-(α : ℝ)) * M_H)) := by ring
        _ = (Lam / lam) * (R ^ (-(α : ℝ)) * M_H) := by rw [hcan, one_mul, div_eq_mul_inv]
    calc lam⁻¹ * lam ^ (-((α : ℝ) / 2)) *
          (C * ((K : ℝ) * Lam ^ ((α : ℝ) / 2) +
            R ^ (-(α : ℝ)) * lam ^ ((α : ℝ) / 2) * (Lam * M_H)))
        = C * (lam⁻¹ * lam ^ (-((α : ℝ) / 2)) * ((K : ℝ) * Lam ^ ((α : ℝ) / 2)) +
            lam⁻¹ * lam ^ (-((α : ℝ) / 2)) *
              (R ^ (-(α : ℝ)) * lam ^ ((α : ℝ) / 2) * (Lam * M_H))) := by ring
      _ = C * ((Lam / lam) ^ ((α : ℝ) / 2) * ((K : ℝ) / lam) +
            (Lam / lam) * (R ^ (-(α : ℝ)) * M_H)) := by rw [hterm1, hterm2]
      _ ≤ C * ((Lam / lam) ^ (1 + (α : ℝ) / 2) * ((K : ℝ) / lam) +
            (Lam / lam) ^ (1 + (α : ℝ) / 2) * (R ^ (-(α : ℝ)) * M_H)) := by gcongr
      _ = C * (Lam / lam) ^ (1 + (α : ℝ) / 2) *
            ((K : ℝ) / lam + R ^ (-(α : ℝ)) * M_H) := by ring
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc ‖H x₁ - H x₂‖ ≤ lam⁻¹ * ‖H' (e.symm x₁) - H' (e.symm x₂)‖ := hH_sub
    _ ≤ lam⁻¹ * (C * ((K' : ℝ) + R' ^ (-(α : ℝ)) * (Lam * M_H)) *
          dist (e.symm x₁) (e.symm x₂) ^ (α : ℝ)) := by gcongr
    _ ≤ lam⁻¹ * (C * ((K' : ℝ) + R' ^ (-(α : ℝ)) * (Lam * M_H)) *
          ((√lam)⁻¹ ^ (α : ℝ) * dist x₁ x₂ ^ (α : ℝ))) := by gcongr
    _ = (lam⁻¹ * (√lam)⁻¹ ^ (α : ℝ) *
          (C * ((K' : ℝ) + R' ^ (-(α : ℝ)) * (Lam * M_H)))) *
          dist x₁ x₂ ^ (α : ℝ) := by ring
    _ ≤ C * (Lam / lam) ^ (1 + (α : ℝ) / 2) * ((K : ℝ) / lam + R ^ (-(α : ℝ)) * M_H) *
          dist x₁ x₂ ^ (α : ℝ) := by gcongr

end HalfSpaceConstCoeffSchauder

end TauCeti.PDE
