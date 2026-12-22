/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BonnetMyers
public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.Riemannian.SecondVariation
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Geodesic Polar Coordinates, Cut Locus, and Radial Area Density

Polar-coordinate infrastructure for Bishop–Gromov comparison on complete boundaryless smooth
Riemannian manifolds: parallel-frame Jacobi ODEs, absence of interior conjugate points before a
minimizing endpoint, cut time/domain/locus, radial area density, Bonnet–Myers diameter/cut-time
bounds, and geodesic polar integration on `M \ cutLocus`.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Parallel-frame ODEs, radial Jacobi fields, and no interior conjugate points -/

section NoInteriorConjugate

/-- Continuous linear map on `EuclideanSpace ℝ ι` induced by a matrix `A : Matrix ι ι ℝ`. -/
def euclideanMatCLM {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp
    ((Matrix.mulVecLin A).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)).toContinuousLinearMap

@[simp] theorem euclideanMatCLM_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) (i : ι) : (euclideanMatCLM A v).ofLp i = ∑ j, A i j * v.ofLp j := rfl

private theorem continuous_euclideanMatCLM {ι : Type*} [Fintype ι] :
    Continuous (euclideanMatCLM (ι := ι)) :=
  LinearMap.continuous_of_finiteDimensional (f := ({
    toFun := euclideanMatCLM (ι := ι)
    map_add' := fun A B ↦ by ext v i; simp [euclideanMatCLM_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r A ↦ by ext v i; simp [euclideanMatCLM_apply, mul_assoc, Finset.mul_sum] } :
      Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))

private theorem eq_zero_of_euclidean_jacobi {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b c : ℝ} (hc : c ∈ Ioo a b) {R : ℝ → V →L[ℝ] V} {x y : ℝ → V}
    (hRc : ContinuousOn R (Icc a b)) (hxc : ContinuousOn x (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (y t) t)
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (-(R t (x t))) t) (hxc0 : x c = 0) (hyc0 : y c = 0) :
    ∀ t ∈ Icc a b, x t = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hRc
  let K : ℝ≥0 := ⟨max 1 M, le_max_of_le_left zero_le_one⟩
  have h := ODE_solution_unique_of_mem_Icc (v := fun t (p : V × V) ↦ (p.2, -(R t p.1)))
    (s := fun _ ↦ univ) (K := K) (f := fun t ↦ (x t, y t)) (g := fun _ ↦ (0, 0))
    (fun t ht ↦ lipschitzOnWith_univ.mpr <| LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      refine max_le ((le_max_right _ _).trans
        (le_mul_of_one_le_left (le_max_of_le_left dist_nonneg) (le_max_left 1 M))) ?_
      rw [neg_sub_neg, ← map_sub]
      refine ((R t).le_opNorm _).trans ?_
      rw [norm_sub_rev, ← dist_eq_norm]
      exact mul_le_mul ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_right 1 M))
        (le_max_left _ _) dist_nonneg K.coe_nonneg)
    hc (hxc.prodMk hyc) (fun t ht ↦ (hxd t ht).prodMk (hyd t ht)) (fun _ _ ↦ trivial)
    continuousOn_const
    (fun t _ ↦ by simpa only [Prod.zero_eq_mk, map_zero, neg_zero] using
      hasDerivAt_const t ((0 : V), (0 : V)))
    (fun _ _ ↦ trivial) (Prod.ext hxc0 hyc0)
  exact fun t ht ↦ (Prod.ext_iff.mp (h ht)).1

private theorem euclidean_index_left_integral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b c ε δ : ℝ} (hcb : c < b) (hε_pos : 0 < ε) (hε_ca : ε < c - a)
    {R : ℝ → V →L[ℝ] V} {x y z₀ z₀' : ℝ → V} {f : ℝ → ℝ}
    (hRsymm : ∀ t ∈ Icc a b, ∀ u w : V, ⟪R t u, w⟫_ℝ = ⟪R t w, u⟫_ℝ)
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (y t) (Icc a b) t) (hyc : ContinuousOn y (Icc a b))
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (-(R t (x t))) t) (hz₀d : ∀ t, HasDerivAt z₀ (z₀' t) t)
    (hz₀_c : Continuous z₀) (hxa : x a = 0) (hz₀a : z₀ a = 0) (hf_one : ∀ t ≤ c - ε, f t = 1)
    (hΔ_int : IntervalIntegrable (fun t ↦ (‖deriv f t • x t + f t • y t + δ • z₀' t‖ ^ 2 -
      ⟪R t (f t • x t + δ • z₀ t), f t • x t + δ • z₀ t⟫_ℝ) -
      δ ^ 2 * (‖z₀' t‖ ^ 2 - ⟪R t (z₀ t), z₀ t⟫_ℝ)) volume a (c - ε)) :
    ∫ t in a..(c - ε), ((‖deriv f t • x t + f t • y t + δ • z₀' t‖ ^ 2 -
        ⟪R t (f t • x t + δ • z₀ t), f t • x t + δ • z₀ t⟫_ℝ) -
      δ ^ 2 * (‖z₀' t‖ ^ 2 - ⟪R t (z₀ t), z₀ t⟫_ℝ)) =
      ⟪y (c - ε), x (c - ε) + (2 * δ) • z₀ (c - ε)⟫_ℝ := by
  have hxc' : ContinuousOn x (Icc a b) := fun t ht ↦ (hxd t ht).continuousWithinAt
  let hbd : ℝ → ℝ := fun t ↦ ⟪y t, x t + (2 * δ) • z₀ t⟫_ℝ
  have hhbd_c : ContinuousOn hbd (Icc a b) :=
    hyc.inner (hxc'.fun_add (continuousOn_const.smul hz₀_c.continuousOn))
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (hhbd_c.mono (Icc_subset_Icc le_rfl (by linarith))) (fun t ht ↦ by
      have htI : t ∈ Ioo a b := ⟨ht.1, by linarith [ht.2]⟩
      have hfd0 : deriv f t = 0 := (Filter.EventuallyEq.deriv_eq
        ((gt_mem_nhds ht.2).mono fun r hr ↦ hf_one r hr.le)).trans (deriv_const _ _)
      refine ((hyd t htI).inner ℝ (((hxd t (Ioo_subset_Icc_self htI)).hasDerivAt
        (Icc_mem_nhds htI.1 htI.2)).add ((hz₀d t).const_smul (2 * δ)))).congr_deriv ?_
      have hsy := hRsymm t (Ioo_subset_Icc_self htI) (z₀ t) (x t)
      have hcomm : ⟪z₀' t, y t⟫_ℝ = ⟪y t, z₀' t⟫_ℝ := real_inner_comm _ _
      simp only [hfd0, hf_one t ht.2.le, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, inner_neg_left, ← real_inner_self_eq_norm_sq,
        hsy, hcomm, Pi.add_apply, Pi.smul_apply]; ring) hΔ_int
  rwa [(show hbd a = 0 by simp [hbd, hxa, hz₀a]), sub_zero] at hsub

private theorem euclidean_index_mid_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c ε δ M M₀ : ℝ} (hac : a < c) (hcb : c < b) (hε_pos : 0 < ε) (hε_ca : ε < c - a)
    (hδ_pos : 0 < δ) (hM_ge : 0 ≤ M) (hM0 : 0 ≤ M₀) {R : ℝ → V →L[ℝ] V} {x y z₀ z₀' : ℝ → V}
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (y t) (Icc a b) t) (hxc : x c = 0)
    (hMnn : ∀ t ∈ Icc a b, ‖y t‖ ≤ M ∧ ‖R t‖ ≤ M ∧ ‖z₀ t‖ ≤ M ∧ ‖z₀' t‖ ≤ M)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M₀)
    {f : ℝ → ℝ} (hf : f = fun s ↦ Real.smoothTransition ((c - s) / ε))
    (hΔ_int : IntervalIntegrable (fun t ↦ (‖deriv f t • x t + f t • y t + δ • z₀' t‖ ^ 2 -
      ⟪R t (f t • x t + δ • z₀ t), f t • x t + δ • z₀ t⟫_ℝ) -
      δ ^ 2 * (‖z₀' t‖ ^ 2 - ⟪R t (z₀ t), z₀ t⟫_ℝ)) volume (c - ε) c) :
    ∫ t in (c - ε)..c, ((‖deriv f t • x t + f t • y t + δ • z₀' t‖ ^ 2 -
        ⟪R t (f t • x t + δ • z₀ t), f t • x t + δ • z₀ t⟫_ℝ) -
      δ ^ 2 * (‖z₀' t‖ ^ 2 - ⟪R t (z₀ t), z₀ t⟫_ℝ)) ≤
      ε * (((M₀ + 1 + δ) * M) ^ 2 + M * ((c - a + δ) * M) ^ 2 + δ ^ 2 * M ^ 3 + 1) := by
  subst hf
  refine (intervalIntegral.integral_mono_on (by linarith) hΔ_int intervalIntegrable_const
    fun t ht ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul])
  obtain ⟨hyt, hRt, hzn, hz'n⟩ := hMnn t ⟨by linarith [ht.1], ht.2.trans hcb.le⟩
  have hxt : ‖x t‖ ≤ M * ε := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := x) (f' := y)
      (s := Icc a c)
      (fun r hr ↦ (hxd r ⟨hr.1, hr.2.trans hcb.le⟩).mono (Icc_subset_Icc le_rfl hcb.le))
      (fun r hr ↦ (hMnn r ⟨hr.1, hr.2.trans hcb.le⟩).1) (convex_Icc a c)
      (right_mem_Icc.mpr hac.le) ⟨by linarith [ht.1], ht.2⟩
    rw [hxc, sub_zero, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hM_ge)
  have hd_bd : |deriv (fun s ↦ Real.smoothTransition ((c - s) / ε)) t| ≤ M₀ / ε := by
    have hsm := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
    have hfd : HasDerivAt (fun s ↦ Real.smoothTransition ((c - s) / ε))
        (deriv Real.smoothTransition ((c - t) / ε) * (-(1 / ε))) t :=
      (hsm _).hasDerivAt.comp t
        ((((hasDerivAt_const t c).sub (hasDerivAt_id t)).div_const ε).congr_deriv (by ring))
    rw [hfd.deriv, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hε_pos, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hε_pos.le
    simpa [Real.norm_eq_abs] using hM₀ ((c - t) / ε)
      ⟨div_nonneg (by linarith [ht.2]) hε_pos.le, (div_le_one hε_pos).mpr (by linarith [ht.1])⟩
  have hf1 : ‖Real.smoothTransition ((c - t) / ε)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hR_bd : ∀ w : V, ∀ B ≥ 0, ‖w‖ ≤ B → |⟪R t w, w⟫_ℝ| ≤ M * B ^ 2 := fun w B _ hw ↦
    (abs_real_inner_le_norm _ _).trans (by
      have hRw := ((R t).le_opNorm w).trans (mul_le_mul_of_nonneg_right hRt (norm_nonneg w))
      nlinarith [mul_le_mul hRw hw (norm_nonneg w) (by positivity),
        mul_le_mul_of_nonneg_left hw hM_ge])
  have hv' : ‖deriv (fun s ↦ Real.smoothTransition ((c - s) / ε)) t • x t +
      Real.smoothTransition ((c - t) / ε) • y t + δ • z₀' t‖ ≤ (M₀ + 1 + δ) * M := by
    have h1 : ‖deriv (fun s ↦ Real.smoothTransition ((c - s) / ε)) t • x t‖ ≤ M₀ * M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hd_bd hxt (norm_nonneg _) (div_nonneg hM0 hε_pos.le)).trans_eq
        (by field_simp [hε_pos.ne'])
    have h2 : ‖Real.smoothTransition ((c - t) / ε) • y t‖ ≤ M := by
      rw [norm_smul]; nlinarith [norm_nonneg (y t)]
    have h4 : ‖δ • z₀' t‖ ≤ δ * M := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]; gcongr
    linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h4)]
  have hv : ‖Real.smoothTransition ((c - t) / ε) • x t + δ • z₀ t‖ ≤ (c - a + δ) * M := by
    have h3 : ‖Real.smoothTransition ((c - t) / ε) • x t‖ ≤ (c - a) * M := by
      rw [norm_smul]; nlinarith [norm_nonneg (x t), mul_le_mul_of_nonneg_left hε_ca.le hM_ge]
    have h5 : ‖δ • z₀ t‖ ≤ δ * M := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]; gcongr
    linarith [(norm_add_le _ _).trans (add_le_add h3 h5)]
  have hR1 := (abs_le.mp (hR_bd _ _ (by positivity) hv)).1
  have hR2' : δ ^ 2 * ⟪R t (z₀ t), z₀ t⟫_ℝ ≤ δ ^ 2 * M ^ 3 :=
    (mul_le_mul_of_nonneg_left (abs_le.mp (hR_bd _ _ hM_ge hzn)).2 (sq_nonneg δ)).trans_eq (by ring)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv' 2,
    mul_nonneg (sq_nonneg δ) (sq_nonneg ‖z₀' t‖)]

private theorem exists_negative_euclidean_index {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b c : ℝ} (hac : a < c) (hcb : c < b) {R : ℝ → V →L[ℝ] V}
    {x y : ℝ → V} (hRc : ContinuousOn R (Icc a b))
    (hRsymm : ∀ t ∈ Icc a b, ∀ u w : V, ⟪R t u, w⟫_ℝ = ⟪R t w, u⟫_ℝ)
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (y t) (Icc a b) t) (hyc : ContinuousOn y (Icc a b))
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (-(R t (x t))) t) (hxa : x a = 0) (hxc : x c = 0)
    (hyc_ne : y c ≠ 0) :
    ∃ (f : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ f ∧ f b = 0 ∧
      ∫ t in a..b, (‖deriv f t • x t + f t • y t + δ • (-(a + b - 2 * t) • y c)‖ ^ 2 -
        ⟪R t (f t • x t + δ • (-((t - a) * (b - t)) • y c)),
          f t • x t + δ • (-((t - a) * (b - t)) • y c)⟫_ℝ) < 0 := by
  have hab : a < b := hac.trans hcb
  have hxc' : ContinuousOn x (Icc a b) := fun t ht ↦ (hxd t ht).continuousWithinAt
  let z₀ : ℝ → V := fun t ↦ (-((t - a) * (b - t))) • y c
  let z₀' : ℝ → V := fun t ↦ (-(a + b - 2 * t)) • y c
  have hz₀d : ∀ t, HasDerivAt z₀ (z₀' t) t := fun t ↦
    ((((hasDerivAt_id t).sub_const a).fun_mul ((hasDerivAt_const t b).fun_sub
      (hasDerivAt_id t))).congr_deriv (by simp only [id_eq]; ring)).neg.smul_const (y c)
  have hz₀_c : Continuous z₀ := (by fun_prop : Continuous fun t : ℝ ↦ -((t - a) * (b - t))).smul
    continuous_const
  have hz₀'_c : Continuous z₀' := (by fun_prop : Continuous fun t : ℝ ↦ -(a + b - 2 * t)).smul
    continuous_const
  let qZ : ℝ → ℝ := fun t ↦ ‖z₀' t‖ ^ 2 - ⟪R t (z₀ t), z₀ t⟫_ℝ
  have hqZ_c : ContinuousOn qZ (Icc a b) := (hz₀'_c.norm.pow 2).continuousOn.fun_sub
    ((hRc.clm_apply hz₀_c.continuousOn).inner hz₀_c.continuousOn)
  let IZZ : ℝ := ∫ t in a..b, qZ t; let α : ℝ := (c - a) * (b - c) * ‖y c‖ ^ 2
  have hα_pos : 0 < α :=
    mul_pos (mul_pos (sub_pos.mpr hac) (sub_pos.mpr hcb)) (sq_pos_of_pos (norm_pos_iff.mpr hyc_ne))
  let δ : ℝ := α / (|IZZ| + 1); have hδ_pos : 0 < δ := div_pos hα_pos (by positivity)
  have hquad : -(2 * δ * α) + δ ^ 2 * IZZ ≤ -(δ * α) := by
    have h1 : δ * |IZZ| ≤ α := (mul_le_mul_of_nonneg_left (by linarith : |IZZ| ≤ |IZZ| + 1)
      hδ_pos.le).trans_eq (div_mul_cancel₀ α (by positivity))
    have h2 : δ ^ 2 * IZZ ≤ δ * (δ * |IZZ|) := by rw [sq, mul_assoc]; gcongr; exact le_abs_self _
    nlinarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hyc.norm.sup hRc.norm).sup (hz₀_c.norm.continuousOn.sup hz₀'_c.norm.continuousOn))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).continuousOn
  have hMnn : ∀ t ∈ Icc a b, ‖y t‖ ≤ M ∧ ‖R t‖ ≤ M ∧ ‖z₀ t‖ ≤ M ∧ ‖z₀' t‖ ≤ M := fun t ht ↦ by
    have hb : max (max ‖y t‖ ‖R t‖) (max ‖z₀ t‖ ‖z₀' t‖) ≤ M :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM t ht)
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hb),
      (le_max_right _ _).trans ((le_max_left _ _).trans hb),
      (le_max_left _ _).trans ((le_max_right _ _).trans hb),
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)⟩
  have hM_ge : 0 ≤ M := (norm_nonneg _).trans (hMnn c ⟨hac.le, hcb.le⟩).1
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  let K : ℝ := ((M₀ + 1 + δ) * M) ^ 2 + M * ((c - a + δ) * M) ^ 2 + δ ^ 2 * M ^ 3 + 1
  let hbd : ℝ → ℝ := fun t ↦ ⟪y t, x t + (2 * δ) • z₀ t⟫_ℝ
  have hhbd_c : ContinuousOn hbd (Icc a b) :=
    hyc.inner (hxc'.fun_add (continuousOn_const.smul hz₀_c.continuousOn))
  have hlim : Tendsto (fun ε : ℝ ↦ hbd (c - ε) + ε * K + δ ^ 2 * IZZ) (𝓝[>] 0)
      (𝓝 (-(2 * δ * α) + δ ^ 2 * IZZ)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ hbd (c - ε)) (𝓝[>] 0) (𝓝 (hbd c)) :=
      ((hhbd_c.continuousAt (Icc_mem_nhds hac hcb)).tendsto.comp (by
        simpa using (tendsto_const_nhds (x := c)).sub (continuous_id.tendsto (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ε * K) (𝓝[>] 0) (𝓝 (0 * K)) :=
      ((continuous_id.tendsto (0 : ℝ)).mul_const K).mono_left nhdsWithin_le_nhds
    simpa [hbd, hxc, z₀, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, α,
      mul_assoc, mul_left_comm, mul_comm] using (h1.add h2).add tendsto_const_nhds
  obtain ⟨ε, hε_lt, hε_pos, hε_ca⟩ := ((hlim.eventually (gt_mem_nhds
    (by linarith [mul_pos hδ_pos hα_pos] : -(2 * δ * α) + δ ^ 2 * IZZ < 0))).and
    (Ioo_mem_nhdsGT (sub_pos.mpr hac))).exists
  let f : ℝ → ℝ := fun t ↦ Real.smoothTransition ((c - t) / ε)
  have hf_s : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)
  have hf_one : ∀ t ≤ c - ε, f t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hε_pos).mpr (by linarith))
  have hf_zero : ∀ t, c ≤ t → f t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le)
  refine ⟨f, δ, hf_s, hf_zero b hcb.le, ?_⟩
  let q : ℝ → ℝ := fun t ↦ ‖deriv f t • x t + f t • y t + δ • z₀' t‖ ^ 2 -
    ⟪R t (f t • x t + δ • z₀ t), f t • x t + δ • z₀ t⟫_ℝ
  let Δ : ℝ → ℝ := fun t ↦ q t - δ ^ 2 * qZ t
  have hq_c : ContinuousOn q (Icc a b) :=
    (((((hf_s.continuous_deriv (by simp)).continuousOn.smul hxc').fun_add
      (hf_s.continuous.continuousOn.smul hyc)).fun_add
      (continuousOn_const.smul hz₀'_c.continuousOn)).norm.pow 2).fun_sub
      ((hRc.clm_apply ((hf_s.continuous.continuousOn.smul hxc').fun_add
        (continuousOn_const.smul hz₀_c.continuousOn))).inner
        ((hf_s.continuous.continuousOn.smul hxc').fun_add
          (continuousOn_const.smul hz₀_c.continuousOn)))
  have hΔ_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable Δ volume u v :=
    fun u v hu huv hv ↦ ((hq_c.fun_sub (continuousOn_const.fun_mul hqZ_c)).mono
      (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have hΔ_eq : ∫ t in a..b, q t = (∫ t in a..b, Δ t) + δ ^ 2 * IZZ := by
    have h1 := intervalIntegral.integral_sub (hq_c.intervalIntegrable_of_Icc (μ := volume) hab.le)
      ((hqZ_c.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul (δ ^ 2))
    rw [intervalIntegral.integral_const_mul] at h1; dsimp only [Δ, IZZ] at *; linarith
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hΔ_int a (c - ε) le_rfl (by linarith) (by linarith))
    (hΔ_int (c - ε) b (by linarith) (by linarith) le_rfl)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hΔ_int (c - ε) c (by linarith) (by linarith) hcb.le) (hΔ_int c b hac.le hcb.le le_rfl)
  have hleft : ∫ t in a..(c - ε), Δ t = hbd (c - ε) :=
    euclidean_index_left_integral hcb hε_pos hε_ca hRsymm hxd hyc hyd hz₀d hz₀_c hxa
      (by simp [z₀]) hf_one (hΔ_int a (c - ε) le_rfl (by linarith) (by linarith))
  have hright : ∫ t in c..b, Δ t = 0 := by
    rw [intervalIntegral.integral_of_le hcb.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hfd0 : deriv f t = 0 := (Filter.EventuallyEq.deriv_eq
      ((lt_mem_nhds ht.1).mono fun r hr ↦ hf_zero r hr.le)).trans (deriv_const _ _)
    simp only [Δ, q, qZ, hfd0, hf_zero t ht.1.le, zero_smul, zero_add, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, mul_pow, map_smul, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hmid : ∫ t in (c - ε)..c, Δ t ≤ ε * K :=
    euclidean_index_mid_le hac hcb hε_pos hε_ca hδ_pos hM_ge hM0 hxd hxc hMnn hM₀ rfl
      (hΔ_int (c - ε) c (by linarith) (by linarith) hcb.le)
  change ∫ t in a..b, q t < 0; linarith

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Linear isometry equivalence `T_{γ a} M ≃ₗᵢ[ℝ] T_{γ t} M` given by parallel transport along a
geodesic `γ` on `[a, b]`. -/
def geodesicParallelEquiv {γ : ℝ → M} {a b t : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hab : a ≤ b) (ht : t ∈ Icc a b) : TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t) :=
  let P : TangentSpace I (γ a) →ₗᵢ[ℝ] TangentSpace I (γ t) :=
    { toFun := fun u ↦ geodesicParallelSection hγ hab u t
      map_add' := fun u w ↦ geodesicParallelSection_add hγ hab u w ht
      map_smul' := fun c u ↦ geodesicParallelSection_smul hγ hab c u ht
      norm_map' := fun u ↦ norm_geodesicParallelSection hγ hab u ht }
  LinearIsometryEquiv.ofSurjective P
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P.toLinearMap)
      ((TauCeti.finrank_tangentSpace (I := I) (γ a)).trans
        (TauCeti.finrank_tangentSpace (I := I) (γ t)).symm)).mp P.injective)

@[simp] theorem geodesicParallelEquiv_apply {γ : ℝ → M} {a b t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (ht : t ∈ Icc a b)
    (u : TangentSpace I (γ a)) :
    geodesicParallelEquiv hγ hab ht u = geodesicParallelSection hγ hab u t := rfl

/-- Coordinates of a vector field `V` along a geodesic `γ` in the parallel-transported orthonormal
frame generated by `b0`. -/
def frameCoord {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ ⟪geodesicParallelSection hγ hab (b0 i) t, V t⟫_ℝ

@[simp] theorem frameCoord_apply {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) (i : ι) :
    (frameCoord hγ hab b0 V t).ofLp i = ⟪geodesicParallelSection hγ hab (b0 i) t, V t⟫_ℝ := rfl

/-- Curvature operator matrix `R_{ij}(t) = ⟪R(E_j(t), γ'(t)) γ'(t), E_i(t)⟫` in the parallel
frame generated by `b0`. -/
def frameCurvMat {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪(leviCivitaConnection I M).curvatureTensor (γ t)
    (geodesicParallelSection hγ hab (b0 j) t) (curveVelocityWithin I γ (Icc a b) t)
    (curveVelocityWithin I γ (Icc a b) t), geodesicParallelSection hγ hab (b0 i) t⟫_ℝ

@[simp] theorem frameCurvMat_apply {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (t : ℝ) (i j : ι) :
    frameCurvMat hγ hab b0 t i j =
      ⟪(leviCivitaConnection I M).curvatureTensor (γ t)
        (geodesicParallelSection hγ hab (b0 j) t) (curveVelocityWithin I γ (Icc a b) t)
        (curveVelocityWithin I γ (Icc a b) t), geodesicParallelSection hγ hab (b0 i) t⟫_ℝ := rfl

theorem sum_frameCoord {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (V : ∀ r, TangentSpace I (γ r))
    (ht : t ∈ Icc a b) :
    ∑ i, (frameCoord hγ hab b0 V t).ofLp i • geodesicParallelSection hγ hab (b0 i) t = V t :=
  (b0.map (geodesicParallelEquiv hγ hab ht)).sum_repr' (V t)

theorem inner_frameCoord {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (V W : ∀ r, TangentSpace I (γ r))
    (ht : t ∈ Icc a b) :
    ⟪frameCoord hγ hab b0 V t, frameCoord hγ hab b0 W t⟫_ℝ = ⟪V t, W t⟫_ℝ := by
  convert (b0.map (geodesicParallelEquiv hγ hab ht)).repr.inner_map_map (V t) (W t) using 2 <;>
    (ext i; simp [frameCoord, OrthonormalBasis.repr_apply_apply, geodesicParallelEquiv])

theorem hasDerivWithinAt_frameCoord {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b t : ℝ}
    (hab : a < b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) {V : ∀ r, TangentSpace I (γ r)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b))
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (frameCoord hγ hab.le b0 V)
      (frameCoord hγ hab.le b0 (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) t)
      (Icc a b) t := by
  classical
  have hsum : ∀ (W : ∀ r, TangentSpace I (γ r)) (r : ℝ), frameCoord hγ hab.le b0 W r =
      ∑ i : ι, ⟪geodesicParallelSection hγ hab.le (b0 i) r, W r⟫_ℝ •
        EuclideanSpace.single i (1 : ℝ) := fun W r ↦ by ext j; simp [frameCoord, Pi.single_apply]
  rw [show frameCoord hγ hab.le b0 V = fun r ↦ ∑ i : ι,
      ⟪geodesicParallelSection hγ hab.le (b0 i) r, V r⟫_ℝ • EuclideanSpace.single i (1 : ℝ) from
    funext (hsum V), hsum]
  refine HasDerivWithinAt.fun_sum fun i _ ↦ (HasDerivWithinAt.smul_const ?_ _)
  have h1 := (isMetricCompatible_leviCivitaConnection (I := I)
    (M := M)).hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn t ht)
    (differentiableWithinAt_sectionCoord _ _ ((contMDiffOn_geodesicParallelSection hγ hab.le
      (b0 i) t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
    (differentiableWithinAt_sectionCoord _ _ ((hV t ht).mdifferentiableWithinAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
  rwa [alongCurveWithin_geodesicParallelSection hγ hab.le (b0 i) ht, inner_zero_left,
    zero_add] at h1

theorem continuousOn_frameCoord {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ} {n : ℕ∞ω}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) {V : ∀ r, TangentSpace I (γ r)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b)) :
    ContinuousOn (frameCoord hγ hab b0 V) (Icc a b) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn <|
    continuousOn_pi.mpr fun i ↦ continuousOn_inner_sectionAlong
      (contMDiffOn_geodesicParallelSection hγ hab (b0 i)).continuousOn hV.continuousOn

theorem continuousOn_frameCurvMat {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) :
    ContinuousOn (frameCurvMat hγ hab b0) (Icc a b) := by
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc a b) t)) (Icc a b) :=
    (hγ.contMDiffOn_curveVelocityLiftWithin_infty.of_le (by simp)).congr fun t _ ↦
      (curveVelocityLiftWithin_apply γ (Icc a b) t).symm
  exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ continuousOn_inner_sectionAlong
    (contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      ((contMDiffOn_geodesicParallelSection hγ hab (b0 j)).of_le (by simp)) hvel hvel).continuousOn
    (contMDiffOn_geodesicParallelSection hγ hab (b0 i)).continuousOn

theorem frameCurvMat_transpose {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) :
    (frameCurvMat hγ hab b0 t)ᵀ = frameCurvMat hγ hab b0 t := by
  ext i j; simp only [Matrix.transpose_apply, frameCurvMat, Matrix.of_apply]
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [hm.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero I),
    (leviCivitaConnection I M).curvatureTensor_antisymm, LinearMap.neg_apply, inner_neg_left,
    hm.inner_curvatureTensor_eq_neg, neg_neg, real_inner_comm]

theorem hasDerivAt_frameCoord_jacobi {ι : Type*} [Fintype ι] {γ : ℝ → M}
    {J : ∀ t, TangentSpace I (γ t)} {a b t : ℝ} (hab : a < b)
    (hJ : IsJacobiFieldOn I γ J (Icc a b)) (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a)))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (frameCoord hJ.isGeodesicCurveOn hab.le b0
        (alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b)))
      (-(euclideanMatCLM (frameCurvMat hJ.isGeodesicCurveOn hab.le b0 t)
        (frameCoord hJ.isGeodesicCurveOn hab.le b0 J t))) t := by
  have htI := Ioo_subset_Icc_self ht
  refine ((hasDerivWithinAt_frameCoord hab hJ.isGeodesicCurveOn b0
    hJ.contMDiffOn_alongCurveWithin htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
  ext i; rw [PiLp.neg_apply, euclideanMatCLM_apply]
  simp only [frameCoord, PiLp.toLp_apply, frameCurvMat, Matrix.of_apply,
    hJ.alongCurveWithin_alongCurveWithin_eq htI, inner_neg_right, neg_inj]
  conv_lhs => rw [← sum_frameCoord hJ.isGeodesicCurveOn hab.le b0 J htI]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right, real_inner_comm (geodesicParallelSection _ _ (b0 i) t)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [frameCoord, mul_comm]

theorem contMDiff_mk_smul_normed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v w : F) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F).tangent ∞
      (fun t : ℝ ↦ (TotalSpace.mk' F (t • v) (t • w) : TangentBundle 𝓘(ℝ, F) F)) := fun t ↦
  contMDiffAt_totalSpace_iff.mpr ⟨(contMDiff_id.smul contMDiff_const).contMDiffAt, by
    simpa [mfld_simps] using
      (contMDiffAt_iff_contDiffAt.mpr (show ContDiffAt ℝ ∞ (fun x : ℝ ↦ x • w) t by fun_prop))⟩

private theorem totalSpace_alongCurveWithin_mfderiv_riemannianExp (p : M) (v w : TangentSpace I p)
    {r : ℝ} (hr : r ∈ geodesicInterval I M p v) :
    TotalSpace.mk' E (riemannianExp I M p (r • v))
      (alongCurveWithin (leviCivitaConnection I M) (fun t ↦ riemannianExp I M p (t • v))
        (fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
        (geodesicInterval I M p v) r) =
    TotalSpace.mk' E (riemannianExp I M p (r • (v + (0 : ℝ) • w)))
      (alongCurve (leviCivitaConnection I M) (fun q ↦ riemannianExp I M p (r • (v + q • w)))
        (fun q ↦ curveVelocity I (fun t ↦ riemannianExp I M p (t • (v + q • w))) r) 0) := by
  let F : ℝ → ℝ → M := fun q t ↦ riemannianExp I M p (t • (v + q • w))
  have hF : ∀ q t, F q t = riemannianExp I M p (t • (v + q • w)) := fun _ _ ↦ rfl
  have h1 := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M)
    (γ₁ := fun t ↦ riemannianExp I M p (t • v)) (γ₂ := F 0)
    (V₁ := fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
    (V₂ := variationField I F) (s := geodesicInterval I M p v)
    (fun s hs ↦ (TotalSpace.ext (congrFun (radialVariation_zero hF) s)
      (by dsimp only; rw [variationField_radialVariation hF hs]; exact HEq.rfl)).symm) hr
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [h1, alongCurveWithin_of_mem_nhds _ (F 0) _
    ((isOpen_geodesicInterval (I := I) (M := M) (p := p) (v := v)).mem_nhds hr), variationField_def,
    alongCurve_curveVelocity_comm (leviCivitaConnection I M)
      ((isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero I))
      ((contMDiffAt_radialVariation hF
        (by simpa using mem_geodesicInterval_iff_smul_mem_expDomain.mp hr)).of_le (by simp))]

/-- **The radial exponential differential `t ↦ d(exp_p)_{t v} (t • w)` is a Jacobi field.** -/
theorem isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (p : M) (v w : TangentSpace I p) :
    IsJacobiFieldOn I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
      (geodesicInterval I M p v) := by
  let F : ℝ → ℝ → M := fun q t ↦ riemannianExp I M p (t • (v + q • w))
  have hF : ∀ q t, F q t = riemannianExp I M p (t • (v + q • w)) := fun _ _ ↦ rfl
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  let J : ∀ t, TangentSpace I (γ t) := fun t ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)
  have hγ_eq : F 0 = γ := radialVariation_zero hF
  refine ⟨(isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
    (fun t _ ↦ riemannianExp_smul p v t), (ContMDiffOn.comp
      (t := Bundle.TotalSpace.proj ⁻¹' expDomain I M p)
      (fun z hz ↦ ((contMDiffOn_riemannianExp p).contMDiffAt
        ((isOpen_expDomain p).mem_nhds hz)).contMDiffAt_tangentMap (m := ∞) (by simp)
        |>.contMDiffWithinAt) (contMDiff_mk_smul_normed v w).contMDiffOn fun t ht ↦
        mem_geodesicInterval_iff_smul_mem_expDomain.mp ht).of_le (by simp), fun t ht ↦ ?_⟩
  have hnhds : geodesicInterval I M p v ∈ 𝓝 t :=
    (isOpen_geodesicInterval (I := I) (M := M) (p := p) (v := v)).mem_nhds ht
  have hF_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    contMDiffAt_radialVariation hF (u := 0)
      (by simpa using mem_geodesicInterval_iff_smul_mem_expDomain.mp ht)
  have hW_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (curveVelocity I (F z.1) z.2)) (0, t) := by
    refine ((hF_smooth.contMDiffAt_tangentMap (m := 2) (by simp)).comp (0, t)
      (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 2 (fun z : ℝ × ℝ ↦
        (TotalSpace.mk' (ℝ × ℝ) z (0, 1) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) (0, t) from
        contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,
          by simpa [mfld_simps] using contMDiffAt_const⟩))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := (1 : ℕ∞ω)) (by simp)).mp
      (hF_smooth.of_le (by simp))] with z hz
    have hslice : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ ↦ (z.1, r)) z.2
        ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr
        ((hasDerivAt_const z.2 z.1).hasFDerivAt.prodMk (hasDerivAt_id' z.2).hasFDerivAt)
    have hchain := (hz.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp z.2 hslice
    refine TotalSpace.ext rfl (by
      have hcv : curveVelocity I (F z.1) z.2 =
          mfderiv 𝓘(ℝ, ℝ) I ((fun y : ℝ × ℝ ↦ F y.1 y.2) ∘ fun r ↦ (z.1, r)) z.2 (1 : ℝ) := by
        rw [← curveVelocityWithin_univ, curveVelocityWithin_apply]; simp [Function.comp_def]
      rw [hcv, hchain.mfderiv]
      change HEq (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun y : ℝ × ℝ ↦ F y.1 y.2) z
        ((1 : ℝ) • (0 : ℝ), (1 : ℝ) • (1 : ℝ))) _
      simp only [one_smul]; rfl)
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve (leviCivitaConnection I M)
    (f := F) (W := fun q r ↦ curveVelocity I (F q) r) (u := 0) (v := t) hW_smooth
  rw [alongCurve_congr (leviCivitaConnection I M) (fun q ↦ F q t) _
    (W := fun q ↦ (0 : TangentSpace I (F q t))) ((eventually_acceleration_radialVariation_eq_zero
      hF ht).mono fun q hq ↦ by simpa only [acceleration_def] using hq),
    alongCurve_zero, zero_sub] at hcomm
  have hD2 : TotalSpace.mk' E (γ t) (alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ J (geodesicInterval I M p v))
        (geodesicInterval I M p v) t) = TotalSpace.mk' E (F 0 t)
      (alongCurve (leviCivitaConnection I M) (F 0) (fun r ↦ alongCurve (leviCivitaConnection I M)
        (fun q ↦ F q r) (fun q ↦ curveVelocity I (F q) r) 0) t) := by
    rw [← alongCurveWithin_of_mem_nhds (s := geodesicInterval I M p v) _ (F 0) _ hnhds]
    exact totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M)
      (fun r hr ↦ totalSpace_alongCurveWithin_mfderiv_riemannianExp p v w hr) ht
  have hJt : TotalSpace.mk' E (F 0 t) (curveVelocity I (fun q ↦ F q t) 0) =
      TotalSpace.mk' E (γ t) (J t) := TotalSpace.ext (congrFun hγ_eq t) (by
    dsimp only; rw [← variationField_apply, variationField_radialVariation hF ht]; exact HEq.rfl)
  have hvel_eq : curveVelocityWithin I γ (geodesicInterval I M p v) t =
      curveVelocity I (F 0) t := by rw [curveVelocityWithin_of_mem_nhds hnhds, hγ_eq]
  have hneg := neg_eq_iff_eq_neg.mp hcomm; rw [hγ_eq] at hD2 hneg hJt
  change alongCurveWithin (leviCivitaConnection I M) γ (alongCurveWithin (leviCivitaConnection I M)
    γ J (geodesicInterval I M p v)) (geodesicInterval I M p v) t +
    (leviCivitaConnection I M).curvatureTensor (γ t) (J t)
      (curveVelocityWithin I γ (geodesicInterval I M p v) t)
      (curveVelocityWithin I γ (geodesicInterval I M p v) t) = 0
  rw [TotalSpace.mk_inj.mp hD2, hneg, TotalSpace.mk_inj.mp hJt, hvel_eq, hγ_eq, neg_add_cancel]

/-- The initial covariant derivative of `t ↦ d(exp_p)_{t v} (t • w)` at `t = 0` is `w`. -/
theorem alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar
    (p : M) (v w : TangentSpace I p) :
    alongCurveWithin (leviCivitaConnection I M) (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
      (geodesicInterval I M p v) 0 = w := by
  have h13 := (totalSpace_alongCurveWithin_mfderiv_riemannianExp (I := I) p v w
    zero_mem_geodesicInterval).trans (by
      simpa only [alongCurveWithin_univ] using totalSpace_alongCurveWithin_eq_of_eqOn
        (leviCivitaConnection I M) (γ₁ := fun q ↦ riemannianExp I M p ((0 : ℝ) • (v + q • w)))
        (γ₂ := fun _ ↦ p) (V₁ := fun q ↦ curveVelocity I (fun t ↦ riemannianExp I M p
          (t • (v + q • w))) 0) (V₂ := fun q : ℝ ↦ (v + q • w : TangentSpace I p)) (s := univ)
        (fun q _ ↦ TotalSpace.ext (by simp) (by
          dsimp only; rw [curveVelocity_riemannianExp_smul_zero]; exact HEq.rfl)) (mem_univ 0))
  rw [show riemannianExp I M p ((0 : ℝ) • v) = p by simp] at h13
  exact (TotalSpace.mk_inj.mp h13).trans (alongCurve_const_of_hasDerivAt _ p
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v))

end NoInteriorConjugate

section NoInteriorConjugateComplete
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Injectivity of `d(exp_p)` strictly before a minimizing endpoint.** -/
theorem injective_mfderiv_riemannianExp_of_lt_minimizing {p : M} {v : TangentSpace I p}
    (hv : ‖v‖ = 1) {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    (hmin : dist p (riemannianExp I M p (r' • v)) = r') :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)) := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hgeo_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_; by_contra hw_ne
  let w0 : TangentSpace I p := w; let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  let J : ∀ t, TangentSpace I (γ t) := fun t ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w0)
  have hJ_univ := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v w0
  rw [hgeo_univ] at hJ_univ
  have hr'_pos : 0 < r' := hr.trans hrr'
  have hJ : IsJacobiFieldOn I γ J (Icc 0 r') :=
    hJ_univ.mono (uniqueDiffOn_Icc hr'_pos) (subset_univ _)
  have hγ := hJ.isGeodesicCurveOn; let b0 := stdOrthonormalBasis ℝ (TangentSpace I (γ 0))
  have hJ_inf : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (J t)) (Icc 0 r') :=
    (((by rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp (contMDiff_mk_smul_normed v w0)).contMDiffOn
  have hlen : pathELength I γ 0 r' = edist (γ 0) (γ r') := by
    rw [show γ = maximalGeodesic I M p v from funext fun s ↦ riemannianExp_smul p v s,
      pathELength_maximalGeodesic (hgeo_univ ▸ mem_univ 0) (hgeo_univ ▸ mem_univ r'),
      ← ofReal_norm, hv, ENNReal.ofReal_one, one_mul, sub_zero, edist_dist]
    simp [← riemannianExp_smul, hmin]
  have hJa : J 0 = 0 := by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (w0 : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  have hJr : J r = 0 := by
    change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w) = 0
    rw [map_smul, hw, smul_zero]
  let x := frameCoord hγ hr'_pos.le b0 J
  let y := frameCoord hγ hr'_pos.le b0 (alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r'))
  let Rop := fun t ↦ euclideanMatCLM (frameCurvMat hγ hr'_pos.le b0 t)
  have hRop_c : ContinuousOn Rop (Icc 0 r') := continuous_euclideanMatCLM.continuousOn.comp
    (continuousOn_frameCurvMat hγ hr'_pos.le b0) (mapsTo_univ _ _)
  have hyr_ne : y r ≠ 0 := fun hy0 ↦ by
    have hx0 := eq_zero_of_euclidean_jacobi ⟨hr, hrr'⟩ hRop_c
      (continuousOn_frameCoord hγ hr'_pos.le b0 hJ.contMDiffOn)
      (continuousOn_frameCoord hγ hr'_pos.le b0 hJ.contMDiffOn_alongCurveWithin)
      (fun t ht ↦ (hasDerivWithinAt_frameCoord hr'_pos hγ b0 (hJ_inf.of_le (by simp))
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun t ht ↦ hasDerivAt_frameCoord_jacobi hr'_pos hJ b0 ht)
      (by ext i; simp [frameCoord, hJr]) hy0
    have hall : ∀ t ∈ Icc 0 r', J t = 0 := fun t ht ↦ by
      rw [← sum_frameCoord hγ hr'_pos.le b0 J ht, hx0 t ht]; simp
    have hDJ0 : alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r') 0 = 0 := by
      rw [alongCurveWithin_congr _ γ J (W := fun _ ↦ 0) (Filter.mem_of_superset self_mem_nhdsWithin
        fun t ht ↦ hall t ht) (hall 0 (left_mem_Icc.mpr hr'_pos.le)), alongCurveWithin_zero]
    have hDJ0' : alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r') 0 = w0 := by
      rw [hJ_univ.alongCurveWithin_subset (uniqueDiffOn_Icc hr'_pos 0 (left_mem_Icc.mpr hr'_pos.le))
        (subset_univ _) (left_mem_Icc.mpr hr'_pos.le), ← hgeo_univ]
      exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v w0
    exact hw_ne (hDJ0'.symm.trans hDJ0)
  have hRop_symm : ∀ t ∈ Icc 0 r', ∀ u z, ⟪Rop t u, z⟫_ℝ = ⟪Rop t z, u⟫_ℝ := fun t _ u z ↦ by
    simp only [Rop, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      euclideanMatCLM_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hT := congrFun (congrFun (frameCurvMat_transpose hγ hr'_pos.le b0 (t := t)) i) j
    rw [Matrix.transpose_apply] at hT; rw [hT]; ring
  obtain ⟨f, δ, hf_s, hfb, hneg⟩ := exists_negative_euclidean_index hr hrr' hRop_c hRop_symm
    (fun t ht ↦ hasDerivWithinAt_frameCoord hr'_pos hγ b0 (hJ_inf.of_le (by simp)) ht)
    (continuousOn_frameCoord hγ hr'_pos.le b0 hJ.contMDiffOn_alongCurveWithin)
    (fun t ht ↦ hasDerivAt_frameCoord_jacobi hr'_pos hJ b0 ht)
    (by ext i; simp [frameCoord, hJa]) (by ext i; simp [frameCoord, hJr]) hyr_ne
  let yr_vec : TangentSpace I (γ 0) := b0.repr.symm (y r)
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦
    f t • J t + (δ * (-((t - 0) * (r' - t)))) • geodesicParallelSection hγ hr'_pos.le yr_vec t
  have hV_s : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc 0 r') :=
    ((hf_s.contMDiff.contMDiffOn).smul_totalSpace hJ_inf).add_sectionAlong
      ((show ContDiff ℝ ∞ (fun t : ℝ ↦ δ * (-((t - 0) * (r' - t)))) by
        fun_prop).contMDiff.contMDiffOn.smul_totalSpace
        (contMDiffOn_geodesicParallelSection hγ hr'_pos.le yr_vec))
  have hnn : 0 ≤ geodesicIndexForm I γ V V 0 r' :=
    geodesicIndexForm_nonneg_of_pathELength_eq_edist hr'_pos.le hγ hlen hV_s
      (by simp [V, hJa]) (by simp [V, hfb])
  have hVp : EqOn (frameCoord hγ hr'_pos.le b0 V)
      (fun t ↦ f t • x t + δ • (-((t - 0) * (r' - t)) • y r)) (Icc 0 r') := fun t ht ↦ by
    ext i; simp only [frameCoord, V, x, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
      inner_add_right, real_inner_smul_right, smul_eq_mul,
      inner_geodesicParallelSection hγ hr'_pos.le (b0 i) yr_vec ht]
    have hby : ⟪b0 i, yr_vec⟫_ℝ = (y r).ofLp i := by
      rw [← b0.repr_apply_apply yr_vec i]
      exact congrArg (fun z ↦ z.ofLp i) (b0.repr.apply_symm_apply _)
    rw [hby]; ring
  have hI_eq : geodesicIndexForm I γ V V 0 r' =
      ∫ t in (0 : ℝ)..r', (‖deriv f t • x t + f t • y t + δ • (-(0 + r' - 2 * t) • y r)‖ ^ 2 -
        ⟪Rop t (f t • x t + δ • (-((t - 0) * (r' - t)) • y r)),
          f t • x t + δ • (-((t - 0) * (r' - t)) • y r)⟫_ℝ) := by
    rw [geodesicIndexForm_def, uIcc_of_le hr'_pos.le]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hr'_pos.le] at ht
    have hDVp : frameCoord hγ hr'_pos.le b0
        (alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 r')) t =
        deriv f t • x t + f t • y t + δ • (-(0 + r' - 2 * t) • y r) := by
      have hpoly : HasDerivAt (fun s : ℝ ↦ (s - 0) * (r' - s)) (0 + r' - 2 * t) t :=
        (((hasDerivAt_id' t).sub_const 0).fun_mul ((hasDerivAt_const t r').fun_sub
          (hasDerivAt_id' t))).congr_deriv (by ring)
      have hfd := ((hf_s.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.smul
        (hasDerivWithinAt_frameCoord hr'_pos hγ b0 (hJ_inf.of_le (by simp)) ht)).add
        ((hpoly.neg.smul_const (y r)).const_smul δ).hasDerivWithinAt
      exact (((hasDerivWithinAt_frameCoord hr'_pos hγ b0 (hV_s.of_le (by simp)) ht).derivWithin
        (uniqueDiffOn_Icc hr'_pos t ht)).symm.trans ((hfd.congr hVp (hVp ht)).derivWithin
          (uniqueDiffOn_Icc hr'_pos t ht))).trans (by dsimp only [x, y]; abel)
    have hRcurv : ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ (Icc 0 r') t) (curveVelocityWithin I γ (Icc 0 r') t), V t⟫_ℝ =
        ⟪Rop t (frameCoord hγ hr'_pos.le b0 V t), frameCoord hγ hr'_pos.le b0 V t⟫_ℝ := by
      conv_lhs => rw [← sum_frameCoord hγ hr'_pos.le b0 V ht]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
        sum_inner, real_inner_smul_left, real_inner_smul_right, Rop,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, euclideanMatCLM_apply,
        Finset.mul_sum, frameCurvMat, Matrix.of_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hT := congrFun (congrFun (frameCurvMat_transpose hγ hr'_pos.le b0 (t := t)) i) j
      simp only [Matrix.transpose_apply, frameCurvMat, Matrix.of_apply] at hT; rw [hT]; ring
    rw [← inner_frameCoord hγ hr'_pos.le b0 _ _ ht, hDVp, real_inner_self_eq_norm_sq,
      hRcurv, hVp ht]
  linarith

end NoInteriorConjugateComplete

/-! ### 2. Cut time, cut domain, cut locus, radial area density, and polar integration -/

section BasisHaarHelper

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

private def basisEquivE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
  ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.equiv (Module.finBasis ℝ E)
    (Equiv.refl _)).toContinuousLinearEquiv

private theorem map_basisEquivE_volume (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Measure.map (basisEquivE E) (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
      (Module.finBasis ℝ E).addHaar := by
  let bF := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  rw [← bF.addHaar_eq_volume, Module.Basis.map_addHaar _ (basisEquivE E)]
  congr 1; ext i; exact bF.toBasis.equiv_apply i (Module.finBasis ℝ E) (Equiv.refl _)

end BasisHaarHelper

section CutLocusAndPolarVolume

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def expDerivLin (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

private def fDerivLin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → M) (x : F) :
    F →ₗ[ℝ] TangentSpace I (f x) := (mfderiv 𝓘(ℝ, F) I f x).toLinearMap

/-- Isometric identification of `ℝⁿ` with the tangent space `T_p M`. -/
def tangentEquivEuclidean (p : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p :=
  ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
    (finCongr (TauCeti.finrank_tangentSpace (I := I) p))).repr.symm

variable (I M) in
/-- The cut time `c(p, v) ∈ [0, ∞]` along the geodesic `t ↦ exp_p(t • v)`. -/
def cutTime (p : M) (v : TangentSpace I p) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ dist p (riemannianExp I M p (t • v)) = t), ENNReal.ofReal t

variable (I M) in
/-- The star-shaped injectivity domain (segment domain) at `p` in `T_p M`. -/
def cutDomain (p : M) : Set (TangentSpace I p) :=
  {w | w = 0 ∨ ENNReal.ofReal ‖w‖ < cutTime I M p (‖w‖⁻¹ • w)}

variable (I M) in
/-- The cut locus of `p` in `M`: complement of `exp_p '' cutDomain p`. -/
def cutLocus (p : M) : Set M := (riemannianExp I M p '' cutDomain I M p)ᶜ

variable (I M) in
/-- The radial area density `𝒜_p(v, r) = r^(n - 1) · |det d(exp_p)_{r • v}|`. -/
def radialAreaDensity (p : M) (v : TangentSpace I p) (r : ℝ) : ℝ :=
  r ^ (Module.finrank ℝ E - 1) *
    LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)).toLinearMap

@[simp] theorem zero_mem_cutDomain (p : M) : (0 : TangentSpace I p) ∈ cutDomain I M p := Or.inl rfl

theorem radialAreaDensity_def (p : M) (v : TangentSpace I p) (r : ℝ) :
    radialAreaDensity I M p v r = r ^ (Module.finrank ℝ E - 1) *
      LinearMap.normDet
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)).toLinearMap := rfl

theorem radialAreaDensity_nonneg (p : M) (v : TangentSpace I p) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialAreaDensity I M p v r := mul_nonneg (pow_nonneg hr _) (LinearMap.normDet_nonneg _)

theorem radialAreaDensity_zero_of_two_le (hdim : 2 ≤ Module.finrank ℝ E)
    (p : M) (v : TangentSpace I p) : radialAreaDensity I M p v 0 = 0 := by
  rw [radialAreaDensity_def, zero_pow (by omega), zero_mul]

theorem le_cutTime_of_dist_eq {p : M} {v : TangentSpace I p} {t : ℝ} (ht : 0 ≤ t)
    (hmin : dist p (riemannianExp I M p (t • v)) = t) : ENNReal.ofReal t ≤ cutTime I M p v :=
  le_iSup₂_of_le t ⟨ht, hmin⟩ le_rfl

theorem exists_gt_dist_eq_of_lt_cutTime {p : M} {v : TangentSpace I p} {t : ℝ} (ht : 0 ≤ t)
    (hlt : ENNReal.ofReal t < cutTime I M p v) :
    ∃ t' : ℝ, t < t' ∧ dist p (riemannianExp I M p (t' • v)) = t' := by
  rw [cutTime, lt_iSup_iff] at hlt; obtain ⟨t', hlt'⟩ := hlt; rw [lt_iSup_iff] at hlt'
  exact ⟨t', (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt'.2, hlt'.1.2⟩

private theorem maximalGeodesic_cast_eq {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) (s : ℝ) :
    maximalGeodesic I M q₁ u s = maximalGeodesic I M q₂ (hq ▸ u) s := by subst hq; rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem setLIntegral_riemannianVolume_image_of_subset_chart
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M}
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} {α : M}
    (hs : MeasurableSet s) (himg : MeasurableSet (f '' s)) (hinj : InjOn f s)
    (hmap : MapsTo f s (chartAt H α).source)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I f x)
    (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ x in s,
        ENNReal.ofReal (LinearMap.normDet (fDerivLin (I := I) f x)) * φ (f x) ∂volume := by
  let n := Module.finrank ℝ E; let F := EuclideanSpace ℝ (Fin n)
  let bF := EuclideanSpace.basisFun (Fin n) ℝ; let bE := Module.finBasis ℝ E
  let L : F ≃L[ℝ] E := basisEquivE E; let ψ : F → F := L.symm ∘ extChartAt I α ∘ f
  have hvol := TauCeti.setLIntegral_riemannianVolume_of_subset (I := I) (α := α) (s := f '' s)
    (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hmap hx) himg φ
  have himg_eq : extChartAt I α '' (f '' s) = L.toHomeomorph '' (ψ '' s) := by
    ext y; simp only [mem_image, ψ, comp_apply, ContinuousLinearEquiv.coe_toHomeomorph]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, L.apply_symm_apply _⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, (L.apply_symm_apply _).symm⟩
  have hψ_inj : InjOn ψ s := L.symm.injective.injOn.comp
    ((extChartAt I α).injOn.comp hinj fun x hx ↦ by rw [extChartAt_source]; exact hmap hx)
    (fun _ _ ↦ mem_univ _)
  have hψ_diff : ∀ x ∈ s, HasFDerivAt ψ (fderiv ℝ ψ x) x := fun x hx ↦
    (L.symm.differentiableAt.comp x (mdifferentiableAt_iff_differentiableAt.mp
      (((contMDiffAt_extChartAt' (hmap hx)).mdifferentiableAt (n := 1) one_ne_zero).comp x
        (hf x hx)))).hasFDerivAt
  rw [hvol, himg_eq, ← map_basisEquivE_volume E,
    show (basisEquivE E : F → E) = L.toHomeomorph from rfl,
    (Homeomorph.measurableEmbedding L.toHomeomorph).restrict_map,
    (Homeomorph.measurableEmbedding L.toHomeomorph).lintegral_map,
    L.toHomeomorph.injective.preimage_image (ψ '' s),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x hx ↦ (hψ_diff x hx).hasFDerivWithinAt) hψ_inj]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have hx_src : f x ∈ (extChartAt I α).source := by rw [extChartAt_source]; exact hmap hx
  rw [show (extChartAt I α).symm (L.toHomeomorph (ψ x)) = f x by
    simp only [ψ, comp_apply, ContinuousLinearEquiv.coe_toHomeomorph, L.apply_symm_apply,
      (extChartAt I α).left_inv hx_src],
    ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |(fderiv ℝ ψ x).det|]
  congr 2
  let A : F →ₗ[ℝ] TangentSpace I (f x) :=
    ((trivializationAt E (TangentSpace I) α).symmL ℝ (f x)).toLinearMap.comp L.toLinearMap
  have hA_det : LinearMap.normDet A = TauCeti.chartVolumeDensity (I := I) α (f x) := by
    have hsq := LinearMap.normDet_sq_eq_det_gram A bF
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    have hAb : ∀ k, A (bF k) = (trivializationAt E (TangentSpace I) α).symmL ℝ (f x) (bE k) :=
      fun k ↦ by
        change (trivializationAt E (TangentSpace I) α).symmL ℝ (f x)
          ((bF.toBasis.equiv bE (Equiv.refl _)) (bF.toBasis k)) = _
        rw [bF.toBasis.equiv_apply k bE (Equiv.refl _)]; rfl
    exact (sq_eq_sq₀ (LinearMap.normDet_nonneg A) (TauCeti.chartVolumeDensity_nonneg α (f x))).mp
      (by rw [hsq, show Matrix.gram ℝ (fun k ↦ A (bF k)) =
            Riemannian.Tensor.chartGramMatrix (I := I) α (f x) by
            ext i j; simp [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply,
              Riemannian.Tensor.chartLocalFrame_eq_symmL, hAb, bE],
            ← TauCeti.chartVolumeDensity_sq])
  have hcomp : fDerivLin (I := I) f x = A.comp (fderiv ℝ ψ x).toLinearMap := by
    have h1 := (hf x hx).hasMFDerivAt.hasFDerivAt_extChartAt_comp
      (e := (mfderiv 𝓘(ℝ, F) I f x : F →L[ℝ] TangentSpace I (f x))) (hmap hx)
    have h2 : fderiv ℝ (extChartAt I α ∘ f) x = L.toContinuousLinearMap.comp (fderiv ℝ ψ x) := by
      rw [show extChartAt I α ∘ f = L ∘ ψ from funext fun z ↦ by simp [ψ]]
      exact (L.hasFDerivAt.comp x (hψ_diff x hx)).fderiv
    ext u
    have h3 := congrArg (fun T : F →L[ℝ] E ↦ (trivializationAt E (TangentSpace I) α).symmL ℝ (f x)
      (T u)) (h1.fderiv.symm.trans h2)
    have h4 := Trivialization.symmL_continuousLinearMapAt (R := ℝ)
      (trivializationAt E (TangentSpace I) α)
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hmap hx)
      (mfderiv 𝓘(ℝ, F) I f x u)
    change (trivializationAt E (TangentSpace I) α).symmL ℝ (f x)
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (f x)
        (mfderiv 𝓘(ℝ, F) I f x u)) = A ((fderiv ℝ ψ x) u) at h3
    rw [h4] at h3; exact h3
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _ (by simp [F, n]), hA_det,
    LinearMap.normDet_eq_abs_det]

variable [I.Boundaryless]

@[simp] theorem cutTime_zero (p : M) : cutTime I M p 0 = 0 :=
  le_antisymm (iSup₂_le fun _ ⟨_, hmin⟩ ↦ by
    rw [smul_zero, riemannianExp_zero, dist_self] at hmin
    rw [← hmin, ENNReal.ofReal_zero]) bot_le

variable [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Myers diameter bound**: on a complete boundaryless `C^∞` Riemannian manifold of dimension
`n ≥ 2` with `Ric ≥ (n - 1) K g` (`K > 0`), every pair of points satisfies `dist x y ≤ π / √K`. -/
theorem dist_le_pi_div_sqrt_of_ricci_ge (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (x y : M) : dist x y ≤ Real.pi / Real.sqrt K :=
  dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hdim hK hRic x y

/-- **Bonnet–Myers cut-time bound**: for `Ric ≥ (n - 1) K g` with `K > 0`, `c(p, v) ≤ π / √K`. -/
theorem cutTime_le_pi_div_sqrt (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {v : TangentSpace I p} :
    cutTime I M p v ≤ ENNReal.ofReal (Real.pi / Real.sqrt K) :=
  iSup₂_le fun _ ⟨_, hmin⟩ ↦ hmin ▸ ENNReal.ofReal_le_ofReal
    (dist_le_pi_div_sqrt_of_ricci_ge hdim hK hRic p _)

theorem dist_riemannianExp_eq_of_le_cutTime {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (hle : ENNReal.ofReal t ≤ cutTime I M p v) :
    dist p (riemannianExp I M p (t • v)) = t := by
  rcases ht.eq_or_lt with rfl | htpos; · simp
  have hlt_c : ∀ s, 0 ≤ s → ENNReal.ofReal s < cutTime I M p v →
      dist p (riemannianExp I M p (s • v)) = s := fun s hs hlt ↦ by
    obtain ⟨t', hst', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime hs hlt
    simpa [norm_smul, Real.norm_of_nonneg hs, hv] using dist_riemannianExp_smul_eq_norm_of_le
      (I := I) (p := p) (v := v) (by simpa [norm_smul, Real.norm_of_nonneg (hs.trans hst'.le), hv]
        using hmin) hs hst'.le
  rcases hle.eq_or_lt with heq | hlt
  · have htend : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2)) * t) • v) atTop (𝓝 (t • v)) := by
      simpa [add_assoc, one_add_one_eq_two] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))).mul
        (tendsto_const_nhds (x := t))).smul_const v
    simpa [norm_smul, Real.norm_of_nonneg htpos.le, hv] using
      (isClosed_setOf_dist_riemannianExp_eq_norm (I := I)
        (expDomain_eq_univ_of_completeSpace p)).mem_of_tendsto htend
        (Eventually.of_forall fun n ↦ by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
          have hmul_nn : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * t := mul_nonneg (by linarith) htpos.le
          have hdist := hlt_c _ hmul_nn (heq ▸ (ENNReal.ofReal_lt_ofReal_iff htpos).mpr
            (by nlinarith [div_pos one_pos hpos]))
          change dist p (riemannianExp I M p (((1 - 1 / ((n : ℝ) + 2)) * t) • v)) =
            ‖((1 - 1 / ((n : ℝ) + 2)) * t) • v‖
          rw [hdist, norm_smul, Real.norm_of_nonneg hmul_nn, hv, mul_one])
  · exact hlt_c t ht hlt

theorem dist_riemannianExp_eq_norm_of_mem_cutDomain {p : M} {w : TangentSpace I p}
    (hw : w ∈ cutDomain I M p) : dist p (riemannianExp I M p w) = ‖w‖ := by
  rcases hw with rfl | hlt; · simp
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hlt
  have h1 := dist_riemannianExp_eq_of_le_cutTime (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]) (norm_nonneg w) hlt.le
  rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul] at h1

/-- **`exp_p` is injective on `cutDomain I M p`.** -/
theorem injOn_riemannianExp_cutDomain (p : M) :
    InjOn (riemannianExp I M p) (cutDomain I M p) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
  have hn : ‖w₁‖ = ‖w₂‖ := by
    rw [← dist_riemannianExp_eq_norm_of_mem_cutDomain hw₁,
      ← dist_riemannianExp_eq_norm_of_mem_cutDomain hw₂, heq]
  rcases eq_or_ne w₁ 0 with rfl | hw₁0
  · rw [norm_zero] at hn; exact (norm_eq_zero.mp hn.symm).symm
  rcases hw₁ with h0 | hlt; · exact absurd h0 hw₁0
  obtain ⟨r', hrr', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime (norm_nonneg w₁) hlt
  let r : ℝ := ‖w₁‖; have hr : 0 < r := norm_pos_iff.mpr hw₁0
  let v₁ := r⁻¹ • w₁; let v₂ := r⁻¹ • w₂
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hv₂ : ‖v₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hn, inv_mul_cancel₀ hr.ne']
  have hw₁_eq : r • v₁ = w₁ := by simp [v₁, smul_smul, mul_inv_cancel₀ hr.ne']
  have hw₂_eq : r • v₂ = w₂ := by simp [v₂, smul_smul, mul_inv_cancel₀ hr.ne']
  have hgeo : ∀ (x : M) (u : TangentSpace I x), geodesicInterval I M x u = univ := fun x u ↦ by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  let q : M := riemannianExp I M p w₁
  have hγ₁ : maximalGeodesic I M p v₁ r = q := by rw [← riemannianExp_smul, hw₁_eq]
  have hγ₂ : maximalGeodesic I M p v₂ r = q := by rw [← riemannianExp_smul, hw₂_eq, ← heq]
  let u₁q : TangentSpace I q :=
    hγ₁ ▸ curveVelocityWithin I (maximalGeodesic I M p v₁) (geodesicInterval I M p v₁) r
  let u₂q : TangentSpace I q :=
    hγ₂ ▸ curveVelocityWithin I (maximalGeodesic I M p v₂) (geodesicInterval I M p v₂) r
  have hnc : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁),
      ‖(hq ▸ u : TangentSpace I q₂)‖ = ‖u‖ := fun {q₁ q₂} hq _ ↦ by subst hq; rfl
  have hnu1 : ‖u₁q‖ = 1 := (hnc hγ₁ _).trans <| by
    simpa [hv₁] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₁)
      (hgeo p v₁ ▸ mem_univ r)
  have hnu2 : ‖u₂q‖ = 1 := (hnc hγ₂ _).trans <| by
    simpa [hv₂] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₂)
      (hgeo p v₂ ▸ mem_univ r)
  have hsame : SameRay ℝ ((-r) • u₂q) (-((r' - r) • u₁q)) := by
    by_contra hnot
    have hlt' := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) q ▸ mem_univ ((-r) • u₂q))
      (expDomain_eq_univ_of_completeSpace (I := I) q ▸ mem_univ ((r' - r) • u₁q)) hnot
    have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v₂) (t := r) (s := -r)
      (hgeo p v₂ ▸ mem_univ _) (hgeo p v₂ ▸ mem_univ _)
    have hf1 := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := r) (s := r' - r)
      (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
    rw [add_neg_cancel, maximalGeodesic_zero, maximalGeodesic_cast_eq hγ₂] at hf2
    rw [add_sub_cancel, ← riemannianExp_smul, maximalGeodesic_cast_eq hγ₁] at hf1
    rw [riemannianExp_smul, ← hf2, riemannianExp_smul, ← hf1, hmin, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr, Real.norm_of_nonneg (sub_pos.mpr hrr').le,
      hnu1, hnu2, mul_one, mul_one] at hlt'; linarith
  have hu_eq : u₁q = u₂q := by
    rw [show (-r) • u₂q = r • (-u₂q) by rw [smul_neg, neg_smul],
      show -((r' - r) • u₁q) = (r' - r) • (-u₁q) by rw [smul_neg]] at hsame
    rcases hsame with h0 | h0 | ⟨c₁, c₂, hc₁, hc₂, hce⟩
    · have hu2z : u₂q = 0 := neg_eq_zero.mp ((smul_eq_zero_iff_right hr.ne').mp h0)
      rw [hu2z, norm_zero] at hnu2; exact absurd hnu2 zero_ne_one
    · have hu1z : u₁q = 0 :=
        neg_eq_zero.mp ((smul_eq_zero_iff_right (sub_pos.mpr hrr').ne').mp h0)
      rw [hu1z, norm_zero] at hnu1; exact absurd hnu1 zero_ne_one
    · rw [smul_smul, smul_smul] at hce
      have hrr'_pos : 0 < r' - r := sub_pos.mpr hrr'
      have hc : c₁ * r = c₂ * (r' - r) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hr, abs_of_pos hc₂,
          abs_of_pos hrr'_pos, hnu1, hnu2] using congrArg norm hce
      rw [← hc] at hce; have hneg := congrArg ((c₁ * r)⁻¹ • ·) hce
      simp only [smul_smul, inv_mul_cancel₀ (mul_pos hc₁ hr).ne', one_smul] at hneg
      exact (neg_inj.mp hneg).symm
  have hfun : (fun s : ℝ ↦ riemannianExp I M p (s • v₁)) =
      fun s : ℝ ↦ riemannianExp I M p (s • v₂) := funext fun s ↦ by
    have hf1 := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := r) (s := s - r)
      (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
    have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v₂) (t := r) (s := s - r)
      (hgeo p v₂ ▸ mem_univ _) (hgeo p v₂ ▸ mem_univ _)
    rw [add_sub_cancel, maximalGeodesic_cast_eq hγ₁] at hf1
    rw [add_sub_cancel, maximalGeodesic_cast_eq hγ₂] at hf2
    rw [riemannianExp_smul, riemannianExp_smul, hf1, hf2]
    change maximalGeodesic I M q u₁q (s - r) = maximalGeodesic I M q u₂q (s - r); rw [hu_eq]
  rw [← hw₁_eq, ← hw₂_eq, ← curveVelocity_riemannianExp_smul_zero (I := I) p v₁,
    ← curveVelocity_riemannianExp_smul_zero (I := I) p v₂, hfun]

private theorem continuous_riemannianExp (p : M) : Continuous (riemannianExp I M p) := by
  rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) p]
  exact (contMDiffOn_riemannianExp p).continuousOn

private theorem measurableSet_preimage_cutDomain (p : M) :
    MeasurableSet (tangentEquivEuclidean (I := I) p ⁻¹' cutDomain I M p) := by
  let e := tangentEquivEuclidean (I := I) p
  rw [show e ⁻¹' cutDomain I M p = {0} ∪ ⋃ (q : ℚ) (_ : (0 : ℚ) < q),
      {x | x ≠ 0 ∧ ‖x‖ < (q : ℝ)} ∩
      {x | dist p (riemannianExp I M p (e (((q : ℝ) * ‖x‖⁻¹) • x))) = (q : ℝ)} by
    ext x; simp only [mem_preimage, cutDomain, mem_union, mem_singleton_iff, mem_iUnion,
      mem_inter_iff, mem_ofPred_eq, e.map_eq_zero_iff, e.norm_map, ← map_smul]; constructor
    · rintro (rfl | hlt); · exact Or.inl rfl
      right; have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hlt
      obtain ⟨t', hxt', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime (norm_nonneg x) hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxt'
      have hqpos : (0 : ℝ) < (q : ℝ) := (norm_nonneg x).trans_lt hq1
      have hqmin := dist_riemannianExp_eq_of_le_cutTime (by
        rw [e.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]) hqpos.le
        (((ENNReal.ofReal_lt_ofReal_iff (hqpos.trans hq2)).mpr hq2).le.trans
          (le_cutTime_of_dist_eq (hqpos.le.trans hq2.le) hmin))
      exact ⟨q, by exact_mod_cast hqpos, ⟨hx0, hq1⟩, by simpa [smul_smul, map_smul] using hqmin⟩
    · rintro (rfl | ⟨q, hq, ⟨_, hlt⟩, hmin⟩); · exact Or.inl rfl
      right; have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      rw [mul_smul, map_smul] at hmin
      exact ((ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hlt).trans_le
        (le_cutTime_of_dist_eq hqpos.le hmin)]
  exact (measurableSet_singleton _).union (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).measurableSet.inter
      (((continuous_const.dist ((continuous_riemannianExp p).comp e.continuous)).measurable.comp
        ((measurable_const.mul continuous_norm.measurable.inv).smul measurable_id))
        (measurableSet_singleton (q : ℝ))))

/-- **The cut locus of `p` has Riemannian volume zero.** -/
theorem riemannianVolume_cutLocus_eq_zero [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) :
    TauCeti.riemannianVolume I M (cutLocus I M p) = 0 := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)); let e := tangentEquivEuclidean (I := I) p
  let S : Set F := e ⁻¹' ({w | dist p (riemannianExp I M p w) = ‖w‖} \ cutDomain I M p)
  have hS_meas : MeasurableSet S :=
    ((isClosed_setOf_dist_riemannianExp_eq_norm
      (expDomain_eq_univ_of_completeSpace (I := I) p)).preimage e.continuous).measurableSet.diff
      (measurableSet_preimage_cutDomain p)
  have hcut_sub : cutLocus I M p ⊆ (riemannianExp I M p ∘ e) '' S := fun q hq ↦ by
    obtain ⟨w, hw_exp, hw_norm⟩ :=
      exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p) q
    exact ⟨e.symm w, ⟨by simp [hw_exp, hw_norm], fun hc ↦ hq ⟨w, by simpa using hc, hw_exp⟩⟩,
      by simp [hw_exp]⟩
  have hvolS : (volume : Measure F) S = 0 := by
    rcases subsingleton_or_nontrivial F with _ | _
    · rw [eq_empty_iff_forall_notMem.mpr fun x (hx : x ∈ S) ↦
        hx.2 (by rw [Subsingleton.elim x 0, map_zero]; exact zero_mem_cutDomain p), measure_empty]
    · have hsub0 : S ⊆ ({0} : Set F)ᶜ := fun x hx h0 ↦
        hx.2 (by rw [mem_singleton_iff.mp h0, map_zero]; exact zero_mem_cutDomain p)
      let T := homeomorphUnitSphereProd F '' (Subtype.val ⁻¹' S)
      have hT_meas : MeasurableSet T := (Homeomorph.measurableEmbedding _).measurableSet_image.mpr
        (hS_meas.preimage measurable_subtypeVal)
      rw [show (volume : Measure F) S = ((volume : Measure F).comap Subtype.val) (Subtype.val ⁻¹' S)
          by rw [comap_subtypeVal_apply (measurableSet_singleton _).compl,
              Subtype.image_preimage_coe, inter_eq_right.mpr hsub0],
        show ((volume : Measure F).comap Subtype.val) (Subtype.val ⁻¹' S) =
            ((volume : Measure F).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1))) T
          by simpa [T, Equiv.preimage_image] using
            (volume : Measure F).measurePreserving_homeomorphUnitSphereProd.measure_preimage_emb
              (Homeomorph.measurableEmbedding _) (s := T), Measure.prod_apply hT_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hT_meas)).mpr
        (Eventually.of_forall fun v ↦ ?_)
      have hcut_eq : ∀ x ∈ S, ENNReal.ofReal ‖x‖ = cutTime I M p (e (‖x‖⁻¹ • x)) := fun x hx ↦
        le_antisymm (le_cutTime_of_dist_eq (norm_nonneg x) (by
          rw [map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hsub0 hx)), one_smul]
          simpa [e.norm_map] using hx.1))
          (by simpa [e.norm_map, map_smul] using not_lt.mp fun h ↦ hx.2 (Or.inr h))
      have hss : (Prod.mk v ⁻¹' T).Subsingleton := by
        rintro ⟨r₁, hr₁⟩ ⟨⟨x₁, _⟩, hx₁, h1⟩ ⟨r₂, hr₂⟩ ⟨⟨x₂, _⟩, hx₂, h2⟩
        have hc1 := hcut_eq x₁ hx₁; have hc2 := hcut_eq x₂ hx₂
        rw [show ‖x₁‖⁻¹ • x₁ = v.val by
              simpa [homeomorphUnitSphereProd, Subtype.ext_iff] using congrArg Prod.fst h1,
            show ‖x₁‖ = r₁ by
              simpa [homeomorphUnitSphereProd, Subtype.ext_iff] using congrArg Prod.snd h1] at hc1
        rw [show ‖x₂‖⁻¹ • x₂ = v.val by
              simpa [homeomorphUnitSphereProd, Subtype.ext_iff] using congrArg Prod.fst h2,
            show ‖x₂‖ = r₂ by
              simpa [homeomorphUnitSphereProd, Subtype.ext_iff] using congrArg Prod.snd h2] at hc2
        exact Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff hr₁.out.le hr₂.out.le).mp
          (hc1.trans hc2.symm))
      rcases hss.eq_empty_or_singleton with hemp | ⟨r₀, hr₀⟩
      · simp [hemp]
      · simp [hr₀, Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton r₀),
          comap_subtypeVal_apply measurableSet_Ioi]
  refine (IsNullSet.mono ?_ hcut_sub).riemannianVolume_eq_zero
  refine TauCeti.isNullSet_image_of_forall_addHaar_image_extChartAt
    (I := 𝓘(ℝ, F)) (J := I) (f := riemannianExp I M p ∘ e) (s := S) fun x₀ y₀ ν _ ↦ ?_
  let L : F ≃L[ℝ] E := basisEquivE E
  let U : Set E := L.symm ⁻¹' (S ∩ (riemannianExp I M p ∘ e) ⁻¹' (chartAt H y₀).source)
  have hsub : (extChartAt I y₀ ∘ (riemannianExp I M p ∘ e) ∘ (extChartAt 𝓘(ℝ, F) x₀).symm) ''
      (extChartAt 𝓘(ℝ, F) x₀ '' (S ∩ (chartAt F x₀).source ∩
        (riemannianExp I M p ∘ e) ⁻¹' (chartAt H y₀).source)) ⊆
      (extChartAt I y₀ ∘ (riemannianExp I M p ∘ e) ∘ L.symm) '' U := by
    rintro _ ⟨_, ⟨x, ⟨⟨hx1, _⟩, hx2⟩, rfl⟩, rfl⟩
    exact ⟨L x, ⟨by simpa using hx1, by simpa using hx2⟩, by simp [L.symm_apply_apply]; rfl⟩
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := ν) (f := extChartAt I y₀ ∘ (riemannianExp I M p ∘ e) ∘ L.symm) (s := U)
    (fun z hz ↦ (mdifferentiableAt_iff_differentiableAt.mp (((contMDiffAt_extChartAt' hz.2).comp z
      (((contMDiffOn_riemannianExp p).contMDiffAt (by
        rw [expDomain_eq_univ_of_completeSpace]; exact univ_mem)).comp z
        (e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp z
        L.symm.contDiff.contMDiff.contMDiffAt))).mdifferentiableAt
          (by simp))).differentiableWithinAt)
    (measure_mono_null (preimage_mono inter_subset_left)
      (Measure.absolutelyContinuous_isAddHaarMeasure ν (Module.finBasis ℝ E).addHaar (by
        rw [← map_basisEquivE_volume E,
          Measure.map_apply L.continuous.measurable (hS_meas.preimage L.symm.continuous.measurable)]
        simpa [preimage_preimage] using hvolS))))

private theorem normDet_fDerivLin_exp_comp (p : M)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    LinearMap.normDet
        (fDerivLin (I := I) (riemannianExp I M p ∘ tangentEquivEuclidean (I := I) p) x) =
      LinearMap.normDet (expDerivLin (I := I) p (tangentEquivEuclidean (I := I) p x)) := by
  let e := tangentEquivEuclidean (I := I) p; let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hcomp : fDerivLin (I := I) (riemannianExp I M p ∘ e) x =
      (expDerivLin (I := I) p (e x)).comp e.toLinearIsometry.toLinearMap := by
    have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e x) :=
      ((contMDiffOn_riemannianExp p).contMDiffAt
        (by rw [expDomain_eq_univ_of_completeSpace]; exact univ_mem)).mdifferentiableAt (by simp)
    have hme : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) e x =
        e.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]; exact e.toContinuousLinearEquiv.hasFDerivAt.fderiv
    ext u; exact congrArg (fun T : F →L[ℝ] TangentSpace I (riemannianExp I M p (e x)) ↦ T u)
      ((mfderiv_comp x hexp_d (mdifferentiableAt_iff_differentiableAt.mpr
        e.toContinuousLinearEquiv.differentiableAt)).trans (by rw [hme]))
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _
    (by simp [TauCeti.finrank_tangentSpace (I := I) p]), e.toLinearIsometry.normDet_eq_one, mul_one]

/-- Continuity of the Jacobian determinant `x ↦ |det d(exp_p)_{e x}|` on `ℝⁿ`. -/
theorem continuous_normDet_mfderiv_riemannianExp (p : M) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      LinearMap.normDet
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
          (tangentEquivEuclidean (I := I) p x)).toLinearMap) := by
  let e := tangentEquivEuclidean (I := I) p; let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let bF := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let f : F → M := riemannianExp I M p ∘ e
  have hf_smooth : ContMDiff 𝓘(ℝ, F) I ∞ f := contMDiffOn_univ.mp
    ((contMDiffOn_riemannianExp p).comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      fun _ _ ↦ by rw [expDomain_eq_univ_of_completeSpace]; exact mem_univ _)
  change Continuous (fun x : F ↦ LinearMap.normDet (expDerivLin (I := I) p (e x)))
  rw [show (fun x : F ↦ LinearMap.normDet (expDerivLin (I := I) p (e x))) =
      fun x ↦ Real.sqrt (Matrix.gram ℝ fun i ↦ fDerivLin (I := I) f x (bF i)).det from
    funext fun x ↦ by
      rw [← normDet_fDerivLin_exp_comp p x, ← Real.sqrt_sq (LinearMap.normDet_nonneg _)]
      have hsq := LinearMap.normDet_sq_eq_det_gram (fDerivLin (I := I) f x) bF
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq; rw [hsq]]
  exact Real.continuous_sqrt.comp (continuous_id.matrix_det.comp (continuousOn_univ.mp <|
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      change ContinuousOn (fun z : F ↦ ⟪mfderiv 𝓘(ℝ, F) I f z (bF i),
        mfderiv 𝓘(ℝ, F) I f z (bF j)⟫_ℝ) univ
      exact (hf_smooth.contMDiffOn.contDiffOn_inner_mfderiv (m := 0) (by simp) isOpen_univ
        (bF i) (bF j)).continuousOn))

/-- **Geodesic polar integration formula on `M \ cutLocus I M p`** (for measurable `φ : M → ℝ≥0∞`
in dimension `n ≥ 1`). -/
theorem lintegral_riemannianVolume_eq_polar
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
        ∫⁻ r in Ioi (0 : ℝ),
          (if ENNReal.ofReal r < cutTime I M p (tangentEquivEuclidean (I := I) p v.val)
           then ENNReal.ofReal
               (radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.val) r) *
             φ (riemannianExp I M p (r • tangentEquivEuclidean (I := I) p v.val))
           else 0)
        ∂volume ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
  let e := tangentEquivEuclidean (I := I) p; let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let f : F → M := riemannianExp I M p ∘ e
  let D : Set F := e ⁻¹' cutDomain I M p
  have hD_meas : MeasurableSet D := measurableSet_preimage_cutDomain p
  have hf_smooth : ContMDiff 𝓘(ℝ, F) I ∞ f := contMDiffOn_univ.mp
    ((contMDiffOn_riemannianExp p).comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      fun _ _ ↦ by rw [expDomain_eq_univ_of_completeSpace]; exact mem_univ _)
  have hf_inj : InjOn f D :=
    (injOn_riemannianExp_cutDomain p).comp e.injective.injOn fun _ hx ↦ hx
  have himg_eq : f '' D = (cutLocus I M p)ᶜ := by
    ext q; simp only [f, D, cutLocus, mem_image, mem_preimage, comp_apply, mem_compl_iff, not_not]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨e x, hx, hfx⟩, fun ⟨w, hw, hfw⟩ ↦ ⟨e.symm w, by simpa using hw,
      by simpa using hfw⟩⟩
  obtain ⟨t, ht_cnt, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun α : M ↦ (chartAt H α).source) fun α ↦ chart_source_mem_nhds H α
  have hvol_D : ∫⁻ y in f '' D, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ x in D, ENNReal.ofReal (LinearMap.normDet (expDerivLin (I := I) p (e x))) *
        φ (f x) ∂volume := by
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · rw [show D = ∅ from eq_empty_iff_forall_notMem.mpr fun x _ ↦ by
        have h := mem_univ (f x); rw [← hcover] at h; simp at h]; simp
    · obtain ⟨αseq, hα_range⟩ := ht_cnt.exists_eq_range ht_ne
      let seq : ℕ → Set M := fun k ↦ (chartAt H (αseq k)).source
      let V : ℕ → Set M := disjointed seq
      have hV_disj : Pairwise (Disjoint on V) := disjoint_disjointed _
      have hV_cov : ⋃ k, V k = univ := by
        rw [iUnion_disjointed, show (⋃ k, seq k) = ⋃ x ∈ range αseq, (chartAt H x).source by
          simp [seq], ← hα_range, hcover]
      have hS_meas : ∀ k, MeasurableSet (D ∩ f ⁻¹' (V k)) := fun k ↦ hD_meas.inter
        ((MeasurableSet.disjointed (fun j ↦ (chartAt H (αseq j)).open_source.measurableSet)
          k).preimage hf_smooth.continuous.measurable)
      have himg_meas : ∀ k, MeasurableSet (f '' (D ∩ f ⁻¹' (V k))) := fun k ↦ by
        let α := αseq k
        have hsub : ∀ x ∈ D ∩ f ⁻¹' (V k), f x ∈ (extChartAt I α).source := fun x hx ↦ by
          rw [extChartAt_source]; exact disjointed_subset seq k hx.2
        rw [show f '' (D ∩ f ⁻¹' (V k)) = Subtype.val ''
            ((fun y : (extChartAt I α).source ↦ extChartAt I α y.val) ⁻¹'
              ((extChartAt I α ∘ f) '' (D ∩ f ⁻¹' (V k)))) by
          ext y
          simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨hfx ▸ hsub x hx, x, hx, hfx ▸ rfl⟩,
            fun ⟨hy, x, hx, hxy⟩ ↦ ⟨x, hx, (extChartAt I α).injOn (hsub x hx) hy hxy⟩⟩]
        exact (MeasurableEmbedding.subtypeVal
          (isOpen_extChartAt_source α).measurableSet).measurableSet_image.mpr
          ((continuousOn_extChartAt α).domRestrict.measurable
            ((hS_meas k).image_of_continuousOn_injOn
              ((continuousOn_extChartAt α).comp hf_smooth.continuous.continuousOn hsub)
              ((extChartAt I α).injOn.comp (hf_inj.mono inter_subset_left) hsub)))
      rw [show D = ⋃ k, D ∩ f ⁻¹' (V k) by
            rw [← inter_iUnion, ← preimage_iUnion, hV_cov, preimage_univ, inter_univ],
        image_iUnion,
        lintegral_iUnion himg_meas (fun i j hij ↦ (hV_disj hij).mono
          (by rintro _ ⟨_, ⟨_, hx⟩, rfl⟩; exact hx) (by rintro _ ⟨_, ⟨_, hx⟩, rfl⟩; exact hx)),
        lintegral_iUnion hS_meas (fun i j hij ↦ (hV_disj hij).preimage f |>.mono inter_subset_right
          inter_subset_right)]
      exact tsum_congr fun k ↦ (setLIntegral_riemannianVolume_image_of_subset_chart
        (hS_meas k) (himg_meas k) (hf_inj.mono inter_subset_left)
        (fun x hx ↦ disjointed_subset seq k hx.2)
        (fun x _ ↦ (hf_smooth x).mdifferentiableAt (by simp)) φ).trans
        (setLIntegral_congr_fun (hS_meas k) fun x _ ↦ by rw [normDet_fDerivLin_exp_comp p x])
  have hcompl_eq : ∫⁻ y, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ y in f '' D, φ y ∂TauCeti.riemannianVolume I M := by
    rw [himg_eq, setLIntegral_congr (ae_eq_univ.mpr (by
      rw [compl_compl]; exact riemannianVolume_cutLocus_eq_zero p)), setLIntegral_univ]
  rw [hcompl_eq, hvol_D]
  let g : F → ℝ≥0∞ := D.indicator fun x ↦
    ENNReal.ofReal (LinearMap.normDet (expDerivLin (I := I) p (e x))) * φ (f x)
  have hg_meas : Measurable g :=
    ((ENNReal.continuous_ofReal.measurable.comp
      (continuous_normDet_mfderiv_riemannianExp (I := I) p).measurable).mul
      (hφ.comp hf_smooth.continuous.measurable)).indicator hD_meas
  rw [show ∫⁻ x in D, ENNReal.ofReal (LinearMap.normDet (expDerivLin (I := I) p (e x))) *
        φ (f x) ∂volume =
      ∫⁻ x : ({(0 : F)}ᶜ : Set F), g x.val ∂((volume : Measure F).comap Subtype.val) by
    rw [← lintegral_indicator hD_meas, ← (MeasurableEmbedding.subtypeVal
      (measurableSet_singleton _).compl).lintegral_map,
      map_comap_subtypeVal (measurableSet_singleton _).compl,
      ← lintegral_add_compl g (measurableSet_singleton (0 : F)),
      setLIntegral_measure_zero _ g (measure_singleton (0 : F)), zero_add],
    (lintegral_congr fun x ↦ by
      simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀
          (norm_ne_zero_iff.mpr x.property)]).trans
      ((volume : Measure F).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _)
        (fun z : sphere (0 : F) 1 × Ioi (0 : ℝ) ↦ g (z.2.val • z.1.val))),
    lintegral_prod]
  · refine lintegral_congr fun v ↦ ?_; dsimp only
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (Module.finrank ℝ F - 1)) by
        fun_prop)
      (g := fun r : Ioi (0 : ℝ) ↦ g (r.val • v.val))
      (hg_meas.comp (continuous_subtypeVal.smul continuous_const).measurable)]
    have hmap := (MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))).lintegral_map
      (μ := (volume : Measure ℝ).comap Subtype.val)
      (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ F - 1)) * g (r • v.val))
    rw [map_comap_subtypeVal measurableSet_Ioi] at hmap; dsimp only [Pi.mul_apply]
    rw [← hmap]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
    have hv1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hmemD : r • v.val ∈ D ↔ ENNReal.ofReal r < cutTime I M p (e v.val) := by
      simp only [D, mem_preimage, cutDomain, mem_ofPred_eq, e.norm_map, norm_smul,
        Real.norm_of_nonneg hr0.le, hv1, mul_one, e.map_eq_zero_iff, smul_eq_zero, hr0.ne',
        false_or, show v.val ≠ 0 from fun h ↦ by rw [h, norm_zero] at hv1; norm_num at hv1]
      rw [map_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    dsimp only [g]
    split_ifs with hcut
    · dsimp only [f, comp_apply]
      rw [indicator_of_mem (hmemD.mpr hcut), radialAreaDensity, map_smul,
        show Module.finrank ℝ F = Module.finrank ℝ E by simp [F],
        ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]; rfl
    · rw [indicator_of_notMem (mt hmemD.mp hcut), mul_zero]
  · exact (hg_meas.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable).aemeasurable

/-- **Geodesic polar volume formula for metric balls** (in dimension `n ≥ 1`). -/
theorem riemannianVolume_ball_eq_lintegral_radialAreaDensity
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) (R : ℝ) :
    TauCeti.riemannianVolume I M (Metric.ball p R) =
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
        ∫⁻ r in Ioo (0 : ℝ) R,
          (if ENNReal.ofReal r < cutTime I M p (tangentEquivEuclidean (I := I) p v.val)
           then ENNReal.ofReal (radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.val) r)
           else 0)
        ∂volume ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
  have h1 := lintegral_riemannianVolume_eq_polar (I := I) hdim p
    (φ := (Metric.ball p R).indicator 1)
    (measurable_const.indicator Metric.isOpen_ball.measurableSet)
  rw [lintegral_indicator_one Metric.isOpen_ball.measurableSet] at h1
  rw [h1]; refine lintegral_congr fun v ↦ ?_; set u := tangentEquivEuclidean (I := I) p v.val
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr0 : 0 < r
  · have hv1 : ‖u‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.property]
    have hmem : ∀ hcut : ENNReal.ofReal r < cutTime I M p u,
        riemannianExp I M p (r • u) ∈ Metric.ball p R ↔ r < R := fun hcut ↦ by
      rw [mem_ball, dist_comm, dist_riemannianExp_eq_of_le_cutTime hv1 hr0.le hcut.le]
    by_cases hrR : r < R
    · simp only [indicator_of_mem (mem_Ioi.mpr hr0),
        indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
      split_ifs with hcut
      · simp [indicator_of_mem ((hmem hcut).mpr hrR)]
      · rfl
    · simp only [indicator_of_mem (mem_Ioi.mpr hr0),
        indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]
      split_ifs with hcut
      · simp [indicator_of_notMem (mt (hmem hcut).mp hrR)]
      · rfl
  · simp [indicator_of_notMem (fun h : r ∈ Ioi 0 ↦ hr0 h),
      indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hr0 h.1)]
end CutLocusAndPolarVolume
end TauCeti.Manifold
