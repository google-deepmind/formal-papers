/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Critical Sobolev Exponents, Coordinate-Split Transfer, and Euclidean Frontier Traces

Under standard Lean axioms, this module develops bounded Lipschitz domain geometry, critical
Sobolev and boundary-trace exponent inequalities, Euclidean coordinate-split equivalences,
Rellich--Kondrachov compactness, subcritical interior embeddings, and the canonical general-$p$ and
$L^2$ Euclidean frontier trace operators on bounded Lipschitz domains $\Omega \subset \mathbb{R}^m$:

## Main definitions

* `PaperLib.Analysis.Sobolev.sobolevCriticalExp`,
  `PaperLib.Analysis.Sobolev.traceCriticalExp`: critical interior conjugate exponent
  $p^* = m p / (m - p)$ and critical boundary-trace exponent $p_* = (m - 1) p / (m - p)$.
* `PaperLib.Analysis.Sobolev.euclideanSplitOpens`,
  `PaperLib.Analysis.Sobolev.w1pEuclideanSplitEquivL`,
  `PaperLib.Analysis.Sobolev.lpInteriorSplitEquiv`,
  `PaperLib.Analysis.Sobolev.lpSurfaceSplitEquiv`: orthogonal first-coordinate splitting of open
  domains and induced Sobolev and interior/surface $L^q$ equivalences.
* `PaperLib.Analysis.Sobolev.subcriticalInteriorEmbeddingL`: compact subcritical interior
  Sobolev embedding $W^{1,p}(\Omega) \to_L L^r(\Omega)$ ($1 \le r < p^*$).
* `PaperLib.Analysis.Sobolev.constOneW1p`: constant function $1$ in $W^{1,2}(\Omega)$.
* `PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL`,
  `PaperLib.Analysis.Sobolev.euclideanFrontierTraceL`: continuous linear Euclidean frontier trace
  operators $W^{1,q}(\Omega) \to_L L^q(\partial\Omega, \sigma_{\partial\Omega})$
  ($1 \le q < \infty$) and the Hilbert $q = 2$ specialization.

## Main results

* `PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain`,
  `PaperLib.Analysis.Sobolev.dim_pos_of_isBoundedLipschitzDomain`,
  `PaperLib.Analysis.Sobolev.isFiniteMeasure_restrict_of_isBounded`,
  `PaperLib.Analysis.Sobolev.isFiniteMeasure_restrict_of_isBoundedLipschitzDomain`,
  `PaperLib.Analysis.Sobolev.isFiniteMeasure_euclideanSurfaceMeasure`,
  `PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier`,
  `PaperLib.Analysis.Sobolev.eqOn_frontier_of_continuousOn_of_ae_eq`: finiteness, local surface
  positivity, and continuous boundary uniqueness.
* `PaperLib.Analysis.Sobolev.lt_traceCriticalExp`,
  `PaperLib.Analysis.Sobolev.traceCriticalExp_lt_sobolevCriticalExp`,
  `PaperLib.Analysis.Sobolev.lt_sobolevCriticalExp`,
  `PaperLib.Analysis.Sobolev.traceAuxExp_lt_sobolevCriticalExp`,
  `PaperLib.Analysis.Sobolev.inv_ofReal_lt_inv_ofReal_add_inv_natCast`: critical exponent orderings
  and reciprocal gain inequalities.
* `PaperLib.Analysis.Sobolev.isCompactOperator_valueL_of_isBoundedLipschitzDomain`,
  `PaperLib.Analysis.Sobolev.denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain`,
  `PaperLib.Analysis.Sobolev.isCompactOperator_subcriticalInteriorEmbeddingL`: Rellich--Kondrachov
  interior compactness and smooth test-function density.
* `PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_ae_eq_of_continuousOn`,
  `PaperLib.Analysis.Sobolev.eq_euclideanFrontierTraceLpL`,
  `PaperLib.Analysis.Sobolev.mem_w1p0Submodule_iff_euclideanFrontierTraceLpL_eq_zero`,
  `PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_posPartAbove_ae`,
  `PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_abs_ae`,
  `PaperLib.Analysis.Sobolev.exists_norm_euclideanFrontierTraceL_le_mul_rpow`,
  `PaperLib.Analysis.Sobolev.isCompactOperator_euclideanFrontierTraceL`,
  `PaperLib.Analysis.Sobolev.denseRange_euclideanFrontierTraceL`: continuous boundary evaluation,
  uniqueness, $W^{1,q}_0$ kernel characterization, Stampacchia lattice compatibility,
  multiplicative trace interpolation, compactness, and dense range.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011
  (`doi:10.1137/1.9781611972030`).
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS, 2017
  (`doi:10.1090/gsm/181`).
* M. Dauge, *Elliptic Boundary Value Problems on Corner Domains*, Springer, 1988
  (`doi:10.1007/bfb0086682`).
* W. P. Ziemer, *Weakly Differentiable Functions*, Springer, 1989
  (`doi:10.1007/978-1-4612-1015-3`).
* M. Costabel, *Boundary integral operators on Lipschitz domains: elementary results*, SIAM J.
  Math. Anal. **19** (1988), 613--626 (`doi:10.1137/0519043`).
* J. Behrndt and A. F. M. ter Elst, *Dirichlet-to-Neumann maps on bounded Lipschitz domains*,
  J. Differential Equations **259** (2015), 5903--5926 (`doi:10.1016/j.jde.2015.07.012`).
* D. Jerison and C. E. Kenig, *The inhomogeneous Dirichlet problem in Lipschitz domains*,
  J. Funct. Anal. **130** (1995), 161--219 (`doi:10.1006/jfan.1995.1067`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Bounded Lipschitz Domains, Measure Finiteness, and Surface Positivity -/

section DomainBasics

variable {m : ℕ}

/-- Every `IsBoundedLipschitzDomain` in `ℝᵐ` is metrically bounded. -/
theorem isBounded_of_isBoundedLipschitzDomain {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain Ω) : Bornology.IsBounded Ω :=
  (isBoundedLipschitzDomain_iff.mp hΩ).1

/-- Every bounded Lipschitz domain in `ℝᵐ` lives in strictly positive ambient dimension `0 < m`. -/
theorem dim_pos_of_isBoundedLipschitzDomain {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain Ω) : 0 < m :=
  (hasLipschitzBoundary_iff.mp (isBoundedLipschitzDomain_iff.mp hΩ).2.choose_spec.choose_spec).1

/-- Every bounded subset `S ⊆ ℝᵐ` has finite restricted Lebesgue volume. -/
theorem isFiniteMeasure_restrict_of_isBounded {S : Set (EuclideanSpace ℝ (Fin m))}
    (hb : IsBounded S) : IsFiniteMeasure (volume.restrict S) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top⟩

/-- Every bounded Lipschitz domain `Ω ⊆ ℝᵐ` has finite restricted interior Lebesgue measure. -/
theorem isFiniteMeasure_restrict_of_isBoundedLipschitzDomain
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  isFiniteMeasure_restrict_of_isBounded (isBounded_of_isBoundedLipschitzDomain hΩ)

/-- Every bounded Lipschitz domain `Ω ⊆ ℝᵐ` has finite Euclidean frontier surface measure. -/
theorem isFiniteMeasure_euclideanSurfaceMeasure {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω),
    ← euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet]
  exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

/-- Every open ball centered at a frontier point of a bounded Lipschitz domain `Ω ⊆ ℝᵐ` carries
strictly positive `(m - 1)`-dimensional Euclidean surface measure. -/
theorem euclideanSurfaceMeasure_ball_pos_of_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain Ω) {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ frontier Ω)
    {δ : ℝ} (hδ : 0 < δ) : 0 < euclideanSurfaceMeasure Ω (ball z δ) := by
  rw [euclideanSurfaceMeasure_apply Ω isOpen_ball.measurableSet, pos_iff_ne_zero, ne_eq,
    Measure.euclideanHausdorffMeasure_eq_zero_iff, ← ne_eq, ← pos_iff_ne_zero]
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hm, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, hC0, hClip, hCmatch⟩ := hcharts z hz
  let r : ℝ := min (r₀ / 2) (δ / (2 * (1 + M)))
  have hr : 0 < r := lt_min (half_pos hr₀) (div_pos hδ (by positivity))
  have hpos_b : 0 < μH[(m - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r) := by
    rw [pos_iff_ne_zero]; intro h0
    rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m - 1)] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (m - 1))) hr).ne' h0
  let proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m - 1)) :=
    fun x ↦ tangentialCoord (C.toCoord x)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]; exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub :
      ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r ⊆ proj '' (ball z δ ∩ frontier Ω) := by
    intro y' hy'; rw [mem_ball_zero_iff] at hy'
    have hy'_r₀ : ‖y'‖ < r₀ := lt_trans (lt_of_lt_of_le hy' (min_le_left _ _)) (half_lt_self hr₀)
    let p : EuclideanSpace ℝ (Fin m) := C.fromCoord (@euclideanSplitJoin m y' (C.profile y'))
    have hp_fr : p ∈ frontier Ω := C.graphPoint_mem_frontier hm hr₀ hM.le hC0 hClip hCmatch hy'_r₀
    have hp_ball : p ∈ ball z δ := by
      rw [mem_ball, ← hcent, dist_eq_norm]; dsimp only [p]
      rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
      have hp_lip : |C.profile y'| ≤ M * ‖y'‖ := by simpa [hC0] using hClip y' 0
      have hsq := norm_sq_euclideanSplitJoin hm y' (C.profile y')
      have hp_sq : (C.profile y') ^ 2 ≤ (M * ‖y'‖) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hp_lip
      have hle : ‖@euclideanSplitJoin m y' (C.profile y')‖ ≤ (1 + M) * ‖y'‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg y']
      have hlt_r : ‖y'‖ < δ / (2 * (1 + M)) := lt_of_lt_of_le hy' (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left hlt_r (by positivity : 0 < 1 + M)
      have hhalf : (1 + M) * (δ / (2 * (1 + M))) = δ / 2 := by field_simp
      linarith
    exact ⟨p, ⟨hp_ball, hp_fr⟩, by simp [proj, p]⟩
  have hle := (measure_mono (μ := μH[(m - 1 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (m - 1)) (ball z δ ∩ frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact hpos_b.trans_le hle

/-- Continuous functions on `frontier Ω` agreeing `euclideanSurfaceMeasure Ω`-a.e. agree on
`frontier Ω`. -/
theorem eqOn_frontier_of_continuousOn_of_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain Ω) {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (frontier Ω)) (hg : ContinuousOn g (frontier Ω))
    (hae : f =ᵐ[euclideanSurfaceMeasure Ω] g) : EqOn f g (frontier Ω) := by
  intro z hz; by_contra hne
  have hpos : 0 < |f z - g z| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousOn_iff.mp (continuous_abs.comp_continuousOn (hf.sub hg)) z hz _ hpos
  have hsub : ball z δ ∩ frontier Ω ⊆ {x | f x ≠ g x} ∩ frontier Ω := fun x ⟨hxb, hxf⟩ ↦
    ⟨fun heq ↦ by
      have hlt := hball x hxf (mem_ball.mp hxb)
      dsimp only [Function.comp_apply, Pi.sub_apply] at hlt
      rw [Real.dist_eq, heq, sub_self, abs_zero, zero_sub, abs_neg, abs_abs] at hlt
      linarith, hxf⟩
  have hball_le : euclideanSurfaceMeasure Ω (ball z δ) ≤
      euclideanSurfaceMeasure Ω {x | f x ≠ g x} := by
    rw [euclideanSurfaceMeasure_def, Measure.restrict_apply isOpen_ball.measurableSet,
      Measure.restrict_apply' isClosed_frontier.measurableSet]
    exact measure_mono hsub
  exact (euclideanSurfaceMeasure_ball_pos_of_mem_frontier hΩ hz hδ).ne'
    (le_antisymm (hball_le.trans_eq (ae_iff.mp hae)) zero_le)

end DomainBasics

/-! ### 2. Critical Sobolev and Boundary Trace Exponents -/

section Exponents

/-- Critical interior Sobolev conjugate exponent $p^* = N p / (N - p)$ in dimension $N$ for
integrability exponent $p$. -/
def sobolevCriticalExp (N : ℕ) (p : ℝ) : ℝ :=
  (N : ℝ) * p / ((N : ℝ) - p)

/-- Definitional unfolding of `sobolevCriticalExp`. -/
theorem sobolevCriticalExp_def (N : ℕ) (p : ℝ) :
    sobolevCriticalExp N p = (N : ℝ) * p / ((N : ℝ) - p) := by rfl

/-- Equation lemma for `sobolevCriticalExp`. -/
@[grind =]
theorem sobolevCriticalExp_apply (N : ℕ) (p : ℝ) :
    sobolevCriticalExp N p = (N : ℝ) * p / ((N : ℝ) - p) := by rfl

/-- Critical boundary trace Sobolev exponent $p_* = (N - 1) p / (N - p)$ in dimension $N$ for
integrability exponent $p$. -/
def traceCriticalExp (N : ℕ) (p : ℝ) : ℝ :=
  ((N : ℝ) - 1) * p / ((N : ℝ) - p)

/-- Definitional unfolding of `traceCriticalExp`. -/
theorem traceCriticalExp_def (N : ℕ) (p : ℝ) :
    traceCriticalExp N p = ((N : ℝ) - 1) * p / ((N : ℝ) - p) := by rfl

/-- Equation lemma for `traceCriticalExp`. -/
@[grind =]
theorem traceCriticalExp_apply (N : ℕ) (p : ℝ) :
    traceCriticalExp N p = ((N : ℝ) - 1) * p / ((N : ℝ) - p) := by rfl

/-- For $0 < p < N$, the critical Sobolev exponent $p^* = N p / (N - p)$ is strictly positive. -/
theorem sobolevCriticalExp_pos {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    0 < sobolevCriticalExp N p := by
  rw [sobolevCriticalExp_def]
  exact div_pos (mul_pos (hp.trans hpN) hp) (sub_pos.mpr hpN)

/-- For $2 \le N$ and $0 < p < N$, $p_* = (N - 1) p / (N - p)$ is strictly positive. -/
theorem traceCriticalExp_pos {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 0 < p) (hpN : p < (N : ℝ)) :
    0 < traceCriticalExp N p := by
  have hN1 : 0 < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (N : ℝ) from Nat.ofNat_le_cast.mpr hN]
  rw [traceCriticalExp_def]
  exact div_pos (mul_pos hN1 hp) (sub_pos.mpr hpN)

/-- For $2 \le N$ and $1 < p < N$, the boundary trace critical exponent satisfies $p < p_*$. -/
theorem lt_traceCriticalExp {N : ℕ} {p : ℝ} (_hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ)) :
    p < traceCriticalExp N p := by
  rw [traceCriticalExp_def, lt_div_iff₀ (sub_pos.mpr hpN)]; nlinarith

/-- For $0 < p < N$, $p_* < p^*$. -/
theorem traceCriticalExp_lt_sobolevCriticalExp {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    traceCriticalExp N p < sobolevCriticalExp N p := by
  rw [traceCriticalExp_def, sobolevCriticalExp_def, div_lt_div_iff_of_pos_right (sub_pos.mpr hpN)]
  linarith

/-- For $0 < p < N$, the interior Sobolev critical exponent satisfies $p < p^*$. -/
theorem lt_sobolevCriticalExp {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    p < sobolevCriticalExp N p := by
  rw [sobolevCriticalExp_def, lt_div_iff₀ (sub_pos.mpr hpN)]; nlinarith

/-- For $1 < p < s$, the auxiliary interior exponent $\mu_s = (s - 1) p / (p - 1)$ satisfies
$p < \mu_s$. -/
theorem lt_traceAuxExp {p s : ℝ} (hp : 1 < p) (hps : p < s) :
    p < (s - 1) * p / (p - 1) := by
  rw [lt_div_iff₀ (sub_pos.mpr hp)]; nlinarith

/-- For $2 \le N$, $1 < p < N$, and $s < p_*$, $\mu_s = (s - 1) p / (p - 1) < p^*$. -/
theorem traceAuxExp_lt_sobolevCriticalExp {N : ℕ} {p s : ℝ} (_hN : 2 ≤ N) (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hs : s < traceCriticalExp N p) :
    (s - 1) * p / (p - 1) < sobolevCriticalExp N p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hsub : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  rw [traceCriticalExp_def, lt_div_iff₀ hsub] at hs
  rw [sobolevCriticalExp_def, div_lt_div_iff₀ hp1 hsub]
  have hlin : (s - 1) * ((N : ℝ) - p) < (N : ℝ) * (p - 1) := by linarith
  nlinarith [zero_lt_one.trans hp, hlin]

/-- For $0 < p < N$ and $0 < q < p^*$, $(\mathrm{ofReal}\, p)^{-1} < (\mathrm{ofReal}\, q)^{-1} +
N^{-1}$ holds in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem inv_ofReal_lt_inv_ofReal_add_inv_natCast {N : ℕ} {p q : ℝ} (hp : 0 < p)
    (hpN : p < (N : ℝ)) (hq : 0 < q) (hq_sub : q < sobolevCriticalExp N p) :
    (ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal q)⁻¹ + (N : ℝ≥0∞)⁻¹ := by
  have hN : 0 < (N : ℝ) := hp.trans hpN
  rw [sobolevCriticalExp_def, lt_div_iff₀ (sub_pos.mpr hpN)] at hq_sub
  have hreal : p⁻¹ < q⁻¹ + (N : ℝ)⁻¹ := by
    have hpos : 0 < p * q * (N : ℝ) := by positivity
    have hdiff : 0 < (q⁻¹ + (N : ℝ)⁻¹ - p⁻¹) * (p * q * (N : ℝ)) := by
      have heq : (q⁻¹ + (N : ℝ)⁻¹ - p⁻¹) * (p * q * (N : ℝ)) =
          (N : ℝ) * p - q * ((N : ℝ) - p) := by field_simp [hp.ne', hq.ne', hN.ne']; ring
      linarith
    linarith [pos_of_mul_pos_left hdiff hpos.le]
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos hN,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq.le) (inv_nonneg.mpr hN.le)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal

end Exponents

/-! ### 3. Euclidean Coordinate-Split Transfer, Rellich--Kondrachov, and Density -/

section EuclideanTransfer

variable {m : ℕ}

/-- Split open domain in `WithLp 2 (ℝ × ℝ^{m - 1})` obtained via `euclideanSplitEquiv`. -/
abbrev euclideanSplitOpens (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :=
  ⟨euclideanSplitEquiv hm '' (Ω : Set (EuclideanSpace ℝ (Fin m))),
    (euclideanSplitEquiv hm).toHomeomorph.isOpenMap _ Ω.isOpen⟩

/-- Definitional unfolding of `euclideanSplitOpens`. -/
theorem euclideanSplitOpens_def (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    euclideanSplitOpens hm Ω =
      ⟨euclideanSplitEquiv hm '' (Ω : Set (EuclideanSpace ℝ (Fin m))),
        (euclideanSplitEquiv hm).toHomeomorph.isOpenMap _ Ω.isOpen⟩ := by rfl

/-- Underlying set coercion of `euclideanSplitOpens`. -/
@[simp, grind =]
theorem coe_euclideanSplitOpens (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      euclideanSplitEquiv hm '' (Ω : Set (EuclideanSpace ℝ (Fin m))) := by rfl

/-- Set-level inverse-preimage characterization of `euclideanSplitOpens`. -/
theorem euclideanSplitOpens_eq_preimage (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
  (euclideanSplitEquiv hm).toEquiv.image_eq_preimage_symm _

/-- Set-level preimage characterization of `Ω` inside `euclideanSplitOpens hm Ω`. -/
theorem euclideanSplitOpens_preimage_eq (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      (euclideanSplitEquiv hm).toAffineIsometryEquiv ⁻¹' (euclideanSplitOpens hm Ω : Set _) := by
  ext x; exact ((euclideanSplitEquiv hm).injective.mem_set_image).symm

/-- `euclideanSplitEquiv` preserves restricted interior Lebesgue measure. -/
theorem measurePreserving_euclideanSplitEquiv_restrict (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (volume.restrict
        (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))) := by
  have h1 := (measurePreserving_euclideanSplitEquiv hm).restrict_preimage
    (euclideanSplitOpens hm Ω).isOpen.measurableSet
  have hpre : euclideanSplitEquiv hm ⁻¹' (euclideanSplitOpens hm Ω : Set _) =
      (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    (euclideanSplitEquiv hm).injective.preimage_image _
  rwa [hpre] at h1

/-- `(euclideanSplitEquiv hm).symm` preserves restricted interior Lebesgue measure. -/
theorem measurePreserving_euclideanSplitEquiv_symm_restrict (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm).symm
      (volume.restrict
        (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have h1 := (euclideanSplitEquiv hm).symm.measurePreserving.restrict_preimage
    Ω.isOpen.measurableSet
  have hpre : (euclideanSplitEquiv hm).symm ⁻¹' (Ω : Set _) =
      (euclideanSplitOpens hm Ω : Set _) :=
    (euclideanSplitOpens_eq_preimage hm Ω).symm
  rwa [hpre] at h1

/-- `euclideanSplitEquiv` transports `euclideanSurfaceMeasure` measure-preservingly to the split
frontier surface measure. -/
theorem measurePreserving_euclideanSplitEquiv_surface (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
        (frontier (euclideanSplitOpens hm Ω : Set _))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hm)
      (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m)))
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) := by
    refine ⟨(euclideanSplitEquiv hm).continuous.measurable, ?_⟩
    ext s hs; rw [Measure.map_apply (euclideanSplitEquiv hm).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hm ⁻¹' s = (euclideanSplitEquiv hm).symm '' s :=
      ((euclideanSplitEquiv hm).symm.toEquiv.image_eq_preimage_symm s).symm
    rw [hpre]; exact (euclideanSplitEquiv hm).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hm) ⁻¹' frontier (euclideanSplitOpens hm Ω : Set _) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    change (euclideanSplitEquiv hm) ⁻¹'
        frontier ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set _)) = frontier (Ω : Set _)
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hm).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- `(euclideanSplitEquiv hm).symm` preserves `(m - 1)`-dimensional Hausdorff surface measure. -/
theorem measurePreserving_euclideanSplitEquiv_symm_surface (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm).symm
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
        (frontier
          (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))))
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hm).symm
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))
      (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))) := by
    refine ⟨(euclideanSplitEquiv hm).symm.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hm).symm.continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : (euclideanSplitEquiv hm).symm ⁻¹' s = euclideanSplitEquiv hm '' s :=
      ((euclideanSplitEquiv hm).toEquiv.image_eq_preimage_symm s).symm
    rw [hpre]; exact (euclideanSplitEquiv hm).isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hm).symm ⁻¹' frontier (Ω : Set _) =
      frontier (euclideanSplitOpens hm Ω : Set _) := by
    rw [coe_euclideanSplitOpens]
    change (euclideanSplitEquiv hm).symm ⁻¹' frontier (Ω : Set _) =
      frontier ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set _))
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_frontier]
    exact ((euclideanSplitEquiv hm).toEquiv.image_eq_preimage_symm _).symm
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- Canonical continuous linear equivalence between $W^{1,q}(\Omega)$ and
$W^{1,q}(\mathrm{euclideanSplitOpens}\, \Omega)$ induced by `euclideanSplitEquiv`. -/
def w1pEuclideanSplitEquivL (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    W1p volume Ω q ≃L[ℝ] W1p volume (euclideanSplitOpens hm Ω) q :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (W1p.compAffineIsometryEquivL
      (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
      (euclideanSplitOpens_eq_preimage hm Ω))
    (W1p.compAffineIsometryEquivL
      (euclideanSplitEquiv hm).toAffineIsometryEquiv
      (euclideanSplitOpens_preimage_eq hm Ω))
    (ContinuousLinearMap.ext fun v ↦
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        (euclideanSplitEquiv hm).toAffineIsometryEquiv
        (euclideanSplitOpens_preimage_eq hm Ω) (euclideanSplitOpens_eq_preimage hm Ω) v)
    (ContinuousLinearMap.ext fun u ↦
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
        (euclideanSplitOpens_eq_preimage hm Ω) (euclideanSplitOpens_preimage_eq hm Ω) u)

/-- Forward action of `w1pEuclideanSplitEquivL`. -/
@[grind =]
theorem w1pEuclideanSplitEquivL_apply (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : W1p volume Ω q) :
    w1pEuclideanSplitEquivL hm Ω q u =
      W1p.compAffineIsometryEquivL
        (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
        (euclideanSplitOpens_eq_preimage hm Ω) u := by rfl

/-- Inverse action of `w1pEuclideanSplitEquivL`. -/
@[grind =]
theorem w1pEuclideanSplitEquivL_symm_apply (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (v : W1p volume (euclideanSplitOpens hm Ω) q) :
    (w1pEuclideanSplitEquivL hm Ω q).symm v =
      W1p.compAffineIsometryEquivL
        (euclideanSplitEquiv hm).toAffineIsometryEquiv
        (euclideanSplitOpens_preimage_eq hm Ω) v := by rfl

/-- `w1pEuclideanSplitEquivL` preserves the full Sobolev norm. -/
theorem norm_w1pEuclideanSplitEquivL (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : W1p volume Ω q) :
    ‖w1pEuclideanSplitEquivL hm Ω q u‖ = ‖u‖ := by
  apply le_antisymm
  · exact W1p.norm_compAffineIsometryEquivL_le _ _ u
  · conv_lhs => rw [← (w1pEuclideanSplitEquivL hm Ω q).symm_apply_apply u]
    exact W1p.norm_compAffineIsometryEquivL_le _ _ _

/-- Isometric equivalence between interior $L^q(\Omega)$ and
$L^q(\mathrm{euclideanSplitOpens}\, \Omega)$ induced by `euclideanSplitEquiv`. -/
def lpInteriorSplitEquiv (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≃ₗᵢ[ℝ]
      Lp ℝ q (volume.restrict
        (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_euclideanSplitEquiv_symm_restrict hm Ω)
    (measurePreserving_euclideanSplitEquiv_restrict hm Ω)
    (Eventually.of_forall (euclideanSplitEquiv hm).symm_apply_apply)

private theorem coeFn_lpInteriorSplitEquiv_symm (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume.restrict
      (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))) :
    ⇑((lpInteriorSplitEquiv hm Ω q).symm f) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      ⇑f ∘ euclideanSplitEquiv hm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ
    (measurePreserving_euclideanSplitEquiv_symm_restrict hm Ω)
    (measurePreserving_euclideanSplitEquiv_restrict hm Ω)
    (Eventually.of_forall (euclideanSplitEquiv hm).symm_apply_apply) f

/-- Isometric equivalence between frontier surface $L^q(\partial\Omega)$ and
$L^q(\partial(\mathrm{euclideanSplitOpens}\, \Omega))$ induced by `euclideanSplitEquiv`. -/
def lpSurfaceSplitEquiv (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≃ₗᵢ[ℝ]
      Lp ℝ q ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
        (frontier
          (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_euclideanSplitEquiv_symm_surface hm Ω)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)
    (Eventually.of_forall (euclideanSplitEquiv hm).symm_apply_apply)

private theorem coeFn_lpSurfaceSplitEquiv_symm (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℝ q ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
      Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
      (frontier
        (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))))) :
    ⇑((lpSurfaceSplitEquiv hm Ω q).symm f) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      ⇑f ∘ euclideanSplitEquiv hm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ
    (measurePreserving_euclideanSplitEquiv_symm_surface hm Ω)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)
    (Eventually.of_forall (euclideanSplitEquiv hm).symm_apply_apply) f

/-- **Rellich--Kondrachov compactness** of `W1p.value : W^{1,q}(Ω) →L[ℝ] L^q(Ω)` on bounded
Lipschitz domains for all $1 \le q \le \infty$. -/
theorem isCompactOperator_valueL_of_isBoundedLipschitzDomain {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := q)) := by
  have hd : 0 < m := dim_pos_of_isBoundedLipschitzDomain hΩ
  obtain ⟨L, hLD, hbdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  rw [← coe_euclideanSplitOpens hd Ω] at hLD hbdd
  exact W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv hLD hbdd
    (euclideanSplitEquiv hd).toAffineIsometryEquiv (euclideanSplitOpens_eq_preimage hd Ω)

private def pullbackTestFunction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (φ' : 𝓓((⊤ : Opens F), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  e.toContinuousLinearEquiv.symm.transportTestFunction ℝ
    (V := (⊤ : Opens F)) (Ω := (⊤ : Opens E)) (mapsTo_univ _ _) φ'

private theorem pullbackTestFunction_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (φ' : 𝓓((⊤ : Opens F), ℝ)) (x : E) :
    pullbackTestFunction e φ' x = φ' (e x) := by
  dsimp only [pullbackTestFunction]
  rw [ContinuousLinearEquiv.transportTestFunction_apply, ContinuousLinearEquiv.symm_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

private theorem toAffineIsometryEquiv_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (x : E) : e.toAffineIsometryEquiv x = e x := rfl

/-- Restrictions of whole-space smooth compactly supported test functions
$\mathcal{D}(\mathbb{R}^m, \mathbb{R})$ are norm-dense in $W^{1,q}(\Omega)$ on any bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^m$ ($1 \le q < \infty$). -/
theorem denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q ≠ ∞) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ q φ)) := by
  have hd : 0 < m := dim_pos_of_isBoundedLipschitzDomain hΩ
  obtain ⟨L, hLD, hbdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  rw [← coe_euclideanSplitOpens hd Ω] at hLD hbdd
  have hdense' := W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := q) hq
    (Ω := euclideanSplitOpens hd Ω) hLD hbdd
  have hsurj : Function.Surjective (w1pEuclideanSplitEquivL hd Ω q).symm :=
    (w1pEuclideanSplitEquivL hd Ω q).symm.surjective
  have hcomp : DenseRange (fun φ' : 𝓓((⊤ : Opens (WithLp 2
        (ℝ × EuclideanSpace ℝ (Fin (m - 1))))), ℝ) ↦
      (w1pEuclideanSplitEquivL hd Ω q).symm
        (W1p.restrictL (le_top : euclideanSplitOpens hd Ω ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ q φ'))) :=
    hsurj.denseRange.comp hdense' (w1pEuclideanSplitEquivL hd Ω q).symm.continuous
  refine Dense.mono ?_ hcomp
  rintro _ ⟨φ', rfl⟩
  let ψ := pullbackTestFunction (euclideanSplitEquiv hd) φ'
  refine ⟨ψ, W1p.ext_value (Lp.ext ?_)⟩
  have hmp := measurePreserving_euclideanSplitEquiv_restrict hd Ω
  let w' := W1p.restrictL (le_top : euclideanSplitOpens hd Ω ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ q φ')
  filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
      (le_top : Ω ≤ ⊤) ψ,
    W1p.value_compAffineIsometryEquivL_ae (p := q)
      (euclideanSplitEquiv hd).toAffineIsometryEquiv
      (euclideanSplitOpens_preimage_eq hd Ω) w',
    hmp.quasiMeasurePreserving.ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
        (le_top : euclideanSplitOpens hd Ω ≤ ⊤) φ')] with x hx1 hx2 hx3
  have hrhs : W1p.value ((w1pEuclideanSplitEquivL hd Ω q).symm w') x =
      φ' (euclideanSplitEquiv hd x) := by
    rw [w1pEuclideanSplitEquivL_symm_apply]
    exact hx2.trans ((congrArg (⇑(W1p.value w'))
      (toAffineIsometryEquiv_apply (euclideanSplitEquiv hd) x)).trans hx3)
  exact hx1.trans ((pullbackTestFunction_apply (euclideanSplitEquiv hd) φ' x).trans hrhs.symm)

private theorem exists_subcriticalInteriorEmbeddingL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (_hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < sobolevCriticalExp N p) :
    ∃ S : W1p volume Ω (ENNReal.ofReal p) →L[ℝ]
        Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      IsCompactOperator S ∧
        ∀ u, (S u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] W1p.value u := by
  have hd : 0 < N := dim_pos_of_isBoundedLipschitzDomain hΩ
  obtain ⟨L, hLD, hbdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  rw [← coe_euclideanSplitOpens hd Ω] at hLD hbdd
  have hfinrank : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) = N := by
    rw [← (euclideanSplitEquiv hd).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hgain : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal r)⁻¹ +
        (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) : ℝ≥0∞)⁻¹ := by
    rw [hfinrank]
    exact inv_ofReal_lt_inv_ofReal_add_inv_natCast (zero_lt_one.trans hp) hpN
      (zero_lt_one.trans_le hr) hr_sub
  obtain ⟨S', hK', hS'⟩ := W1p.exists_isCompactOperator_of_isLipschitzDomain
    (mu := volume) (p := ENNReal.ofReal p) (q := ENNReal.ofReal r) ENNReal.ofReal_ne_top hgain
    hLD.isLipschitzDomain hbdd
  let pullL := (w1pEuclideanSplitEquivL hd Ω (ENNReal.ofReal p)).toContinuousLinearMap
  let pushL :=
    (lpInteriorSplitEquiv hd Ω (ENNReal.ofReal r)).symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨pushL.comp (S'.comp pullL), (hK'.comp_clm pullL).clm_comp pushL, fun u ↦ ?_⟩
  have hmp := measurePreserving_euclideanSplitEquiv_restrict hd Ω
  have hpush : (pushL.comp (S'.comp pullL)) u =
      (lpInteriorSplitEquiv hd Ω (ENNReal.ofReal r)).symm (S' (pullL u)) := rfl
  rw [hpush]
  filter_upwards [coeFn_lpInteriorSplitEquiv_symm hd Ω (ENNReal.ofReal r) (S' (pullL u)),
    hmp.quasiMeasurePreserving.ae (hS' (pullL u)),
    hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm
      (euclideanSplitOpens_eq_preimage hd Ω) u)] with x hx1 hx2 hx3
  rw [hx1, Function.comp_apply, hx2]
  dsimp only [pullL, ContinuousLinearEquiv.coe_coe]
  rw [w1pEuclideanSplitEquivL_apply, hx3]
  exact congrArg (W1p.value u) ((euclideanSplitEquiv hd).symm_apply_apply x)

/-- Canonical continuous linear embedding $W^{1,p}(\Omega) \to L^r(\Omega)$ on a bounded Lipschitz
domain $\Omega \subseteq \mathbb{R}^N$ for $2 \le N$, $1 < p < N$, and subcritical target exponent
$1 \le r < p^* = N p / (N - p)$. -/
def subcriticalInteriorEmbeddingL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < sobolevCriticalExp N p) :
    W1p volume Ω (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (exists_subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hr hr_sub).choose

/-- `subcriticalInteriorEmbeddingL` agrees almost everywhere on $\Omega$ with `W1p.value`. -/
theorem subcriticalInteriorEmbeddingL_ae_eq_value {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < sobolevCriticalExp N p)
    (u : W1p volume Ω (ENNReal.ofReal p)) :
    (subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hr hr_sub u :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] W1p.value u :=
  (exists_subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hr hr_sub).choose_spec.2 u

/-- **Subcritical Rellich--Kondrachov compactness**: for $2 \le N$, $1 < p < N$, and
$1 \le r < p^*$, `subcriticalInteriorEmbeddingL` is a compact linear operator. -/
theorem isCompactOperator_subcriticalInteriorEmbeddingL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < sobolevCriticalExp N p) :
    IsCompactOperator (subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hr hr_sub) :=
  (exists_subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hr hr_sub).choose_spec.1

end EuclideanTransfer

/-! ### 4. Constant Sobolev Functions and Euclidean Frontier Trace ($1 \le q < \infty$) -/

section EuclideanFrontierTrace

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- The constant function `1` in `W^{1,2}(Ω)` on a bounded open set `Ω ⊆ ℝᵐ`. -/
def constOneW1p (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) : W1p volume Ω 2 :=
  let _ := isFiniteMeasure_restrict_of_isBounded hb; W1p.const 1

/-- Definitional formula for `constOneW1p`. -/
theorem constOneW1p_def (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    constOneW1p Ω hb = (let _ := isFiniteMeasure_restrict_of_isBounded hb; W1p.const 1) := by rfl

/-- Almost everywhere on `Ω`, `constOneW1p Ω hb` evaluates to `1`. -/
theorem value_constOneW1p_ae (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    W1p.value (constOneW1p Ω hb) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun _ ↦ (1 : ℝ) := by
  have := isFiniteMeasure_restrict_of_isBounded hb; rw [constOneW1p, W1p.value_const]
  exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) (1 : ℝ)

/-- The weak gradient of `constOneW1p` vanishes identically. -/
@[simp, grind =]
theorem gradient_constOneW1p (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    W1p.gradient (constOneW1p Ω hb) = 0 := by
  have := isFiniteMeasure_restrict_of_isBounded hb; rw [constOneW1p, W1p.gradient_const]

/-- On any nonempty bounded open set `Ω ⊆ ℝᵐ`, `constOneW1p Ω hb ≠ 0`. -/
theorem constOneW1p_ne_zero (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) : constOneW1p Ω hb ≠ 0 := fun h0 ↦ by
  have hpos : 0 < (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) univ := by
    rw [Measure.restrict_apply_univ]; exact Ω.isOpen.measure_pos volume hne
  have hae : (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ω : Set _)]
      (fun _ ↦ (0 : ℝ)) := (value_constOneW1p_ae Ω hb).symm.trans <| by
    rw [h0, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  exact hpos.ne' (le_antisymm ((measure_mono (fun _ _ ↦ one_ne_zero)).trans_eq (ae_iff.mp hae))
    zero_le)

/-- Canonical continuous linear Euclidean boundary trace
$W^{1,q}(\Omega) \to_L L^q(\partial\Omega, \sigma_{\partial\Omega})$ on a bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^m$ for arbitrary $1 \le q < \infty$. -/
def euclideanFrontierTraceLpL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    W1p volume Ω q →L[ℝ] Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := q) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)).toContinuousLinearMap).comp
    ((W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := q) hq hLD.1 hLD.2).comp
      (W1p.compAffineIsometryEquivL (p := q)
        (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
        (euclideanSplitOpens_eq_preimage hm Ω)))

/-- Continuous-up-to-boundary evaluation of `euclideanFrontierTraceLpL`. -/
theorem euclideanFrontierTraceLpL_ae_eq_of_continuousOn {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {u : W1p volume Ω q} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f) :
    euclideanFrontierTraceLpL hq Ω hΩ u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] f := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let pullL := W1p.compAffineIsometryEquivL (p := q) e.symm (euclideanSplitOpens_eq_preimage hm Ω)
  have hmp := measurePreserving_euclideanSplitEquiv_surface hm Ω
  have hcl : MapsTo e.symm (closure (euclideanSplitOpens hm Ω : Set _)) (closure (Ω : Set _)) := by
    intro y hy; change y ∈ closure ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ closure (Ω : Set _)
    rwa [e.symm_apply_apply x]
  have hu' : W1p.value (pullL u) =ᵐ[volume.restrict (euclideanSplitOpens hm Ω : Set _)]
      fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm (euclideanSplitOpens_eq_preimage hm Ω) u).trans
      ((measurePreserving_euclideanSplitEquiv_symm_restrict hm Ω).quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := euclideanSplitOpens hm Ω) (p := q)
    hq hLD.1 hLD.2 (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := q) hq hLD.1 hLD.2 (pullL u)) hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (euclideanSplitEquiv hm) hmp
    (W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := q) hq hLD.1 hLD.2 (pullL u))) x =
    f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply]
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

/-- On any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^m$, the boundary trace of the
constant Sobolev function `W1p.const c` equals $c$ almost everywhere on $\partial\Omega$. -/
theorem euclideanFrontierTraceLpL_const_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    euclideanFrontierTraceLpL hq Ω hΩ (W1p.const c : W1p volume Ω q) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun _ ↦ c := by
  refine euclideanFrontierTraceLpL_ae_eq_of_continuousOn hq Ω hΩ continuousOn_const ?_
  rw [W1p.value_const]
  exact Lp.coeFn_const q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) c

/-- Uniqueness of the Euclidean boundary trace: any continuous linear operator
$W^{1,q}(\Omega) \to_L L^q(\partial\Omega, \sigma_{\partial\Omega})$ ($1 \le q < \infty$) agreeing
with restriction on smooth compactly supported test functions equals `euclideanFrontierTraceLpL`. -/
theorem eq_euclideanFrontierTraceLpL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (T : W1p volume Ω q →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hT : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
      T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ q φ)) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] φ) :
    T = euclideanFrontierTraceLpL hq Ω hΩ := by
  refine DFunLike.coe_injective <|
    (denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain hq Ω hΩ).equalizer
      T.continuous (euclideanFrontierTraceLpL hq Ω hΩ).continuous (funext fun φ ↦ Lp.ext ?_)
  exact (hT φ).trans (euclideanFrontierTraceLpL_ae_eq_of_continuousOn hq Ω hΩ
    φ.continuous.continuousOn
    (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q) le_top φ)).symm

/-- Kernel characterization: $u \in W^{1,q}_0(\Omega)$ if and only if
`euclideanFrontierTraceLpL hq Ω hΩ u = 0` ($1 \le q < \infty$). -/
theorem mem_w1p0Submodule_iff_euclideanFrontierTraceLpL_eq_zero {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω q) :
    u ∈ w1p0Submodule volume Ω q ↔ euclideanFrontierTraceLpL hq Ω hΩ u = 0 := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := q) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)
  have hdef : euclideanFrontierTraceLpL hq Ω hΩ u =
      backLI (W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := q) hq
        hLD.1 hLD.2 (W1p.compAffineIsometryEquivL e.symm
          (euclideanSplitOpens_eq_preimage hm Ω) u)) := rfl
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := euclideanSplitOpens hm Ω) (p := q) hq hLD.1 hLD.2 e
    (euclideanSplitOpens_eq_preimage hm Ω) u, hdef]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ backLI.injective (by simpa using h)⟩

/-- **Truncation compatibility of the Euclidean boundary trace (`posPartAbove`)**: for every
$k \ge 0$ and $u \in W^{1,q}(\Omega)$ ($1 \le q < \infty$), the boundary trace of $(u - k)^+$
equals $\max(\gamma u - k, 0)$ almost everywhere on $\partial\Omega$. -/
theorem euclideanFrontierTraceLpL_posPartAbove_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω q) :
    euclideanFrontierTraceLpL hq Ω hΩ (W1p.posPartAbove hq hk u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ max (euclideanFrontierTraceLpL hq Ω hΩ u x - k) 0 := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hmem : ∀ g : Lp ℝ q σ, MemLp (fun x ↦ max (g x - k) 0) q σ := fun g ↦
    (Lp.memLp g).of_le
      (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        rcases le_or_gt (g x) k with hle | hgt
        · rw [max_eq_right (sub_nonpos.mpr hle)]; exact abs_nonneg _
        · rw [max_eq_left (sub_pos.mpr hgt).le]; linarith [le_abs_self (g x)])
  let truncLp : Lp ℝ q σ → Lp ℝ q σ := fun g ↦ (hmem g).toLp (fun x ↦ max (g x - k) 0)
  have htrunc_lip : LipschitzWith 1 truncLp := LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (truncLp g₁) (truncLp g₂), (hmem g₁).coeFn_toLp,
      (hmem g₂).coeFn_toLp, Lp.coeFn_sub g₁ g₂] with x hsub₁ h₁ h₂ hsub₂
    rw [hsub₁, Pi.sub_apply, h₁, h₂, hsub₂, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    cases le_max_iff.mp (le_rfl : max (g₁ x - k) 0 ≤ _) <;>
      cases le_max_iff.mp (le_rfl : max (g₂ x - k) 0 ≤ _) <;>
      · simp only [max_def]; split_ifs <;>
          (rw [abs_le]; constructor <;>
            linarith [le_abs_self (g₁ x - g₂ x), neg_abs_le (g₁ x - g₂ x)])
  have heq : euclideanFrontierTraceLpL hq Ω hΩ (W1p.posPartAbove hq hk u) =
      truncLp (euclideanFrontierTraceLpL hq Ω hΩ u) := by
    refine (denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain hq Ω hΩ).induction_on u
      (isClosed_eq ((euclideanFrontierTraceLpL hq Ω hΩ).continuous.comp
        (W1p.continuous_posPartAbove hq hk))
        (htrunc_lip.continuous.comp (euclideanFrontierTraceLpL hq Ω hΩ).continuous)) fun φ ↦ ?_
    let w := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ q φ)
    have hval_pos : W1p.value (W1p.posPartAbove hq hk w) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun x ↦ max (φ x - k) 0 := by
      filter_upwards [W1p.value_posPartAbove_ae hq hk w,
        W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q) (le_top : Ω ≤ ⊤) φ]
        with x hx1 hx2
      rw [hx1, hx2]
    have hcont : ContinuousOn (fun x ↦ max (φ x - k) 0)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
      ((φ.continuous.sub continuous_const).max continuous_const).continuousOn
    have h1 := euclideanFrontierTraceLpL_ae_eq_of_continuousOn hq Ω hΩ hcont hval_pos
    have h2 := euclideanFrontierTraceLpL_ae_eq_of_continuousOn hq Ω hΩ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q) (le_top : Ω ≤ ⊤) φ)
    refine Lp.ext ?_
    filter_upwards [h1, (hmem (euclideanFrontierTraceLpL hq Ω hΩ w)).coeFn_toLp, h2]
      with x hx1 hx_tr hx2
    rw [hx1, hx_tr, hx2]
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ q σ ↦ (f : _ → ℝ)) heq)).trans
    (hmem (euclideanFrontierTraceLpL hq Ω hΩ u)).coeFn_toLp

/-- **Positive-part compatibility of the Euclidean boundary trace (`posPart`)**. -/
theorem euclideanFrontierTraceLpL_posPart_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω q) :
    euclideanFrontierTraceLpL hq Ω hΩ (W1p.posPart hq u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ max (euclideanFrontierTraceLpL hq Ω hΩ u x) 0 := by
  rw [← W1p.posPartAbove_zero hq u]
  filter_upwards [euclideanFrontierTraceLpL_posPartAbove_ae hq Ω hΩ le_rfl u] with x hx
  simpa only [sub_zero] using hx

/-- **Negative-part compatibility of the Euclidean boundary trace (`negPart`)**. -/
theorem euclideanFrontierTraceLpL_negPart_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω q) :
    euclideanFrontierTraceLpL hq Ω hΩ (W1p.negPart hq u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ max (-euclideanFrontierTraceLpL hq Ω hΩ u x) 0 := by
  rw [W1p.negPart_def]
  have hneg : euclideanFrontierTraceLpL hq Ω hΩ (-u) =
      -(euclideanFrontierTraceLpL hq Ω hΩ u) := (euclideanFrontierTraceLpL hq Ω hΩ).map_neg u
  filter_upwards [euclideanFrontierTraceLpL_posPart_ae hq Ω hΩ (-u),
    Lp.coeFn_neg (euclideanFrontierTraceLpL hq Ω hΩ u)] with x hx hnx
  rw [hx, hneg, hnx, Pi.neg_apply]

/-- **Absolute-value compatibility of the Euclidean boundary trace (`abs`)**. -/
theorem euclideanFrontierTraceLpL_abs_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω q) :
    euclideanFrontierTraceLpL hq Ω hΩ (W1p.abs hq u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ |euclideanFrontierTraceLpL hq Ω hΩ u x| := by
  rw [W1p.abs_def, map_add]
  filter_upwards [Lp.coeFn_add
      (euclideanFrontierTraceLpL hq Ω hΩ (W1p.posPart hq u))
      (euclideanFrontierTraceLpL hq Ω hΩ (W1p.negPart hq u)),
    euclideanFrontierTraceLpL_posPart_ae hq Ω hΩ u,
    euclideanFrontierTraceLpL_negPart_ae hq Ω hΩ u] with x hadd hp hn
  rw [hadd, Pi.add_apply, hp, hn]
  rcases le_or_gt 0 (euclideanFrontierTraceLpL hq Ω hΩ u x) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), add_zero, abs_of_nonneg h0]
  · rw [max_eq_right h0.le, max_eq_left (neg_nonneg.mpr h0.le), zero_add, abs_of_neg h0]

/-- Canonical $L^2$ Euclidean boundary trace
`W^{1,2}(Ω) →L[ℝ] L²(∂Ω, euclideanSurfaceMeasure Ω)`. -/
def euclideanFrontierTraceL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  euclideanFrontierTraceLpL ENNReal.ofNat_ne_top Ω hΩ

/-- Definitional formula for `euclideanFrontierTraceL`. -/
theorem euclideanFrontierTraceL_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    euclideanFrontierTraceL hΩ =
      (let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
      let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
      ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hm)
        (measurePreserving_euclideanSplitEquiv_surface hm Ω)).toContinuousLinearMap).comp
        ((W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := 2) ENNReal.ofNat_ne_top
          hLD.1 hLD.2).comp (W1p.compAffineIsometryEquivL (p := 2)
            (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
            (euclideanSplitOpens_eq_preimage hm Ω)))) := by rfl

/-- Continuous-up-to-boundary evaluation of `euclideanFrontierTraceL`. -/
theorem euclideanFrontierTraceL_ae_eq_of_continuousOn
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {u : W1p volume Ω 2} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f) :
    euclideanFrontierTraceL hΩ u =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      f :=
  euclideanFrontierTraceLpL_ae_eq_of_continuousOn ENNReal.ofNat_ne_top Ω hΩ hf hu

/-- Kernel characterization: `u ∈ W^{1,2}_0(Ω)` iff `euclideanFrontierTraceL hΩ u = 0`. -/
theorem mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω 2) :
    u ∈ w1p0Submodule volume Ω 2 ↔ euclideanFrontierTraceL hΩ u = 0 :=
  mem_w1p0Submodule_iff_euclideanFrontierTraceLpL_eq_zero ENNReal.ofNat_ne_top Ω hΩ u

/-- **Global multiplicative trace inequality** for `euclideanFrontierTraceL` on bounded Lipschitz
domains: `‖γ_Ω u‖_{L²(∂Ω)} ≤ C ‖u‖_{L²(Ω)}^{1/2} ‖u‖_{H¹(Ω)}^{1/2}`. -/
theorem exists_norm_euclideanFrontierTraceL_le_mul_rpow
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ C ≥ 0, ∀ u : W1p volume Ω 2,
      ‖euclideanFrontierTraceL hΩ u‖ ≤ C * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let pullL := w1pEuclideanSplitEquivL hm Ω 2
  obtain ⟨C, hC, htr⟩ :=
    W1p.exists_norm_frontierTrace_le_mul_rpow (Ω := euclideanSplitOpens hm Ω) hLD.1 hLD.2
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hnorm_eq : ‖euclideanFrontierTraceL hΩ u‖ =
      ‖W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := 2) ENNReal.ofNat_ne_top
        hLD.1 hLD.2 (pullL u)‖ :=
    LinearIsometry.norm_map
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hm)
        (measurePreserving_euclideanSplitEquiv_surface hm Ω))
      (W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := 2) ENNReal.ofNat_ne_top
        hLD.1 hLD.2 (pullL u))
  have hmp := measurePreserving_euclideanSplitEquiv_symm_restrict hm Ω
  have hval_eq : ‖W1p.value (pullL u)‖ = ‖W1p.value u‖ := by
    rw [← Lp.norm_compMeasurePreserving (W1p.value u) hmp]
    exact congrArg norm <| Lp.ext <|
      (W1p.value_compAffineIsometryEquivL_ae
        (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
        (euclideanSplitOpens_eq_preimage hm Ω) u).trans
        (Lp.coeFn_compMeasurePreserving (W1p.value u) hmp).symm
  have hpull_eq : ‖pullL u‖ = ‖u‖ := norm_w1pEuclideanSplitEquivL hm Ω 2 u
  calc
    ‖euclideanFrontierTraceL hΩ u‖
        = ‖W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) (p := 2) ENNReal.ofNat_ne_top
            hLD.1 hLD.2 (pullL u)‖ := hnorm_eq
    _ ≤ C * ‖W1p.value (pullL u)‖ ^ (1 / 2 : ℝ) * ‖pullL u‖ ^ (1 / 2 : ℝ) := htr (pullL u)
    _ = C * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by rw [hval_eq, hpull_eq]

/-- **Compactness** of `euclideanFrontierTraceL` on bounded Lipschitz domains. -/
theorem isCompactOperator_euclideanFrontierTraceL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    IsCompactOperator (euclideanFrontierTraceL hΩ) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  exact ((W1p.isCompactOperator_frontierTrace (Ω := euclideanSplitOpens hm Ω) hLD.1 hLD.2).comp_clm
    (W1p.compAffineIsometryEquivL (p := 2)
      (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
      (euclideanSplitOpens_eq_preimage hm Ω))).clm_comp
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hm)
      (measurePreserving_euclideanSplitEquiv_surface hm Ω)).toContinuousLinearMap

/-- **Dense range** of `euclideanFrontierTraceL` in `L²(∂Ω, euclideanSurfaceMeasure Ω)`. -/
theorem denseRange_euclideanFrontierTraceL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    DenseRange (euclideanFrontierTraceL hΩ) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let pullL := w1pEuclideanSplitEquivL hm Ω 2
  have hsurj_pull : Function.Surjective pullL := pullL.surjective
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)
  have hsurj_back : Function.Surjective backLI := by
    let e_inv := (euclideanSplitEquiv hm).symm
    have hmp_inv := measurePreserving_euclideanSplitEquiv_symm_surface hm Ω
    intro f; refine ⟨Lp.compMeasurePreserving e_inv hmp_inv f, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e_inv hmp_inv f)
        (measurePreserving_euclideanSplitEquiv_surface hm Ω),
      (measurePreserving_euclideanSplitEquiv_surface hm Ω).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving f hmp_inv)] with x h1 h2
    change (Lp.compMeasurePreserving (euclideanSplitEquiv hm) _ _) x = f x
    rw [h1, Function.comp_apply, h2, Function.comp_apply, (euclideanSplitEquiv hm).symm_apply_apply]
  exact hsurj_back.denseRange.comp
    ((W1p.denseRange_frontierTrace (Ω := euclideanSplitOpens hm Ω) hLD.1 hLD.2).comp
      hsurj_pull.denseRange
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hLD.1 hLD.2).continuous)
    backLI.continuous

/-- Boundary trace of `constOneW1p` equals `1` a.e. on `∂Ω`. -/
theorem euclideanFrontierTraceL_constOneW1p_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    euclideanFrontierTraceL hΩ (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun _ ↦ (1 : ℝ) :=
  euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ continuousOn_const
    (value_constOneW1p_ae Ω (isBounded_of_isBoundedLipschitzDomain hΩ))

/-- On any nonempty bounded Lipschitz domain, `euclideanFrontierTraceL` of `constOneW1p` is nonzero.
-/
theorem euclideanFrontierTraceL_constOneW1p_ne_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    euclideanFrontierTraceL hΩ (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) ≠ 0 :=
  fun h0 ↦ by
  have hpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) univ := by
    rw [euclideanSurfaceMeasure_univ]
    have h := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
    rwa [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at h
  have hae := (euclideanFrontierTraceL_constOneW1p_ae hΩ).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 _)
  exact hpos.ne' (le_antisymm ((measure_mono (fun _ _ ↦ one_ne_zero)).trans_eq (ae_iff.mp hae))
    zero_le)

end EuclideanFrontierTrace

/-! ### 5. Private Non-Vacuity Witness on the Unit Ball in $\mathbb{R}^3$ -/

section Witness

local instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance instFactOneLeOfRealThreeHalves : Fact (1 ≤ ENNReal.ofReal ((3 : ℝ) / 2)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance instIsFiniteMeasureUnitBallThree :
    IsFiniteMeasure
      (volume.restrict
        ((⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) :=
  isFiniteMeasure_restrict_of_isBounded isBounded_ball

private theorem euclideanFrontierTraceL_unitBall_three :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
      (isBoundedCkHolderDomain_ball (d := 3) (k := 1) (γ := 0)
        (by omega) le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    IsCompactOperator (subcriticalInteriorEmbeddingL (p := 2) (r := 3 / 2) Ω hΩ
      (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [sobolevCriticalExp_def]; norm_num)) ∧
    (euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ
        (W1p.const 1 : W1p volume Ω (ENNReal.ofReal 2)) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ (1 : ℝ)) ∧
    (W1p.const 1 : W1p volume Ω (ENNReal.ofReal 2)) ∉
      w1p0Submodule volume Ω (ENNReal.ofReal 2) := by
  intro Ω hΩ
  refine ⟨isCompactOperator_subcriticalInteriorEmbeddingL (p := 2) (r := 3 / 2) Ω hΩ
      (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [sobolevCriticalExp_def]; norm_num),
    euclideanFrontierTraceLpL_const_ae ENNReal.ofReal_ne_top Ω hΩ 1, ?_⟩
  rw [mem_w1p0Submodule_iff_euclideanFrontierTraceLpL_eq_zero ENNReal.ofReal_ne_top Ω hΩ]
  intro hzero
  have hae : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3)))] 0 :=
    (euclideanFrontierTraceLpL_const_ae ENNReal.ofReal_ne_top Ω hΩ 1).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
  have hnull : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3))) univ = 0 := by
    simpa using ae_iff.mp hae
  have hpos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ
    ⟨0, mem_ball_self zero_lt_one⟩
  rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
    ← euclideanSurfaceMeasure_univ] at hpos
  exact hpos.ne' hnull

end Witness

end PaperLib.Analysis.Sobolev

end
