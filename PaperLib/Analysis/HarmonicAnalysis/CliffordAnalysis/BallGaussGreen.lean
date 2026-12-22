/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.Topology.Instances.Real.TSupport

/-!
# General-Dimension Euclidean Ball Gauss--Green and Excised-Ball Divergence Theorems

This module establishes the canonical Gauss--Green boundary bundle and divergence theorem on open
Euclidean balls $B(x_0, R) \subset \mathbb{R}^n$ uniformly for all dimensions $n \ge 1$ (including
for $F \in C(\overline{B}(x_0, R), \mathbb{R}^n) \cap C^1(B(x_0, R), \mathbb{R}^n)$ with
$\mathrm{div}\,F \in L^1(B(x_0, R))$), constructs smooth compactly supported extensions from open
neighborhoods of compact sets, lifts scalar Gauss--Green domains to finite-dimensional real
normed-space-valued vector fields $G : \mathrm{Fin}\,n \to \mathbb{R}^n \to V$ defined on open
neighborhoods of $\overline{\Omega}$, and deduces the excised-ball divergence theorem on
$\Omega \setminus B(x, \varepsilon)$ for $V$-valued fields that are $C^1$ on $W \setminus \{x\}$
for an open neighborhood $W \supseteq \overline{\Omega}$.

## Main declarations

* `PaperLib.MeasureTheory.ballGaussGreenBundle`, `PaperLib.MeasureTheory.ballGaussGreenBundle_def`:
  canonical Gauss--Green boundary bundle on $B(x_0, R) \subset \mathbb{R}^n$ with Lebesgue volume,
  $\mathcal{H}^{n-1}_{\mathrm{E}} \llcorner \partial B(x_0, R)$, and radial unit normal.
* `PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere`: ball Gauss--Green divergence
  theorem for $F \in C(\overline{B}(x_0, R)) \cap C^1(B(x_0, R))$ with
  $\mathrm{div}\,F \in L^1(B(x_0, R))$.
* `PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball`: $C^1$ Gauss--Green divergence theorem
  on $B(x_0, R) \subset \mathbb{R}^n$ for every $n \ge 1$ and $R > 0$.
* `PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact`: smooth compactly supported
  extension from an open neighborhood of a compact set.
* `PaperLib.MeasureTheory.integral_sum_fderiv_single_eq_boundary_integral`,
  `PaperLib.MeasureTheory.integral_sum_fderiv_single_eq_boundary_integral_of_contDiffOn`:
  vector-valued $C^1$ divergence theorems for finite-dimensional real normed spaces $V$ on any
  Gauss--Green domain (global $C^1$ and local $C^1(W)$ on an open neighborhood
  $W \supseteq \overline{\Omega}$).
* `PaperLib.MeasureTheory.integral_sum_fderiv_single_sdiff_ball`: excised-ball $C^1$ divergence
  theorem on $\Omega \setminus B(x, \varepsilon)$ for fields $C^1$ on $W \setminus \{x\}$ with
  $\overline{\Omega} \subseteq W$.
* `PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball_one`,
  `PaperLib.MeasureTheory.not_isGaussGreenBoundaryDomain_zero_normal_of_pos`: one-dimensional
  positive witness and general-dimension zero-normal negative witness.
-/

public section

noncomputable section

open Filter Metric Set _root_.MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### General-Dimension Euclidean Ball Gauss--Green Bundle -/

section BallGaussGreen

/-- Canonical Gauss--Green bundle on $B(x_0, R) \subset \mathbb{R}^n$ equipped with Lebesgue
volume, normalized $(n - 1)$-dimensional Euclidean Hausdorff measure
$\mathcal{H}^{n-1}_{\mathrm{E}} \llcorner \partial B(x_0, R)$, and radial unit normal
$\|x - x_0\|^{-1}(x - x_0)$. -/
def ballGaussGreenBundle (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    GaussGreenBundle n where
  interiorSet := ball x₀ R
  boundarySet := frontier (ball x₀ R)
  interiorMeasure := volume
  boundaryMeasure :=
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (ball x₀ R))
  outwardNormal := fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)

/-- Explicit constructor formula for `ballGaussGreenBundle`. -/
theorem ballGaussGreenBundle_def (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ballGaussGreenBundle n x₀ R =
      ⟨ball x₀ R, frontier (ball x₀ R), volume,
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (ball x₀ R)),
        fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)⟩ := by rfl

/-- Interior set of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_interiorSet (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle n x₀ R).interiorSet = ball x₀ R := by rfl

/-- Boundary set of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_boundarySet (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle n x₀ R).boundarySet = frontier (ball x₀ R) := by rfl

/-- Interior measure of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_interiorMeasure (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle n x₀ R).interiorMeasure = volume := by rfl

/-- Boundary surface measure of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_boundaryMeasure (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle n x₀ R).boundaryMeasure =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (ball x₀ R)) := by rfl

/-- Outward normal field of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_outwardNormal (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle n x₀ R).outwardNormal = fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀) := by rfl

private lemma continuous_fderivDivergence_ball {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_fderivDivergence_eq_zero_of_hasCompactSupport_pos {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) ∧ ∫ x, fderivDivergence F x = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
    have hfc : HasCompactSupport f := by
      change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
      exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
    obtain ⟨hfi, hfz⟩ := _root_.MeasureTheory.integral_divergence_eq_zero hf hfc
    have hdiv_eq : ∀ u : Fin (m + 1) → ℝ,
        (∑ j : Fin (m + 1), fderiv ℝ f u (Pi.single j 1) j) =
          fderivDivergence F (e.symm u) := by
      intro u; rw [fderivDivergence_apply]
      have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
        pj.hasFDerivAt.comp u hfd.hasFDerivAt
      let qj : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
        (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
      have hchain : HasFDerivAt (pj ∘ f)
          ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
        hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
      have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
      simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
    let me : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
    have hme_eq : ∀ u : Fin (m + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
      exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
    · rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma fderivDivergence_radial_smul_gen {n : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ ρ (‖y‖ ^ 2) • F y) x =
      2 * deriv ρ (‖x‖ ^ 2) * ⟪F x, x⟫_ℝ + ρ (‖x‖ ^ 2) * fderivDivergence F x := by
  have hη : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2))
      (deriv ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    (hρ.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2) * F y j) x
          (EuclideanSpace.single j 1) =
        2 * deriv ρ (‖x‖ ^ 2) * (x j * F x j) +
          ρ (‖x‖ ^ 2) * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) x) x :=
      ((qj.contDiff.comp hF).differentiable one_ne_zero x).hasFDerivAt
    rw [(hη.fun_mul hFj).fderiv]; simp [PiLp.inner_apply, PiLp.single_apply]; ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma integral_toSphere_inner_const_eq_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪v, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  let En := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure En).toSphere
  let negL : En ≃ₗᵢ[ℝ] En := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : En) 1 → sphere (0 : En) 1 :=
    Subtype.map negL fun x hx ↦ by simpa using hx
  have hmap_vol : (volume : Measure En).map negL = volume :=
    Measure.map_neg_eq_self (volume : Measure En)
  have hmap_σ : σ.map g = σ := by
    simpa [σ, g, hmap_vol] using negL.map_toSphere (volume : Measure En)
  have hge : MeasurableEmbedding g :=
    (Homeomorph.mk
      ⟨g, g, fun θ ↦ Subtype.ext (neg_neg (θ : En)),
        fun θ ↦ Subtype.ext (neg_neg (θ : En))⟩
      (continuous_subtypeVal.neg.subtype_mk _)
      (continuous_subtypeVal.neg.subtype_mk _)).measurableEmbedding
  have hI : (∫ θ : sphere (0 : En) 1, ⟪v, (θ : En)⟫_ℝ ∂σ) =
      -(∫ θ : sphere (0 : En) 1, ⟪v, (θ : En)⟫_ℝ ∂σ) := by
    conv_lhs => rw [← hmap_σ]
    rw [hge.integral_map]
    have hpt : ∀ θ : sphere (0 : En) 1, ⟪v, (g θ : En)⟫_ℝ = -⟪v, (θ : En)⟫_ℝ := fun θ ↦
      inner_neg_right v (θ : En)
    simp_rw [hpt, integral_neg]
  linarith

private lemma continuousOn_integral_toSphere_inner {n : ℕ} {R : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : Continuous F) :
    ContinuousOn
      (fun r : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪F (r • (θ : EuclideanSpace ℝ (Fin n))), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (Icc 0 R) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hF.continuousOn
  have hmem : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      r • (θ : EuclideanSpace ℝ (Fin n)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro r hr θ
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun r _ ↦ ?_) (fun r hr ↦ ?_)
    (integrable_const C) (ae_of_all _ fun θ ↦ ?_)
  · have hc_smul : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        r • (θ : EuclideanSpace ℝ (Fin n)) :=
      (continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r).smul
        continuous_subtypeVal
    exact ((hF.comp hc_smul).inner (𝕜 := ℝ) continuous_subtypeVal).aestronglyMeasurable
  · refine ae_of_all _ fun θ ↦ ?_
    calc ‖⟪F (r • (θ : EuclideanSpace ℝ (Fin n))), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ‖
      _ ≤ ‖F (r • (θ : EuclideanSpace ℝ (Fin n)))‖ * ‖(θ : EuclideanSpace ℝ (Fin n))‖ :=
          norm_inner_le_norm _ _
      _ = ‖F (r • (θ : EuclideanSpace ℝ (Fin n)))‖ := by rw [norm_eq_of_mem_sphere θ, mul_one]
      _ ≤ C := hC _ (hmem r hr θ)
  · have hc_r : Continuous fun r : ℝ ↦ r • (θ : EuclideanSpace ℝ (Fin n)) :=
      continuous_id.smul continuous_const
    exact ((hF.comp hc_r).inner (𝕜 := ℝ) continuous_const).continuousOn

private lemma gaussGreen_ball_zero_gen {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    ∫ x in ball 0 R, fderivDivergence F x =
      ∫ x in sphere 0 R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
  let En := EuclideanSpace ℝ (Fin n)
  have : Nontrivial En :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let σ := (volume : Measure En).toSphere
  let g : En → ℝ := fderivDivergence F
  have hg_cont : Continuous g := continuous_fderivDivergence_ball hF
  let Φ : ℝ → ℝ := fun r ↦
    r ^ (n - 1) * ∫ θ : sphere (0 : En) 1, ⟪F (r • (θ : En)), (θ : En)⟫_ℝ ∂σ
  let γ₀ : ℝ → ℝ := fun s ↦ s ^ (n - 1) * ∫ θ : sphere (0 : En) 1, g (s • (θ : En)) ∂σ
  let γ : ℝ → ℝ := fun r ↦ γ₀ (max r 0)
  let Ψ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, γ t
  have hΦ_cont : ContinuousOn Φ (Icc 0 R) :=
    (continuousOn_id.pow (n - 1)).mul (continuousOn_integral_toSphere_inner hF.continuous)
  have hΦ_zero : Φ 0 = 0 := by
    dsimp only [Φ, σ]
    simp only [zero_smul]
    rw [integral_toSphere_inner_const_eq_zero, mul_zero]
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]; intro r
    have hγ₀_B : ContinuousOn γ₀ (Icc 0 (|r| + 1)) :=
      (continuousOn_id.pow (n - 1)).mul (hg_cont.continuousOn.integral_toSphere_smul (μ := volume))
    exact (hγ₀_B.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦
      ⟨le_max_right s 0, max_le hs (by positivity)⟩).continuousAt
        (Iic_mem_nhds (by linarith [le_abs_self r]))
  have hΨ_deriv : ∀ r : ℝ, HasDerivAt Ψ (γ r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable _ _)
      (hγ_cont.stronglyMeasurableAtFilter _ _) hγ_cont.continuousAt
  have hΨ_cont : Continuous Ψ := Differentiable.continuous fun r ↦ (hΨ_deriv r).differentiableAt
  have hkey : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ r, deriv ψ r • (Φ r - Ψ r) = 0 := by
    intro ψ hψ hψs
    obtain ⟨R', _, _, hψs'⟩ := TauCeti.exists_lt_tsupport_subset_Ioo hR hψs
    let ρ : ℝ → ℝ := fun t ↦ ψ (√t) / (√t) ^ 0
    have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_div_sqrt_pow hψ (hψs'.trans Ioo_subset_Ioi_self) 0
    have hρ_eq : ∀ t : ℝ, ρ t = ψ (√t) := fun t ↦ by simp [ρ]
    have hψ_comp : ∀ r : ℝ, 0 < r → ψ r = ρ (r ^ 2) := fun r hr ↦ by
      rw [hρ_eq, Real.sqrt_sq hr.le]
    have hderiv_ψ : ∀ r : ℝ, 0 < r → deriv ψ r = 2 * r * deriv ρ (r ^ 2) := by
      intro r hr
      have hev : ψ =ᶠ[𝓝 r] (ρ ∘ fun s : ℝ ↦ s ^ 2) := eventually_of_mem (Ioi_mem_nhds hr) hψ_comp
      have hd := ((hρ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)
      rw [hev.deriv_eq, hd.deriv]; push_cast; ring
    let G : En → En := fun x ↦ ρ (‖x‖ ^ 2) • F x
    have hG : ContDiff ℝ 1 G := ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).smul hF
    have hGc : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : En) R') ?_
      intro x hx; rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have hsq : R' ≤ √(‖x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg x)]; exact hgt.le
      have h0 : ρ (‖x‖ ^ 2) = 0 := (hρ_eq _).trans
        (image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs' hm).2.not_ge hsq)
      exact hx (by simp [G, h0])
    obtain ⟨hGi, hGz⟩ :=
      integral_fderivDivergence_eq_zero_of_hasCompactSupport_pos hn hG hGc
    have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hGi
    rw [hGz, finrank_euclideanSpace_fin] at hpol
    have hslice : ∀ r ∈ Ioi (0 : ℝ),
        (r ^ (n - 1) • ∫ θ : sphere (0 : En) 1, fderivDivergence G (r • (θ : En)) ∂σ) =
          deriv ψ r * Φ r + ψ r * γ r := by
      intro r hr; rw [mem_Ioi] at hr
      have hpt : ∀ θ : sphere (0 : En) 1, fderivDivergence G (r • (θ : En)) =
          (2 * deriv ρ (r ^ 2) * r) * ⟪F (r • (θ : En)), (θ : En)⟫_ℝ +
            ρ (r ^ 2) * g (r • (θ : En)) := fun θ ↦ by
        have hnorm : ‖r • (θ : En)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.property, mul_one]
        rw [fderivDivergence_radial_smul_gen hρ hF, hnorm, inner_smul_right]; ring
      have : IsFiniteMeasure σ :=
        ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
      have hc_smul : Continuous fun θ : sphere (0 : En) 1 ↦ r • (θ : En) :=
        (continuous_const : Continuous fun _ : sphere (0 : En) 1 ↦ r).smul continuous_subtypeVal
      have hc1 : Continuous fun θ : sphere (0 : En) 1 ↦ ⟪F (r • (θ : En)), (θ : En)⟫_ℝ :=
        (hF.continuous.comp hc_smul).inner (𝕜 := ℝ) continuous_subtypeVal
      have hc2 : Continuous fun θ : sphere (0 : En) 1 ↦ g (r • (θ : En)) := hg_cont.comp hc_smul
      have hi1 : Integrable (fun θ : sphere (0 : En) 1 ↦ ⟪F (r • (θ : En)), (θ : En)⟫_ℝ) σ :=
        hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun θ : sphere (0 : En) 1 ↦ g (r • (θ : En))) σ :=
        hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
        smul_eq_mul, ← hψ_comp r hr, hderiv_ψ r hr]
      simp only [Φ, γ, γ₀, max_eq_left hr.le]; ring
    have hpol' : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ r + ψ r * γ r) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi hslice).symm.trans hpol.symm
    have hsupp_ψ : ∀ r, r ∉ Ioo 0 R → ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs hm)
    have hsupp_dψ : ∀ r, r ∉ Ioo 0 R → deriv ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs (tsupport_deriv_subset hm))
    have hIoi_eq : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ r + ψ r * γ r) =
        ∫ r in (0 : ℝ)..R, (deriv ψ r * Φ r + ψ r * γ r) := by
      rw [intervalIntegral.integral_of_le hR.le, _root_.MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
      intro r ⟨_, hrn⟩; rw [hsupp_ψ r hrn, hsupp_dψ r hrn, zero_mul, zero_mul, add_zero]
    rw [hIoi_eq] at hpol'
    have hiΨ : IntervalIntegrable (fun r ↦ deriv ψ r * Ψ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).mul hΨ_cont).add
        (hψ.continuous.mul hγ_cont)).intervalIntegrable 0 R
    have hibp : ∫ r in (0 : ℝ)..R, (deriv ψ r * Ψ r + ψ r * γ r) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hψ.differentiable (by simp) r).hasDerivAt.mul (hΨ_deriv r)) hiΨ]
      simp only [Pi.mul_apply, hsupp_ψ R (fun h ↦ h.2.ne rfl), hsupp_ψ 0 (fun h ↦ h.1.ne rfl),
        zero_mul, sub_self]
    have hiΦ : IntervalIntegrable (fun r ↦ deriv ψ r * Φ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).continuousOn.mul hΦ_cont).add
        (hψ.continuous.mul hγ_cont).continuousOn).intervalIntegrable_of_Icc hR.le
    have hdiff0R : ∫ r in (0 : ℝ)..R, deriv ψ r * (Φ r - Ψ r) = 0 := by
      have hsub : (fun r ↦ deriv ψ r * (Φ r - Ψ r)) =
          fun r ↦ (deriv ψ r * Φ r + ψ r * γ r) - (deriv ψ r * Ψ r + ψ r * γ r) := by ext r; ring
      rw [hsub, intervalIntegral.integral_sub hiΦ hiΨ, hpol', hibp, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 R) fun r hr ↦ by
      simp [hsupp_dψ r fun hm ↦ hr ⟨hm.1, hm.2.le⟩]]
    simpa [smul_eq_mul, intervalIntegral.integral_of_le hR.le] using hdiff0R
  obtain ⟨c, hc⟩ := (hΦ_cont.sub hΨ_cont.continuousOn |>.mono Ioo_subset_Icc_self
    ).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  have hcl : EqOn (Φ - Ψ) (fun _ ↦ c) (closure (Ioo 0 R)) :=
    hc.of_subset_closure (by rw [closure_Ioo hR.ne]; exact hΦ_cont.sub hΨ_cont.continuousOn)
      continuousOn_const subset_closure subset_rfl
  rw [closure_Ioo hR.ne] at hcl
  have hc0 : c = 0 := by simpa [hΦ_zero, Ψ] using (hcl (left_mem_Icc.mpr hR.le)).symm
  have hR_eq : Φ R = Ψ R := sub_eq_zero.mp ((hcl (right_mem_Icc.mpr hR.le)).trans hc0)
  have hΨR : Ψ R = ∫ x in ball (0 : En) R, g x := by
    have hint_g : IntegrableOn g (ball 0 R) volume :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_g, finrank_euclideanSpace_fin]
    simp only [Ψ, γ, γ₀, intervalIntegral.integral_of_le hR.le,
      _root_.MeasureTheory.integral_Ioc_eq_integral_Ioo, smul_eq_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [max_eq_left hr.1.le]
  have hΦR : Φ R = ∫ x in sphere (0 : En) R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    have hfin : n - 1 = Module.finrank ℝ En - 1 := by rw [finrank_euclideanSpace_fin]
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hR, hfin,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map, ← hfin,
      smul_eq_mul]
    dsimp only [Φ, σ]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hnorm : ‖(0 : En) + R • (θ : En)‖ = R := by
      rw [zero_add, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp θ.property,
          mul_one]
    rw [hnorm, zero_add, inv_smul_smul₀ hR.ne']
  exact hΨR.symm.trans (hR_eq.symm.trans hΦR)

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^n$ ($n \ge 1$, $R > 0$) satisfies
`IsGaussGreenBoundaryDomain` with respect to `ballGaussGreenBundle n x₀ R`. -/
theorem isGaussGreenBoundaryDomain_ball {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsGaussGreenBoundaryDomain (ball x₀ R) (ballGaussGreenBundle n x₀ R) := by
  let En := EuclideanSpace ℝ (Fin n)
  have : Nontrivial En :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hfin_bd : IsFiniteMeasure (ballGaussGreenBundle n x₀ R).boundaryMeasure := by
    refine ⟨?_⟩
    have hfin : n - 1 = Module.finrank ℝ En - 1 := by rw [finrank_euclideanSpace_fin]
    rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ, hfr, hfin,
      TauCeti.euclideanHausdorffMeasure_sphere x₀ hR, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hcompl : (ballGaussGreenBundle n x₀ R).boundaryMeasure (frontier (ball x₀ R))ᶜ = 0 := by
    rw [ballGaussGreenBundle_boundaryMeasure,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self, measure_empty]
  have hmeas_ν : Measurable (ballGaussGreenBundle n x₀ R).outwardNormal := by
    rw [ballGaussGreenBundle_outwardNormal]
    exact (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
  have hunit_ν : ∀ x ∈ frontier (ball x₀ R),
      ‖(ballGaussGreenBundle n x₀ R).outwardNormal x‖ = 1 := by
    intro x hx; rw [hfr, mem_sphere_iff_norm] at hx
    rw [ballGaussGreenBundle_outwardNormal, norm_smul, Real.norm_eq_abs, hx,
      abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ hR.ne']
  refine isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩
  have hint_div : IntegrableOn (fderivDivergence F) (ball x₀ R) volume :=
    ((continuous_fderivDivergence_ball hF).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hint_flux : IntegrableOn (fun x ↦ ⟪F x, (ballGaussGreenBundle n x₀ R).outwardNormal x⟫_ℝ)
      (frontier (ball x₀ R)) (ballGaussGreenBundle n x₀ R).boundaryMeasure := by
    obtain ⟨C, hC⟩ :=
      (isCompact_sphere x₀ R).exists_bound_of_continuousOn hF.continuous.continuousOn
    have hmeas_f : Measurable fun x ↦ ⟪F x, (ballGaussGreenBundle n x₀ R).outwardNormal x⟫_ℝ :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hF.continuous.measurable.prodMk hmeas_ν)
    refine Integrable.mono' (integrable_const C) hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    calc ‖⟪F x, (ballGaussGreenBundle n x₀ R).outwardNormal x⟫_ℝ‖
      _ ≤ ‖F x‖ * ‖(ballGaussGreenBundle n x₀ R).outwardNormal x‖ := norm_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hunit_ν x hx, mul_one]
      _ ≤ C := hC x (hfr ▸ hx)
  refine ⟨hint_div, hint_flux, ?_⟩
  let F₀ : En → En := fun x ↦ F (x₀ + x)
  have hF₀ : ContDiff ℝ 1 F₀ := hF.comp (contDiff_const.add contDiff_id)
  have hdiv_shift : ∀ x : En, fderivDivergence F₀ x = fderivDivergence F (x₀ + x) := fun x ↦ by
    simp only [fderivDivergence_apply, F₀]
    exact Finset.sum_congr rfl fun j _ ↦
      DFunLike.congr_fun (fderiv_comp_add_left (f := fun y : En ↦ F y j) x₀)
        (EuclideanSpace.single j 1)
  have hvol_eq : ∫ y in ball x₀ R, fderivDivergence F y =
      ∫ x in ball 0 R, fderivDivergence F₀ x := by
    have hmp := measurePreserving_add_left (volume : Measure En) x₀
    have hpre : (x₀ + ·) ⁻¹' ball x₀ R = ball 0 R := by rw [preimage_add_ball, sub_self]
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x₀), hpre]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hdiv_shift x).symm
  have hbd_eq : ∫ y in frontier (ball x₀ R),
        ⟪F y, (ballGaussGreenBundle n x₀ R).outwardNormal y⟫_ℝ
          ∂(ballGaussGreenBundle n x₀ R).boundaryMeasure =
      ∫ x in sphere 0 R, ⟪F₀ x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
      hfr, ballGaussGreenBundle_outwardNormal,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) x₀ hR,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hR]
    congr 1; refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u _ ↦ ?_
    simp [F₀, add_sub_cancel_left]
  rw [hvol_eq, hbd_eq]
  exact gaussGreen_ball_zero_gen hn hR hF₀

/-- Smooth compactly supported extension from an open neighborhood of a compact set: if
$K \subseteq W \subseteq E$ with $K$ compact and $W$ open in a finite-dimensional real normed
space $E$, and $f \in C^k(W, F)$, then there exists a compactly supported $g \in C^k(E, F)$ with
$\mathrm{tsupport}\,g \subseteq W$ that agrees with $f$ on an open neighborhood $V \subseteq W$ of
$K$. -/
theorem exists_contDiff_eqOn_nhds_of_isCompact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {f : E → F} (hf : ContDiffOn ℝ k f W) :
    ∃ g : E → F, ContDiff ℝ k g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ EqOn g f V := by
  classical
  have hpoint : ∀ x : K, ∃ φ : E → ℝ, tsupport φ ⊆ W ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
      range φ ⊆ Icc 0 1 ∧ φ x.val = 1 :=
    fun x ↦ exists_contDiff_tsupport_subset (hW.mem_nhds (hKW x.property))
  choose φ hφ_ts hφ_cs hφ_cd hφ_rng hφ_one using hpoint
  let U : K → Set E := fun x ↦ {y : E | (1 / 2 : ℝ) < φ x y}
  have hU_open : ∀ x : K, IsOpen (U x) :=
    fun x ↦ isOpen_lt continuous_const (hφ_cd x).continuous
  have hK_cov : K ⊆ ⋃ x : K, U x := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, by change (1 / 2 : ℝ) < φ ⟨y, hy⟩ y; rw [hφ_one]; norm_num⟩
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover U hU_open hK_cov
  let ψ : E → ℝ := fun y ↦ 1 - ∏ x ∈ s, (1 - φ x y)
  have hprod_cd : ∀ t : Finset K, ContDiff ℝ ∞ (fun y : E ↦ ∏ x ∈ t, (1 - φ x y)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℝ)))
    | @insert a t hat ih =>
      simp_rw [Finset.prod_insert hat]
      exact (contDiff_const.sub (hφ_cd a)).mul ih
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.sub (hprod_cd s)
  have hψ_zero_out : ∀ y, (∀ x ∈ s, y ∉ tsupport (φ x)) → ψ y = 0 := fun y hy ↦ by
    have h0 : ∀ x ∈ s, 1 - φ x y = 1 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hy x hx), sub_zero]
    simp [ψ, Finset.prod_congr rfl h0]
  have hψ_supp_sub : Function.support ψ ⊆ ⋃ x ∈ s, tsupport (φ x) := fun y hy ↦ by
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    exact hy (hψ_zero_out y hnot)
  have htsupp_ψ_sub : tsupport ψ ⊆ ⋃ x ∈ s, tsupport (φ x) :=
    closure_minimal hψ_supp_sub (s.finite_toSet.isClosed_biUnion fun x _ ↦ isClosed_tsupport _)
  have htsupp_ψ_W : tsupport ψ ⊆ W :=
    htsupp_ψ_sub.trans (iUnion₂_subset fun x _ ↦ hφ_ts x)
  have hψ_cs : HasCompactSupport ψ :=
    (s.finite_toSet.isCompact_biUnion fun x _ ↦ hφ_cs x).of_isClosed_subset
      (isClosed_tsupport ψ) htsupp_ψ_sub
  have hψ_pos : ∀ y ∈ K, (1 / 2 : ℝ) < ψ y := fun y hy ↦ by
    have hmem := hs_cov hy
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨x₀, hx₀s, hx₀y⟩ := hmem
    have h01 : ∀ x ∈ s, 0 ≤ 1 - φ x y ∧ 1 - φ x y ≤ 1 := fun x _ ↦ by
      obtain ⟨h0, h1⟩ := hφ_rng x (mem_range_self y)
      exact ⟨by linarith, by linarith⟩
    have hprod_le : ∏ x ∈ s, (1 - φ x y) ≤ 1 - φ x₀ y := by
      rw [← Finset.mul_prod_erase s _ hx₀s]
      have her : ∏ x ∈ s.erase x₀, (1 - φ x y) ≤ 1 := by
        have hle1 : ∀ t : Finset K, (∀ x ∈ t, 0 ≤ 1 - φ x y ∧ 1 - φ x y ≤ 1) →
            ∏ x ∈ t, (1 - φ x y) ≤ 1 := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert a t hat ih =>
            intro ht; rw [Finset.prod_insert hat]
            have ha := ht a (Finset.mem_insert_self a t)
            have ht' := ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)
            exact (mul_le_mul_of_nonneg_left ht' ha.1).trans (by linarith)
        exact hle1 _ fun x hx ↦ h01 x (Finset.mem_of_mem_erase hx)
      exact (mul_le_mul_of_nonneg_left her (h01 x₀ hx₀s).1).trans_eq (mul_one _)
    have hx₀_lt : (1 / 2 : ℝ) < φ x₀ y := hx₀y
    change (1 / 2 : ℝ) < 1 - ∏ x ∈ s, (1 - φ x y)
    linarith
  let b1 : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let χ : E → ℝ := fun y ↦ 1 - b1 (1 - ψ y)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (b1.contDiff.comp (contDiff_const.sub hψ_cd))
  have hχ_zero_of_psi_zero : ∀ y, ψ y = 0 → χ y = 0 := fun y hy ↦ by
    have hb : b1 (1 - ψ y) = 1 := by
      rw [hy, sub_zero]
      exact b1.one_of_mem_closedBall (by simp [mem_closedBall]; norm_num)
    simp [χ, hb]
  have htsupp_χ_sub : tsupport χ ⊆ tsupport ψ :=
    closure_minimal (fun y hy ↦ subset_tsupport ψ fun h0 ↦ hy (hχ_zero_of_psi_zero y h0))
      (isClosed_tsupport ψ)
  have htsupp_χ_W : tsupport χ ⊆ W := htsupp_χ_sub.trans htsupp_ψ_W
  have hχ_cs : HasCompactSupport χ :=
    hψ_cs.of_isClosed_subset (isClosed_tsupport χ) htsupp_χ_sub
  let V : Set E := {y : E | (1 / 2 : ℝ) < ψ y}
  have hV_open : IsOpen V := isOpen_lt continuous_const hψ_cd.continuous
  have hKV : K ⊆ V := hψ_pos
  have hVW : V ⊆ W := fun y hy ↦ by
    have hne : ψ y ≠ 0 := by change (1 / 2 : ℝ) < ψ y at hy; linarith
    exact htsupp_ψ_W (subset_tsupport ψ hne)
  have hχ_one : ∀ y ∈ V, χ y = 1 := fun y hy ↦ by
    have hy' : (1 / 2 : ℝ) < ψ y := hy
    have hψ_le1 : ψ y ≤ 1 := by
      have hnonneg : 0 ≤ ∏ x ∈ s, (1 - φ x y) :=
        Finset.prod_nonneg fun x _ ↦ by linarith [(hφ_rng x (mem_range_self y)).2]
      change 1 - ∏ x ∈ s, (1 - φ x y) ≤ 1
      linarith
    have hdist : (1 / 2 : ℝ) ≤ dist (1 - ψ y) 1 := by
      rw [Real.dist_eq, show (1 - ψ y) - 1 = -ψ y by ring, abs_neg, abs_of_pos (by linarith)]
      linarith [hψ_le1]
    simp [χ, b1.zero_of_le_dist hdist]
  let g : E → F := fun y ↦ χ y • f y
  have htsupp_g : tsupport g ⊆ tsupport χ :=
    closure_minimal (fun y hy ↦ subset_tsupport χ fun h0 ↦ hy (by simp [g, h0]))
      (isClosed_tsupport χ)
  have hg_cd : ContDiff ℝ k g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ_cd.of_le (mod_cast le_top)).contDiffAt.smul
        (hf.contDiffAt (hW.mem_nhds (htsupp_χ_W hy)))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨g, hg_cd, hχ_cs.of_isClosed_subset (isClosed_tsupport g) htsupp_g,
    htsupp_g.trans htsupp_χ_W, V, hV_open, hKV, hVW, fun y hy ↦ by simp [g, hχ_one y hy]⟩

/-- **Arbitrary-dimensional ball Gauss--Green theorem** under minimal boundary continuity:
for $n \ge 1$, $x_0 \in \mathbb{R}^n$, $R > 0$, and every vector field
$F \in C(\overline{B}(x_0, R), \mathbb{R}^n) \cap C^1(B(x_0, R), \mathbb{R}^n)$ with
$\mathrm{div}\,F \in L^1(B(x_0, R))$,
$\int_{B(x_0, R)} \mathrm{div}\,F = \int_{\partial B(x_0, R)} \langle F(y), \|y - x_0\|^{-1}(y -
x_0)\rangle\,d\mathcal{H}^{n-1}_{\mathrm{E}}(y)$. -/
theorem integral_fderivDivergence_ball_eq_sphere {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContinuousOn F (closedBall x₀ R))
    (hF_diff : ContDiffOn ℝ 1 F (ball x₀ R))
    (hdiv_int : IntegrableOn (fderivDivergence F) (ball x₀ R) volume) :
    ∫ x in ball x₀ R, fderivDivergence F x =
      ∫ y in sphere x₀ R, ⟪F y, ‖y - x₀‖⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1] := by
  let En := EuclideanSpace ℝ (Fin n)
  have : Nontrivial En :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hshell : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ x in ball x₀ r, fderivDivergence F x =
        ∫ y in sphere x₀ r, ⟪F y, ‖y - x₀‖⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1] := by
    intro r hr
    obtain ⟨G, hG_cd, -, -, V, hV_open, hKV, -, hGV⟩ :=
      exists_contDiff_eqOn_nhds_of_isCompact (k := 1) (isCompact_closedBall x₀ r) isOpen_ball
        (closedBall_subset_ball hr.2) hF_diff
    have hdiv_eq : EqOn (fderivDivergence G) (fderivDivergence F) (ball x₀ r) := fun y hy ↦ by
      have hev : G =ᶠ[𝓝 y] F :=
        eventually_of_mem (hV_open.mem_nhds (hKV (ball_subset_closedBall hy))) hGV
      simp only [fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hevj : (fun z ↦ G z j) =ᶠ[𝓝 y] fun z ↦ F z j := hev.mono fun z hz ↦ congrArg (· j) hz
      rw [hevj.fderiv_eq]
    have hgg := ((isGaussGreenBoundaryDomain_iff.mp
      (isGaussGreenBoundaryDomain_ball hn x₀ hr.1)).2.2.2.2.2.2.2 G hG_cd).2.2
    rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
      frontier_ball x₀ hr.1.ne', ballGaussGreenBundle_outwardNormal] at hgg
    rw [← setIntegral_congr_fun measurableSet_ball hdiv_eq, hgg]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      dsimp only; rw [hGV (hKV (sphere_subset_closedBall hy))]
  have hlim_lhs : Tendsto (fun r : ℝ ↦ ∫ x in ball x₀ r, fderivDivergence F x)
      (𝓝[<] R) (𝓝 (∫ x in ball x₀ R, fderivDivergence F x)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (ball x₀ R)) (l := 𝓝[<] R)
      (F := fun r : ℝ ↦ (ball x₀ r).indicator (fderivDivergence F))
      (f := fderivDivergence F)
      (bound := fun x ↦ ‖fderivDivergence F x‖)
      (Eventually.of_forall fun r ↦ hdiv_int.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ ball x₀ r <;> simp [hx])
      hdiv_int.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hlt : dist x x₀ < R := mem_ball.mp hx
        refine (tendsto_const_nhds (f := 𝓝[<] R) (x := fderivDivergence F x)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
        exact (indicator_of_mem (mem_ball.mpr hr.1) _).symm)
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right
      (ball_subset_ball hr.2.le)]
  have hlim_rhs : Tendsto
      (fun r : ℝ ↦ ∫ y in sphere x₀ r, ⟪F y, ‖y - x₀‖⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1])
      (𝓝[<] R) (𝓝 (∫ y in sphere x₀ R, ⟪F y, ‖y - x₀‖⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1])) := by
    have : IsFiniteMeasure ((μHE[n - 1] : Measure En).restrict (sphere (0 : En) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ,
            TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
              (by rw [finrank_euclideanSpace_fin]; omega)]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨CF, hCF⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hF_cont
    have hsphere_int : ∀ r : ℝ, 0 < r →
        (∫ y in sphere x₀ r, ⟪F y, ‖y - x₀‖⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1]) =
          r ^ (n - 1) * ∫ u in sphere (0 : En) 1, ⟪F (x₀ + r • u), u⟫_ℝ ∂μHE[n - 1] := by
      intro r hr
      rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) x₀ hr, smul_eq_mul]
      congr 1
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u hu ↦ ?_
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hnorm : ‖(x₀ + r • u) - x₀‖ = r := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
      rw [hnorm, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    have hunit_lim : Tendsto
        (fun r : ℝ ↦ ∫ u in sphere (0 : En) 1, ⟪F (x₀ + r • u), u⟫_ℝ ∂μHE[n - 1])
        (𝓝[<] R) (𝓝 (∫ u in sphere (0 : En) 1, ⟪F (x₀ + R • u), u⟫_ℝ ∂μHE[n - 1])) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max CF 0)
        (by
          filter_upwards [Ioo_mem_nhdsLT hR] with r hr
          have hc_emb : ContinuousOn (fun u : En ↦ x₀ + r • u) (sphere 0 1) :=
            (continuous_const.add (continuous_const_smul r)).continuousOn
          have hmaps : MapsTo (fun u : En ↦ x₀ + r • u) (sphere 0 1) (closedBall x₀ R) := by
            intro u hu
            rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.1.le,
              mem_sphere_zero_iff_norm.mp hu, mul_one]
            exact hr.2.le
          exact ((hF_cont.comp hc_emb hmaps).inner (𝕜 := ℝ) continuousOn_id).aestronglyMeasurable
            isClosed_sphere.measurableSet)
        (by
          filter_upwards [Ioo_mem_nhdsLT hR] with r hr
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
          have hmem : x₀ + r • u ∈ closedBall x₀ R := by
            rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.1.le,
              mem_sphere_zero_iff_norm.mp hu, mul_one]
            exact hr.2.le
          calc ‖⟪F (x₀ + r • u), u⟫_ℝ‖
            _ ≤ ‖F (x₀ + r • u)‖ * ‖u‖ := norm_inner_le_norm _ _
            _ = ‖F (x₀ + r • u)‖ := by rw [mem_sphere_zero_iff_norm.mp hu, mul_one]
            _ ≤ max CF 0 := (hCF _ hmem).trans (le_max_left _ _))
        (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
          have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
          have hmemR : x₀ + R • u ∈ closedBall x₀ R := by
            rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hR.le, hu1,
              mul_one]
          have hmaps : ∀ᶠ r in 𝓝[<] R, x₀ + r • u ∈ closedBall x₀ R := by
            filter_upwards [Ioo_mem_nhdsLT hR] with r hr
            rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.1.le, hu1,
              mul_one]
            exact hr.2.le
          have harg : Tendsto (fun r : ℝ ↦ x₀ + r • u) (𝓝[<] R)
              (𝓝[closedBall x₀ R] (x₀ + R • u)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((tendsto_const_nhds (x := x₀)).add
                ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 R) (𝓝 R))).smul
                  tendsto_const_nhds)) hmaps
          exact ((hF_cont _ hmemR).tendsto.comp harg).inner tendsto_const_nhds)
    have hmul_lim := ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 R) (𝓝 R))).pow (n - 1)).mul hunit_lim
    rw [← hsphere_int R hR] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact (hsphere_int r hr.1).symm
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (eventually_of_mem (Ioo_mem_nhdsLT hR) fun r hr ↦ (hshell r hr).symm))

end BallGaussGreen

/-! ### Vector-Valued Divergence and Excised-Ball Gauss--Green Theorems -/

section VectorValuedDivergence

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Vector-valued $C^1$ divergence theorem on any Gauss--Green boundary domain: for a
finite-dimensional real normed space $V$ and $C^1$ fields $G_j : \mathbb{R}^n \to V$,
$\int_\Omega \sum_j \partial_j G_j = \int_{\partial\Omega} \sum_j \nu_j G_j \, d\sigma$. -/
theorem integral_sum_fderiv_single_eq_boundary_integral
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {G : Fin n → EuclideanSpace ℝ (Fin n) → V} (hG : ∀ j : Fin n, ContDiff ℝ 1 (G j)) :
    IntegrableOn (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) Ω volume ∧
    IntegrableOn (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y)
      (frontier Ω) D.boundaryMeasure ∧
    (∫ y in Ω, (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))) =
      ∫ y in frontier Ω, (∑ j : Fin n, D.outwardNormal y j • G j y) ∂D.boundaryMeasure := by
  classical
  let e := Module.finBasis ℝ V
  let d := Module.finrank ℝ V
  have hD' := isGaussGreenBoundaryDomain_iff.mp hD
  let coordL : Fin d → (V →L[ℝ] ℝ) := fun i ↦ (e.coord i).toContinuousLinearMap
  let F : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i y ↦ WithLp.toLp 2 fun j ↦ coordL i (G j y)
  have hF_cd : ∀ i : Fin d, ContDiff ℝ 1 (F i) := fun i ↦ by
    have hpi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ fun j : Fin n ↦ coordL i (G j y)) :=
      contDiff_pi.mpr fun j ↦ (coordL i).contDiff.comp (hG j)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hpi
  have hF_gg : ∀ i : Fin d,
      IntegrableOn (fderivDivergence (F i)) Ω volume ∧
      IntegrableOn (fun y ↦ ⟪F i y, D.outwardNormal y⟫_ℝ) (frontier Ω) D.boundaryMeasure ∧
      ∫ y in Ω, fderivDivergence (F i) y =
        ∫ y in frontier Ω, ⟪F i y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure :=
    fun i ↦ hD'.2.2.2.2.2.2.2 (F i) (hF_cd i)
  have hdiv_coord : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin n)),
      coordL i (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) =
        fderivDivergence (F i) y := by
    intro i y
    rw [map_sum, fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp : HasFDerivAt (fun z ↦ coordL i (G j z))
        ((coordL i).comp (fderiv ℝ (G j) y)) y :=
      (coordL i).hasFDerivAt.comp y ((hG j).differentiable one_ne_zero y).hasFDerivAt
    have hfun : (fun z ↦ F i z j) = fun z ↦ coordL i (G j z) := rfl
    rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hflux_coord : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin n)),
      coordL i (∑ j : Fin n, D.outwardNormal y j • G j y) = ⟪F i y, D.outwardNormal y⟫_ℝ := by
    intro i y
    simp only [map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      F]
  have hdiv_recon : (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) =
      fun y ↦ ∑ i : Fin d, fderivDivergence (F i) y • e i := by
    ext y
    rw [← e.sum_repr (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (coordL i (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))) • e i = _
    rw [hdiv_coord i y]
  have hflux_recon : (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y) =
      fun y ↦ ∑ i : Fin d, ⟪F i y, D.outwardNormal y⟫_ℝ • e i := by
    ext y
    rw [← e.sum_repr (∑ j : Fin n, D.outwardNormal y j • G j y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (coordL i (∑ j : Fin n, D.outwardNormal y j • G j y)) • e i = _
    rw [hflux_coord i y]
  have hint_div_i : ∀ i : Fin d,
      IntegrableOn (fun y ↦ fderivDivergence (F i) y • e i) Ω volume :=
    fun i ↦ (hF_gg i).1.smul_const (e i)
  have hint_flux_i : ∀ i : Fin d,
      IntegrableOn (fun y ↦ ⟪F i y, D.outwardNormal y⟫_ℝ • e i) (frontier Ω) D.boundaryMeasure :=
    fun i ↦ (hF_gg i).2.1.smul_const (e i)
  have hint_div : IntegrableOn
      (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) Ω volume := by
    rw [hdiv_recon]
    exact integrable_finsetSum _ fun i _ ↦ hint_div_i i
  have hint_flux : IntegrableOn (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y)
      (frontier Ω) D.boundaryMeasure := by
    rw [hflux_recon]
    exact integrable_finsetSum _ fun i _ ↦ hint_flux_i i
  refine ⟨hint_div, hint_flux, ?_⟩
  rw [hdiv_recon, hflux_recon, integral_finsetSum _ fun i _ ↦ hint_div_i i,
    integral_finsetSum _ fun i _ ↦ hint_flux_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const, integral_smul_const, (hF_gg i).2.2]

/-- Local-neighborhood vector-valued $C^1$ divergence theorem on a bounded measurable Gauss--Green
domain $\Omega \subset \mathbb{R}^n$: if $W \supseteq \overline{\Omega}$ is open and
$G_j \in C^1(W, V)$, then $\int_\Omega \sum_j \partial_j G_j = \int_{\partial\Omega} \sum_j \nu_j
G_j \, d\sigma$. -/
theorem integral_sum_fderiv_single_eq_boundary_integral_of_contDiffOn
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
    {G : Fin n → EuclideanSpace ℝ (Fin n) → V} (hG : ∀ j : Fin n, ContDiffOn ℝ 1 (G j) W) :
    IntegrableOn (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) Ω volume ∧
    IntegrableOn (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y)
      (frontier Ω) D.boundaryMeasure ∧
    (∫ y in Ω, (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))) =
      ∫ y in frontier Ω, (∑ j : Fin n, D.outwardNormal y j • G j y) ∂D.boundaryMeasure := by
  have hpi : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ fun j : Fin n ↦ G j y) W :=
    contDiffOn_pi.mpr hG
  obtain ⟨Gext, hGext_cd, -, -, U, hU_open, hclU, -, hGext_eq⟩ :=
    exists_contDiff_eqOn_nhds_of_isCompact hΩb.isCompact_closure hW hΩW hpi
  let Gtilde : Fin n → EuclideanSpace ℝ (Fin n) → V := fun j y ↦ Gext y j
  have hGtilde_cd : ∀ j : Fin n, ContDiff ℝ 1 (Gtilde j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ V) j).contDiff.comp hGext_cd
  obtain ⟨hi_div, hi_flux, heq⟩ := integral_sum_fderiv_single_eq_boundary_integral hD hGtilde_cd
  have hdiv_eq : EqOn (fun y ↦ ∑ j : Fin n, fderiv ℝ (Gtilde j) y (EuclideanSpace.single j 1))
      (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) Ω := fun y hy ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : Gtilde j =ᶠ[𝓝 y] G j := by
      filter_upwards [hU_open.mem_nhds (hclU (subset_closure hy))] with z hz
      exact congrFun (hGext_eq hz) j
    rw [hev.fderiv_eq]
  have hflux_eq : EqOn (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • Gtilde j y)
      (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y) (frontier Ω) := fun y hy ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Gtilde]
    rw [congrFun (hGext_eq (hclU (frontier_subset_closure hy))) j]
  refine ⟨hi_div.congr_fun hdiv_eq hΩm,
    hi_flux.congr_fun hflux_eq isClosed_frontier.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hΩm hdiv_eq,
    ← setIntegral_congr_fun isClosed_frontier.measurableSet hflux_eq, heq]

/-- Excised-ball $C^1$ divergence theorem: if $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) is a
bounded open Gauss--Green domain containing $\overline{B(x, \varepsilon)}$ ($\varepsilon > 0$),
$W \supseteq \overline{\Omega}$ is open, and $G_j \in C^1(W \setminus \{x\}, V)$ into a
finite-dimensional real normed space $V$, then the divergence integral over
$\Omega \setminus B(x, \varepsilon)$ equals the outer boundary flux minus the inner spherical flux
over $S(x, \varepsilon)$. -/
theorem integral_sum_fderiv_single_sdiff_ball (hn : 1 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) (hsub : closedBall x ε ⊆ Ω)
    {G : Fin n → EuclideanSpace ℝ (Fin n) → V}
    (hG : ∀ j : Fin n, ∀ y ∈ W, y ≠ x → ContDiffAt ℝ 1 (G j) y) :
    IntegrableOn (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))
      (Ω \ ball x ε) volume ∧
    IntegrableOn (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y)
      (frontier Ω) D.boundaryMeasure ∧
    IntegrableOn (fun y ↦ ∑ j : Fin n, (‖y - x‖⁻¹ * (y j - x j)) • G j y)
      (sphere x ε) μHE[n - 1] ∧
    (∫ y in Ω \ ball x ε, (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))) =
      (∫ y in frontier Ω, (∑ j : Fin n, D.outwardNormal y j • G j y) ∂D.boundaryMeasure) -
        (∫ y in sphere x ε, (∑ j : Fin n, (‖y - x‖⁻¹ * (y j - x j)) • G j y) ∂μHE[n - 1]) := by
  let En := EuclideanSpace ℝ (Fin n)
  let b : ContDiffBump x := ⟨ε / 3, 2 * ε / 3, by linarith, by linarith⟩
  let Gtilde : Fin n → En → V := fun j y ↦ (1 - b y) • G j y
  have hGtilde_cdOn : ∀ j : Fin n, ContDiffOn ℝ 1 (Gtilde j) W := fun j y hyW ↦ by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hy : y = x
    · subst hy
      have hev : Gtilde j =ᶠ[𝓝 y] fun _ ↦ (0 : V) := by
        filter_upwards [b.eventuallyEq_one] with z hz
        have hz' : b z = 1 := hz
        simp [Gtilde, hz']
      exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq hev
    · exact (contDiffAt_const.sub b.contDiffAt).smul (hG j y hyW hy)
  have hGtilde_eq_of_ge : ∀ (j : Fin n) {y : En}, 2 * ε / 3 ≤ dist y x → Gtilde j y = G j y := by
    intro j y hy
    have hb0 : b y = 0 := b.zero_of_le_dist hy
    simp [Gtilde, hb0]
  have hGtilde_ev_eq : ∀ (j : Fin n) {y : En}, 2 * ε / 3 < dist y x → Gtilde j =ᶠ[𝓝 y] G j := by
    intro j y hy
    have hmem : {z : En | 2 * ε / 3 < dist z x} ∈ 𝓝 y :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hy
    filter_upwards [hmem] with z hz
    exact hGtilde_eq_of_ge j (le_of_lt hz)
  have hfderiv_eq : ∀ {y : En}, 2 * ε / 3 < dist y x →
      (∑ j : Fin n, fderiv ℝ (Gtilde j) y (EuclideanSpace.single j 1)) =
        (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1)) := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hGtilde_ev_eq j hy).fderiv_eq]
  have hfr_dist : ∀ y ∈ frontier Ω, ε ≤ dist y x := by
    intro y hy
    by_contra! hlt
    exact hy.2 (hΩ.interior_eq.symm ▸ hsub (le_of_lt hlt))
  have hfr_eq : ∀ y ∈ frontier Ω,
      (∑ j : Fin n, D.outwardNormal y j • Gtilde j y) =
        (∑ j : Fin n, D.outwardNormal y j • G j y) := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hGtilde_eq_of_ge j (by linarith [hfr_dist y hy])]
  have hsphere_eq : ∀ y ∈ sphere x ε,
      (∑ j : Fin n, (ballGaussGreenBundle n x ε).outwardNormal y j • Gtilde j y) =
        (∑ j : Fin n, (‖y - x‖⁻¹ * (y j - x j)) • G j y) := by
    intro y hy
    have hdist : dist y x = ε := mem_sphere.mp hy
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hGtilde_eq_of_ge j (by linarith), ballGaussGreenBundle_outwardNormal]
    simp [PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hiΩ_div, hiΩ_bd, hΩ_eq⟩ :=
    integral_sum_fderiv_single_eq_boundary_integral_of_contDiffOn hΩ.measurableSet hΩb hW hΩW hD
      hGtilde_cdOn
  have hB := isGaussGreenBoundaryDomain_ball hn x hε
  obtain ⟨-, hiB_bd, hB_eq⟩ :=
    integral_sum_fderiv_single_eq_boundary_integral_of_contDiffOn measurableSet_ball isBounded_ball
      hW ((closure_ball_subset_closedBall.trans hsub).trans (subset_closure.trans hΩW)) hB
      hGtilde_cdOn
  have hfrB : frontier (ball x ε) = sphere x ε := frontier_ball x hε.ne'
  have hdiv_sdiff_tilde : IntegrableOn
      (fun y ↦ ∑ j : Fin n, fderiv ℝ (Gtilde j) y (EuclideanSpace.single j 1))
      (Ω \ ball x ε) volume := hiΩ_div.mono_set sdiff_subset
  have hdiv_sdiff : IntegrableOn
      (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))
      (Ω \ ball x ε) volume := by
    refine hdiv_sdiff_tilde.congr_fun (fun y hy ↦ ?_) (hΩ.measurableSet.diff measurableSet_ball)
    have hge : ε ≤ dist y x := not_lt.mp (mem_ball.not.mp hy.2)
    exact hfderiv_eq (by linarith)
  have hbd_Ω : IntegrableOn (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y)
      (frontier Ω) D.boundaryMeasure :=
    hiΩ_bd.congr_fun hfr_eq isClosed_frontier.measurableSet
  have hbd_B : IntegrableOn (fun y ↦ ∑ j : Fin n, (‖y - x‖⁻¹ * (y j - x j)) • G j y)
      (sphere x ε) μHE[n - 1] := by
    rw [IntegrableOn]
    have hiB_bd' : IntegrableOn
        (fun y ↦ ∑ j : Fin n, (ballGaussGreenBundle n x ε).outwardNormal y j • Gtilde j y)
        (sphere x ε) μHE[n - 1] := by
      simpa only [IntegrableOn, ballGaussGreenBundle_boundaryMeasure,
        Measure.restrict_restrict_of_subset subset_rfl, hfrB] using hiB_bd
    exact hiB_bd'.congr_fun hsphere_eq isClosed_sphere.measurableSet
  refine ⟨hdiv_sdiff, hbd_Ω, hbd_B, ?_⟩
  have hvol_sdiff :
      (∫ y in Ω \ ball x ε, (∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))) =
        (∫ y in Ω, (∑ j : Fin n, fderiv ℝ (Gtilde j) y (EuclideanSpace.single j 1))) -
          (∫ y in ball x ε, (∑ j : Fin n, fderiv ℝ (Gtilde j) y (EuclideanSpace.single j 1))) := by
    rw [← setIntegral_sdiff measurableSet_ball hiΩ_div (ball_subset_closedBall.trans hsub)]
    refine setIntegral_congr_fun (hΩ.measurableSet.diff measurableSet_ball) fun y hy ↦ ?_
    have hge : ε ≤ dist y x := not_lt.mp (mem_ball.not.mp hy.2)
    exact (hfderiv_eq (by linarith)).symm
  have hbd_Ω_eq :
      (∫ y in frontier Ω, (∑ j : Fin n, D.outwardNormal y j • Gtilde j y) ∂D.boundaryMeasure) =
        ∫ y in frontier Ω, (∑ j : Fin n, D.outwardNormal y j • G j y) ∂D.boundaryMeasure :=
    setIntegral_congr_fun isClosed_frontier.measurableSet hfr_eq
  have hbd_B_eq :
      (∫ y in frontier (ball x ε),
          (∑ j : Fin n, (ballGaussGreenBundle n x ε).outwardNormal y j • Gtilde j y)
          ∂(ballGaussGreenBundle n x ε).boundaryMeasure) =
        ∫ y in sphere x ε, (∑ j : Fin n, (‖y - x‖⁻¹ * (y j - x j)) • G j y) ∂μHE[n - 1] := by
    rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl, hfrB]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet hsphere_eq
  rw [hvol_sdiff, hΩ_eq, hB_eq, hbd_Ω_eq, hbd_B_eq]

end VectorValuedDivergence

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- One-dimensional positive witness: the open interval $B(x_0, R) \subset \mathbb{R}^1$ ($R > 0$)
satisfies `IsGaussGreenBoundaryDomain` with respect to `ballGaussGreenBundle 1 x₀ R`. -/
theorem isGaussGreenBoundaryDomain_ball_one (x₀ : EuclideanSpace ℝ (Fin 1)) {R : ℝ} (hR : 0 < R) :
    IsGaussGreenBoundaryDomain (ball x₀ R) (ballGaussGreenBundle 1 x₀ R) :=
  isGaussGreenBoundaryDomain_ball le_rfl x₀ hR

/-- Negative witness for `IsGaussGreenBoundaryDomain` in every positive dimension $n \ge 1$:
equipping $B(0, 1) \subset \mathbb{R}^n$ with the zero normal vector field fails the unit-normal
condition on $\partial B(0, 1)$. -/
theorem not_isGaussGreenBoundaryDomain_zero_normal_of_pos {n : ℕ} (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n))) :
    ¬ IsGaussGreenBoundaryDomain (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      ⟨ball 0 1, frontier (ball 0 1), volume, σ, 0⟩ := by
  intro h
  have hunit := (isGaussGreenBoundaryDomain_iff.mp h).2.2.2.2.2.2.1
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : e₀ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]
    simp [e₀, PiLp.norm_single]
  have h1 := hunit e₀ he₀
  simp at h1

end Witnesses

end PaperLib.MeasureTheory

end
