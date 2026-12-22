/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.Riemannian.SecondVariation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Busemann Functions, Asymptotic Rays, and Smooth Upper Support Functions

Metric and differential-geometric infrastructure for Busemann functions along rays and geodesic
lines in complete Riemannian manifolds with nonnegative Ricci curvature:

* Metric properties of `busemannFun γ x = lim_{t → ∞} (dist x (γ t) - t)`: existence of the limit
  as an infimum over `[0, ∞)`, 1-Lipschitz regularity, exact values along a geodesic line, and
  nonnegativity of the sum of opposite Busemann functions `b₊ + b₋ ≥ 0`.
* Existence of an asymptotic unit-speed geodesic ray `σ` from every point `p` satisfying
  `busemannFun γ (σ t) = busemannFun γ p - t` for all `t ≥ 0`.
* Hessian along a geodesic as the second derivative `d²/ds²|_{s = 0} (f ∘ γ)`.
* Cut-locus-free smooth upper support functions for `busemannFun γ` near every point `p`, built
  from the energy of parallel-transported exponential variations along an asymptotic ray `σ`,
  yielding `Δ g_r (p) ≤ (dim M) / r` whenever `Ric ≥ 0`.

## Main declarations
* `TauCeti.busemannFun`, `TauCeti.tendsto_sub_busemannFun`, `TauCeti.lipschitzWith_busemannFun`,
  `TauCeti.busemannFun_apply_line`, `TauCeti.busemannFun_add_reverse_nonneg`,
  `TauCeti.busemannFun_add_reverse_apply`: metric API for Busemann functions.
* `TauCeti.exists_asymptoticRay`: existence of an asymptotic geodesic ray from every point `p`.
* `TauCeti.Manifold.hasDerivAt_deriv_comp_geodesic_eq_hessian`: second derivative of a `C²`
  function along a geodesic equals its Riemannian Hessian.
* `TauCeti.exists_smooth_upperBarrier_busemannFun`: smooth upper support function for
  `busemannFun` at any point `p` with Laplacian bounded above by `(finrank ℝ E) / r` under
  `Ric ≥ 0`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Busemann functions in metric spaces -/

section MetricBusemann

variable {M : Type*} [PseudoMetricSpace M]

/-- The **Busemann function** of a curve `γ : ℝ → M`, defined as the infimum over `t ≥ 0` of
`dist x (γ t) - t`. Whenever `γ` is an isometric embedding on `[0, ∞)`, this equals the monotone
limit `lim_{t → ∞} (dist x (γ t) - t)`. -/
def busemannFun (γ : ℝ → M) (x : M) : ℝ :=
  sInf ((fun t : ℝ ↦ dist x (γ t) - t) '' Ici 0)

/-- Along a ray `γ` (isometric on `[0, ∞)`), `t ↦ dist x (γ t) - t` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_dist_sub_of_ray {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) (x : M) :
    AntitoneOn (fun t : ℝ ↦ dist x (γ t) - t) (Ici 0) := by
  intro s hs t ht hst
  have hdist : dist (γ s) (γ t) = t - s := by
    rw [hγ s t hs ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith [dist_triangle x (γ s) (γ t)]

/-- Along a ray `γ`, `t ↦ dist x (γ t) - t` is bounded below on `[0, ∞)` by
`-dist x (γ 0)`. -/
theorem neg_dist_le_dist_sub_of_ray {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|)
    (x : M) {t : ℝ} (ht : 0 ≤ t) :
    -dist x (γ 0) ≤ dist x (γ t) - t := by
  have h0t : dist (γ 0) (γ t) = t := by
    rw [hγ 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]
  have htri : dist (γ 0) (γ t) ≤ dist (γ 0) x + dist x (γ t) := dist_triangle _ _ _
  rw [dist_comm (γ 0) x, h0t] at htri
  linarith

/-- For a ray `γ`, the Busemann function `busemannFun γ x` is bounded above by `dist x (γ t) - t`
for every `t ≥ 0`. -/
theorem busemannFun_le_dist_sub {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|)
    (x : M) {t : ℝ} (ht : 0 ≤ t) :
    busemannFun γ x ≤ dist x (γ t) - t := by
  refine csInf_le ⟨-dist x (γ 0), ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact neg_dist_le_dist_sub_of_ray hγ x hs

/-- For a ray `γ`, `dist x (γ t) - t` tends to `busemannFun γ x` as `t → ∞`. -/
theorem tendsto_sub_busemannFun {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) (x : M) :
    Tendsto (fun t : ℝ ↦ dist x (γ t) - t) atTop (𝓝 (busemannFun γ x)) := by
  set S := (fun t : ℝ ↦ dist x (γ t) - t) '' Ici 0
  have hne : S.Nonempty := ⟨dist x (γ 0) - 0, 0, le_rfl, rfl⟩
  have hbdd : BddBelow S :=
    ⟨-dist x (γ 0), by rintro _ ⟨s, hs, rfl⟩; exact neg_dist_le_dist_sub_of_ray hγ x hs⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (busemannFun γ x) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hle : busemannFun γ x ≤ dist x (γ t) - t :=
    busemannFun_le_dist_sub hγ x (ht₀.trans ht)
  have hanti : dist x (γ t) - t ≤ dist x (γ t₀) - t₀ :=
    antitoneOn_dist_sub_of_ray hγ x ht₀ (ht₀.trans ht) ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

/-- The Busemann function of a ray is 1-Lipschitz:
`|busemannFun γ x - busemannFun γ y| ≤ dist x y`. -/
theorem abs_busemannFun_sub_le {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) (x y : M) :
    |busemannFun γ x - busemannFun γ y| ≤ dist x y := by
  have hlim : Tendsto (fun t : ℝ ↦ |(dist x (γ t) - t) - (dist y (γ t) - t)|) atTop
      (𝓝 |busemannFun γ x - busemannFun γ y|) :=
    ((tendsto_sub_busemannFun hγ x).sub (tendsto_sub_busemannFun hγ y)).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun t ↦ ?_)
  have hsub : (dist x (γ t) - t) - (dist y (γ t) - t) = dist x (γ t) - dist y (γ t) := by ring
  rw [hsub]
  exact abs_dist_sub_le x y (γ t)

/-- The Busemann function of a ray is 1-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_busemannFun {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) :
    LipschitzWith 1 (busemannFun γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_busemannFun_sub_le hγ x y

/-- The Busemann function of a ray is continuous. -/
theorem continuous_busemannFun {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) :
    Continuous (busemannFun γ) :=
  (lipschitzWith_busemannFun hγ).continuous

/-- Along a geodesic line `γ` (`∀ s t, dist (γ s) (γ t) = |s - t|`), the Busemann function
satisfies `busemannFun γ (γ s) = -s`. -/
theorem busemannFun_apply_line {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) (s : ℝ) :
    busemannFun γ (γ s) = -s := by
  have hray : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → dist (γ u) (γ v) = |u - v| :=
    fun u v _ _ ↦ hγ u v
  have hev : (fun t : ℝ ↦ dist (γ s) (γ t) - t) =ᶠ[atTop] fun _ ↦ -s := by
    filter_upwards [eventually_ge_atTop (max 0 s)] with t ht
    have hst : s ≤ t := (le_max_right 0 s).trans ht
    rw [hγ s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    ring
  exact tendsto_nhds_unique (tendsto_sub_busemannFun hray (γ s))
    (tendsto_const_nhds.congr' hev.symm)

/-- For a geodesic line `γ`, the sum of the two opposite Busemann functions is nonnegative
everywhere: `0 ≤ busemannFun γ x + busemannFun (fun t ↦ γ (-t)) x`. -/
theorem busemannFun_add_reverse_nonneg {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) (x : M) :
    0 ≤ busemannFun γ x + busemannFun (fun t ↦ γ (-t)) x := by
  have hγ_ray : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → dist (γ u) (γ v) = |u - v| :=
    fun u v _ _ ↦ hγ u v
  have hγ_rev : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → dist (γ (-u)) (γ (-v)) = |u - v| :=
    fun u v _ _ ↦ by
      rw [hγ (-u) (-v), show -u - -v = -(u - v) by ring, abs_neg]
  have hlim : Tendsto (fun t : ℝ ↦ (dist x (γ t) - t) + (dist x (γ (-t)) - t)) atTop
      (𝓝 (busemannFun γ x + busemannFun (fun t ↦ γ (-t)) x)) :=
    (tendsto_sub_busemannFun hγ_ray x).add (tendsto_sub_busemannFun hγ_rev x)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h2t : dist (γ t) (γ (-t)) = 2 * t := by
    rw [hγ t (-t), show t - -t = 2 * t by ring, abs_of_nonneg (by linarith)]
  have htri : dist (γ t) (γ (-t)) ≤ dist (γ t) x + dist x (γ (-t)) := dist_triangle _ _ _
  rw [dist_comm (γ t) x, h2t] at htri
  linarith

/-- Along the geodesic line `γ`, the sum of the two opposite Busemann functions vanishes. -/
theorem busemannFun_add_reverse_apply {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) (s : ℝ) :
    busemannFun γ (γ s) + busemannFun (fun t ↦ γ (-t)) (γ s) = 0 := by
  have hrev : ∀ u v : ℝ, dist (γ (-u)) (γ (-v)) = |u - v| := fun u v ↦ by
    rw [hγ (-u) (-v), show -u - -v = -(u - v) by ring, abs_neg]
  have h1 : busemannFun γ (γ s) = -s := busemannFun_apply_line hγ s
  have h2 : busemannFun (fun t ↦ γ (-t)) (γ s) = s := by
    simpa only [neg_neg] using busemannFun_apply_line hrev (-s)
  linarith

end MetricBusemann

/-! ### 2. Asymptotic rays from every point -/

section AsymptoticRay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Existence of an asymptotic geodesic ray.** In a complete Riemannian manifold, for any ray
`γ : ℝ → M` (isometric on `[0, ∞)`) and any base point `p : M`, there exists a unit tangent
vector `u : TangentSpace I p` such that the all-time geodesic `σ t = riemannianExp I M p (t • u)`
satisfies `busemannFun γ (σ t) = busemannFun γ p - t` for every `t ≥ 0`, and hence
`busemannFun γ x ≤ busemannFun γ p - r + dist x (σ r)` for every `x : M` and `r ≥ 0`. -/
theorem exists_asymptoticRay [CompleteSpace M] {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) (p : M) :
    ∃ u : TangentSpace I p, ‖u‖ = 1 ∧
      let σ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
      IsGeodesicCurve I σ ∧
      σ 0 = p ∧
      curveVelocity I σ 0 = u ∧
      (∀ t : ℝ, ‖curveVelocity I σ t‖ = 1) ∧
      (∀ t : ℝ, 0 ≤ t → busemannFun γ (σ t) = busemannFun γ p - t) ∧
      (∀ (x : M) (r : ℝ), 0 ≤ r →
        busemannFun γ x ≤ busemannFun γ p - r + dist x (σ r)) := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (dist p (γ 0) + 1)
  have hdist_pos : ∀ k : ℕ, 1 ≤ dist p (γ ((k + N₀ : ℕ) : ℝ)) := fun k ↦ by
    have h0 : dist (γ 0) (γ ((k + N₀ : ℕ) : ℝ)) = (k : ℝ) + (N₀ : ℝ) := by
      rw [hγ 0 _ le_rfl (Nat.cast_nonneg _), zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add]
    have htri : dist (γ 0) (γ ((k + N₀ : ℕ) : ℝ)) ≤
        dist (γ 0) p + dist p (γ ((k + N₀ : ℕ) : ℝ)) :=
      dist_triangle _ _ _
    rw [dist_comm (γ 0) p, h0] at htri
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hmin : ∀ k : ℕ, ∃ v : TangentSpace I p,
      riemannianExp I M p v = γ ((k + N₀ : ℕ) : ℝ) ∧
        ‖v‖ = dist p (γ ((k + N₀ : ℕ) : ℝ)) :=
    fun k ↦ exists_riemannianExp_eq_and_norm_eq_dist hexp_univ (γ ((k + N₀ : ℕ) : ℝ))
  let v : ℕ → TangentSpace I p := fun k ↦ (hmin k).choose
  have hv_exp : ∀ k, riemannianExp I M p (v k) = γ ((k + N₀ : ℕ) : ℝ) :=
    fun k ↦ (hmin k).choose_spec.1
  have hv_norm : ∀ k, ‖v k‖ = dist p (γ ((k + N₀ : ℕ) : ℝ)) :=
    fun k ↦ (hmin k).choose_spec.2
  have hv_pos : ∀ k, 0 < ‖v k‖ := fun k ↦ by linarith [hv_norm k, hdist_pos k]
  let uSeq : ℕ → TangentSpace I p := fun k ↦ ‖v k‖⁻¹ • v k
  have huSeq_mem : ∀ k, uSeq k ∈ sphere (0 : TangentSpace I p) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hv_pos k), inv_mul_cancel₀ (hv_pos k).ne']
  obtain ⟨u, hu_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : TangentSpace I p) 1).tendsto_subseq huSeq_mem
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
  let σ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hJ : geodesicInterval I M p u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  have hσ_eq : σ = maximalGeodesic I M p u := funext fun t ↦ riemannianExp_smul p u t
  have hσ_geo : IsGeodesicCurve I σ := by
    rw [hσ_eq, ← isGeodesicCurveOn_univ, ← hJ]
    exact (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn
  have hσ_zero : σ 0 = p := by simp [σ]
  have hσ_vel0 : curveVelocity I σ 0 = u := by
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic p u).velocity_heq
    rw [hJ, curveVelocityWithin_univ, ← hσ_eq] at hvel
    exact eq_of_heq hvel
  have hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1 := fun t ↦ by
    rw [hσ_eq, ← curveVelocityWithin_univ, ← hJ, norm_curveVelocityWithin_maximalGeodesic
      (hJ ▸ mem_univ t), hu1]
  have hσ_buse : ∀ t : ℝ, 0 ≤ t → busemannFun γ (σ t) = busemannFun γ p - t := by
    intro t ht
    let s : ℕ → ℝ := fun j ↦ ((φ j + N₀ : ℕ) : ℝ)
    have hs_top : Tendsto s atTop atTop := by
      refine tendsto_atTop_mono (fun j ↦ ?_)
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      simp only [s, Function.comp_apply, Nat.cast_add, le_add_iff_nonneg_right, Nat.cast_nonneg]
    have hnorm_top : Tendsto (fun j ↦ ‖v (φ j)‖) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hs_top (B + dist p (γ 0))
      refine ⟨J, fun j hj ↦ ?_⟩
      have h0 : dist (γ 0) (γ (s j)) = s j := by
        rw [hγ 0 (s j) le_rfl (Nat.cast_nonneg _), zero_sub, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
      have htri : dist (γ 0) (γ (s j)) ≤ dist (γ 0) p + dist p (γ (s j)) :=
        dist_triangle _ _ _
      rw [dist_comm (γ 0) p, h0] at htri
      rw [hv_norm (φ j)]
      linarith [hJ j hj]
    have hlim_pt :
        Tendsto (fun j ↦ riemannianExp I M p (t • uSeq (φ j))) atTop (𝓝 (σ t)) := by
      have hexp_cont : Continuous (riemannianExp I M p) :=
        continuousOn_univ.mp (hexp_univ ▸ continuousOn_riemannianExp p)
      exact (hexp_cont.continuousAt.tendsto).comp (hφ_lim.const_smul t)
    have hdist_zero :
        Tendsto (fun j ↦ dist (σ t) (riemannianExp I M p (t • uSeq (φ j)))) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := σ t)).dist hlim_pt
    have hsub_eq : ∀ᶠ j in atTop,
        dist (riemannianExp I M p (t • uSeq (φ j))) (γ (s j)) - s j =
          (dist p (γ (s j)) - s j) - t := by
      filter_upwards [hnorm_top.eventually_ge_atTop t] with j hj
      have hlj : ‖v (φ j)‖ • uSeq (φ j) = v (φ j) := smul_inv_smul₀ (hv_pos (φ j)).ne' _
      have hu1j : ‖uSeq (φ j)‖ = 1 := mem_sphere_zero_iff_norm.mp (huSeq_mem (φ j))
      have hminj : dist p (riemannianExp I M p (‖v (φ j)‖ • uSeq (φ j))) =
          ‖‖v (φ j)‖ • uSeq (φ j)‖ := by
        rw [hlj, hv_exp, hv_norm]
      have hd := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc (I := I) (p := p)
        (v := uSeq (φ j)) (a := ‖v (φ j)‖) hminj (s := t) (t := ‖v (φ j)‖) ⟨ht, hj⟩
        ⟨(hv_pos (φ j)).le, le_rfl⟩
      rw [hlj, hv_exp, hu1j, mul_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj),
        hv_norm (φ j)] at hd
      dsimp only [s]
      linarith
    have hlim_left :
        Tendsto (fun j ↦ dist (σ t) (γ (s j)) - s j) atTop (𝓝 (busemannFun γ (σ t))) :=
      (tendsto_sub_busemannFun hγ (σ t)).comp hs_top
    have hlim_right : Tendsto (fun j ↦ (dist p (γ (s j)) - s j) - t) atTop
        (𝓝 (busemannFun γ p - t)) :=
      ((tendsto_sub_busemannFun hγ p).comp hs_top).sub tendsto_const_nhds
    have hdiff_zero : Tendsto
        (fun j ↦ (dist (σ t) (γ (s j)) - s j) -
          (dist (riemannianExp I M p (t • uSeq (φ j))) (γ (s j)) - s j))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j ↦ ?_) hdist_zero
      rw [Real.norm_eq_abs,
        show (dist (σ t) (γ (s j)) - s j) -
            (dist (riemannianExp I M p (t • uSeq (φ j))) (γ (s j)) - s j) =
          dist (σ t) (γ (s j)) -
            dist (riemannianExp I M p (t • uSeq (φ j))) (γ (s j)) by ring]
      exact abs_dist_sub_le _ _ _
    have hlim_mid :
        Tendsto (fun j ↦ dist (riemannianExp I M p (t • uSeq (φ j))) (γ (s j)) - s j)
          atTop (𝓝 (busemannFun γ p - t)) :=
      hlim_right.congr' (hsub_eq.mono fun _ h ↦ h.symm)
    have hlim_left' : Tendsto (fun j ↦ dist (σ t) (γ (s j)) - s j) atTop
        (𝓝 (busemannFun γ p - t)) := by
      have hsum := hdiff_zero.add hlim_mid
      rw [zero_add] at hsum
      refine hsum.congr fun j ↦ by ring
    exact tendsto_nhds_unique hlim_left hlim_left'
  refine ⟨u, hu1, hσ_geo, hσ_zero, hσ_vel0, hσ_speed, hσ_buse, fun x r hr ↦ ?_⟩
  have hlip := abs_busemannFun_sub_le hγ x (σ r)
  rw [hσ_buse r hr] at hlip
  linarith [(abs_le.mp hlip).2]

end AsymptoticRay

/-! ### 3. Hessian along a geodesic -/

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Second derivative along a geodesic equals the Riemannian Hessian.** If `f : M → ℝ` is `C²`
at `p` and `γ : ℝ → M` is an all-time geodesic with `γ 0 = p`, then the second derivative of
`f ∘ γ` at `0` equals `hessian I f p w w` where `w` is the initial velocity of `γ`. -/
theorem hasDerivAt_deriv_comp_geodesic_eq_hessian {f : M → ℝ} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) {γ : ℝ → M} (hγ : IsGeodesicCurve I γ)
    (hγ0 : γ 0 = p) :
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f p (hγ0 ▸ curveVelocity I γ 0) (hγ0 ▸ curveVelocity I γ 0)) 0 := by
  subst hγ0
  let cov := leviCivitaConnection I M
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ.contMDiff_infty
  have hγ_mdiff : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := fun s ↦
    (hγ_smooth s).mdifferentiableAt (by simp)
  have hf_ev : ∀ᶠ x in 𝓝 (γ 0), ContMDiffAt I 𝓘(ℝ) 2 f x :=
    (TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2) (f := f)
      (by simp)).mem_nhds hf
  have hderiv_ev : deriv (f ∘ γ) =ᶠ[𝓝 0]
      fun s ↦ inner ℝ (mgradient I f (γ s)) (curveVelocity I γ s) := by
    filter_upwards [(hγ_smooth.continuous.continuousAt).preimage_mem_nhds hf_ev] with s hs
    have hfs : MDifferentiableAt I 𝓘(ℝ) f (γ s) := hs.mdifferentiableAt two_ne_zero
    have hcomp : HasDerivAt (f ∘ γ) (mvfderiv I f (γ s) (curveVelocity I γ s)) s := by
      have hm := hasMFDerivAt_iff_hasFDerivAt.mp
        (hfs.hasMFDerivAt.comp s (hγ_mdiff s).hasMFDerivAt)
      refine hasDerivAt_iff_hasFDerivAt.mpr (hm.congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ s) (x : TangentSpace 𝓘(ℝ, ℝ) s) =
          x • curveVelocity I γ s := by
        calc (mfderiv 𝓘(ℝ, ℝ) I γ s) (x : TangentSpace 𝓘(ℝ, ℝ) s)
            = (mfderiv 𝓘(ℝ, ℝ) I γ s) (x • (1 : TangentSpace 𝓘(ℝ, ℝ) s)) :=
              congrArg (mfderiv 𝓘(ℝ, ℝ) I γ s) (mul_one x).symm
          _ = x • curveVelocity I γ s := by rw [map_smul, curveVelocity_apply]; rfl
      change (mfderiv I 𝓘(ℝ) f (γ s)) ((mfderiv 𝓘(ℝ, ℝ) I γ s) (x : TangentSpace 𝓘(ℝ, ℝ) s)) =
        x • mvfderiv I f (γ s) (curveVelocity I γ s)
      rw [h1, map_smul]
      rfl
    rw [hcomp.deriv, ← inner_mgradient (I := I) (f := f) (x := γ s)]
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_c1 : ContMDiffAt I I.tangent 1
      (fun y ↦ TotalSpace.mk' E y (mgradient I f y)) (γ 0) :=
    contMDiffAt_mgradient (I := I) (f := f) (x := γ 0) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : MDiffAt (T% (mgradient I f)) (γ 0) := hgrad_c1.mdifferentiableAt one_ne_zero
  have hbase : γ 0 ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)
  have hgrad_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun s ↦ mgradient I f (γ s)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ (fun s ↦ mgradient I f (γ s))
      (hgrad_mdiff.comp 0 (hγ_mdiff 0)) hbase
  have hvel_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ 0)) 0 :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_smooth.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ 0)
  have hprod := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    (hγ_mdiff 0) hgrad_coord hvel_coord
  have hpull : alongCurve cov γ (fun s ↦ mgradient I f (γ s)) 0 =
      cov (mgradient I f) (γ 0) (curveVelocity I γ 0) := by
    simpa only [alongCurveWithin_univ, curveVelocityWithin_univ] using
      alongCurveWithin_pullback_curveVelocityWithin cov γ (mgradient I f)
        (uniqueDiffOn_univ 0 (mem_univ 0)) (hγ_mdiff 0).mdifferentiableWithinAt hgrad_mdiff
  have hacc : alongCurve cov γ (curveVelocity I γ) 0 = 0 := by
    rw [← acceleration_def]
    exact (isGeodesicCurve_iff.mp hγ).2 0
  refine (hprod.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
  rw [hpull, hacc, inner_zero_right, add_zero, I.hessian_eq_inner_leviCivitaConnection_mgradient]

end Manifold

/-! ### 4. Cut-locus-free smooth upper support functions for Busemann functions -/

section UpperSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Helper: smoothness of `v ↦ ∫ t in (0 : ℝ)..r, G (v, t)` when `G : V × ℝ → ℝ` is `C^∞` on
`univ` and `0 ≤ r`. -/
private theorem contDiff_intervalIntegral_of_contDiff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : V × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (fun v : V ↦ ∫ t in (0 : ℝ)..r, G (v, t)) := by
  let μ : Measure (Icc (0 : ℝ) r) := Measure.comap Subtype.val volume
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) r → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hmeas_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    exact measure_Icc_lt_top
  have h1_int : Integrable (fun _ : Icc (0 : ℝ) r ↦ (1 : ℝ)) μ := integrable_const 1
  have hsm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
    (g := fun _ : Icc (0 : ℝ) r ↦ (1 : ℝ)) (ι := Subtype.val) (W := univ) (U := univ)
    (n := (⊤ : ℕ∞)) h1_int continuous_subtypeVal isOpen_univ hG.contDiffOn
    (fun _ _ _ ↦ mem_univ _)
  have hsm' : ContDiffOn ℝ ∞ (fun v : V ↦ ∫ t in (0 : ℝ)..r, G (v, t)) univ :=
    hsm.congr fun v _ ↦ by
      rw [intervalIntegral.integral_of_le hr, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_subtype_comap measurableSet_Icc (fun t ↦ G (v, t))]
      simp only [μ, one_smul]
  exact contDiffOn_univ.mp hsm'

omit [IsRiemannianManifold I M] in
/-- Parallel orthonormal frame along a global geodesic extending an orthonormal basis at `p`. -/
private theorem exists_parallelOrthonormalFrame_along_geodesic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → M} {p : M}
    (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = p)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    ∃ Eframe : ι → ∀ t, TangentSpace I (σ t),
      (∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t))) ∧
      (∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0) ∧
      (∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0) := by
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hpar_ex : ∀ i, ∃ W : ∀ t, TangentSpace I (σ t),
      W 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ W t = 0) := fun i ↦ by
    obtain ⟨W, hW0, hWsm, hWpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨W, hW0, hWsm, hWpar⟩
  let Eframe : ι → ∀ t, TangentSpace I (σ t) := fun i ↦ (hpar_ex i).choose
  have hEf0 : ∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) :=
    fun i ↦ (hpar_ex i).choose_spec.1
  have hEf_sm :
      ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) :=
    fun i ↦ (hpar_ex i).choose_spec.2.1
  have hEf_par : ∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0 :=
    fun i ↦ (hpar_ex i).choose_spec.2.2
  refine ⟨Eframe, hEf0, hEf_sm, hEf_par, fun i j t ↦ ?_⟩
  have hconst :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i)
        ((hEf_sm i s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe j)
        ((hEf_sm j s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par i s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par j s)
      (mem_univ t) (mem_univ 0)
  rw [hconst, hEf0 i, hEf0 j]
  have hcast : ∀ (q : M) (hq : q = p) (x y : TangentSpace I p),
      inner ℝ (hq.symm ▸ x : TangentSpace I q) (hq.symm ▸ y : TangentSpace I q) =
        inner ℝ x y := by
    intro q hq x y; subst hq; rfl
  rw [hcast (σ 0) hσ0 (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Trace of the curvature operator over an orthonormal frame equals the Ricci tensor. -/
private theorem sum_inner_curvatureTensor_eq_ricciTensor
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : M}
    {e : ι → TangentSpace I q} (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I q))
    (v : TangentSpace I q) :
    ∑ i : ι, inner ℝ ((leviCivitaConnection I M).curvatureTensor q (e i) v v) (e i) =
      (leviCivitaConnection I M).ricciTensor q v v := by
  have horth : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  let b0 := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard
  have hb0 : ∀ i, b0 i = e i := fun i ↦ by
    simp only [b0, coe_basisOfLinearIndependentOfCardEqFinrank]
  let bt : OrthonormalBasis ι ℝ (TangentSpace I q) :=
    b0.toOrthonormalBasis (by rwa [show (⇑b0 : ι → TangentSpace I q) = e from funext hb0])
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner q bt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbt : bt i = e i := by
    rw [Basis.coe_toOrthonormalBasis, hb0]
  rw [hbt, real_inner_comm]

/-- Smooth energy upper barrier constructed from parallel-transported exponential variations along
a unit-speed geodesic `σ`, together with its Hessian along the orthonormal basis `b`. -/
private theorem exists_smooth_variationEnergy_of_parallelFrame [CompleteSpace M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → M} {p : M}
    (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = p)
    (hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (Eframe : ι → ∀ t, TangentSpace I (σ t))
    (hEf0 : ∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)))
    (hEf_sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)))
    (hEf_par : ∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0)
    (hEf_inner : ∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧ g p = c ∧
      (∀ᶠ x in 𝓝 p, c - r + dist x (σ r) ≤ g x) ∧
      ∀ i : ι, hessian I g p (b i) (b i) =
        ∫ t in (0 : ℝ)..r,
          ((1 / r) ^ 2 - (1 - t / r) ^ 2 *
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
              (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) := by
  have hcomp_all : ∀ x : M, expDomain I M x = univ :=
    fun x ↦ expDomain_eq_univ_of_completeSpace x
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  let P : TangentSpace I p → ∀ t, TangentSpace I (σ t) :=
    fun v t ↦ ∑ i, inner ℝ (b i) v • Eframe i t
  have hP0 : ∀ v, P v 0 = (hσ0.symm ▸ v : TangentSpace I (σ 0)) := fun v ↦ by
    dsimp only [P]
    simp_rw [hEf0]
    have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I p),
        (∑ i, inner ℝ (b i) w • (hq.symm ▸ b i : TangentSpace I q)) =
          (hq.symm ▸ w : TangentSpace I q) := by
      intro q hq w; subst hq; exact b.sum_repr' w
    exact hcast (σ 0) hσ0 v
  have hP_smul : ∀ (s : ℝ) (v : TangentSpace I p) (t : ℝ), P (s • v) t = s • P v t := by
    intro s v t
    simp only [P, inner_smul_right, Finset.smul_sum, mul_smul]
  let χ : ℝ → ℝ := fun t ↦ 1 - t / r
  let V : TangentSpace I p → ∀ t, TangentSpace I (σ t) := fun v t ↦ χ t • P v t
  let F : TangentSpace I p × ℝ → M := fun z ↦ riemannianExp I M (σ z.2) (V z.1 z.2)
  have hV_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I.tangent ∞
      (fun z : TangentSpace I p × ℝ ↦ TotalSpace.mk' E (σ z.2) (V z.1 z.2)) := by
    have hχ_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) 𝓘(ℝ) ∞
        (fun z : TangentSpace I p × ℝ ↦ χ z.2) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_snd.div_const r))
    have hP_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I.tangent ∞
        (fun z : TangentSpace I p × ℝ ↦ TotalSpace.mk' E (σ z.2) (P z.1 z.2)) := by
      refine ContMDiff.sum_sectionAlong Finset.univ
        (fun i (z : TangentSpace I p × ℝ) ↦ inner ℝ (b i) z.1 • Eframe i z.2)
        (hσ_smooth.comp contDiff_snd.contMDiff) fun i _ ↦ ?_
      have hc : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) 𝓘(ℝ) ∞
          (fun z : TangentSpace I p × ℝ ↦ inner ℝ (b i) z.1) :=
        contMDiff_iff_contDiff.mpr (contDiff_const.inner ℝ contDiff_fst)
      exact hc.smul_totalSpace ((hEf_sm i).comp contDiff_snd.contMDiff)
    exact hχ_sm.smul_totalSpace hP_sm
  have hF_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I ∞ F := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) := by
      have huniv : {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} = univ := by
        ext z
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact hcomp_all z.proj ▸ mem_univ z.snd
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact hexp_all.comp hV_sm
  let G : TangentSpace I p × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p × ℝ) I F z (0, (1 : ℝ)))
      (mfderiv 𝓘(ℝ, TangentSpace I p × ℝ) I F z (0, (1 : ℝ)))
  have hG_sm : ContDiff ℝ ∞ G := by
    simpa only [contDiffOn_univ] using
      hF_sm.contMDiffOn.contDiffOn_inner_mfderiv (m := (∞ : ℕ∞ω)) (by simp) isOpen_univ
        ((0 : TangentSpace I p), (1 : ℝ)) ((0 : TangentSpace I p), (1 : ℝ))
  have hG_eq : ∀ (v : TangentSpace I p) (t : ℝ),
      G (v, t) = ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2 := fun v t ↦ by
    rw [← real_inner_self_eq_norm_sq]
    have hvel : curveVelocity I (fun s ↦ F (v, s)) t =
        mfderiv 𝓘(ℝ, TangentSpace I p × ℝ) I F (v, t) (0, 1) := by
      have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p × ℝ) I F (v, t) :=
        (hF_sm (v, t)).mdifferentiableAt (by simp)
      have hpath_f : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ ↦ (v, s))
          ((0 : ℝ →L[ℝ] TangentSpace I p).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
        (hasFDerivAt_const (𝕜 := ℝ) v t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
      have hpath := hasMFDerivAt_iff_hasFDerivAt.mpr hpath_f
      have hcomp := (hmd.hasMFDerivAt.comp t hpath).mfderiv
      rw [curveVelocity_apply]
      have hev := congrFun (congrArg DFunLike.coe hcomp) (1 : ℝ)
      exact hev.trans rfl
    rw [hvel]
  let Efun : TangentSpace I p → ℝ := fun v ↦
    c - r / 2 + energy I (fun t ↦ F (v, t)) 0 r
  have hEfun_sm : ContDiff ℝ ∞ Efun := by
    have hint : ContDiff ℝ ∞
        (fun v ↦ c - r / 2 + (∫ t in (0 : ℝ)..r, G (v, t)) / 2) :=
      contDiff_const.add ((contDiff_intervalIntegral_of_contDiff hG_sm hr.le).div_const 2)
    have hint' : ContDiffOn ℝ ∞ Efun univ :=
      hint.contDiffOn.congr fun v _ ↦ by
        dsimp only [Efun]
        rw [energy_def]
        congr 2
        exact intervalIntegral.integral_congr fun t _ ↦ (hG_eq v t).symm
    exact contDiffOn_univ.mp hint'
  obtain ⟨R, hR_pos, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  let U : Set (TangentSpace I p) := ball 0 R
  let g : M → ℝ := fun x ↦ Efun (riemannianLog I M p U x)
  have hp_img : p ∈ riemannianExp I M p '' U :=
    ⟨0, mem_ball_self hR_pos, riemannianExp_zero p⟩
  have hg_sm : ContMDiffAt I 𝓘(ℝ) ∞ g p :=
    hEfun_sm.contMDiff.contMDiffAt.comp p
      (hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hp_img))
  have hF_zero : (fun t ↦ F (0, t)) = σ := funext fun t ↦ by
    dsimp only [F, V, P]
    simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, smul_zero, riemannianExp_zero]
  have hg_p : g p = c := by
    dsimp only [g, Efun]
    rw [hU.riemannianLog_self, hF_zero, energy_def]
    have hint : ∫ t in (0 : ℝ)..r, ‖curveVelocity I σ t‖ ^ 2 = r := by
      simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [hint]
    ring
  have hg_ge : ∀ᶠ x in 𝓝 p, c - r + dist x (σ r) ≤ g x := by
    filter_upwards [hU.isOpen_image.mem_nhds hp_img] with x hx
    set v := riemannianLog I M p U x
    have hv_exp : riemannianExp I M p v = x := riemannianExp_riemannianLog hx
    have hcv_0 : F (v, 0) = x := by
      dsimp only [F, V, χ]
      rw [zero_div, sub_zero, one_smul, hP0 v]
      have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I p),
          riemannianExp I M q (hq.symm ▸ w : TangentSpace I q) = riemannianExp I M p w := by
        intro q hq w; subst hq; rfl
      rw [hcast (σ 0) hσ0 v, hv_exp]
    have hcv_r : F (v, r) = σ r := by
      dsimp only [F, V, χ]
      rw [div_self hr.ne', sub_self, zero_smul, riemannianExp_zero]
    have hcv_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t ↦ F (v, t)) :=
      hF_sm.comp (contDiff_const.prodMk contDiff_id).contMDiff
    have hcv_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t ↦ F (v, t)) (Icc 0 r) :=
      (hcv_sm.of_le (by simp)).contMDiffOn
    have hG_int : IntervalIntegrable
        (fun t : ℝ ↦ ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2) volume 0 r := by
      have hcontG : Continuous (fun t : ℝ ↦ G (v, t)) :=
        hG_sm.continuous.comp (continuous_const.prodMk continuous_id)
      have hcont : Continuous (fun t : ℝ ↦ ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2) :=
        hcontG.congr fun t ↦ hG_eq v t
      exact hcont.intervalIntegrable 0 r
    have hdist_le : dist x (σ r) ≤ √(2 * r * energy I (fun t ↦ F (v, t)) 0 r) := by
      have hed : edist x (σ r) ≤
          ENNReal.ofReal √(2 * (r - 0) * energy I (fun t ↦ F (v, t)) 0 r) :=
        calc edist x (σ r)
            = edist (F (v, 0)) (F (v, r)) := by rw [hcv_0, hcv_r]
          _ ≤ pathELength I (fun t ↦ F (v, t)) 0 r :=
              IsRiemannianManifold.edist_le_pathELength hcv_c1 hr.le
          _ ≤ ENNReal.ofReal √(2 * (r - 0) * energy I (fun t ↦ F (v, t)) 0 r) :=
              pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hr.le hG_int
      rw [sub_zero, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
    have hE_nn : 0 ≤ energy I (fun t ↦ F (v, t)) 0 r := energy_nonneg _ hr.le
    have hamgm : √(2 * r * energy I (fun t ↦ F (v, t)) 0 r) ≤
        r / 2 + energy I (fun t ↦ F (v, t)) 0 r := by
      have hsq : √(2 * r * energy I (fun t ↦ F (v, t)) 0 r) ^ 2 ≤
          (r / 2 + energy I (fun t ↦ F (v, t)) 0 r) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (r / 2 - energy I (fun t ↦ F (v, t)) 0 r)]
      nlinarith [Real.sqrt_nonneg (2 * r * energy I (fun t ↦ F (v, t)) 0 r)]
    dsimp only [g, Efun]
    linarith
  refine ⟨g, hg_sm, hg_p, hg_ge, fun i ↦ ?_⟩
  let η : ℝ → M := fun s ↦ riemannianExp I M p (s • b i)
  have hJη : geodesicInterval I M p (b i) = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hcomp_all p, preimage_univ]
  have hη_eq : η = maximalGeodesic I M p (b i) :=
    funext fun s ↦ riemannianExp_smul p (b i) s
  have hη_geo : IsGeodesicCurve I η := by
    rw [hη_eq, ← isGeodesicCurveOn_univ, ← hJη]
    exact (isGeodesicCurveOnFrom_maximalGeodesic p (b i)).isGeodesicCurveOn
  have hη0 : η 0 = p := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I p) = b i := by
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic p (b i)).velocity_heq
    rw [hJη, curveVelocityWithin_univ, ← hη_eq] at hvel
    have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I q),
        HEq (hq ▸ w : TangentSpace I p) w := by
      intro q hq w; subst hq; rfl
    exact eq_of_heq ((hcast (η 0) hη0 (curveVelocity I η 0)).trans hvel)
  have h1 := hasDerivAt_deriv_comp_geodesic_eq_hessian (hg_sm.of_le (by simp)) hη_geo hη0
  rw [hη_vel0] at h1
  let Vi : ∀ t, TangentSpace I (σ t) := fun t ↦ χ t • Eframe i t
  have hPi : ∀ t, P (b i) t = Eframe i t := fun t ↦ by
    dsimp only [P]
    simp_rw [orthonormal_iff_ite.mp b.orthonormal]
    simp
  have hVi_eq : ∀ s t, F (s • b i, t) = exponentialVariation I σ Vi s t := fun s t ↦ by
    dsimp only [F, V, Vi]
    rw [hP_smul, hPi, smul_comm, exponentialVariation_apply]
  have hgη_ev : g ∘ η =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ c - r / 2 + energy I (exponentialVariation I σ Vi s) 0 r := by
    have hball_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), s • b i ∈ U :=
      ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa [U] using isOpen_ball.mem_nhds (mem_ball_self hR_pos))
    filter_upwards [hball_nhds] with s hs
    dsimp only [Function.comp_apply, g, η, Efun]
    rw [hU.riemannianLog_riemannianExp hs]
    congr 1
    exact energy_congr fun t _ ↦ hVi_eq s t
  have hVi_sm :
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (Vi t)) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_id.div_const r))).smul_totalSpace
      (hEf_sm i)
  have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 r) := by
    rw [uIoo_of_le hr.le]
    exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have h2 := hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
    (fun t _ ↦ (hVi_sm t).of_le (by simp))
  have hderiv_ev : deriv (g ∘ η) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun s ↦ energy I (exponentialVariation I σ Vi s) 0 r) := by
    filter_upwards [hgη_ev.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const_add]
  have hhess_idx : hessian I g p (b i) (b i) = geodesicIndexForm I σ Vi Vi 0 r :=
    h1.unique (h2.congr_of_eventuallyEq hderiv_ev)
  rw [hhess_idx, geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
    (hVi_sm.of_le (by simp)).contMDiffOn (hVi_sm.of_le (by simp)).contMDiffOn]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hχ_deriv : HasDerivAt χ (-(1 / r)) t := by
    simpa only [zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const r)
  have hEf_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (Eframe i) (σ t)) t :=
    differentiableAt_sectionCoord σ (Eframe i) ((hEf_sm i t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDtVi : alongCurve (leviCivitaConnection I M) σ Vi t = (-(1 / r)) • Eframe i t := by
    simpa only [alongCurveWithin_univ, derivWithin_univ, hχ_deriv.deriv, hEf_par i t, smul_zero,
      add_zero] using
      alongCurveWithin_smul (leviCivitaConnection I M) σ (Eframe i) χ univ
        hχ_deriv.differentiableAt.differentiableWithinAt hEf_coord.differentiableWithinAt
  have hnorm_Ef : inner ℝ (Eframe i t) (Eframe i t) = 1 := by
    simpa only [↓reduceIte] using hEf_inner i i t
  rw [hDtVi, real_inner_smul_left, real_inner_smul_right, hnorm_Ef]
  dsimp only [Vi, χ]
  simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Cut-locus-free smooth upper support function for a Busemann function.**
On a complete boundaryless `C^∞` Riemannian manifold `(M, g)` with `Ric ≥ 0`, let `γ : ℝ → M` be
a ray (`∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|`). Then for every point `p : M` and
every `r > 0`, there exists a function `g : M → ℝ` which is `C^∞` at `p`, agrees with
`busemannFun γ` at `p`, dominates `busemannFun γ` on a neighborhood of `p`, and satisfies
`laplaceBeltrami I g p ≤ (Module.finrank ℝ E : ℝ) / r`. -/
theorem exists_smooth_upperBarrier_busemannFun [CompleteSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|)
    (p : M) {r : ℝ} (hr : 0 < r) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧ g p = busemannFun γ p ∧
      (∀ᶠ x in 𝓝 p, busemannFun γ x ≤ g x) ∧
      laplaceBeltrami I g p ≤ (Module.finrank ℝ E : ℝ) / r := by
  obtain ⟨u, hu1, hσ_geo, hσ0, -, hσ_speed, -, hσ_buse_le⟩ :=
    exists_asymptoticRay (I := I) hγ p
  let σ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hdim_pos : 0 < Module.finrank ℝ (TangentSpace I p) :=
    Module.finrank_pos_iff.mpr ⟨⟨u, 0, fun h ↦ by simp [h] at hu1⟩⟩
  let _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) := Fin.pos_iff_nonempty.mp hdim_pos
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  obtain ⟨Eframe, hEf0, hEf_sm, hEf_par, hEf_inner⟩ :=
    exists_parallelOrthonormalFrame_along_geodesic hσ_geo hσ0 b
  obtain ⟨g, hg_sm, hg_p, hg_ge_dist, hhess_each⟩ :=
    exists_smooth_variationEnergy_of_parallelFrame hσ_geo hσ0 hσ_speed b Eframe
      hEf0 hEf_sm hEf_par hEf_inner (busemannFun γ p) hr
  have hg_ge : ∀ᶠ x in 𝓝 p, busemannFun γ x ≤ g x :=
    hg_ge_dist.mono fun x hx ↦ (hσ_buse_le x r hr.le).trans hx
  let term : Fin (Module.finrank ℝ (TangentSpace I p)) → ℝ → ℝ := fun i t ↦
    (1 / r) ^ 2 - (1 - t / r) ^ 2 *
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
        (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)
  have hint_each : ∀ i, IntervalIntegrable (term i) volume 0 r := fun i ↦ by
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) (Icc 0 r) := by
      have hv := (isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty
      refine ((hv.of_le (by simp)).mono (subset_univ _)).congr fun t _ ↦ ?_
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hEf_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) (Icc 0 r) :=
      ((hEf_sm i).of_le (by simp)).contMDiffOn
    have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hEf_on hvel_sm hvel_sm
    have hcurv_cont : ContinuousOn (fun t ↦
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) (Icc 0 r) :=
      continuousOn_inner_sectionAlong hR.continuousOn (hEf_sm i).continuous.continuousOn
    have hχ2 : ContinuousOn (fun t : ℝ ↦ (1 - t / r) ^ 2) (Icc 0 r) := by fun_prop
    exact (continuousOn_const.sub (hχ2.mul hcurv_cont)).intervalIntegrable_of_Icc hr.le
  have hsum_Ric : ∀ t : ℝ,
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I p)),
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t) =
        (leviCivitaConnection I M).ricciTensor (σ t)
          (curveVelocity I σ t) (curveVelocity I σ t) := fun t ↦
    sum_inner_curvatureTensor_eq_ricciTensor (fun i j ↦ hEf_inner i j t)
      (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace])
      (curveVelocity I σ t)
  refine ⟨g, hg_sm, hg_p, hg_ge, ?_⟩
  rw [laplaceBeltrami_eq_sum_hessian I g p b]
  simp_rw [hhess_each]
  change ∑ i, ∫ t in (0 : ℝ)..r, term i t ≤ _
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i]
  have hpoint : ∀ t ∈ Icc (0 : ℝ) r,
      ∑ i, term i t ≤ (Module.finrank ℝ E : ℝ) * (1 / r) ^ 2 := fun t _ ↦ by
    dsimp only [term]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_Ric t, TauCeti.finrank_tangentSpace]
    have hnn : 0 ≤ (1 - t / r) ^ 2 *
        (leviCivitaConnection I M).ricciTensor (σ t)
          (curveVelocity I σ t) (curveVelocity I σ t) :=
      mul_nonneg (sq_nonneg _) (hRic (σ t) (curveVelocity I σ t))
    linarith
  have hint_sum : IntervalIntegrable (fun t : ℝ ↦ ∑ i, term i t) volume 0 r := by
    have hfn : (fun t : ℝ ↦ ∑ i, term i t) = ∑ i, term i :=
      funext fun t ↦ (Finset.sum_apply t Finset.univ term).symm
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_each i
  calc ∫ t in (0 : ℝ)..r, ∑ i, term i t
      ≤ ∫ t in (0 : ℝ)..r, (Module.finrank ℝ E : ℝ) * (1 / r) ^ 2 :=
        intervalIntegral.integral_mono_on hr.le hint_sum intervalIntegrable_const hpoint
    _ = (Module.finrank ℝ E : ℝ) / r := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [hr.ne']

end UpperSupport

end TauCeti

end
