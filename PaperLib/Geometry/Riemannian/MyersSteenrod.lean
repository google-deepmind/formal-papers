module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# The Myers–Steenrod Theorem

Every surjective metric-space isometry `Φ : M ≃ᵢ N` between smooth, boundaryless,
finite-dimensional Riemannian manifolds carrying their intrinsic Riemannian distances is a smooth
Riemannian isometry: `Φ` is `C^∞` with `C^∞` inverse, and its differential `mfderiv I J Φ p`
preserves the Riemannian inner product at every point `p : M`.

We formalize Palais's proof in normal coordinates, which requires no completeness assumption:

1. **Uniformly minimizing radial geodesics**: around every `p : M`, uniformly normal
   neighbourhoods supply a radius `ε > 0` such that every unit-speed radial geodesic
   `t ↦ exp_p (t • v)` realizes distances on `[-ε, ε]`.
2. **Globalized metric-segment characterization**: any curve `γ : ℝ → N` realizing distances on
   `[-ε, ε]` is a unit-speed radial geodesic on the entire open interval `(-ε, ε)`. Applying this
   to `t ↦ Φ (exp_p (t • v))` yields a map `L : T_p M → T_{Φ p} N` satisfying
   `Φ (exp_p w) = exp_{Φ p} (L w)` for all `w ∈ B(0, ε)` and `L (t • w) = t • L w`.
3. **Infinitesimal distance limit**: norm distortion of normal coordinates implies that
   `dist (exp_p (t • w₁)) (exp_p (t • w₂)) / t → ‖w₁ - w₂‖` as `t → 0⁺`.
4. **Linearity and orthogonality of `L`**: combining (2) and (3) shows `L` preserves distances
   and fixes `0`; by polarization `L` preserves inner products and is therefore a linear isometry.
5. **Local smoothness and differential**: on a normal ball around `p`, `Φ = exp_{Φ p} ∘ L ∘ log_p`
   is `C^∞` with `mfderiv I J Φ p = L`. Applying the same argument to `Φ.symm` yields a
   `TauCeti.RiemannianIsometry`.

Everything is proved under standard Lean axioms.

## Main declarations

* `IsometryEquiv.contMDiffAt_of_isRiemannianManifold`,
  `IsometryEquiv.contMDiff_of_isRiemannianManifold`: every surjective metric isometry between
  smooth Riemannian manifolds is `C^∞`.
* `IsometryEquiv.inner_mfderiv_of_isRiemannianManifold`,
  `IsometryEquiv.norm_mfderiv_of_isRiemannianManifold`: its differential preserves the Riemannian
  inner product and tangent norms.
* `IsometryEquiv.toSmoothRiemannianIsometry`, `IsometryEquiv.riemannianIsometryEquiv`: upgrade of
  a metric isometry equivalence `M ≃ᵢ N` to `TauCeti.RiemannianIsometry I J M N`, together with
  the resulting equivalence `(M ≃ᵢ N) ≃ TauCeti.RiemannianIsometry I J M N`.
* `Bundle.ContMDiffRiemannianMetric.nonempty_riemannianIsometry_of_edist_equiv`: bundled-metric
  formulation for `ContMDiffRiemannianMetric` on `T₃` preconnected smooth manifolds.
* `IsometryEquiv.exists_nontrivial_toRiemannianIsometry_flatTorus` and
  `ContMDiffRiemannianMetric.exists_nontrivial_riemannianIsometry_flatTorus_of_edist_equiv`:
  non-degenerate witnesses on the flat 3-torus `UnitAddTorus (Fin 3)`.

## References

* S. B. Myers and N. E. Steenrod, *The group of isometries of a Riemannian manifold*,
  Ann. of Math. (2) 40 (1939), 400–416.
* R. S. Palais, *On the differentiability of isometries*, Proc. Amer. Math. Soc. 8 (1957),
  805–807.
* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace IsometryEquiv

section LocalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Around every point `p`, there is a uniform radius `ε > 0` such that every unit-speed radial
geodesic from `p` realizes distances on `[-ε, ε]`. -/
private theorem exists_pos_dist_riemannianExp_smul_eq_abs (p : M) :
    ∃ ε > 0, Metric.ball (0 : TangentSpace I p) ε ⊆ expDomain I M p ∧
      ∀ v : TangentSpace I p, ‖v‖ = 1 →
        ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε,
          dist (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) = |s - t| := by
  obtain ⟨r, hr, W, hW, hnormal⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) p
  have hpre : riemannianExp I M p ⁻¹' W ∈ 𝓝 (0 : TangentSpace I p) := by
    have hcont : ContinuousAt (riemannianExp I M p) 0 :=
      continuousAt_riemannianExp (zero_mem_expDomain p)
    rw [← riemannianExp_zero (I := I) (M := M) p] at hW
    exact hcont.preimage_mem_nhds hW
  have hdom : expDomain I M p ∈ 𝓝 (0 : TangentSpace I p) :=
    (isOpen_expDomain p).mem_nhds (zero_mem_expDomain p)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (Filter.eventually_mem_set.2 (inter_mem hpre hdom))
  set ε := min (δ / 2) (r / 4)
  have hε : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h2εr : 2 * ε < r := by
    have h1 : ε ≤ r / 4 := min_le_right _ _
    linarith
  refine ⟨ε, hε, fun w hw ↦ (hball w (Metric.ball_subset_ball hεδ.le hw)).2, ?_⟩
  intro v hv s hs t ht
  have hsnorm : ‖s • v‖ < δ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    exact (abs_le.mpr hs).trans_lt hεδ
  have htnorm : ‖t • v‖ < δ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt hεδ
  have hsball : s • v ∈ Metric.ball (0 : TangentSpace I p) δ := mem_ball_zero_iff.mpr hsnorm
  have htball : t • v ∈ Metric.ball (0 : TangentSpace I p) δ := mem_ball_zero_iff.mpr htnorm
  have hsdom : s ∈ geodesicInterval I M p v :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hball _ hsball).2
  have htdom : t ∈ geodesicInterval I M p v :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hball _ htball).2
  set q := maximalGeodesic I M p v s
  have hqW : q ∈ W := by
    dsimp only [q]
    rw [← riemannianExp_smul p v s]
    exact (hball _ hsball).1
  have hqnorm : IsNormalDomain I M q (Metric.ball 0 r) := (hnormal q hqW).1
  set u : TangentSpace I q :=
    curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) s
  have hu : ‖u‖ = 1 := by
    simpa only [u, hv] using norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) hsdom
  have hadd : maximalGeodesic I M p v t = riemannianExp I M q ((t - s) • u) := by
    conv_lhs => rw [show t = s + (t - s) by ring]
    rw [maximalGeodesic_add hsdom (by simpa [add_sub_cancel] using htdom), riemannianExp_smul]
  have hts_ball : (t - s) • u ∈ Metric.ball (0 : TangentSpace I q) r := by
    rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs]
    have habs : |t - s| ≤ 2 * ε := by
      have h1 := hs.1
      have h2 := hs.2
      have h3 := ht.1
      have h4 := ht.2
      rw [abs_le]
      constructor <;> linarith
    exact habs.trans_lt h2εr
  rw [riemannianExp_smul, riemannianExp_smul, hadd]
  have hdist := hqnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hts_ball
  rw [hdist, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_sub_comm]

/-- A curve realizing distances on `[-ε, ε]` is a unit-speed geodesic on `(-ε, ε)`, hence agrees
on all of `(-ε, ε)` with a unit-speed radial geodesic from `γ 0`. -/
private theorem exists_eqOn_riemannianExp_smul_of_dist_eq_abs {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, dist (γ s) (γ t) = |s - t|) :
    ∃ v : TangentSpace I (γ 0), ‖v‖ = 1 ∧
      (∀ t ∈ Ioo (-ε) ε, t • v ∈ expDomain I M (γ 0)) ∧
      EqOn γ (fun t ↦ riemannianExp I M (γ 0) (t • v)) (Ioo (-ε) ε) := by
  have hlocal : ∀ r ∈ Ioo (-ε) ε,
      ∃ ρ > 0, IsGeodesicCurveOn I γ (Ioo (r - ρ) (r + ρ)) := by
    intro r hr
    set δ := min (r + ε) (ε - r)
    have hδ : 0 < δ := lt_min (by linarith [hr.1]) (by linarith [hr.2])
    have hshift_mem : ∀ s ∈ Icc (-δ) δ, r + s ∈ Icc (-ε) ε := by
      intro s hs
      have h1 : δ ≤ r + ε := min_le_left _ _
      have h2 : δ ≤ ε - r := min_le_right _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hshift_dist : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ,
        dist (γ (r + s)) (γ (r + t)) = |s - t| := by
      intro s hs t ht
      rw [hdist _ (hshift_mem s hs) _ (hshift_mem t ht),
        show r + s - (r + t) = s - t by ring]
    set η : ℝ → M := fun s ↦ γ (r + s)
    obtain ⟨u, -, heq⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I)
      (γ := η) hδ hshift_dist
    have heq' : ∀ᶠ s in 𝓝 (0 : ℝ),
        γ (r + s) = maximalGeodesic I M (η 0) u s := by
      filter_upwards [heq] with s hs
      simpa only [η, riemannianExp_smul] using hs
    have hdom : geodesicInterval I M (η 0) u ∈ 𝓝 (0 : ℝ) :=
      isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (heq'.and (Filter.eventually_mem_set.2 hdom))
    have hmaps : MapsTo (fun t : ℝ ↦ (1 : ℝ) * t + (-r)) (Ioo (r - ρ) (r + ρ))
        (geodesicInterval I M (η 0) u) := by
      intro t ht
      have hdist_tr : dist (t - r) 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa only [one_mul, ← sub_eq_add_neg] using (hball (t - r) hdist_tr).2
    have hσ : IsGeodesicCurveOn I (maximalGeodesic I M (η 0) u ∘ fun t : ℝ ↦ (1 : ℝ) * t + (-r))
        (Ioo (r - ρ) (r + ρ)) :=
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (η 0) u).isGeodesicCurveOn
        |>.comp_affine 1 (-r) (uniqueDiffOn_Ioo _ _) hmaps
    refine ⟨ρ, hρ, hσ.congr ?_⟩
    intro t ht
    have hdist_tr : dist (t - r) 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := (hball (t - r) hdist_tr).1
    simpa only [Function.comp_apply, one_mul, ← sub_eq_add_neg, add_sub_cancel] using h
  have hgeo : IsGeodesicCurveOn I γ (Ioo (-ε) ε) := by
    rw [isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨ρ, hρ, hloc⟩ := hlocal r hr
      have hr_mem : Ioo (r - ρ) (r + ρ) ∈ 𝓝 r :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      exact (hloc.contMDiffOn.contMDiffAt hr_mem).contMDiffWithinAt
    · obtain ⟨ρ, hρ, hloc⟩ := hlocal r hr
      exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).1 hloc).2 r ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, heq0⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I) hε hdist
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hvel : curveVelocityWithin I γ (Ioo (-ε) ε) 0 = v := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0_mem),
      heq0.curveVelocity_eq (I := I), curveVelocity_riemannianExp_smul_zero]
  have hfrom : IsGeodesicCurveOnFrom I γ (Ioo (-ε) ε) (γ 0) v := by
    rw [← hvel]
    exact hgeo.isGeodesicCurveOnFrom h0_mem
  refine ⟨v, hv, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact mem_geodesicInterval_iff_smul_mem_expDomain.1 (hfrom.subset_geodesicInterval ht)
  · dsimp only
    rw [riemannianExp_smul]
    exact (hfrom.eqOn_maximalGeodesic ht).symm

/-- Infinitesimal lower distance bound in normal coordinates: for any `c > 1`, as `t → 0⁺` we
eventually have `c⁻¹ * ‖w₁ - w₂‖ ≤ dist (exp_p (t • w₁)) (exp_p (t • w₂)) / t`. -/
private theorem eventually_inv_mul_norm_sub_le_dist_riemannianExp_smul_div (p : M)
    (w₁ w₂ : TangentSpace I p) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c⁻¹ * ‖w₁ - w₂‖ ≤
        dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) / t := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨r, hr, hn, -, hlog_bound⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p hc
  set cNN : ℝ≥0 := ⟨c, hc0.le⟩
  set K : ℝ := max (max ‖w₁‖ ‖w₂‖) ‖w₁ - w₂‖ + 1
  have hK : 0 < K := by
    have : 0 ≤ max (max ‖w₁‖ ‖w₂‖) ‖w₁ - w₂‖ := le_max_of_le_right (norm_nonneg _)
    linarith
  have hρ : 0 < r / (4 * K) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ⟨ht0, htρ⟩
  have htK : t * K < r / 4 := by
    have hmul := mul_lt_mul_of_pos_right htρ (by positivity : (0 : ℝ) < 4 * K)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hw₁_lt : t * ‖w₁‖ < r / 4 := by
    have h1 : ‖w₁‖ ≤ K := by
      have : ‖w₁‖ ≤ max (max ‖w₁‖ ‖w₂‖) ‖w₁ - w₂‖ := le_max_of_le_left (le_max_left _ _)
      linarith
    exact (mul_le_mul_of_nonneg_left h1 ht0.le).trans_lt htK
  have hw₂_lt : t * ‖w₂‖ < r / 4 := by
    have h2 : ‖w₂‖ ≤ K := by
      have : ‖w₂‖ ≤ max (max ‖w₁‖ ‖w₂‖) ‖w₁ - w₂‖ := le_max_of_le_left (le_max_right _ _)
      linarith
    exact (mul_le_mul_of_nonneg_left h2 ht0.le).trans_lt htK
  have hw₁₂_lt : t * ‖w₁ - w₂‖ < r / 4 := by
    have h3 : ‖w₁ - w₂‖ ≤ K := by
      have : ‖w₁ - w₂‖ ≤ max (max ‖w₁‖ ‖w₂‖) ‖w₁ - w₂‖ := le_max_right _ _
      linarith
    exact (mul_le_mul_of_nonneg_left h3 ht0.le).trans_lt htK
  have hv₁ : t • w₁ ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
    linarith
  have hv₂ : t • w₂ ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
    linarith
  rw [le_div_iff₀ ht0]
  have hgoal_edist :
      ENNReal.ofReal (c⁻¹ * ‖w₁ - w₂‖ * t) ≤
        edist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) := by
    rw [IsRiemannianManifold.out (I := I)]
    refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    by_cases hstay : MapsTo γ (Icc (0 : ℝ) 1) (riemannianExp I M p '' Metric.ball 0 r)
    · have hlog_comp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1
          (riemannianLog I M p (Metric.ball 0 r) ∘ γ) (Icc (0 : ℝ) 1) :=
        (hn.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hstay
      have hlog_diff : ∀ s ∈ Icc (0 : ℝ) 1,
          MDifferentiableAt I 𝓘(ℝ, TangentSpace I p)
            (riemannianLog I M p (Metric.ball 0 r)) (γ s) :=
        fun s hs ↦ hn.mdifferentiableAt_riemannianLog (hstay hs)
      have hbound := enorm_sub_le_mul_pathELength (I := I) (F := TangentSpace I p)
        (f := riemannianLog I M p (Metric.ball 0 r))
        zero_le_one (hγ.mdifferentiableOn one_ne_zero) hlog_comp hlog_diff (C := cNN)
        (fun s hs ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by exact_mod_cast cNN.coe_nonneg)]
          exact ENNReal.ofReal_le_ofReal (hlog_bound (γ s) (hstay hs) _).2)
      rw [hγ0, hγ1, hn.riemannianLog_riemannianExp hv₁,
        hn.riemannianLog_riemannianExp hv₂, ← smul_sub, ← ofReal_norm, norm_smul,
        Real.norm_of_nonneg ht0.le, norm_sub_rev] at hbound
      have hcancel : (cNN : ℝ≥0∞) * ENNReal.ofReal c⁻¹ = 1 := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul cNN.coe_nonneg]
        change ENNReal.ofReal (c * c⁻¹) = 1
        rw [mul_inv_cancel₀ hc0.ne', ENNReal.ofReal_one]
      calc
        ENNReal.ofReal (c⁻¹ * ‖w₁ - w₂‖ * t)
            = ENNReal.ofReal (t * ‖w₁ - w₂‖) * ENNReal.ofReal c⁻¹ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
        _ ≤ (cNN : ℝ≥0∞) * pathELength I γ 0 1 * ENNReal.ofReal c⁻¹ :=
              mul_le_mul_left hbound (ENNReal.ofReal c⁻¹)
        _ = (cNN : ℝ≥0∞) * ENNReal.ofReal c⁻¹ * pathELength I γ 0 1 := by
              rw [mul_right_comm]
        _ = pathELength I γ 0 1 := by rw [hcancel, one_mul]
    · rw [MapsTo] at hstay
      push Not at hstay
      obtain ⟨s, hs, hsout⟩ := hstay
      have hs_dist : r ≤ dist p (γ s) := by
        by_contra hlt
        push Not at hlt
        apply hsout
        rw [hn.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hlt
      have h0_dist : dist p (γ 0) = t * ‖w₁‖ := by
        rw [hγ0, hn.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁, norm_smul,
          Real.norm_of_nonneg ht0.le]
      have htri : r ≤ dist p (γ 0) + dist (γ 0) (γ s) :=
        hs_dist.trans (dist_triangle p (γ 0) (γ s))
      have hds : c⁻¹ * ‖w₁ - w₂‖ * t ≤ dist (γ 0) (γ s) := by
        have hcinv : c⁻¹ ≤ 1 := (inv_le_one₀ hc0).mpr hc.le
        have h1 : c⁻¹ * ‖w₁ - w₂‖ * t ≤ 1 * (t * ‖w₁ - w₂‖) := by
          have : c⁻¹ * (t * ‖w₁ - w₂‖) ≤ 1 * (t * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_right hcinv (by positivity)
          linarith
        linarith
      calc
        ENNReal.ofReal (c⁻¹ * ‖w₁ - w₂‖ * t)
            ≤ ENNReal.ofReal (dist (γ 0) (γ s)) := ENNReal.ofReal_le_ofReal hds
        _ = edist (γ 0) (γ s) := (edist_dist _ _).symm
        _ ≤ pathELength I γ 0 s :=
          IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc_right hs.2)) hs.1
        _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hs.2
  rw [dist_edist]
  exact ENNReal.ofReal_le_iff_le_toReal (edist_ne_top _ _) |>.1 hgoal_edist

/-- In normal coordinates around `p`, rescaled distances between radial rays converge to the
Euclidean distance between the corresponding tangent vectors. -/
private theorem tendsto_dist_riemannianExp_smul_div (p : M) (w₁ w₂ : TangentSpace I p) :
    Tendsto
      (fun t : ℝ ↦ dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) / t)
      (𝓝[>] 0) (𝓝 ‖w₁ - w₂‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hupper : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) / t < ‖w₁ - w₂‖ + ε := by
    filter_upwards [
      eventually_edist_riemannianExp_smul_le (I := I) (M := M) p w₁ w₂ (half_pos hε),
      self_mem_nhdsWithin] with t hle (ht : 0 < t)
    have hdist : dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) ≤
        t * (‖w₂ - w₁‖ + ε / 2) := by
      rw [dist_edist]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    rw [norm_sub_rev] at hdist
    have hdiv : dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) / t ≤
        ‖w₁ - w₂‖ + ε / 2 := (div_le_iff₀ ht).mpr (by linarith)
    linarith
  have hlower : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖w₁ - w₂‖ - ε <
        dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) / t := by
    by_cases h0 : ‖w₁ - w₂‖ = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have : 0 ≤ dist (riemannianExp I M p (t • w₁)) (riemannianExp I M p (t • w₂)) / t :=
        div_nonneg dist_nonneg ht.le
      linarith
    · have hpos : 0 < ‖w₁ - w₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      set c := 1 + ε / (2 * ‖w₁ - w₂‖)
      have hc : 1 < c := lt_add_of_pos_right 1 (by positivity)
      have hcinv : ‖w₁ - w₂‖ - ε < c⁻¹ * ‖w₁ - w₂‖ := by
        have hcpos : 0 < c := zero_lt_one.trans hc
        have hlt : c * (‖w₁ - w₂‖ - ε) < ‖w₁ - w₂‖ := by
          have h1 : (1 + ε / (2 * ‖w₁ - w₂‖)) * (‖w₁ - w₂‖ - ε) =
              ‖w₁ - w₂‖ - ε / 2 - ε ^ 2 / (2 * ‖w₁ - w₂‖) := by
            field_simp [hpos.ne']
            ring
          have h2 : 0 < ε ^ 2 / (2 * ‖w₁ - w₂‖) := by positivity
          linarith
        calc
          ‖w₁ - w₂‖ - ε = c⁻¹ * (c * (‖w₁ - w₂‖ - ε)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
          _ < c⁻¹ * ‖w₁ - w₂‖ := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcpos)
      filter_upwards [eventually_inv_mul_norm_sub_le_dist_riemannianExp_smul_div p w₁ w₂ hc]
        with t ht
      exact hcinv.trans_le ht
  filter_upwards [hupper, hlower] with t hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end LocalAnalysis

section MyersSteenrod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]

/-- Palais's local exponential-conjugacy lemma: at every point `p : M`, a surjective metric
isometry `Φ : M ≃ᵢ N` is locally conjugate via the exponential maps to a linear isometry
`L : T_p M →ₗᵢ[ℝ] T_{Φ p} N`. -/
private theorem exists_linearIsometry_riemannianExp_conj (Φ : M ≃ᵢ N) (p : M) :
    ∃ (δ : ℝ) (L : TangentSpace I p →ₗᵢ[ℝ] TangentSpace J (Φ p)),
      0 < δ ∧ IsNormalDomain I M p (Metric.ball 0 δ) ∧
      ∀ w ∈ Metric.ball (0 : TangentSpace I p) δ,
        Φ (riemannianExp I M p w) = riemannianExp J N (Φ p) (L w) := by
  obtain ⟨ε, hε, hε_dom, hε_dist⟩ := exists_pos_dist_riemannianExp_smul_eq_abs (I := I) p
  -- Define the candidate tangent map `L₀ w` via the initial velocity of `t ↦ Φ (exp_p (t • w))`.
  let L₀ : TangentSpace I p → TangentSpace J (Φ p) :=
    fun w ↦ curveVelocity J (fun t : ℝ ↦ Φ (riemannianExp I M p (t • w))) 0
  have hL₀_zero : L₀ 0 = 0 := by
    dsimp only [L₀]
    have hconst : (fun t : ℝ ↦ Φ (riemannianExp I M p (t • (0 : TangentSpace I p)))) =
        fun _ ↦ Φ p := by
      funext t
      rw [smul_zero, riemannianExp_zero]
    rw [hconst, curveVelocity_const]
  -- On every unit ray `v`, `t ↦ Φ (exp_p (t • v))` agrees on `(-ε, ε)` with the radial geodesic
  -- with initial velocity `L₀ v`.
  have hunit_ray : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      EqOn (fun t : ℝ ↦ Φ (riemannianExp I M p (t • v)))
        (fun t : ℝ ↦ riemannianExp J N (Φ p) (t • L₀ v)) (Ioo (-ε) ε) := by
    intro v hv
    set γ : ℝ → N := fun t ↦ Φ (riemannianExp I M p (t • v))
    have hγ0 : γ 0 = Φ p := by simp [γ]
    have hγ_dist : ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, dist (γ s) (γ t) = |s - t| := by
      intro s hs t ht
      rw [Φ.dist_eq, hε_dist v hv s hs t ht]
    obtain ⟨u, -, -, hγ_eq⟩ := exists_eqOn_riemannianExp_smul_of_dist_eq_abs (I := J) hε hγ_dist
    have hγ_nhds : γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ riemannianExp J N (γ 0) (t • u) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩) hγ_eq
    have hu_eq : L₀ v = u := by
      change curveVelocity J γ 0 = u
      rw [hγ_nhds.curveVelocity_eq (I := J), curveVelocity_riemannianExp_smul_zero]
    intro t ht
    have h := hγ_eq ht
    rw [hγ0, ← hu_eq] at h
    exact h
  -- Homogeneity of `L₀` and exponential conjugacy on `B(0, ε)`.
  have hconj_ray : ∀ (w : TangentSpace I p) (t : ℝ), ‖t • w‖ < ε →
      Φ (riemannianExp I M p (t • w)) = riemannianExp J N (Φ p) (t • L₀ w) := by
    intro w t htw
    by_cases hw : w = 0
    · simp [hw, hL₀_zero]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set v : TangentSpace I p := ‖w‖⁻¹ • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      have hwv : w = ‖w‖ • v := by
        simp [v, smul_smul, mul_inv_cancel₀ hwn.ne']
      have hray := hunit_ray v hv
      have hLw : L₀ w = ‖w‖ • L₀ v := by
        have hnhds : (fun s : ℝ ↦ Φ (riemannianExp I M p (s • w))) =ᶠ[𝓝 (0 : ℝ)]
            (fun s : ℝ ↦ riemannianExp J N (Φ p) (s • (‖w‖ • L₀ v))) := by
          have hcont : ContinuousAt (fun s : ℝ ↦ s * ‖w‖) 0 := by fun_prop
          have hmem : (fun s : ℝ ↦ s * ‖w‖) ⁻¹' Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) :=
            hcont.preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)
          filter_upwards [hmem] with s hs
          have h := hray hs
          calc
            Φ (riemannianExp I M p (s • w))
                = Φ (riemannianExp I M p ((s * ‖w‖) • v)) := by
                  conv_lhs => rw [hwv]
                  rw [smul_smul]
            _ = riemannianExp J N (Φ p) ((s * ‖w‖) • L₀ v) := h
            _ = riemannianExp J N (Φ p) (s • (‖w‖ • L₀ v)) := by rw [smul_smul]
        change curveVelocity J (fun s : ℝ ↦ Φ (riemannianExp I M p (s • w))) 0 = ‖w‖ • L₀ v
        rw [hnhds.curveVelocity_eq (I := J), curveVelocity_riemannianExp_smul_zero]
      have ht_mem : t * ‖w‖ ∈ Ioo (-ε) ε := by
        rw [norm_smul, Real.norm_eq_abs] at htw
        have habs : |t * ‖w‖| < ε := by
          rw [abs_mul, abs_of_pos hwn]
          exact htw
        exact abs_lt.1 habs
      have h := hray ht_mem
      calc
        Φ (riemannianExp I M p (t • w))
            = Φ (riemannianExp I M p ((t * ‖w‖) • v)) := by
              conv_lhs => rw [hwv]
              rw [smul_smul]
        _ = riemannianExp J N (Φ p) ((t * ‖w‖) • L₀ v) := h
        _ = riemannianExp J N (Φ p) (t • L₀ w) := by rw [hLw, smul_smul]
  -- `L₀` preserves distances by the infinitesimal distance limit.
  have hL₀_dist : ∀ w₁ w₂ : TangentSpace I p, ‖L₀ w₁ - L₀ w₂‖ = ‖w₁ - w₂‖ := by
    intro w₁ w₂
    have h₁ := tendsto_dist_riemannianExp_smul_div (I := I) p w₁ w₂
    have h₂ := tendsto_dist_riemannianExp_smul_div (I := J) (Φ p) (L₀ w₁) (L₀ w₂)
    have heq : (fun t : ℝ ↦ dist (riemannianExp I M p (t • w₁))
        (riemannianExp I M p (t • w₂)) / t) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ dist (riemannianExp J N (Φ p) (t • L₀ w₁))
          (riemannianExp J N (Φ p) (t • L₀ w₂)) / t) := by
      have hsmul : ∀ w : TangentSpace I p, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t • w‖ < ε := by
        intro w
        have hc : Tendsto (fun t : ℝ ↦ ‖t • w‖) (𝓝 0) (𝓝 0) :=
          (by fun_prop : Continuous fun t : ℝ ↦ ‖t • w‖).tendsto' 0 0 (by simp)
        exact (hc.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)
      filter_upwards [hsmul w₁, hsmul w₂] with t ht₁ ht₂
      rw [← Φ.dist_eq, hconj_ray w₁ t ht₁, hconj_ray w₂ t ht₂]
    exact tendsto_nhds_unique (h₂.congr' heq.symm) h₁
  have hL₀_norm : ∀ w : TangentSpace I p, ‖L₀ w‖ = ‖w‖ := fun w ↦ by
    simpa only [hL₀_zero, sub_zero] using hL₀_dist w 0
  -- Polarization: `L₀` preserves inner products.
  have hL₀_inner : ∀ w₁ w₂ : TangentSpace I p, inner ℝ (L₀ w₁) (L₀ w₂) = inner ℝ w₁ w₂ := by
    intro w₁ w₂
    have h1 := norm_sub_sq_real (L₀ w₁) (L₀ w₂)
    have h2 := norm_sub_sq_real w₁ w₂
    rw [hL₀_dist, hL₀_norm, hL₀_norm] at h1
    linarith
  -- Inner-product preservation forces linearity.
  have hL₀_add : ∀ w₁ w₂ : TangentSpace I p, L₀ (w₁ + w₂) = L₀ w₁ + L₀ w₂ := by
    intro w₁ w₂
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hL₀_inner]
    ring
  have hL₀_smul : ∀ (a : ℝ) (w : TangentSpace I p), L₀ (a • w) = a • L₀ w := by
    intro a w
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hL₀_inner]
    ring
  let L : TangentSpace I p →ₗᵢ[ℝ] TangentSpace J (Φ p) :=
    { toFun := L₀
      map_add' := hL₀_add
      map_smul' := hL₀_smul
      norm_map' := hL₀_norm }
  obtain ⟨R, hR, hnormal⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  set δ := min ε R
  have hδ : 0 < δ := lt_min hε hR
  refine ⟨δ, L, hδ, hnormal.ball (Metric.ball_subset_ball (min_le_right _ _)) hδ, fun w hw ↦ ?_⟩
  have hwε : ‖(1 : ℝ) • w‖ < ε := by
    rw [one_smul]
    exact (mem_ball_zero_iff.mp hw).trans_le (min_le_left _ _)
  change Φ (riemannianExp I M p w) = riemannianExp J N (Φ p) (L₀ w)
  simpa only [one_smul] using hconj_ray w 1 hwε

/-- **Myers–Steenrod Theorem (local smoothness).** A surjective metric isometry between smooth,
boundaryless, finite-dimensional Riemannian manifolds is `C^∞` at every point. -/
theorem contMDiffAt_of_isRiemannianManifold (Φ : M ≃ᵢ N) (p : M) :
    ContMDiffAt I J ∞ Φ p := by
  obtain ⟨δ, L, -, hnormal, hconj⟩ :=
    Φ.exists_linearIsometry_riemannianExp_conj (I := I) (J := J) p
  have heq : Φ =ᶠ[𝓝 p]
      (riemannianExp J N (Φ p) ∘ L.toContinuousLinearMap ∘
        riemannianLog I M p (Metric.ball 0 δ)) := by
    filter_upwards [hnormal.image_mem_nhds] with q hq
    have hlog_mem : riemannianLog I M p (Metric.ball 0 δ) q ∈ Metric.ball 0 δ :=
      riemannianLog_mem hq
    have hexp_log : riemannianExp I M p (riemannianLog I M p (Metric.ball 0 δ) q) = q :=
      riemannianExp_riemannianLog hq
    simpa only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hexp_log] using
      hconj _ hlog_mem
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞
      (riemannianLog I M p (Metric.ball 0 δ)) p :=
    hnormal.contMDiffOn_riemannianLog.contMDiffAt hnormal.image_mem_nhds
  have hL : ContMDiffAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J (Φ p)) ∞
      L.toContinuousLinearMap (riemannianLog I M p (Metric.ball 0 δ) p) :=
    L.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace J (Φ p)) J ∞ (riemannianExp J N (Φ p))
      (L.toContinuousLinearMap (riemannianLog I M p (Metric.ball 0 δ) p)) := by
    rw [hnormal.riemannianLog_self, map_zero]
    exact contMDiffAt_riemannianExp (zero_mem_expDomain (Φ p))
  exact (hexp.comp p (hL.comp p hlog)).congr_of_eventuallyEq heq

/-- **Myers–Steenrod Theorem (global smoothness).** A surjective metric isometry between smooth,
boundaryless, finite-dimensional Riemannian manifolds is `C^∞`. -/
theorem contMDiff_of_isRiemannianManifold (Φ : M ≃ᵢ N) :
    ContMDiff I J ∞ Φ :=
  fun p ↦ Φ.contMDiffAt_of_isRiemannianManifold (I := I) (J := J) p

/-- **Myers–Steenrod Theorem (inner-product preservation).** The differential of a surjective
metric isometry between smooth, boundaryless, finite-dimensional Riemannian manifolds preserves
the Riemannian inner product at every point. -/
theorem inner_mfderiv_of_isRiemannianManifold (Φ : M ≃ᵢ N) (p : M) (v w : TangentSpace I p) :
    inner ℝ (mfderiv I J Φ p v) (mfderiv I J Φ p w) = inner ℝ v w := by
  obtain ⟨δ, L, hδ, -, hconj⟩ := Φ.exists_linearIsometry_riemannianExp_conj (I := I) (J := J) p
  have hmf : ∀ u : TangentSpace I p, mfderiv I J Φ p u = L u := by
    intro u
    set γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
    have hΦ_diff : MDifferentiableAt I J Φ (γ 0) := by
      have h0 : γ 0 = p := by simp [γ]
      rw [h0]
      exact (Φ.contMDiffAt_of_isRiemannianManifold (I := I) (J := J) p).mdifferentiableAt
        (by simp)
    have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
      (contMDiffAt_riemannianExp_smul_zero p u).mdifferentiableAt (by simp)
    have hmap := curveVelocityWithin_map (I := I) (J := J) (s := univ) hΦ_diff
      (uniqueDiffOn_univ 0 (mem_univ 0)) hγ_diff.mdifferentiableWithinAt
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ] at hmap
    have hγ0 : γ 0 = p := by simp [γ]
    have hvel : curveVelocity I γ 0 = u := curveVelocity_riemannianExp_smul_zero p u
    have hcomp_nhds : Φ ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ riemannianExp J N (Φ p) (t • L u) := by
      have hc : Tendsto (fun t : ℝ ↦ ‖t • u‖) (𝓝 0) (𝓝 0) :=
        (by fun_prop : Continuous fun t : ℝ ↦ ‖t • u‖).tendsto' 0 0 (by simp)
      filter_upwards [hc.eventually (Iio_mem_nhds hδ)] with t ht
      have h := hconj (t • u) (mem_ball_zero_iff.mpr ht)
      simpa only [Function.comp_apply, γ, map_smul] using h
    have hvel_comp : curveVelocity J (Φ ∘ γ) 0 = L u := by
      rw [hcomp_nhds.curveVelocity_eq (I := J), curveVelocity_riemannianExp_smul_zero]
    rw [hγ0, hvel] at hmap
    exact hmap.symm.trans hvel_comp
  rw [hmf v, hmf w, L.inner_map_map]

/-- The differential of a surjective metric isometry between smooth, boundaryless,
finite-dimensional Riemannian manifolds preserves tangent-vector norms. -/
theorem norm_mfderiv_of_isRiemannianManifold (Φ : M ≃ᵢ N) (p : M) (v : TangentSpace I p) :
    ‖mfderiv I J Φ p v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    Φ.inner_mfderiv_of_isRiemannianManifold (I := I) (J := J) p v v]

variable (I J) in
/-- **Myers–Steenrod Theorem.** Every surjective metric-space isometry `Φ : M ≃ᵢ N` between
smooth, boundaryless, finite-dimensional Riemannian manifolds upgrades to a smooth Riemannian
isometry `TauCeti.RiemannianIsometry I J M N`. -/
def toSmoothRiemannianIsometry (Φ : M ≃ᵢ N) : TauCeti.RiemannianIsometry I J M N where
  toEquiv := Φ.toEquiv
  contMDiff_toFun := Φ.contMDiff_of_isRiemannianManifold (I := I) (J := J)
  contMDiff_invFun := Φ.symm.contMDiff_of_isRiemannianManifold (I := J) (J := I)
  inner_mfderiv' := Φ.inner_mfderiv_of_isRiemannianManifold (I := I) (J := J)

/-- The underlying map of `Φ.toSmoothRiemannianIsometry I J` coincides with `Φ`. -/
@[simp]
theorem coe_toSmoothRiemannianIsometry (Φ : M ≃ᵢ N) :
    ⇑(Φ.toSmoothRiemannianIsometry I J) = Φ := by
  ext x
  rfl

/-- Pointwise evaluation of `Φ.toSmoothRiemannianIsometry I J`. -/
theorem toSmoothRiemannianIsometry_apply (Φ : M ≃ᵢ N) (x : M) :
    Φ.toSmoothRiemannianIsometry I J x = Φ x := by
  rw [coe_toSmoothRiemannianIsometry]

/-- `toSmoothRiemannianIsometry` commutes with inversion. -/
@[simp]
theorem toSmoothRiemannianIsometry_symm (Φ : M ≃ᵢ N) :
    (Φ.toSmoothRiemannianIsometry I J).symm = Φ.symm.toSmoothRiemannianIsometry J I := by
  ext y
  rw [coe_toSmoothRiemannianIsometry]
  apply Φ.injective
  rw [IsometryEquiv.apply_symm_apply, ← toSmoothRiemannianIsometry_apply (I := I) (J := J)]
  exact (Φ.toSmoothRiemannianIsometry I J).apply_symm_apply y

/-- `toSmoothRiemannianIsometry` sends the identity metric isometry to the identity Riemannian
isometry. -/
@[simp]
theorem toSmoothRiemannianIsometry_refl :
    (IsometryEquiv.refl M).toSmoothRiemannianIsometry I I =
      TauCeti.RiemannianIsometry.refl I M := by
  ext x
  rw [coe_toSmoothRiemannianIsometry, TauCeti.RiemannianIsometry.refl_apply]
  rfl

/-- `toSmoothRiemannianIsometry` commutes with composition. -/
theorem toSmoothRiemannianIsometry_trans
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''} [K.Boundaryless]
    {P : Type*} [MetricSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    [RiemannianBundle (fun z : P ↦ TangentSpace K z)]
    [IsContMDiffRiemannianBundle K ∞ G (fun z : P ↦ TangentSpace K z)]
    [IsRiemannianManifold K P]
    (Φ : M ≃ᵢ N) (Ψ : N ≃ᵢ P) :
    (Φ.trans Ψ).toSmoothRiemannianIsometry I K =
      (Φ.toSmoothRiemannianIsometry I J).trans (Ψ.toSmoothRiemannianIsometry J K) := by
  ext x
  rw [coe_toSmoothRiemannianIsometry, TauCeti.RiemannianIsometry.trans_apply,
    coe_toSmoothRiemannianIsometry, coe_toSmoothRiemannianIsometry, IsometryEquiv.trans_apply]

/-- Upgrading the metric isometry underlying a smooth Riemannian isometry recovers the original
Riemannian isometry. -/
@[simp]
theorem toSmoothRiemannianIsometry_toIsometryEquiv (Ψ : TauCeti.RiemannianIsometry I J M N) :
    (Ψ : M ≃ᵢ N).toSmoothRiemannianIsometry I J = Ψ := by
  ext x
  rw [coe_toSmoothRiemannianIsometry]
  rfl

variable (I J) in
/-- **Myers–Steenrod bijection.** On smooth, boundaryless, finite-dimensional Riemannian
manifolds, metric-space isometry equivalences are in canonical bijection with smooth Riemannian
isometries. -/
def riemannianIsometryEquiv :
    (M ≃ᵢ N) ≃ TauCeti.RiemannianIsometry I J M N where
  toFun := fun Φ ↦ Φ.toSmoothRiemannianIsometry I J
  invFun := fun Ψ ↦ (Ψ : M ≃ᵢ N)
  left_inv := fun Φ ↦ by
    ext x
    rw [IsometryClass.coe_coe, coe_toSmoothRiemannianIsometry]
  right_inv := fun Ψ ↦ toSmoothRiemannianIsometry_toIsometryEquiv Ψ

/-- Forward evaluation of `IsometryEquiv.riemannianIsometryEquiv`. -/
@[simp]
theorem riemannianIsometryEquiv_apply (Φ : M ≃ᵢ N) :
    riemannianIsometryEquiv (M := M) (N := N) I J Φ = Φ.toSmoothRiemannianIsometry I J := by
  rw [riemannianIsometryEquiv]
  rfl

/-- Inverse evaluation of `IsometryEquiv.riemannianIsometryEquiv`. -/
@[simp]
theorem riemannianIsometryEquiv_symm_apply (Ψ : TauCeti.RiemannianIsometry I J M N) :
    (riemannianIsometryEquiv (M := M) (N := N) I J).symm Ψ = (Ψ : M ≃ᵢ N) := by
  rw [riemannianIsometryEquiv]
  rfl

end MyersSteenrod

end IsometryEquiv

namespace Bundle.ContMDiffRiemannianMetric

section BundledMyersSteenrod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- **Myers–Steenrod Theorem for bundled Riemannian metrics.** Given smooth Riemannian metrics `g`
on `M` and `h` on `N` (with `M`, `N` boundaryless, finite-dimensional, `T₃`, and preconnected) and
a bijection `Φ : M ≃ N` preserving the intrinsic Riemannian extended distances, there exists a
smooth Riemannian isometry `Ψ : WithMetric g ≃ᵢᵣ WithMetric h` inducing `Φ`. -/
theorem nonempty_riemannianIsometry_of_edist_equiv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ N) (hΦ : ∀ x y : M, h.edist (Φ x) (Φ y) = g.edist x y) :
    ∃ Ψ : TauCeti.RiemannianIsometry I J (WithMetric g) (WithMetric h),
      ∀ x : M, (Ψ (WithMetric.toWithMetric g x)).ofWithMetric = Φ x := by
  have _ : RegularSpace (WithMetric g) := (WithMetric.homeomorph g).isInducing.regularSpace
  have _ : T0Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t0Space
  have _ : RegularSpace (WithMetric h) := (WithMetric.homeomorph h).isInducing.regularSpace
  have _ : T0Space (WithMetric h) := (WithMetric.homeomorph h).isEmbedding.t0Space
  have _ : PreconnectedSpace (WithMetric g) :=
    ⟨by
      simpa only [Set.image_univ, Homeomorph.range_coe] using
        isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn⟩
  have _ : PreconnectedSpace (WithMetric h) :=
    ⟨by
      simpa only [Set.image_univ, Homeomorph.range_coe] using
        isPreconnected_univ.image _ (WithMetric.homeomorph h).symm.continuous.continuousOn⟩
  let _ : MetricSpace (WithMetric g) := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)
  let _ : MetricSpace (WithMetric h) := TauCeti.MetricSpace.ofRiemannianMetric J (WithMetric h)
  let Φw : WithMetric g ≃ WithMetric h :=
    (WithMetric.equiv g).trans (Φ.trans (WithMetric.equiv h).symm)
  have hΦw_iso : Isometry Φw := by
    intro x y
    rw [IsRiemannianManifold.out (I := J), IsRiemannianManifold.out (I := I)]
    have hx : x = WithMetric.toWithMetric g x.ofWithMetric :=
      (WithMetric.toWithMetric_ofWithMetric g x).symm
    have hy : y = WithMetric.toWithMetric g y.ofWithMetric :=
      (WithMetric.toWithMetric_ofWithMetric g y).symm
    have hgx : g.edist x.ofWithMetric y.ofWithMetric =
        Manifold.riemannianEDist I x y := by
      simpa only [← hx, ← hy] using
        g.edist_eq_riemannianEDist_withMetric x.ofWithMetric y.ofWithMetric
    have hhy : h.edist (Φ x.ofWithMetric) (Φ y.ofWithMetric) =
        Manifold.riemannianEDist J (Φw x) (Φw y) := by
      simpa only [Φw, Equiv.trans_apply, WithMetric.equiv_apply,
        WithMetric.equiv_symm_apply] using
        h.edist_eq_riemannianEDist_withMetric (Φ x.ofWithMetric) (Φ y.ofWithMetric)
    rw [← hhy, hΦ, hgx]
  let Φiso : WithMetric g ≃ᵢ WithMetric h :=
    { toEquiv := Φw
      isometry_toFun := hΦw_iso }
  refine ⟨Φiso.toSmoothRiemannianIsometry I J, fun x ↦ ?_⟩
  simp [Φiso, Φw]

end BundledMyersSteenrod

end Bundle.ContMDiffRiemannianMetric

section FlatTorusWitness

/-- Smoothness of right translation on `UnitAddTorus (Fin 3)`, deduced via the Euclidean
covering map `UnitAddTorus.ofEuclidean 3`. -/
private theorem contMDiff_add_right_torus3 (b : UnitAddTorus (Fin 3)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) ∞
      (fun z : UnitAddTorus (Fin 3) ↦ z + b) := by
  rw [← (UnitAddTorus.isLocalDiffeomorph_ofEuclidean (n := 3) ∞).contMDiff_comp_iff
    (UnitAddTorus.surjective_ofEuclidean 3) le_rfl]
  obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 3 b
  have heq : ((fun z : UnitAddTorus (Fin 3) ↦ z + UnitAddTorus.ofEuclidean 3 y) ∘
      UnitAddTorus.ofEuclidean 3) =
      UnitAddTorus.ofEuclidean 3 ∘ fun x : EuclideanSpace ℝ (Fin 3) ↦ x + y := by
    funext x
    exact (UnitAddTorus.ofEuclidean_add x y).symm
  rw [heq]
  exact (UnitAddTorus.contMDiff_ofEuclidean ∞).comp
    (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))

/-- Differential of right translation on `UnitAddTorus (Fin 3)` acts as the identity on
`Fin 3 → ℝ`. -/
private theorem mfderiv_add_right_torus3 (b z : UnitAddTorus (Fin 3)) (v : Fin 3 → ℝ)
    (i : Fin 3) :
    (mfderiv (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (fun u : UnitAddTorus (Fin 3) ↦ u + b) z v : Fin 3 → ℝ) i = v i := by
  let IT3 := ModelWithCorners.pi (fun _ : Fin 3 ↦ 𝓘(ℝ))
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 3 z
  obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 3 b
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm v
  have hvE :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) IT3 (UnitAddTorus.ofEuclidean 3) x vE = v := by
    rw [UnitAddTorus.mfderiv_ofEuclidean_apply]
    rfl
  have h1 := DFunLike.congr_fun (mfderiv_comp x
    ((contMDiff_add_right_torus3 (UnitAddTorus.ofEuclidean 3 y)).mdifferentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0) (UnitAddTorus.ofEuclidean 3 x))
    ((UnitAddTorus.contMDiff_ofEuclidean ∞).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) x)) vE
  rw [ContinuousLinearMap.comp_apply] at h1
  have hcomp_eq : ((fun u : UnitAddTorus (Fin 3) ↦ u + UnitAddTorus.ofEuclidean 3 y) ∘
      UnitAddTorus.ofEuclidean 3) =
      UnitAddTorus.ofEuclidean 3 ∘ fun w : EuclideanSpace ℝ (Fin 3) ↦ w + y := by
    funext w
    exact (UnitAddTorus.ofEuclidean_add w y).symm
  have hshift : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ w + y) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ((hasFDerivAt_id x).add_const y).hasMFDerivAt
  have hcov := (UnitAddTorus.hasMFDerivAt_ofEuclidean (x + y)).comp x hshift
  have h2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) IT3
      ((fun u : UnitAddTorus (Fin 3) ↦ u + UnitAddTorus.ofEuclidean 3 y) ∘
        UnitAddTorus.ofEuclidean 3) x vE : Fin 3 → ℝ) i = v i := by
    rw [hcomp_eq, hcov.mfderiv]
    rfl
  have hstep1 : (mfderiv IT3 IT3 (fun u : UnitAddTorus (Fin 3) ↦ u + UnitAddTorus.ofEuclidean 3 y)
      (UnitAddTorus.ofEuclidean 3 x) v : Fin 3 → ℝ) i =
      (mfderiv IT3 IT3 (fun u : UnitAddTorus (Fin 3) ↦ u + UnitAddTorus.ofEuclidean 3 y)
        (UnitAddTorus.ofEuclidean 3 x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) IT3 (UnitAddTorus.ofEuclidean 3) x vE) :
        Fin 3 → ℝ) i := by
    rw [hvE]
  have hstep2 := congrFun h1.symm i
  exact (hstep1.trans hstep2).trans h2

/-- Translation on `UnitAddTorus (Fin 3)` by any vector `a` preserves the flat Riemannian extended
distance. -/
private theorem flatMetric_edist_add_right (a x y : UnitAddTorus (Fin 3)) :
    (UnitAddTorus.flatMetric 3).edist (x + a) (y + a) =
      (UnitAddTorus.flatMetric 3).edist x y := by
  let IT3 := ModelWithCorners.pi (fun _ : Fin 3 ↦ 𝓘(ℝ))
  let g := UnitAddTorus.flatMetric 3
  let Φw : WithMetric g ≃ WithMetric g :=
    { toFun := fun z ↦ WithMetric.toWithMetric g (z.ofWithMetric + a)
      invFun := fun z ↦ WithMetric.toWithMetric g (z.ofWithMetric + (-a))
      left_inv := fun z ↦ by
        simp only [add_neg_cancel_right, WithMetric.toWithMetric_ofWithMetric]
      right_inv := fun z ↦ by
        simp only [neg_add_cancel_right, WithMetric.toWithMetric_ofWithMetric] }
  have hcont_to : ContMDiff IT3 IT3 ∞ Φw := by
    change ContMDiff IT3 IT3 ∞
      (WithMetric.toWithMetric g ∘
        (fun u : UnitAddTorus (Fin 3) ↦ u + a) ∘ WithMetric.ofWithMetric)
    exact WithMetric.contMDiff_toWithMetric.comp
      ((contMDiff_add_right_torus3 a).comp WithMetric.contMDiff_ofWithMetric)
  have hcont_inv : ContMDiff IT3 IT3 ∞ Φw.symm := by
    change ContMDiff IT3 IT3 ∞
      (WithMetric.toWithMetric g ∘
        (fun u : UnitAddTorus (Fin 3) ↦ u + (-a)) ∘ WithMetric.ofWithMetric)
    exact WithMetric.contMDiff_toWithMetric.comp
      ((contMDiff_add_right_torus3 (-a)).comp WithMetric.contMDiff_ofWithMetric)
  let D : Diffeomorph IT3 IT3 (WithMetric g) (WithMetric g) ∞ :=
    { toEquiv := Φw
      contMDiff_toFun := hcont_to
      contMDiff_invFun := hcont_inv }
  let Φ : TauCeti.RiemannianIsometry IT3 IT3 (WithMetric g) (WithMetric g) :=
    { toDiffeomorph := D
      inner_mfderiv' := fun z v w ↦ by
        have hcomp : ∀ (u : TangentSpace IT3 z) (i : Fin 3),
            (mfderiv IT3 IT3 (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3))
              (D z) (mfderiv IT3 IT3 D z u) : Fin 3 → ℝ) i =
            (mfderiv IT3 IT3 (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3))
              z u : Fin 3 → ℝ) i := by
          intro u i
          have h1 := DFunLike.congr_fun (mfderiv_comp z
            ((WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞)).mdifferentiable
              (by simp : (∞ : ℕ∞ω) ≠ 0) (D z))
            (D.contMDiff.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) z)) u
          rw [ContinuousLinearMap.comp_apply] at h1
          have hfun : ((WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)) ∘ D) =
              (fun y : UnitAddTorus (Fin 3) ↦ y + a) ∘
                (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)) := by
            funext y
            rfl
          have h2 := DFunLike.congr_fun (mfderiv_comp z
            ((contMDiff_add_right_torus3 a).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
              z.ofWithMetric)
            ((WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞)).mdifferentiable
              (by simp : (∞ : ℕ∞ω) ≠ 0) z)) u
          rw [ContinuousLinearMap.comp_apply] at h2
          have hs1 := congrFun h1.symm i
          have hs2 : (mfderiv IT3 IT3
              ((WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)) ∘ D)
              z u : Fin 3 → ℝ) i =
              (mfderiv IT3 IT3
                ((fun y : UnitAddTorus (Fin 3) ↦ y + a) ∘
                  (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)))
                z u : Fin 3 → ℝ) i := by
            rw [hfun]
          have hs3 := congrFun h2 i
          have hs4 := mfderiv_add_right_torus3 a z.ofWithMetric
            (mfderiv IT3 IT3
              (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)) z u) i
          exact ((hs1.trans hs2).trans hs3).trans hs4
        rw [WithMetric.inner_def, WithMetric.inner_def]
        dsimp only [g]
        have hl := UnitAddTorus.flatMetric_inner (n := 3) (D z).ofWithMetric
          (mfderiv IT3 IT3 (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3))
            (D z) (mfderiv IT3 IT3 D z v))
          (mfderiv IT3 IT3 (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3))
            (D z) (mfderiv IT3 IT3 D z w))
        have hr := UnitAddTorus.flatMetric_inner (n := 3) z.ofWithMetric
          (mfderiv IT3 IT3 (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)) z v)
          (mfderiv IT3 IT3 (WithMetric.ofWithMetric : WithMetric g → UnitAddTorus (Fin 3)) z w)
        refine hl.trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans hr.symm)
        rw [hcomp v i, hcomp w i] }
  rw [g.edist_eq_riemannianEDist_withMetric, g.edist_eq_riemannianEDist_withMetric]
  exact Φ.riemannianEDist_eq (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)

/-- Concrete half-period translation vector on `UnitAddTorus (Fin 3)`, shown to be nonzero. -/
private def halfShiftTorus3 : UnitAddTorus (Fin 3) :=
  fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)

private theorem halfShiftTorus3_ne_zero : halfShiftTorus3 ≠ 0 := by
  intro h
  have h0 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := congrFun h 0
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hk' : (k : ℝ) = 1 / 2 := by simpa using hk
  have h1 : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show ((2 * k : ℤ) : ℝ) = (1 : ℝ) by push_cast; linarith)
  omega

namespace IsometryEquiv

/-- Concrete non-degenerate witness for `IsometryEquiv.toSmoothRiemannianIsometry` on the flat
3-torus `WithMetric (UnitAddTorus.flatMetric 3)`: translating by a nonzero vector produces a
genuine nontrivial smooth Riemannian isometry whose value at `0` is nonzero. -/
theorem exists_nontrivial_toRiemannianIsometry_flatTorus :
    have _ : RegularSpace (WithMetric (UnitAddTorus.flatMetric 3)) :=
      (WithMetric.homeomorph _).isInducing.regularSpace
    have _ : T0Space (WithMetric (UnitAddTorus.flatMetric 3)) :=
      (WithMetric.homeomorph _).isEmbedding.t0Space
    have _ : PreconnectedSpace (WithMetric (UnitAddTorus.flatMetric 3)) :=
      ⟨by
        simpa only [Set.image_univ, Homeomorph.range_coe] using
          isPreconnected_univ.image _ (WithMetric.homeomorph _).symm.continuous.continuousOn⟩
    let _ : MetricSpace (WithMetric (UnitAddTorus.flatMetric 3)) :=
      TauCeti.MetricSpace.ofRiemannianMetric (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (WithMetric (UnitAddTorus.flatMetric 3))
    ∃ Φ : WithMetric (UnitAddTorus.flatMetric 3) ≃ᵢ
        WithMetric (UnitAddTorus.flatMetric 3),
      (Φ.toSmoothRiemannianIsometry (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (WithMetric.toWithMetric (UnitAddTorus.flatMetric 3) 0)).ofWithMetric ≠ 0 := by
  have _ : RegularSpace (WithMetric (UnitAddTorus.flatMetric 3)) :=
    (WithMetric.homeomorph _).isInducing.regularSpace
  have _ : T0Space (WithMetric (UnitAddTorus.flatMetric 3)) :=
    (WithMetric.homeomorph _).isEmbedding.t0Space
  have _ : PreconnectedSpace (WithMetric (UnitAddTorus.flatMetric 3)) :=
    ⟨by
      simpa only [Set.image_univ, Homeomorph.range_coe] using
        isPreconnected_univ.image _ (WithMetric.homeomorph _).symm.continuous.continuousOn⟩
  let _ : MetricSpace (WithMetric (UnitAddTorus.flatMetric 3)) :=
    TauCeti.MetricSpace.ofRiemannianMetric (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (WithMetric (UnitAddTorus.flatMetric 3))
  let Φw : WithMetric (UnitAddTorus.flatMetric 3) ≃ WithMetric (UnitAddTorus.flatMetric 3) :=
    { toFun := fun z ↦ WithMetric.toWithMetric (UnitAddTorus.flatMetric 3)
        (z.ofWithMetric + halfShiftTorus3)
      invFun := fun z ↦ WithMetric.toWithMetric (UnitAddTorus.flatMetric 3)
        (z.ofWithMetric + (-halfShiftTorus3))
      left_inv := fun z ↦ by
        simp only [add_neg_cancel_right, WithMetric.toWithMetric_ofWithMetric]
      right_inv := fun z ↦ by
        simp only [neg_add_cancel_right, WithMetric.toWithMetric_ofWithMetric] }
  let Φ : WithMetric (UnitAddTorus.flatMetric 3) ≃ᵢ WithMetric (UnitAddTorus.flatMetric 3) :=
    { toEquiv := Φw
      isometry_toFun := fun x y ↦ by
        rw [IsRiemannianManifold.out (I := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)),
          IsRiemannianManifold.out (I := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))]
        have hx := (UnitAddTorus.flatMetric 3).edist_eq_riemannianEDist_withMetric
          x.ofWithMetric y.ofWithMetric
        have hxa := (UnitAddTorus.flatMetric 3).edist_eq_riemannianEDist_withMetric
          (x.ofWithMetric + halfShiftTorus3) (y.ofWithMetric + halfShiftTorus3)
        rw [WithMetric.toWithMetric_ofWithMetric, WithMetric.toWithMetric_ofWithMetric] at hx
        rw [← hx, ← flatMetric_edist_add_right halfShiftTorus3 x.ofWithMetric y.ofWithMetric]
        simpa only [Φw, Equiv.coe_fn_mk] using hxa.symm }
  refine ⟨Φ, ?_⟩
  rw [IsometryEquiv.toSmoothRiemannianIsometry_apply]
  have hval : (Φ (WithMetric.toWithMetric (UnitAddTorus.flatMetric 3) 0)).ofWithMetric =
      halfShiftTorus3 := by
    change (0 : UnitAddTorus (Fin 3)) + halfShiftTorus3 = halfShiftTorus3
    exact zero_add halfShiftTorus3
  rw [hval]
  exact halfShiftTorus3_ne_zero

end IsometryEquiv

namespace Bundle.ContMDiffRiemannianMetric

/-- Concrete non-degenerate witness for
`Bundle.ContMDiffRiemannianMetric.nonempty_riemannianIsometry_of_edist_equiv` on the flat 3-torus
`UnitAddTorus (Fin 3)`. -/
theorem exists_nontrivial_riemannianIsometry_flatTorus_of_edist_equiv :
    ∃ Ψ : TauCeti.RiemannianIsometry (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (WithMetric (UnitAddTorus.flatMetric 3)) (WithMetric (UnitAddTorus.flatMetric 3)),
      (Ψ (WithMetric.toWithMetric (UnitAddTorus.flatMetric 3) 0)).ofWithMetric ≠ 0 := by
  obtain ⟨Ψ, hΨ⟩ := (UnitAddTorus.flatMetric 3).nonempty_riemannianIsometry_of_edist_equiv
    (UnitAddTorus.flatMetric 3) (Equiv.addRight halfShiftTorus3)
    (flatMetric_edist_add_right halfShiftTorus3)
  refine ⟨Ψ, ?_⟩
  rw [hΨ 0]
  change 0 + halfShiftTorus3 ≠ 0
  rw [zero_add]
  exact halfShiftTorus3_ne_zero

end Bundle.ContMDiffRiemannianMetric

end FlatTorusWitness

end
