module

public import PaperLib.Geometry.Metric.ComparisonAngle.CATZero
public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Point-Triple Alexandrov Angles in $\mathrm{CAT}(0)$ Spaces

This module develops point-triple Alexandrov angles, their upper semicontinuity, and the sharp
isosceles acute-angle bound in $\mathrm{CAT}(0)$ metric spaces:

- Point-triple Alexandrov angles (`Metric.catZeroAngle`), symmetry, degenerate self-angles,
  $[0, \pi]$ bounds, infimum and comparison-angle characterizations, geodesic ray-invariance
  (`Metric.catZeroAngle_catZeroGeodesic_left`), triangle inequality, and collinearity equality
  $\angle_p(x, y) = \pi$.
- Exact compatibility with `InnerProductGeometry.angle` in real inner product spaces
  (`Metric.catZeroAngle_eq_innerProduct_angle`).
- Filter and sequential upper semicontinuity (`Metric.catZeroAngle_eventually_lt_add`,
  `Metric.upperSemicontinuousAt_catZeroAngle`).
- The isosceles arccosine bound (`Metric.catZeroAngle_le_arccos_of_dist_le`), acute-angle
  estimate (`Metric.catZeroAngle_lt_pi_div_two_of_dist_le`), and Euclidean $\mathbb{R}^2$
  isosceles and right-triangle sharpness witnesses.

## Main declarations

- `Metric.catZeroAngle`: point-triple Alexandrov angle $\angle_p(x, y)$ along canonical
  minimizing geodesics.
- `Metric.catZeroAngle_eventually_lt_add`, `Metric.upperSemicontinuousAt_catZeroAngle`: filter
  and topological upper semicontinuity of `Metric.catZeroAngle`.
- `Metric.catZeroAngle_le_arccos_of_dist_le`, `Metric.catZeroAngle_lt_pi_div_two_of_dist_le`:
  sharp isosceles acute-angle bounds.
- `Metric.catZeroAngle_eq_innerProduct_angle`: agreement with `InnerProductGeometry.angle` in real
  inner product spaces.

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Metric

section PointAngle

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Point-triple Alexandrov angle $\angle_p(x, y) = \angle_p([p, x], [p, y])$ in a $\mathrm{CAT}(0)$
metric space. -/
noncomputable def catZeroAngle (p x y : X) : ℝ :=
  alexandrovAngle (TauCeti.catZeroGeodesic p x) (TauCeti.catZeroGeodesic p y)

theorem catZeroAngle_def (p x y : X) :
    catZeroAngle p x y =
      alexandrovAngle (TauCeti.catZeroGeodesic p x) (TauCeti.catZeroGeodesic p y) :=
  rfl

theorem catZeroAngle_comm (p x y : X) : catZeroAngle p x y = catZeroAngle p y x :=
  alexandrovAngle_comm (by simp)

@[simp, grind =]
theorem catZeroAngle_left_self (p y : X) : catZeroAngle p p y = Real.pi / 2 :=
  alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr fun _ ↦ by simp)

@[simp, grind =]
theorem catZeroAngle_right_self (p x : X) : catZeroAngle p x p = Real.pi / 2 := by
  rw [catZeroAngle_comm, catZeroAngle_left_self]

theorem catZeroAngle_mem_Icc (p x y : X) : catZeroAngle p x y ∈ Icc 0 Real.pi := by
  by_cases hx : x = p
  · subst hx; rw [catZeroAngle_left_self]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  by_cases hy : y = p
  · subst hy; rw [catZeroAngle_right_self]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact alexandrovAngle_mem_Icc_of_isCATZeroSpace hx hy
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x) (TauCeti.isGeodesicSegment_catZeroGeodesic p y)

theorem catZeroAngle_nonneg (p x y : X) : 0 ≤ catZeroAngle p x y := (catZeroAngle_mem_Icc p x y).1

theorem catZeroAngle_le_pi (p x y : X) : catZeroAngle p x y ≤ Real.pi :=
  (catZeroAngle_mem_Icc p x y).2

theorem catZeroAngle_eq_sInf {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    catZeroAngle p x y =
      sInf ((fun q : ℝ × ℝ ↦
          comparisonAngle p (TauCeti.catZeroGeodesic p x q.1) (TauCeti.catZeroGeodesic p y q.2)) ''
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
  alexandrovAngle_eq_sInf_of_isCATZeroSpace hx hy
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x) (TauCeti.isGeodesicSegment_catZeroGeodesic p y)

theorem catZeroAngle_le_comparisonAngle_apply {p x y : X} (hx : x ≠ p) (hy : y ≠ p)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    catZeroAngle p x y ≤
      comparisonAngle p (TauCeti.catZeroGeodesic p x s) (TauCeti.catZeroGeodesic p y t) :=
  alexandrovAngle_le_comparisonAngle_of_isCATZeroSpace hx hy
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x) (TauCeti.isGeodesicSegment_catZeroGeodesic p y)
    hs ht

theorem catZeroAngle_le_comparisonAngle (p x y : X) :
    catZeroAngle p x y ≤ comparisonAngle p x y := by
  by_cases hx : x = p
  · subst hx; simp
  by_cases hy : y = p
  · subst hy; simp
  exact alexandrovAngle_le_comparisonAngle_endpoints_of_isCATZeroSpace hx hy
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x) (TauCeti.isGeodesicSegment_catZeroGeodesic p y)

@[simp, grind =]
theorem catZeroAngle_self {p x : X} (hx : x ≠ p) : catZeroAngle p x x = 0 :=
  le_antisymm ((catZeroAngle_le_comparisonAngle p x x).trans_eq (comparisonAngle_self hx))
    (catZeroAngle_nonneg p x x)

/-- Ray-invariance of `catZeroAngle`: replacing $x$ by $[p, x](s)$ ($s \in (0, 1]$) preserves
$\angle_p(x, y)$. -/
theorem catZeroAngle_catZeroGeodesic_left {p x y : X} (hx : x ≠ p) (hy : y ≠ p) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    catZeroAngle p (TauCeti.catZeroGeodesic p x s) y = catZeroAngle p x y := by
  have htend_mul : Tendsto (fun q : ℝ × ℝ ↦ (q.1 * s, q.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
    change Tendsto (Prod.map (fun u : ℝ ↦ u * s) id)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
    refine Tendsto.prodMap (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) tendsto_id
    · simpa only [zero_mul] using
        (Continuous.tendsto (f := fun u : ℝ ↦ u * s) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos hu hs.1
  have hlim := ((hasAlexandrovAngle_of_isCATZeroSpace hx hy
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x)
    (TauCeti.isGeodesicSegment_catZeroGeodesic p y)).tendsto_alexandrovAngle).comp htend_mul
  refine alexandrovAngle_eq_of_tendsto (hlim.congr' ?_)
  have hseg : TauCeti.IsGeodesicSegment
      (fun u ↦ TauCeti.catZeroGeodesic p x (AffineMap.lineMap 0 s u))
      p (TauCeti.catZeroGeodesic p x s) := by
    simpa only [TauCeti.catZeroGeodesic_zero] using
      (TauCeti.isGeodesicSegment_catZeroGeodesic p x).comp_lineMap
        (left_mem_Icc.2 zero_le_one) ⟨hs.1.le, hs.2⟩
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one)
    (Ioo_mem_nhdsGT zero_lt_one)] with ⟨u, v⟩ ⟨hu, _⟩
  simp only [Function.comp_apply, TauCeti.catZeroGeodesic_zero]
  rw [← hseg.eq_catZeroGeodesic ⟨hu.1.le, hu.2.le⟩, AffineMap.lineMap_apply_ring', sub_zero,
    add_zero]

theorem catZeroAngle_triangle {p x y z : X} (hx : x ≠ p) (hy : y ≠ p) (hz : z ≠ p) :
    catZeroAngle p x z ≤ catZeroAngle p x y + catZeroAngle p y z :=
  alexandrovAngle_triangle_of_isCATZeroSpace hx hy hz
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x)
    (TauCeti.isGeodesicSegment_catZeroGeodesic p y)
    (TauCeti.isGeodesicSegment_catZeroGeodesic p z)

/-- Distance to any point `p` is convex along any minimizing geodesic segment in a $\mathrm{CAT}(0)$
space. -/
theorem convexOn_dist_of_isGeodesicSegment (p : X) {γ : ℝ → X} {a b : X}
    (hγ : TauCeti.IsGeodesicSegment γ a b) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ dist p (γ t)) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hαβ ↦ ?_⟩
  dsimp only [smul_eq_mul]
  set u := α * s + β * t
  have hu : u ∈ Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hs ht hα hβ hαβ
  rcases eq_or_lt_of_le (show 0 ≤ dist (γ s) (γ t) from dist_nonneg) with hd0 | hd_pos
  · have hst : γ s = γ t := dist_eq_zero.mp hd0.symm
    have hdu : dist (γ s) (γ u) = 0 := by
      rw [hγ.dist_eq s hs u hu]
      rcases eq_or_lt_of_le (show 0 ≤ dist a b from dist_nonneg) with hab0 | hab_pos
      · rw [← hab0, mul_zero]
      · have hs_t : s - t = 0 := by
          have h_eq : |s - t| * dist a b = 0 := by
            have := hγ.dist_eq s hs t ht
            linarith
          rcases mul_eq_zero.mp h_eq with h1 | h2
          · exact abs_eq_zero.mp h1
          · linarith
        have hst_eq : s = t := sub_eq_zero.mp hs_t
        have hsu : s = u := by dsimp [u]; rw [← hst_eq]; linear_combination -s * hαβ
        rw [hsu, sub_self, abs_zero, zero_mul]
    have hsu : γ s = γ u := dist_eq_zero.mp hdu
    rw [← hsu, ← hst]
    have hsm : α * dist p (γ s) + β * dist p (γ s) = (α + β) * dist p (γ s) := by ring
    rw [hsm, hαβ, one_mul]
  · wlog hst : s ≤ t generalizing s t α β
    · have hts : t ≤ s := le_of_not_ge hst
      rw [add_comm α β] at hαβ
      have hu' : β * t + α * s ∈ Icc (0 : ℝ) 1 := by
        simpa only [add_comm (β * t) (α * s)] using hu
      have hcomm := this t ht s hs β α hβ hα hαβ hu' (by rw [dist_comm]; exact hd_pos) hts
      simpa only [add_comm (β * t) (α * s), add_comm (β * dist p (γ t)) (α * dist p (γ s))]
        using hcomm
    have h_line : TauCeti.IsGeodesicSegment
        (fun w ↦ γ (AffineMap.lineMap s t w)) (γ s) (γ t) :=
      hγ.comp_lineMap hs ht
    have h_beta_mem : β ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
    have h_line_u : AffineMap.lineMap s t β = u := by
      rw [AffineMap.lineMap_apply_module']
      dsimp [u]
      linear_combination -s * hαβ
    have hcmp := h_line.dist_sq_le p h_beta_mem
    rw [h_line_u, hγ.dist_eq s hs t ht, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hcmp
    have h1m : 1 - β = α := by linarith
    rw [h1m] at hcmp
    have h_quad : (α * dist p (γ s) + β * dist p (γ t)) ^ 2 -
        (α * dist p (γ s) ^ 2 + β * dist p (γ t) ^ 2 - β * α * ((t - s) * dist a b) ^ 2) =
        α * β * (((t - s) * dist a b) ^ 2 - (dist p (γ s) - dist p (γ t)) ^ 2) := by
      calc
        (α * dist p (γ s) + β * dist p (γ t)) ^ 2 -
            (α * dist p (γ s) ^ 2 + β * dist p (γ t) ^ 2 - β * α * ((t - s) * dist a b) ^ 2)
          = (α * dist p (γ s) + β * dist p (γ t)) ^ 2 -
              (α + β) * (α * dist p (γ s) ^ 2 + β * dist p (γ t) ^ 2) +
              β * α * ((t - s) * dist a b) ^ 2 := by rw [hαβ, one_mul]; ring
        _ = α * β * (((t - s) * dist a b) ^ 2 - (dist p (γ s) - dist p (γ t)) ^ 2) := by ring
    have h_lip : (dist p (γ s) - dist p (γ t)) ^ 2 ≤ ((t - s) * dist a b) ^ 2 := by
      have htri : |dist p (γ s) - dist p (γ t)| ≤ (t - s) * dist a b := by
        have h1 := abs_dist_sub_le (γ s) (γ t) p
        rw [dist_comm (γ s) p, dist_comm (γ t) p, hγ.dist_eq s hs t ht,
          abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at h1
        exact h1
      have hsq : (dist p (γ s) - dist p (γ t)) ^ 2 ≤ ((t - s) * dist a b) ^ 2 := by
        nlinarith [abs_le.mp htri, show 0 ≤ (t - s) * dist a b by positivity]
      exact hsq
    have h_nn : 0 ≤ α * β * (((t - s) * dist a b) ^ 2 -
        (dist p (γ s) - dist p (γ t)) ^ 2) := by
      exact mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr h_lip)
    have htri_sq : dist p (γ u) ^ 2 ≤ (α * dist p (γ s) + β * dist p (γ t)) ^ 2 := by linarith
    have h_nn1 : 0 ≤ dist p (γ u) := dist_nonneg
    have h_nn2 : 0 ≤ α * dist p (γ s) + β * dist p (γ t) := by positivity
    nlinarith

theorem catZeroAngle_eq_pi_of_dist_eq_add {p x y : X} (hx : x ≠ p) (hy : y ≠ p)
    (h : dist x y = dist x p + dist p y) : catZeroAngle p x y = Real.pi := by
  refine le_antisymm (catZeroAngle_le_pi p x y) ?_
  rw [catZeroAngle_eq_sInf hx hy]
  refine le_csInf ⟨_, ⟨(1, 1), ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  set u := TauCeti.catZeroGeodesic p x s
  set v := TauCeti.catZeroGeodesic p y t
  have hpu : dist p u = s * dist p x :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x).dist_source_apply ⟨hs.1.le, hs.2⟩
  have hux : dist u x = (1 - s) * dist p x :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x).dist_apply_target ⟨hs.1.le, hs.2⟩
  have hpv : dist p v = t * dist p y :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic p y).dist_source_apply ⟨ht.1.le, ht.2⟩
  have hvy : dist v y = (1 - t) * dist p y :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic p y).dist_apply_target ⟨ht.1.le, ht.2⟩
  have hu : u ≠ p := fun h0 ↦
    (mul_pos hs.1 (dist_pos.2 hx.symm)).ne' (by rw [h0, dist_self] at hpu; exact hpu.symm)
  have hv : v ≠ p := fun h0 ↦
    (mul_pos ht.1 (dist_pos.2 hy.symm)).ne' (by rw [h0, dist_self] at hpv; exact hpv.symm)
  have huv : dist u v = dist u p + dist p v := by
    refine le_antisymm (dist_triangle u p v) ?_
    have h4 : dist x y ≤ dist x u + dist u v + dist v y := by
      linarith [dist_triangle x u y, dist_triangle u v y]
    rw [dist_comm x p] at h; rw [dist_comm x u] at h4; rw [dist_comm u p]
    linarith
  exact ((comparisonAngle_eq_pi_iff hu hv).2 huv).ge

/-- Filter and sequential upper semicontinuity of `catZeroAngle`: if $(p_\alpha, x_\alpha, y_\alpha)
\to (p, x, y)$ with $x \ne p$ and $y \ne p$, then eventually $\angle_{p_\alpha}(x_\alpha, y_\alpha)
< \angle_p(x, y) + \varepsilon$. -/
theorem catZeroAngle_eventually_lt_add {α : Type*} {l : Filter α} {fp fx fy : α → X}
    {p x y : X} (hp : Tendsto fp l (𝓝 p)) (hx' : Tendsto fx l (𝓝 x)) (hy' : Tendsto fy l (𝓝 y))
    (hx : x ≠ p) (hy : y ≠ p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, catZeroAngle (fp a) (fx a) (fy a) < catZeroAngle p x y + ε := by
  have hlt : sInf ((fun q : ℝ × ℝ ↦
      comparisonAngle p (TauCeti.catZeroGeodesic p x q.1) (TauCeti.catZeroGeodesic p y q.2)) ''
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) < catZeroAngle p x y + ε / 2 := by
    rw [← catZeroAngle_eq_sInf hx hy]; linarith
  have hne : ((fun q : ℝ × ℝ ↦
      comparisonAngle p (TauCeti.catZeroGeodesic p x q.1) (TauCeti.catZeroGeodesic p y q.2)) ''
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)).Nonempty :=
    ⟨_, ⟨(1, 1), ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩⟩
  obtain ⟨_, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, hst_lt⟩ := exists_lt_of_csInf_lt hne hlt
  set u := TauCeti.catZeroGeodesic p x s
  set v := TauCeti.catZeroGeodesic p y t
  have hpu : dist p u = s * dist p x :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic p x).dist_source_apply ⟨hs.1.le, hs.2⟩
  have hpv : dist p v = t * dist p y :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic p y).dist_source_apply ⟨ht.1.le, ht.2⟩
  have hu : u ≠ p := fun h0 ↦
    (mul_pos hs.1 (dist_pos.2 hx.symm)).ne' (by rw [h0, dist_self] at hpu; exact hpu.symm)
  have hv : v ≠ p := fun h0 ↦
    (mul_pos ht.1 (dist_pos.2 hy.symm)).ne' (by rw [h0, dist_self] at hpv; exact hpv.symm)
  have hfu : Tendsto (fun a ↦ TauCeti.catZeroGeodesic (fp a) (fx a) s) l (𝓝 u) :=
    TauCeti.continuous_catZeroGeodesic.continuousAt.tendsto.comp
      (hp.prodMk_nhds (hx'.prodMk_nhds tendsto_const_nhds))
  have hfv : Tendsto (fun a ↦ TauCeti.catZeroGeodesic (fp a) (fy a) t) l (𝓝 v) :=
    TauCeti.continuous_catZeroGeodesic.continuousAt.tendsto.comp
      (hp.prodMk_nhds (hy'.prodMk_nhds tendsto_const_nhds))
  have hcmp := (tendsto_comparisonAngle_of_tendsto hp hfu hfv hu hv).eventually
    (Iio_mem_nhds (lt_add_of_pos_right (comparisonAngle p u v) (half_pos hε)))
  have hx_ev : ∀ᶠ a in l, fx a ≠ fp a := by
    filter_upwards [(hp.dist hx').eventually (Ioi_mem_nhds (dist_pos.2 hx.symm))] with a ha
    exact (dist_pos.1 ha).symm
  have hy_ev : ∀ᶠ a in l, fy a ≠ fp a := by
    filter_upwards [(hp.dist hy').eventually (Ioi_mem_nhds (dist_pos.2 hy.symm))] with a ha
    exact (dist_pos.1 ha).symm
  filter_upwards [hx_ev, hy_ev, hcmp] with a hxa hya hca
  exact (catZeroAngle_le_comparisonAngle_apply hxa hya hs ht).trans_lt (by linarith [mem_Iio.1 hca])

/-- Joint upper semicontinuity of `catZeroAngle` at any triple $(p, x, y)$ with $x \ne p$,
$y \ne p$. -/
theorem upperSemicontinuousAt_catZeroAngle {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    UpperSemicontinuousAt (fun q : X × X × X ↦ catZeroAngle q.1 q.2.1 q.2.2) (p, x, y) := by
  intro b hb
  have h1 : ContinuousAt (fun q : X × X × X ↦ q.1) (p, x, y) := continuous_fst.continuousAt
  have h2 : ContinuousAt (fun q : X × X × X ↦ q.2.1) (p, x, y) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have h3 : ContinuousAt (fun q : X × X × X ↦ q.2.2) (p, x, y) :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [catZeroAngle_eventually_lt_add h1 h2 h3 hx hy (sub_pos.2 hb)] with q hq
  linarith

/-- Isosceles arccosine bound: if $d(x, y) = r$, $d(x, z) \le r$, $x \ne y$, and $y \ne z$, then
$\angle_y(x, z) \le \arccos(d(y, z) / (2r))$. -/
theorem catZeroAngle_le_arccos_of_dist_le {x y z : X} {r : ℝ} (hr : dist x y = r)
    (hxz : dist x z ≤ r) (hxy : x ≠ y) (hyz : y ≠ z) :
    catZeroAngle y x z ≤ Real.arccos (dist y z / (2 * r)) := by
  have hr_pos : 0 < r := hr ▸ dist_pos.2 hxy
  have hyz_pos : 0 < dist y z := dist_pos.2 hyz
  have hyx : dist y x = r := by rwa [dist_comm]
  have hxz_sq : dist x z ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := x) (y := z)]
  refine (catZeroAngle_le_comparisonAngle y x z).trans ?_
  rw [comparisonAngle_def]
  refine Real.arccos_le_arccos ?_
  rw [comparisonCos_def, hyx, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

omit [TauCeti.IsCATZeroSpace X] in
/-- For $d(x, y) = r$, $d(x, z) \le r$, $x \ne y$, and $y \ne z$,
$\arccos(d(y, z) / (2r)) < \pi / 2$. -/
theorem arccos_dist_div_two_mul_lt_pi_div_two {x y z : X} {r : ℝ} (hr : dist x y = r)
    (hxz : dist x z ≤ r) (hxy : x ≠ y) (hyz : y ≠ z) :
    Real.arccos (dist y z / (2 * r)) < Real.pi / 2 := by
  have hr_pos : 0 < r := hr ▸ dist_pos.2 hxy
  have hyz_pos : 0 < dist y z := dist_pos.2 hyz
  have hyz_le : dist y z ≤ 2 * r := by
    have htri := dist_triangle y x z
    rw [dist_comm y x, hr] at htri
    linarith
  rw [← Real.arccos_zero]
  have hnonneg : 0 ≤ dist y z / (2 * r) := by positivity
  exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
    ⟨by linarith, (div_le_one (by positivity)).2 hyz_le⟩ (div_pos hyz_pos (by positivity))

/-- Isosceles acute-angle lemma: if $d(x, z) \le d(x, y)$, $x \ne y$, and $y \ne z$, then
$\angle_y(x, z) < \pi / 2$. -/
theorem catZeroAngle_lt_pi_div_two_of_dist_le {x y z : X} (hxz : dist x z ≤ dist x y)
    (hxy : x ≠ y) (hyz : y ≠ z) : catZeroAngle y x z < Real.pi / 2 :=
  (catZeroAngle_le_arccos_of_dist_le rfl hxz hxy hyz).trans_lt
    (arccos_dist_div_two_mul_lt_pi_div_two rfl hxz hxy hyz)

/-- Isosceles acute-angle corollary when $d(x, y) = d(x, z)$ with $x \ne y$ and $y \ne z$. -/
theorem catZeroAngle_lt_pi_div_two_of_dist_eq {x y z : X} (hxz : dist x y = dist x z)
    (hxy : x ≠ y) (hyz : y ≠ z) : catZeroAngle y x z < Real.pi / 2 :=
  catZeroAngle_lt_pi_div_two_of_dist_le hxz.symm.le hxy hyz

end PointAngle

section InnerProductAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space, `catZeroAngle` agrees identically with the unoriented
inner-product angle `InnerProductGeometry.angle (x - p) (y - p)`. -/
theorem catZeroAngle_eq_innerProduct_angle (p x y : E) :
    catZeroAngle p x y = InnerProductGeometry.angle (x - p) (y - p) := by
  by_cases hx : x = p
  · subst hx; simp
  by_cases hy : y = p
  · subst hy; simp
  have hseg_line (q : E) : TauCeti.IsGeodesicSegment (AffineMap.lineMap p q) p q :=
    { source := AffineMap.lineMap_apply_zero p q
      target := AffineMap.lineMap_apply_one p q
      dist_eq := fun u _ v _ ↦ by rw [dist_lineMap_lineMap, Real.dist_eq] }
  rw [catZeroAngle_eq_sInf hx hy]
  have hconst : ∀ q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      comparisonAngle p (TauCeti.catZeroGeodesic p x q.1) (TauCeti.catZeroGeodesic p y q.2) =
        InnerProductGeometry.angle (x - p) (y - p) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [← (hseg_line x).eq_catZeroGeodesic ⟨hs.1.le, hs.2⟩,
      ← (hseg_line y).eq_catZeroGeodesic ⟨ht.1.le, ht.2⟩,
      comparisonAngle_eq_innerProduct_angle, AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module', add_sub_cancel_right, add_sub_cancel_right,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hs.1,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht.1]
  have himg : (fun q : ℝ × ℝ ↦
      comparisonAngle p (TauCeti.catZeroGeodesic p x q.1) (TauCeti.catZeroGeodesic p y q.2)) ''
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) = {InnerProductGeometry.angle (x - p) (y - p)} := by
    ext θ; simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨q, hq, hθ⟩ ↦ hθ.symm.trans (hconst q hq),
      fun hθ ↦ ⟨(1, 1), ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩,
        (hconst (1, 1) ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩).trans hθ.symm⟩⟩
  rw [himg, csInf_singleton]

theorem catZeroAngle_eq_comparisonAngle_of_innerProductSpace (p x y : E) :
    catZeroAngle p x y = comparisonAngle p x y := by
  rw [catZeroAngle_eq_innerProduct_angle, comparisonAngle_eq_innerProduct_angle]

/-- Positive witness in $\mathbb{R}^2$: for $x = (0, 0)$, $y = (1, 0)$, $z = (0, 1)$,
$d(x, y) = d(x, z) = 1$ and $0 < \angle_y(x, z) = \pi / 4 < \pi / 2$. -/
theorem catZeroAngle_euclidean_fin2_isosceles :
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    dist (0 : EuclideanSpace ℝ (Fin 2)) y = 1 ∧ dist (0 : EuclideanSpace ℝ (Fin 2)) z = 1 ∧
      catZeroAngle y 0 z = Real.pi / 4 ∧ 0 < catZeroAngle y 0 z ∧
      catZeroAngle y 0 z < Real.pi / 2 := by
  intro y z
  have hy : ‖y‖ = 1 := by simp [y]
  have hz : ‖z‖ = 1 := by simp [z]
  have hyz_inner : inner ℝ y z = 0 := by simp [y, z, PiLp.inner_apply]
  have hang : catZeroAngle y 0 z = Real.pi / 4 := by
    rw [catZeroAngle_eq_innerProduct_angle, InnerProductGeometry.angle]
    have h1 : inner ℝ ((0 : EuclideanSpace ℝ (Fin 2)) - y) (z - y) = 1 := by
      simp [y, z, PiLp.inner_apply]
    have h2 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖ = 1 := by rw [zero_sub, norm_neg, hy]
    have h3 : ‖z - y‖ = Real.sqrt 2 := by
      have hsq : ‖z - y‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, hy, hz, real_inner_comm, hyz_inner]; ring
      rw [← Real.sqrt_sq (norm_nonneg (z - y)), hsq]
    rw [h1, h2, h3, one_mul, show (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 by
      rw [div_eq_div_iff (Real.sqrt_pos.2 zero_lt_two).ne' two_ne_zero, one_mul,
        Real.mul_self_sqrt zero_le_two], ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨by simpa [dist_zero_left] using hy, by simpa [dist_zero_left] using hz, hang,
    by rw [hang]; positivity, by rw [hang]; linarith [Real.pi_pos]⟩

/-- Sharpness witness in $\mathbb{R}^2$: for $x = (0, 0)$, $y = (1, 0)$, $z' = (1, 1)$,
$x \ne y$, $y \ne z'$, $d(x, y) < d(x, z')$, and $\angle_y(x, z') = \pi / 2$. -/
theorem catZeroAngle_euclidean_fin2_right_triangle_sharpness :
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let z' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ y ∧ y ≠ z' ∧
      dist (0 : EuclideanSpace ℝ (Fin 2)) y < dist (0 : EuclideanSpace ℝ (Fin 2)) z' ∧
      catZeroAngle y 0 z' = Real.pi / 2 := by
  intro y z'
  have hy_norm : ‖y‖ = 1 := by simp [y]
  have hz'_norm : ‖z'‖ = Real.sqrt 2 := by
    have hsq : ‖z'‖ ^ 2 = 2 := by
      simp only [z']
      rw [norm_add_sq_real]
      have hi : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace.single 1 1) = 0 := by simp [PiLp.inner_apply]
      simp [hi]; ring
    rw [← Real.sqrt_sq (norm_nonneg z'), hsq]
  refine ⟨fun h ↦ by have := congrArg (‖·‖) h; norm_num [hy_norm] at this,
    fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [y, z'] at h1,
    ?_, ?_⟩
  · simp only [dist_zero_left, hy_norm, hz'_norm]
    exact (Real.lt_sqrt zero_le_one).2 (by norm_num)
  · rw [catZeroAngle_eq_innerProduct_angle, show z' - y = EuclideanSpace.single 1 1 by
      simp [y, z'], zero_sub, InnerProductGeometry.angle]
    have hi : inner ℝ (-y) (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := by
      simp [y, PiLp.inner_apply]
    rw [hi, zero_div, Real.arccos_zero]

end InnerProductAngle

end Metric
