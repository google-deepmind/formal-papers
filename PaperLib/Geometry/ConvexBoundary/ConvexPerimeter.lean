module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.VariationMeasure
public import TauCeti.Geometry.Euclidean.Volume.SurfaceArea
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Ball
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.LineSection
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real

import Mathlib.Analysis.Convex.Gauge
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Coarea.Basic
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Perimeter and Boundary Hausdorff Measure of Convex Sets

This module identifies the De Giorgi distributional perimeter `TauCeti.perimeter volume U Ω` of any
open convex set `Ω` (bounded or unbounded, in any finite-dimensional real inner product space `E`,
including dimensions `0` and `1`) with the `(dim E - 1)`-dimensional Euclidean Hausdorff measure
`μHE[dim E - 1] (frontier Ω ∩ U)` of its topological boundary, and deduces upper Ahlfors regularity
on balls, open-set equality of the essential and topological boundaries, and identification of the
distributional variation measure `|Dχ_Ω|` with `μHE[dim E - 1].restrict (frontier Ω)`.

## Proof outline

1. **Frontier localization of perimeter** (`MeasureTheory.perimeter_congr_of_inter_frontier_eq`):
   By `TauCeti.perimeter_eq_of_frontier_inter_subset`, `P(s; U)` depends only on
   `U ∩ frontier s`.
2. **Gauge coarea identification**
   (`Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen`):
   After translating an interior point to `0`, the Minkowski gauge `g = gauge Ω` is globally
   Lipschitz, positively `1`-homogeneous, satisfies `frontier Ω = {g = 1}`, and has surjective
   Fréchet derivative at every differentiability point with `g x > 0`
   (since `fderiv ℝ g x x = g x`). For any open `U`, on the truncated open cone
   `A_U = {x | 1 < g x < 2 ∧ (g x)⁻¹ • x ∈ U}`, the BV coarea formula
   (`LocallyLipschitzOn.lintegral_perimeter_eq_setLIntegral_enorm_fderiv`) and the geometric coarea
   formula (`lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv`
   in `MeasureTheory`) yield the same gradient integral `∫⁻ x in A_U, ‖fderiv ℝ g x‖ₑ`. Scaling
   homogeneity pulls out the common positive finite factor `∫⁻ t in Ioo 1 2, t ^ (n - 1)`,
   identifying `P(Ω; U) = μHE[n - 1] (frontier Ω ∩ U)` directly, even for unbounded `Ω`, infinite
   perimeter, and dimension `≤ 1`.
3. **Upper Ahlfors regularity and variation measure**: Combining the identification with
   `Convex.euclideanHausdorffMeasure_frontier_le` and `TauCeti.perimeter_ball` gives
   `μHE[n - 1] (frontier Ω ∩ ball c r) ≤ n * ω_n * r ^ (n - 1)` for every open convex `Ω`,
   center `c`, and radius `r > 0`, as well as local finiteness and identification of `|Dχ_Ω|`.

## Main declarations

- `frontier_inter_isOpen_subset`: frontier localization under intersection with an open set.
- `MeasureTheory.perimeter_congr_of_inter_frontier_eq`: De Giorgi perimeter depends only on the
  intersection of the open domain with `frontier s`.
- `Convex.essentialBoundary_eq_frontier_of_isOpen`: the essential boundary of any open convex set
  (including `∅`) equals its topological frontier.
- `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen`,
  `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen`,
  `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_nonempty_interior`,
  `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior`: exact identity
  `TauCeti.perimeter volume U Ω = μHE[finrank ℝ E - 1] (frontier Ω ∩ U)` in all dimensions for
  bounded or unbounded convex sets.
- `Convex.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier`: identification of
  the distributional perimeter measure `|Dχ_Ω|` with `μHE[finrank ℝ E - 1].restrict (frontier Ω)`.
- `Convex.euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball`,
  `Convex.euclideanHausdorffMeasure_frontier_inter_ball_le_sphere`,
  `Convex.euclideanHausdorffMeasure_frontier_inter_ball_le`,
  `Convex.euclideanHausdorffMeasure_frontier_inter_ball_lt_top`: upper Ahlfors regularity and local
  finiteness of `μHE[finrank ℝ E - 1]` on convex boundaries.
- `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo`,
  `Convex.euclideanHausdorffMeasure_frontier_halfSpace_inter_ball_le_euclideanFinTwo`,
  `Convex.not_perimeter_eq_euclideanHausdorffMeasure_frontier_segment_euclideanFinTwo`:
  non-vacuity and sharpness witnesses in `EuclideanSpace ℝ (Fin 2)`.

## References

* Olivier Pironneau, Pierre-Henri Tournier, *Simulation of the 3D Radiative Transfer with
  Anisotropic Scattering for Convective Trails*, arXiv:2306.05833 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Topological Frontier Localization -/

section FrontierLocalization

variable {X : Type*} [TopologicalSpace X]

/-- Intersecting a set with an open set `U` preserves every boundary point lying in `U`:
`frontier s ∩ U ⊆ frontier (s ∩ U)`. -/
theorem frontier_inter_isOpen_subset {s U : Set X} (hU : IsOpen U) :
    frontier s ∩ U ⊆ frontier (s ∩ U) :=
  (frontier_inter_open_inter hU).symm.subset.trans inter_subset_left

end FrontierLocalization

/-! ### 2. Perimeter Localization on the Frontier -/

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Frontier locality of perimeter.** For a null-measurable set `s`, the De Giorgi perimeter
`TauCeti.perimeter μ U s` depends only on the intersection `U ∩ frontier s`. -/
theorem perimeter_congr_of_inter_frontier_eq {s : Set E} {U V : Opens E}
    (hs : NullMeasurableSet s μ)
    (hUV : (U : Set E) ∩ frontier s = (V : Set E) ∩ frontier s) :
    TauCeti.perimeter μ U s = TauCeti.perimeter μ V s := by
  have h1 : TauCeti.perimeter μ (U ⊓ V) s = TauCeti.perimeter μ U s :=
    TauCeti.perimeter_eq_of_frontier_inter_subset (hs.mono Measure.restrict_le_self) inf_le_left
      fun x hx ↦ ⟨hx.2, ((Set.ext_iff.1 hUV x).1 ⟨hx.2, hx.1⟩).1⟩
  have h2 : TauCeti.perimeter μ (U ⊓ V) s = TauCeti.perimeter μ V s :=
    TauCeti.perimeter_eq_of_frontier_inter_subset (hs.mono Measure.restrict_le_self) inf_le_right
      fun x hx ↦ ⟨((Set.ext_iff.1 hUV x).2 ⟨hx.2, hx.1⟩).1, hx.2⟩
  rw [← h1, h2]

end MeasureTheory

/-! ### 3. Essential Boundary of Convex Sets -/

namespace Convex

section EssentialBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex set with nonempty interior has the same frontier as its interior. -/
private lemma frontier_interior_eq_frontier {C : Set E} (hC : Convex ℝ C)
    (hCi : (interior C).Nonempty) : frontier (interior C) = frontier C := by
  rw [frontier, frontier, interior_interior]
  exact congrArg (· \ interior C) (hC.closure_interior_eq_closure_of_nonempty_interior hCi)

/-- **Essential boundary of an open convex set.** Against any additive Haar measure `μ`, the
essential boundary of any open convex set `Ω` (including `∅`) equals its topological frontier. -/
theorem essentialBoundary_eq_frontier_of_isOpen {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) :
    TauCeti.essentialBoundary μ Ω = frontier Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · rw [frontier_empty]
    exact subset_empty_iff.1
      ((TauCeti.essentialBoundary_subset_frontier (μ := μ) (s := ∅)).trans (by simp))
  · exact hΩ.essentialBoundary_eq_frontier (by rwa [hΩ_open.interior_eq])

end EssentialBoundary

/-! ### 4. Gauge Coarea Identification of Perimeter and Boundary Hausdorff Measure -/

section GaugeCoarea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For an open convex set `Ω` containing `0`, its Minkowski gauge is globally Lipschitz. -/
private lemma exists_lipschitzWith_gauge {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (h0 : (0 : E) ∈ Ω) : ∃ K : ℝ≥0, LipschitzWith K (gauge Ω) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hΩ_open.mem_nhds h0)
  have habs : Absorbent ℝ Ω := absorbent_nhds_zero (hΩ_open.mem_nhds h0)
  have hbound (v : E) : gauge Ω v ≤ r⁻¹ * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < r⁻¹ * ‖v‖ + ε := by positivity
      have hmem : (r⁻¹ * ‖v‖ + ε)⁻¹ • v ∈ Ω := by
        apply hball
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
          inv_mul_lt_iff₀ hpos]
        have : ‖v‖ = r * (r⁻¹ * ‖v‖) := by field_simp [hr.ne']
        nlinarith
      exact gauge_le_of_mem hpos.le ((mem_smul_set_iff_inv_smul_mem₀ hpos.ne' Ω v).2 hmem)
  refine ⟨NNReal.mk r⁻¹ (inv_nonneg.2 hr.le), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk]
  have h1 : gauge Ω x - gauge Ω y ≤ r⁻¹ * ‖x - y‖ := by
    have := gauge_add_le hΩ habs y (x - y)
    rw [add_sub_cancel] at this
    linarith [hbound (x - y)]
  have h2 : gauge Ω y - gauge Ω x ≤ r⁻¹ * ‖x - y‖ := by
    have := gauge_add_le hΩ habs x (y - x)
    rw [add_sub_cancel] at this
    rw [← norm_neg (x - y), neg_sub]
    linarith [hbound (y - x)]
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For an open convex set `Ω` containing `0`, its frontier is the unit level set
`{gauge Ω = 1}`. -/
private lemma frontier_eq_setOf_gauge_eq_one {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (h0 : (0 : E) ∈ Ω) : frontier Ω = {x : E | gauge Ω x = 1} := by
  ext x
  have hcl : x ∈ closure Ω ↔ gauge Ω x ≤ 1 :=
    (gauge_le_one_iff_mem_closure hΩ (hΩ_open.mem_nhds h0)).symm
  have hmem : x ∈ Ω ↔ gauge Ω x < 1 := by
    have hset : x ∈ {y : E | gauge Ω y < 1} ↔ x ∈ Ω :=
      congrArg (x ∈ ·) (setOfPred_gauge_lt_one_eq_self_of_isOpen hΩ h0 hΩ_open) |>.to_iff
    exact hset.symm
  change x ∈ closure Ω \ interior Ω ↔ gauge Ω x = 1
  rw [hΩ_open.interior_eq, Set.mem_sdiff, hcl, hmem, not_lt]
  exact le_antisymm_iff.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At every point `x` where `gauge Ω` is differentiable with `gauge Ω x > 0`, the derivative
satisfies `fderiv ℝ (gauge Ω) x x = gauge Ω x` and is therefore surjective onto `ℝ`. -/
private lemma surjective_fderiv_gauge {Ω : Set E} {x : E}
    (hd : DifferentiableAt ℝ (gauge Ω) x) (hpos : 0 < gauge Ω x) :
    Function.Surjective (fderiv ℝ (gauge Ω) x) := by
  have hray : HasDerivAt (fun c : ℝ ↦ gauge Ω (c • x)) (fderiv ℝ (gauge Ω) x x) 1 := by
    have h1 : HasDerivAt (fun c : ℝ ↦ c • x) ((1 : ℝ) • x) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const x
    have hd' : HasFDerivAt (gauge Ω) (fderiv ℝ (gauge Ω) x) ((1 : ℝ) • x) := by
      simpa using hd.hasFDerivAt
    have hcomp := hd'.comp_hasDerivAt (1 : ℝ) h1
    simpa [Function.comp_def, one_smul] using hcomp
  have hlin : HasDerivAt (fun c : ℝ ↦ c * gauge Ω x) (gauge Ω x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (gauge Ω x)
  have heq : (fun c : ℝ ↦ gauge Ω (c • x)) =ᶠ[𝓝 (1 : ℝ)] fun c : ℝ ↦ c * gauge Ω x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with c (hc : 0 < c)
    exact gauge_smul_of_nonneg hc.le x
  have hval : fderiv ℝ (gauge Ω) x x = gauge Ω x :=
    hray.unique (hlin.congr_of_eventuallyEq heq)
  intro r
  exact ⟨(r / gauge Ω x) • x, by rw [map_smul, hval, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- For any continuous linear functional `L : E →L[ℝ] ℝ`, the coarea Jacobian `L.adjoint.normDet`
equals the operator norm `‖L‖`. -/
private lemma normDet_adjoint_clm_real (L : E →L[ℝ] ℝ) :
    L.adjoint.normDet = ‖L‖ := by
  rw [LinearMap.normDet_eq_norm_apply_one]
  change ‖L.adjoint 1‖ = ‖L‖
  have hadj : ‖L.adjoint‖ = ‖L‖ := ContinuousLinearMap.adjoint.norm_map L
  rw [← hadj]
  refine le_antisymm ?_ ?_
  · simpa using L.adjoint.le_opNorm (1 : ℝ)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ le_of_eq ?_
    calc ‖L.adjoint t‖ = ‖L.adjoint (t • (1 : ℝ))‖ := by simp
      _ = ‖t‖ * ‖L.adjoint 1‖ := by rw [map_smul, norm_smul]
      _ = ‖L.adjoint 1‖ * ‖t‖ := mul_comm _ _

/-- Core gauge-coarea identification when `0 ∈ Ω` and `Nontrivial E`. -/
private lemma perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_zero_mem [Nontrivial E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω) (U : Opens E) :
    TauCeti.perimeter volume U Ω = μHE[finrank ℝ E - 1] (frontier Ω ∩ U) := by
  set g : E → ℝ := gauge Ω
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gauge hΩ hΩ_open h0
  have hg_cont : Continuous g := hK.continuous
  have hfront_eq : frontier Ω = {x : E | g x = 1} :=
    frontier_eq_setOf_gauge_eq_one hΩ hΩ_open h0
  -- Open scale-invariant cone `V` agreeing with `U` on `frontier Ω`.
  let Vset : Set E := {x : E | 0 < g x} ∩ (fun x ↦ (g x)⁻¹ • x) ⁻¹' (U : Set E)
  have hV_open : IsOpen Vset := by
    have hcontOn : ContinuousOn (fun x : E ↦ (g x)⁻¹ • x) {x : E | 0 < g x} :=
      (hg_cont.continuousOn.inv₀ fun x (hx : 0 < g x) ↦ hx.ne').smul continuousOn_id
    exact hcontOn.isOpen_inter_preimage (isOpen_lt continuous_const hg_cont) U.isOpen
  let V : Opens E := ⟨Vset, hV_open⟩
  have hV_smul {t : ℝ} (ht : 0 < t) : MapsTo (fun x : E ↦ t • x) V V := by
    rintro x ⟨hpos, hxU⟩
    have hgt : g (t • x) = t * g x := gauge_smul_of_nonneg ht.le x
    refine ⟨?_, ?_⟩
    · change 0 < g (t • x); rw [hgt]; exact mul_pos ht hpos
    · change (g (t • x))⁻¹ • (t • x) ∈ (U : Set E)
      rw [hgt, smul_smul, show (t * g x)⁻¹ * t = (g x)⁻¹ by field_simp [ht.ne']]
      exact hxU
  have hVU_front : (V : Set E) ∩ frontier Ω = (U : Set E) ∩ frontier Ω := by
    ext x
    simp only [mem_inter_iff, hfront_eq, mem_ofPred_eq, V, Opens.coe_mk, Vset, mem_preimage]
    constructor
    · rintro ⟨⟨-, hxU⟩, hgx⟩
      rw [hgx, inv_one, one_smul] at hxU
      exact ⟨hxU, hgx⟩
    · rintro ⟨hxU, hgx⟩
      refine ⟨⟨?_, ?_⟩, hgx⟩
      · rw [hgx]; exact zero_lt_one
      · rw [hgx, inv_one, one_smul]; exact hxU
  -- Annular truncation `A = V ∩ {1 < g < 2}`.
  let A : Opens E := V ⊓ ⟨{x : E | 1 < g x ∧ g x < 2},
    (isOpen_lt continuous_const hg_cont).inter (isOpen_lt hg_cont continuous_const)⟩
  -- Identify the fibers `A ∩ g ⁻¹' {t}` for `t ∈ Ioo 1 2` and outside.
  have hfiber_mem {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
      (A : Set E) ∩ g ⁻¹' {t} = t • (frontier Ω ∩ (U : Set E)) := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, A, Opens.coe_inf, Opens.coe_mk,
      V, Vset, mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ ht0.ne', hfront_eq]
    constructor
    · rintro ⟨⟨⟨-, hxU⟩, -⟩, hgx⟩
      rw [hgx] at hxU
      refine ⟨?_, hxU⟩
      change gauge Ω (t⁻¹ • x) = 1
      rw [gauge_smul_of_nonneg (inv_nonneg.2 ht0.le), smul_eq_mul, show gauge Ω x = t from hgx,
        inv_mul_cancel₀ ht0.ne']
    · rintro ⟨hg1, hxU⟩
      have hgx : g x = t := by
        have hsm := gauge_smul_of_nonneg (inv_nonneg.2 ht0.le) x (s := Ω)
        change g (t⁻¹ • x) = t⁻¹ * g x at hsm
        rw [hg1] at hsm
        exact ((inv_mul_eq_one₀ ht0.ne').1 hsm.symm).symm
      refine ⟨⟨⟨hgx ▸ ht0, hgx ▸ hxU⟩, hgx ▸ ht.1, hgx ▸ ht.2⟩, hgx⟩
  have hfiber_notMem {t : ℝ} (ht : t ∉ Ioo (1 : ℝ) 2) : (A : Set E) ∩ g ⁻¹' {t} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and, A, Opens.coe_inf]
    rintro ⟨-, h1, h2⟩ rfl
    exact ht ⟨h1, h2⟩
  -- Step 1: Geometric coarea formula on `s = {x ∈ A | DifferentiableAt ℝ g x}`.
  let s : Set E := (A : Set E) ∩ {x : E | DifferentiableAt ℝ g x}
  have hAs_null : volume ((A : Set E) \ s) = 0 := by
    have hae := hK.locallyLipschitz.locallyLipschitzOn (s := (A : Set E)).ae_differentiableAt_of_mem
      A.isOpen (μ := volume)
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
    exact fun h ↦ hx.2 ⟨hx.1, h hx.1⟩
  have hs_nullMeas : NullMeasurableSet s volume := by
    have hdiff_ae : s =ᵐ[volume] (A : Set E) := by
      refine ae_eq_set.2 ⟨?_, hAs_null⟩
      rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
    exact A.isOpen.measurableSet.nullMeasurableSet.congr hdiff_ae.symm
  have hgeom : ∫⁻ t : ℝ, μHE[finrank ℝ E - 1] ((A : Set E) ∩ g ⁻¹' {t}) =
      ∫⁻ x in (A : Set E), ‖fderiv ℝ g x‖ₑ := by
    have hsurj : ∀ x ∈ s, Function.Surjective (fderiv ℝ g x) := fun x hx ↦
      surjective_fderiv_gauge hx.2 (zero_lt_one.trans hx.1.2.1)
    have hcoarea :=
      lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
        (f := g) hs_nullMeas (fun _ hx ↦ hx.2) hsurj
    rw [Module.finrank_self] at hcoarea
    -- `μHE[n - 1] (s ∩ g ⁻¹' {t}) = μHE[n - 1] (A ∩ g ⁻¹' {t})` for a.e. `t` by Eilenberg.
    have heil_null : μHE[finrank ℝ ℝ + (finrank ℝ E - 1)] ((A : Set E) \ s) = 0 := by
      rw [Module.finrank_self, add_comm, Nat.sub_add_cancel Module.finrank_pos,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact hAs_null
    have hae_fib :=
      (hK.lipschitzOnWith
        (s := (A : Set E) \ s)).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
        (μ := volume) heil_null
    have hfib_eq : (fun t : ℝ ↦ μHE[finrank ℝ E - 1] ((A : Set E) ∩ g ⁻¹' {t})) =ᵐ[volume]
        fun t : ℝ ↦ μHE[finrank ℝ E - 1] (s ∩ g ⁻¹' {t}) := by
      filter_upwards [hae_fib] with t ht
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ inter_subset_left))
      calc μHE[finrank ℝ E - 1] ((A : Set E) ∩ g ⁻¹' {t})
          ≤ μHE[finrank ℝ E - 1] (s ∩ g ⁻¹' {t} ∪ ((A : Set E) \ s) ∩ g ⁻¹' {t}) :=
            measure_mono fun x ⟨hxA, hxt⟩ ↦ by
              by_cases hxs : x ∈ s
              · exact Or.inl ⟨hxs, hxt⟩
              · exact Or.inr ⟨⟨hxA, hxs⟩, hxt⟩
        _ ≤ μHE[finrank ℝ E - 1] (s ∩ g ⁻¹' {t}) +
            μHE[finrank ℝ E - 1] (((A : Set E) \ s) ∩ g ⁻¹' {t}) := measure_union_le _ _
        _ = μHE[finrank ℝ E - 1] (s ∩ g ⁻¹' {t}) := by rw [ht, add_zero]
    have hs_ae : s =ᵐ[volume] (A : Set E) := ae_eq_set.2
      ⟨by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty], hAs_null⟩
    rw [lintegral_congr_ae hfib_eq, hcoarea, setLIntegral_congr hs_ae]
    refine setLIntegral_congr_fun A.isOpen.measurableSet fun x _ ↦ ?_
    rw [normDet_adjoint_clm_real, ofReal_norm]
  -- Step 2: BV coarea formula on `A`.
  have hbv : ∫⁻ t : ℝ, TauCeti.perimeter volume A {x : E | t < g x} =
      ∫⁻ x in (A : Set E), ‖fderiv ℝ g x‖ₑ :=
    (hK.locallyLipschitz.locallyLipschitzOn
      (s := (A : Set E))).lintegral_perimeter_eq_setLIntegral_enorm_fderiv
  -- Step 3: Evaluate both level integrals on `Ioo 1 2` and cancel the positive finite factor.
  have hmeas_pow : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (finrank ℝ E - 1))) := by fun_prop
  have hgeom_val : ∫⁻ t : ℝ, μHE[finrank ℝ E - 1] ((A : Set E) ∩ g ⁻¹' {t}) =
      (∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (t ^ (finrank ℝ E - 1))) *
        μHE[finrank ℝ E - 1] (frontier Ω ∩ U) := by
    rw [← lintegral_mul_const _ hmeas_pow, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (1 : ℝ) 2
    · have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [hfiber_mem ht, indicator_of_mem ht,
        Measure.euclideanHausdorffMeasure_smul₀ (d := finrank ℝ E - 1) ht0.ne'
          (frontier Ω ∩ (U : Set E)),
        ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow,
        show (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal t by
          rw [ENNReal.ofReal_eq_coe_nnreal ht0.le]; congr 1; exact Real.nnNorm_of_nonneg ht0.le,
        ENNReal.ofReal_pow ht0.le]
    · rw [hfiber_notMem ht, measure_empty, indicator_of_notMem ht]
  have hbv_val : ∫⁻ t : ℝ, TauCeti.perimeter volume A {x : E | t < g x} =
      (∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (t ^ (finrank ℝ E - 1))) *
        TauCeti.perimeter volume U Ω := by
    rw [← lintegral_mul_const _ hmeas_pow, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (1 : ℝ) 2
    · have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [indicator_of_mem ht]
      -- On `V`, `frontier {t < g} ⊆ {g = t} ⊆ A`, so `P({t < g}; A) = P({t < g}; V)`.
      have hmeas_gt : NullMeasurableSet {x : E | t < g x} volume :=
        (isOpen_lt continuous_const hg_cont).measurableSet.nullMeasurableSet
      have hfront_sub : frontier {x : E | t < g x} ∩ (V : Set E) ⊆ (A : Set E) := by
        rintro x ⟨⟨hxcl, hxint⟩, hxV⟩
        have hsub_le : {y : E | t < g y} ⊆ {y : E | t ≤ g y} :=
          fun _ (hy : t < g _) ↦ show t ≤ g _ from hy.le
        have hgt_le : t ≤ g x :=
          closure_minimal hsub_le (isClosed_le continuous_const hg_cont) hxcl
        have hgt_ge : g x ≤ t := by
          by_contra hlt
          push Not at hlt
          have hmem_int : x ∈ interior {y : E | t < g y} := by
            rw [(isOpen_lt continuous_const hg_cont).interior_eq]
            exact hlt
          exact hxint hmem_int
        have hgx : g x = t := le_antisymm hgt_ge hgt_le
        exact ⟨hxV, hgx ▸ ht.1, hgx ▸ ht.2⟩
      have hloc : TauCeti.perimeter volume A {x : E | t < g x} =
          TauCeti.perimeter volume V {x : E | t < g x} :=
        TauCeti.perimeter_eq_of_frontier_inter_subset
          (hmeas_gt.mono Measure.restrict_le_self) inf_le_left hfront_sub
      -- Replace `{t < g}` by its complement `{g ≤ t} = t • closure Ω =ᵐ t • Ω`.
      have hcompl : ({x : E | t < g x} : Set E)ᶜ = t • closure Ω := by
        ext x
        simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
        exact gauge_le_iff_mem_smul_closure hΩ (hΩ_open.mem_nhds h0) ht0
      have hae_smul : (t • closure Ω : Set E) =ᵐ[volume] t • Ω := by
        refine ae_eq_set.2 ⟨?_, ?_⟩
        · have hsub : (t • closure Ω : Set E) \ (t • Ω) ⊆ frontier (t • Ω) := by
            rintro x ⟨hxcl, hxn⟩
            rw [frontier, (hΩ_open.smul₀ ht0.ne').interior_eq, closure_smul₀' ht0.ne']
            exact ⟨hxcl, hxn⟩
          exact measure_mono_null hsub ((hΩ.smul t).addHaar_frontier volume)
        · rw [sdiff_eq_empty.2 (smul_set_mono subset_closure), measure_empty]
      rw [hloc, ← TauCeti.perimeter_compl, hcompl,
        TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae_smul),
        TauCeti.perimeter_smul ht0.ne' (hV_smul ht0) (hV_smul (inv_pos.2 ht0)),
        abs_of_pos ht0,
        perimeter_congr_of_inter_frontier_eq hΩ_open.measurableSet.nullMeasurableSet hVU_front]
    · rw [indicator_of_notMem ht]
      rcases le_or_gt t 1 with ht1 | ht1
      · have heq : {x : E | t < g x} ∩ (A : Set E) = univ ∩ (A : Set E) := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, and_iff_right_iff_imp,
            A, Opens.coe_inf]
          exact fun hx ↦ ht1.trans_lt hx.2.1
        rw [TauCeti.perimeter_congr_of_inter_eq heq, TauCeti.perimeter_univ]
      · have ht2 : 2 ≤ t := not_lt.1 fun h2 ↦ ht ⟨ht1, h2⟩
        have heq : {x : E | t < g x} ∩ (A : Set E) = ∅ ∩ (A : Set E) := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, false_and, iff_false,
            not_and, A, Opens.coe_inf]
          exact fun hlt _ hlt2 ↦ not_lt_of_ge ht2 (hlt.trans hlt2.2)
        rw [TauCeti.perimeter_congr_of_inter_eq heq, TauCeti.perimeter_empty]
  -- Cancel the positive finite constant `C = ∫⁻ t in Ioo 1 2, t ^ (n - 1)`.
  set C : ℝ≥0∞ := ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (t ^ (finrank ℝ E - 1))
  have hC0 : C ≠ 0 := by
    have hle : (1 : ℝ≥0∞) ≤ C := by
      calc (1 : ℝ≥0∞) = volume (Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
        _ = ∫⁻ _ in Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
        _ ≤ C := setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ht.1.le)
    exact (zero_lt_one.trans_le hle).ne'
  have hCtop : C ≠ ∞ := by
    have hle : C ≤ ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E - 1)) := by
      calc C ≤ ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E - 1)) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans ht.1.le) ht.2.le _)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E - 1)) := by
            rw [setLIntegral_const, Real.volume_Ioo]; norm_num
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have heq : C * TauCeti.perimeter volume U Ω = C * μHE[finrank ℝ E - 1] (frontier Ω ∩ U) := by
    rw [← hbv_val, ← hgeom_val, hbv, hgeom]
  exact (ENNReal.mul_right_inj hC0 hCtop).1 heq

/-- **Perimeter equals boundary Hausdorff measure for open convex sets (localized).** For any open
convex set `Ω` (bounded or unbounded) in a finite-dimensional real inner product space `E` (of any
dimension, including `0` and `1`) and any open set `U : Opens E`,
`TauCeti.perimeter volume U Ω = μHE[Module.finrank ℝ E - 1] (frontier Ω ∩ U)`. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen {Ω : Set E}
    (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (U : Opens E) :
    TauCeti.perimeter volume U Ω = μHE[finrank ℝ E - 1] (frontier Ω ∩ U) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hΩ_univ : Ω = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
      simp [hΩ_univ]
  · rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · -- Translate `x₀` to `0` using `y ↦ y + x₀`.
      let Ω₀ : Set E := (· + x₀) ⁻¹' Ω
      let U₀ : Opens E := Opens.comap (ContinuousMap.addRight x₀) U
      have hΩ₀ : Convex ℝ Ω₀ := by
        intro x hx y hy a b ha hb hab
        change a • x + b • y + x₀ ∈ Ω
        have hcomb : a • x + b • y + x₀ = a • (x + x₀) + b • (y + x₀) := by
          rw [smul_add, smul_add]
          conv_lhs => rw [← one_smul ℝ x₀, ← hab, add_smul]
          abel
        rw [hcomb]
        exact hΩ hx hy ha hb hab
      have hΩ₀_open : IsOpen Ω₀ := hΩ_open.preimage (continuous_id.add continuous_const)
      have h0 : (0 : E) ∈ Ω₀ := by simpa [Ω₀] using hx₀
      have hper : TauCeti.perimeter volume U Ω = TauCeti.perimeter volume U₀ Ω₀ :=
        (TauCeti.perimeter_comap_add_right (μ := volume) (Ω := U) (s := Ω) (h := x₀)).symm
      have hiso : Isometry (fun y : E ↦ y + x₀) := isometry_add_right x₀
      have hfront : (fun y : E ↦ y + x₀) '' (frontier Ω₀ ∩ (U₀ : Set E)) = frontier Ω ∩ U := by
        have hf0 : frontier Ω₀ = (Homeomorph.addRight x₀) ⁻¹' frontier Ω :=
          ((Homeomorph.addRight x₀).preimage_frontier Ω).symm
        ext z
        simp only [mem_image, mem_inter_iff, hf0, Homeomorph.coe_addRight, mem_preimage,
          U₀, Opens.coe_comap]
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy,
          fun hz ↦ ⟨z - x₀, by simpa using hz, sub_add_cancel z x₀⟩⟩
      rw [hper,
        perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_zero_mem hΩ₀ hΩ₀_open h0 U₀,
        ← hiso.euclideanHausdorffMeasure_image, hfront]

/-- **Perimeter equals boundary Hausdorff measure for open convex sets (global).** For any open
convex set `Ω` (bounded or unbounded, in any dimension) in a finite-dimensional real inner product
space `E`, `TauCeti.perimeter volume ⊤ Ω = μHE[Module.finrank ℝ E - 1] (frontier Ω)`. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) :
    TauCeti.perimeter volume ⊤ Ω = μHE[finrank ℝ E - 1] (frontier Ω) := by
  simpa using hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen hΩ_open ⊤

/-- **Perimeter equals boundary Hausdorff measure for convex sets with nonempty interior
(localized).** -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_nonempty_interior {C : Set E}
    (hC : Convex ℝ C) (hCi : (interior C).Nonempty) (U : Opens E) :
    TauCeti.perimeter volume U C = μHE[finrank ℝ E - 1] (frontier C ∩ U) := by
  have hae : C =ᵐ[volume] interior C := by
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 interior_subset, measure_empty]⟩
    refine measure_mono_null (fun x ⟨hxC, hxi⟩ ↦ ?_) (hC.addHaar_frontier volume)
    exact ⟨subset_closure hxC, hxi⟩
  rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae),
    hC.interior.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen isOpen_interior U,
    frontier_interior_eq_frontier hC hCi]

/-- **Perimeter equals boundary Hausdorff measure for convex sets with nonempty interior
(global).** -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior {C : Set E}
    (hC : Convex ℝ C) (hCi : (interior C).Nonempty) :
    TauCeti.perimeter volume ⊤ C = μHE[finrank ℝ E - 1] (frontier C) := by
  simpa using hC.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_nonempty_interior hCi ⊤

end GaugeCoarea

/-! ### 5. Upper Ahlfors Regularity and Variation Measure -/

section AhlforsAndVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Ball-trace boundary bound for open convex sets.** For any open convex set `Ω` (bounded or
unbounded), any center `c : E`, and any radius `r : ℝ`,
`μHE[dim E - 1] (frontier Ω ∩ ball c r) ≤ μHE[dim E - 1] (frontier (ball c r))`. -/
theorem euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball {Ω : Set E}
    (hΩ : Convex ℝ Ω) (_hΩo : IsOpen Ω) (c : E) (r : ℝ) :
    μHE[finrank ℝ E - 1] (frontier Ω ∩ ball c r) ≤ μHE[finrank ℝ E - 1] (frontier (ball c r)) :=
  (measure_mono (frontier_inter_isOpen_subset isOpen_ball)).trans <|
    (hΩ.inter (convex_ball c r)).euclideanHausdorffMeasure_frontier_le inter_subset_right
      isBounded_ball (finrank ℝ E - 1)

/-- **Sphere comparison for open convex boundaries.** In a finite-dimensional real inner
product space `E`, for any open convex `Ω`, center `c : E`, and `r > 0`,
`μHE[dim E - 1] (frontier Ω ∩ ball c r) ≤ μHE[dim E - 1] (sphere c r)`. -/
theorem euclideanHausdorffMeasure_frontier_inter_ball_le_sphere {Ω : Set E}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (c : E) {r : ℝ} (hr : 0 < r) :
    μHE[finrank ℝ E - 1] (frontier Ω ∩ ball c r) ≤ μHE[finrank ℝ E - 1] (sphere c r) := by
  simpa [frontier_ball c hr.ne'] using
    hΩ.euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball hΩo c r

/-- **Upper Ahlfors regularity of open convex boundaries.** For any open convex set `Ω` (bounded or
unbounded), any `c : E`, and any `r > 0`,
`μHE[dim E - 1] (frontier Ω ∩ ball c r) ≤ dim E * r ^ (dim E - 1) * volume (ball 0 1)`. -/
theorem euclideanHausdorffMeasure_frontier_inter_ball_le {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hΩo : IsOpen Ω) (c : E) {r : ℝ} (hr : 0 < r) :
    μHE[finrank ℝ E - 1] (frontier Ω ∩ ball c r) ≤
      finrank ℝ E * ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * volume (ball (0 : E) 1) := by
  calc μHE[finrank ℝ E - 1] (frontier Ω ∩ ball c r)
      ≤ μHE[finrank ℝ E - 1] (frontier (ball c r)) :=
        hΩ.euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball hΩo c r
    _ = TauCeti.perimeter volume ⊤ (ball c r) :=
        ((convex_ball c r).perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen
          isOpen_ball).symm
    _ = finrank ℝ E * ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * volume (ball (0 : E) 1) :=
        TauCeti.perimeter_ball hr

/-- For any open convex set `Ω`, the `(dim E - 1)`-dimensional Hausdorff measure of
`frontier Ω ∩ ball c r` is finite for every `c : E` and `r : ℝ`. -/
theorem euclideanHausdorffMeasure_frontier_inter_ball_lt_top {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hΩo : IsOpen Ω) (c : E) (r : ℝ) :
    μHE[finrank ℝ E - 1] (frontier Ω ∩ ball c r) < ∞ :=
  (hΩ.euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball hΩo c r).trans_lt <|
    (convex_ball c r).euclideanHausdorffMeasure_frontier_lt_top isBounded_ball

/-- The restriction of `μHE[dim E - 1]` to the frontier of an open convex set is locally finite. -/
theorem isLocallyFiniteMeasure_euclideanHausdorffMeasure_restrict_frontier {Ω : Set E}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) :
    IsLocallyFiniteMeasure ((μHE[finrank ℝ E - 1] : Measure E).restrict (frontier Ω)) := by
  refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  exact hΩ.euclideanHausdorffMeasure_frontier_inter_ball_lt_top hΩo x 1

/-- **Variation measure of an open convex set.** For any open convex set `Ω` (bounded or
unbounded), the pushforward of its distributional perimeter measure `|Dχ_Ω|` to `E` equals
`μHE[dim E - 1].restrict (frontier Ω)`. -/
theorem map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier {Ω : Set E}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) :
    (TauCeti.variationMeasure volume (⊤ : Opens E) (Ω.indicator 1)).map
        ((↑) : (⊤ : Opens E) → E) =
      (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier Ω) := by
  have hloc : LocallyIntegrableOn (Ω.indicator (1 : E → ℝ)) (⊤ : Opens E) volume :=
    locallyIntegrableOn_indicator_const (hΩo.measurableSet.nullMeasurableSet.mono
      Measure.restrict_le_self) 1
  have hfin : ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U (Ω.indicator 1) ≠ ∞ := by
    intro K hK _
    obtain ⟨r, -, hKr⟩ := hK.isBounded.subset_ball_lt 0 0
    refine ⟨⟨ball 0 r, isOpen_ball⟩, hKr, ?_⟩
    rw [← TauCeti.perimeter_def,
      hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen hΩo]
    exact (hΩ.euclideanHausdorffMeasure_frontier_inter_ball_lt_top hΩo 0 r).ne
  refine Measure.ext_of_generateFrom_of_iUnion {W : Set E | IsOpen W}
    (fun k : ℕ ↦ ball (0 : E) k) BorelSpace.measurable_eq isPiSystem_isOpen
    (iUnion_ball_nat (0 : E)) (fun _ ↦ isOpen_ball) (fun k ↦ ?_) (fun W hW ↦ ?_)
  · rw [Measure.map_apply continuous_subtypeVal.measurable measurableSet_ball]
    change (TauCeti.variationMeasure volume (⊤ : Opens E) (Ω.indicator 1))
        (((↑) : (⊤ : Opens E) → E) ⁻¹' ((⟨ball 0 k, isOpen_ball⟩ : Opens E) : Set E)) ≠ ∞
    rw [TauCeti.variationMeasure_preimage_coe hloc hfin (U := ⟨ball 0 k, isOpen_ball⟩) (by simp),
      ← TauCeti.perimeter_def,
      hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen hΩo]
    exact (hΩ.euclideanHausdorffMeasure_frontier_inter_ball_lt_top hΩo 0 k).ne
  · rw [Measure.map_apply continuous_subtypeVal.measurable hW.measurableSet]
    change (TauCeti.variationMeasure volume (⊤ : Opens E) (Ω.indicator 1))
        (((↑) : (⊤ : Opens E) → E) ⁻¹' ((⟨W, hW⟩ : Opens E) : Set E)) = _
    rw [TauCeti.variationMeasure_preimage_coe hloc hfin (U := ⟨W, hW⟩) (by simp),
      ← TauCeti.perimeter_def,
      hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter_of_isOpen hΩo,
      Measure.restrict_apply hW.measurableSet, inter_comm]
    rfl

end AhlforsAndVariation

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma volume_unitBall_euclideanFinTwo :
    volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi := by
  rw [← ofReal_measureReal measure_ball_lt_top.ne, TauCeti.volume_real_unitBall,
    finrank_euclideanSpace_fin]
  norm_num

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: for the open unit ball `ball 0 1`, its
De Giorgi perimeter equals `μHE[1] (frontier (ball 0 1)) = 2 * π`, and inclusion
`ball 0 1 ⊆ ball 0 2` yields strict monotonicity of boundary Hausdorff measure. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo :
    TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = ENNReal.ofReal (2 * Real.pi) ∧
      μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) <
        μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  have h1 : TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    simpa [finrank_euclideanSpace_fin] using
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2))
        1).perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen isOpen_ball
  have h2 : TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) =
      μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
    simpa [finrank_euclideanSpace_fin] using
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2))
        2).perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen isOpen_ball
  have hv1 : μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [← h1, TauCeti.perimeter_ball one_pos, finrank_euclideanSpace_fin,
      volume_unitBall_euclideanFinTwo]
    norm_num [ENNReal.ofReal_mul]
  have hv2 : μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) =
      ENNReal.ofReal (4 * Real.pi) := by
    rw [← h2, TauCeti.perimeter_ball zero_lt_two, finrank_euclideanSpace_fin,
      volume_unitBall_euclideanFinTwo]
    rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine ⟨h1, hv1, ?_⟩
  rw [hv1, hv2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [Real.pi_pos])

/-- Positive witness for an unbounded open convex half-space `H = {x : ℝ² | 0 < x 0}`:
`frontier H ∩ ball 0 1 ⊆ frontier (H ∩ ball 0 1)` and
`μHE[1] (frontier H ∩ ball 0 1) ≤ ENNReal.ofReal (2 * Real.pi)`. -/
theorem euclideanHausdorffMeasure_frontier_halfSpace_inter_ball_le_euclideanFinTwo :
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
    frontier H ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        frontier (H ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      μHE[1] (frontier H ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
        ENNReal.ofReal (2 * Real.pi) := by
  intro H
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
    · have : 0 ≤ b * y 0 := mul_nonneg hb (le_of_lt hy)
      linarith [mul_pos ha' hx]
  have hH_open : IsOpen H := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  refine ⟨frontier_inter_isOpen_subset isOpen_ball, ?_⟩
  calc μHE[1] (frontier H ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ≤ μHE[1] (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
        simpa [finrank_euclideanSpace_fin] using
          hH_conv.euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball hH_open 0 1
    _ = ENNReal.ofReal (2 * Real.pi) :=
        perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1

/-- Sharpness witness in `EuclideanSpace ℝ (Fin 2)`: dropping `(interior C).Nonempty` breaks
`TauCeti.perimeter volume ⊤ C = μHE[1] (frontier C)`. For the closed unit segment
`S = [-1, 1] × {0}`, `S` is bounded and convex with `interior S = ∅`,
`TauCeti.perimeter volume ⊤ S = 0`, and `μHE[1] (frontier S) = 2 ≠ 0`. -/
theorem not_perimeter_eq_euclideanHausdorffMeasure_frontier_segment_euclideanFinTwo :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0}
    Convex ℝ S ∧ Bornology.IsBounded S ∧ interior S = ∅ ∧
      TauCeti.perimeter volume ⊤ S = 0 ∧ μHE[1] (frontier S) = 2 ∧
      TauCeti.perimeter volume ⊤ S ≠ μHE[1] (frontier S) := by
  intro S
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1.1, hy.1.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1.2, hy.1.2]
    · simp [hx.2, hy.2]
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, fun x hx ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx.2]
    simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq (abs_nonneg _)]
    exact abs_le.2 hx.1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hS_eq_img : S = (fun t : ℝ ↦ t • e₀) '' Icc (-1 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0, hx.1, ?_⟩
      ext i
      fin_cases i
      · simp [e₀]
      · simp [e₀, hx.2]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa [e₀] using ht, by simp [e₀]⟩
  have hiso : Isometry (fun t : ℝ ↦ t • e₀) := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single],
      mul_one, Real.norm_eq_abs, Real.dist_eq]
  have hS_int : interior S = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx)
    have hmem : x + (δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S :=
      interior_subset <| hball <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          show ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 by simp [PiLp.norm_single],
          mul_one, Real.norm_of_nonneg (half_pos hδ).le]
        exact half_lt_self hδ
    have hx1 : x 1 = 0 := (interior_subset hx).2
    have h1 : (x + (δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 := hmem.2
    have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, he1, zero_add, mul_one] at h1
    linarith
  have hS_vol0 : volume S = 0 :=
    (hS_conv.addHaar_eq_zero_iff_interior_eq_empty (μ := volume)).2 hS_int
  have hS_per0 : TauCeti.perimeter volume ⊤ S = 0 := by
    have hae : S =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
      ae_eq_set.2 ⟨by simpa using hS_vol0, by simp⟩
    rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae), TauCeti.perimeter_empty]
  have hS_front : frontier S = S := by
    rw [frontier, hS_closed.closure_eq, hS_int, sdiff_empty]
  have hS_mu : μHE[1] (frontier S) = 2 := by
    rw [hS_front, hS_eq_img, hiso.euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  exact ⟨hS_conv, hS_bdd, hS_int, hS_per0, hS_mu, by rw [hS_per0, hS_mu]; norm_num⟩

end Witnesses

end Convex

end

end

