module

public import PaperLib.Geometry.Convex.LpProjectionBody.Basic
public import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Polytope $L_p$-Projection Bodies and Explicit Formulas

This module proves a general facet-decomposition theorem for the surface-area measure and
Lutwak--Yang--Zhang $L_p$-projection support functional of finite convex polytopes, and derives
exact closed-form formulas for the unit cube $B_\infty^n$, the cross-polytope $B_1^n$, and the
centered regular simplex $\Delta_c^n$:

- **General polytope facet-decomposition theorem**: for any convex body
  $K = \bigcap_{i \in I} \{x \in E \mid \langle x, u_i \rangle \le h_i\}$ with
  $0 \in \mathrm{int}(K)$ and pairwise distinct unit outer normals $u_i$, the reduced-boundary
  integral of any bounded Borel function $g(\nu_K(x))$ against $|D\chi_K|$ reduces to the facet sum
  $\sum_{i \in I} \mathcal{H}^{n - 1}(F_i) \, g(u_i)$
  (`ConvexBody.integral_outerNormal_of_polytope`), and hence
  $$h_{\Pi_p K}^p(a) = \frac{1}{2} \sum_{i \in I} \mathcal{H}^{n - 1}(F_i) \,
    h_K(u_i)^{1 - p} |\langle a, u_i \rangle|^p$$
  (`ConvexBody.lpProjectionSupport_rpow_of_polytope`).
- **Exact closed-form $L_p$-projection formulas** (for $p > 0$):
  - Cube $B_\infty^n$: $h_{\Pi_p B_\infty^n}^p(a) = 2^{n - 1} \sum_{i = 1}^n |a_i|^p$
    (`ConvexBody.lpProjectionSupport_rpow_linfUnitBall`).
  - Cross-polytope $B_1^n$ ($n \ge 1$):
    $$h_{\Pi_p B_1^n}^p(a) = \frac{1}{2 (n - 1)!} \sum_{\varepsilon \in \{-1, 1\}^n}
      \left|\sum_{i = 1}^n \varepsilon_i a_i\right|^p
      = \frac{2^{n - 1}}{(n - 1)!} \mathbb{E}\left|\sum_{i = 1}^n a_i \varepsilon_i\right|^p$$
    (`ConvexBody.lpProjectionSupport_rpow_l1UnitBall`,
    `ConvexBody.lpProjectionSupport_rpow_l1UnitBall_rademacher`).
  - Centered regular simplex $\Delta_c^n \subset \mathcal{H}_0$ ($n \ge 1$):
    $$h_{\Pi_p \Delta_c^n}^p(a) = \frac{(n + 1)^{(2 p - 1) / 2}}{2 (n - 1)!}
      \sum_{i = 1}^{n + 1} |a_i|^p$$
    (`ConvexBody.lpProjectionSupport_rpow_centeredSimplex`), specializing at $p = 1$ to
    $$\mathrm{vol}_{n - 1}(P_{a^\perp} \Delta_c^n) = \frac{\sqrt{n + 1}}{2 (n - 1)!}
      \sum_{i = 1}^{n + 1} |a_i|$$
    (`ConvexBody.projArea_centeredSimplex`).

## Main declarations

- `ConvexBody.integral_outerNormal_of_polytope`, `ConvexBody.lpProjectionSupport_rpow_of_polytope`:
  polytope surface-area decomposition and $L_p$-projection support formula.
- `ConvexBody.lpProjectionSupport_rpow_linfUnitBall`: exact formula for the cube $B_\infty^n$.
- `ConvexBody.integral_pi_rademacherMeasure`, `ConvexBody.lpProjectionSupport_rpow_l1UnitBall`,
  `ConvexBody.lpProjectionSupport_rpow_l1UnitBall_rademacher`: exact sum and Rademacher
  expectation formulas for the cross-polytope $B_1^n$.
- `ConvexBody.lpProjectionSupport_rpow_centeredSimplex`, `ConvexBody.projArea_centeredSimplex`:
  exact $L_p$-projection and classical hyperplane projection formulas for $\Delta_c^n$.
-/

open MeasureTheory Metric Module Set TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace Pointwise Topology Distributions

namespace ConvexBody

public noncomputable section

/-! ### General polytope surface-area decomposition -/

section PolytopeSurfaceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An affine hyperplane `{x | ⟪x, u⟫ = c}` has zero ambient Lebesgue measure for any nonzero
vector `u`. -/
private lemma volume_setOf_inner_eq_zero' {u : E} (hu : u ≠ 0) (c : ℝ) :
    (volume : Measure E) {x : E | ⟪x, u⟫_ℝ = c} = 0 := by
  let S : AffineSubspace ℝ E :=
    AffineSubspace.mk' ((c / ‖u‖ ^ 2) • u) (ℝ ∙ u)ᗮ
  have hS_eq : (S : Set E) = {x : E | ⟪x, u⟫_ℝ = c} := by
    ext x
    simp only [S, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, mem_ofPred_eq]
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [div_mul_cancel₀ _ hnorm, sub_eq_zero]
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : (c / ‖u‖ ^ 2) • u + u ∈ S := htop.symm ▸ trivial
    rw [← SetLike.mem_coe, hS_eq, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hmem
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [div_mul_cancel₀ _ hnorm] at hmem
    linarith [pow_pos (norm_pos_iff.mpr hu) 2]
  rw [← hS_eq]
  exact Measure.addHaar_affineSubspace volume S hS_ne_top

/-- The intersection of two hyperplanes with non-collinear unit normals has zero
`(n - 1)`-dimensional Euclidean Hausdorff measure. -/
private lemma euclideanHausdorffMeasure_inter_hyperplanes_eq_zero {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (huv' : u ≠ -v) (a b : ℝ) :
    μHE[finrank ℝ E - 1] ({x : E | ⟪x, u⟫_ℝ = a} ∩ {x : E | ⟪x, v⟫_ℝ = b}) = 0 := by
  have hmeas : MeasurableSet ({x : E | ⟪x, v⟫_ℝ = b}) :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [inter_comm, ← Measure.restrict_apply hmeas,
    TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu a,
    Measure.map_apply (TauCeti.isometry_smul_add_coe a).continuous.measurable hmeas]
  let v_perp : (ℝ ∙ u)ᗮ :=
    ⟨v - ⟪v, u⟫_ℝ • u, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring⟩
  have hv_perp_ne : v_perp ≠ 0 := by
    intro h0
    have hv_eq : v = ⟪v, u⟫_ℝ • u := sub_eq_zero.mp (congrArg Subtype.val h0)
    have hnorm : |⟪v, u⟫_ℝ| = 1 := by
      have := congrArg norm hv_eq
      rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    rcases eq_or_eq_neg_of_abs_eq hnorm with h1 | h1
    · exact huv (by rw [hv_eq, h1, one_smul])
    · exact huv' (by rw [hv_eq, h1, neg_one_smul, neg_neg])
  have hpre : (fun y : (ℝ ∙ u)ᗮ ↦ a • u + (y : E)) ⁻¹' {x : E | ⟪x, v⟫_ℝ = b} =
      {y : (ℝ ∙ u)ᗮ | ⟪y, v_perp⟫_ℝ = b - a * ⟪u, v⟫_ℝ} := by
    ext y
    have hyu : ⟪(y : E), u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left,
      real_inner_smul_left, Submodule.coe_inner, v_perp, inner_sub_right,
      real_inner_smul_right, hyu, mul_zero, sub_zero]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact volume_setOf_inner_eq_zero' hv_perp_ne (b - a * ⟪u, v⟫_ℝ)

/-- On an open set `U`, the variation measure of the half-space `{x | ⟪x, u⟫ < c}` pushes forward
along the subtype inclusion to `μHE[n - 1]` restricted to `U ∩ {x | ⟪x, u⟫ = c}`, and its polar
density equals `-u` almost everywhere. -/
private lemma variationMeasure_and_polarDensity_halfSpace
    {u : E} (hu : ‖u‖ = 1) (c : ℝ) (U : Opens E) :
    (TauCeti.variationMeasure volume U ({x : E | ⟪x, u⟫_ℝ < c}.indicator (1 : E → ℝ))).map
        ((↑) : U → E) =
      μHE[finrank ℝ E - 1].restrict ((U : Set E) ∩ {x : E | ⟪x, u⟫_ℝ = c}) ∧
    (fun _ : U ↦ -u) =ᵐ[TauCeti.variationMeasure volume U
        ({x : E | ⟪x, u⟫_ℝ < c}.indicator (1 : E → ℝ))]
      TauCeti.polarDensity volume U ({x : E | ⟪x, u⟫_ℝ < c}.indicator (1 : E → ℝ)) := by
  set H : Set E := {x : E | ⟪x, u⟫_ℝ < c}
  set S : Set E := {x : E | ⟪x, u⟫_ℝ = c}
  have hH_meas : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hS_meas : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hloc : LocallyIntegrableOn (H.indicator (1 : E → ℝ)) U volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hH_meas).locallyIntegrableOn U
  have hfin : ∀ C : Set E, IsCompact C → C ⊆ (U : Set E) →
      ∃ V : Opens E, C ⊆ (V : Set E) ∧
        TauCeti.totalVariationOn volume V (H.indicator (1 : E → ℝ)) ≠ ∞ := by
    intro C hC hCU
    obtain ⟨R, hCR⟩ := hC.isBounded.subset_ball (0 : E)
    refine ⟨U ⊓ ⟨ball (0 : E) (max R 1), isOpen_ball⟩, fun x hx ↦
      ⟨hCU hx, (hCR hx).trans_le (le_max_left R 1)⟩, ?_⟩
    rw [← TauCeti.perimeter_def, TauCeti.perimeter_setOf_inner_lt hu c]
    have hle : μHE[finrank ℝ E - 1]
        (((U ⊓ ⟨ball (0 : E) (max R 1), isOpen_ball⟩ : Opens E) : Set E) ∩ S) ≤
        μHE[finrank ℝ E - 1] (ball (0 : E) (max R 1) ∩ S) :=
      measure_mono (inter_subset_inter_left S inter_subset_right)
    refine ne_top_of_le_ne_top ?_ hle
    rw [← Measure.restrict_apply' hS_meas,
      TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu c,
      Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable measurableSet_ball]
    have hbdd : Bornology.IsBounded
        ((fun y : (ℝ ∙ u)ᗮ ↦ c • u + (y : E)) ⁻¹' ball (0 : E) (max R 1)) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : (ℝ ∙ u)ᗮ)]
      refine ⟨max R 1 + |c|, fun y hy ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 : ‖c • u + (y : E)‖ < max R 1 := by simpa [mem_ball_zero_iff] using hy
      have h2 : ‖y‖ ≤ ‖c • u + (y : E)‖ + ‖c • u‖ := by
        have hsub : (y : E) = (c • u + (y : E)) - c • u := by abel
        calc ‖y‖ = ‖(y : E)‖ := rfl
          _ ≤ ‖c • u + (y : E)‖ + ‖c • u‖ := by
              conv_lhs => rw [hsub]
              exact norm_sub_le _ _
      have h3 : ‖c • u‖ = |c| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      linarith
    exact hbdd.measure_lt_top.ne
  have hfin_S : IsFiniteMeasureOnCompacts (μHE[finrank ℝ E - 1].restrict S) := by
    rw [TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu c]
    refine ⟨fun C hC ↦ ?_⟩
    rw [Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
      hC.measurableSet]
    exact ((TauCeti.isometry_smul_add_coe c).isClosedEmbedding.isCompact_preimage hC).measure_lt_top
  have hemb : Topology.IsOpenEmbedding ((↑) : U → E) := U.isOpen.isOpenEmbedding_subtypeVal
  have hme : MeasurableEmbedding ((↑) : U → E) := hemb.measurableEmbedding
  have hvar_eq : TauCeti.variationMeasure volume U (H.indicator (1 : E → ℝ)) =
      (μHE[finrank ℝ E - 1].restrict S).comap ((↑) : U → E) := by
    have : (μHE[finrank ℝ E - 1].restrict S).OuterRegular := inferInstance
    have := Measure.OuterRegular.comap' (μHE[finrank ℝ E - 1].restrict S) hemb.continuous hme
    refine (TauCeti.eq_variationMeasure hloc hfin fun V hVU ↦ ?_).symm
    rw [hme.comap_apply,
      show ((↑) : U → E) '' (((↑) : U → E) ⁻¹' (V : Set E)) = (V : Set E) by
        rw [image_preimage_eq_inter_range, Subtype.range_coe]
        exact inter_eq_left.mpr hVU,
      Measure.restrict_apply V.isOpen.measurableSet, ← TauCeti.perimeter_def]
    exact (TauCeti.perimeter_setOf_inner_lt hu c V).symm
  have hmap : (TauCeti.variationMeasure volume U (H.indicator (1 : E → ℝ))).map ((↑) : U → E) =
      μHE[finrank ℝ E - 1].restrict ((U : Set E) ∩ S) := by
    rw [hvar_eq, hme.map_comap, Subtype.range_coe,
      Measure.restrict_restrict U.isOpen.measurableSet]
  refine ⟨hmap, ?_⟩
  have hloc_u : LocallyIntegrable (fun _ : U ↦ -u)
      (TauCeti.variationMeasure volume U (H.indicator (1 : E → ℝ))) := by
    have hlf : IsLocallyFiniteMeasure
        (TauCeti.variationMeasure volume U (H.indicator (1 : E → ℝ))) := by
      have : IsFiniteMeasureOnCompacts
          (TauCeti.variationMeasure volume U (H.indicator (1 : E → ℝ))) := by
        refine ⟨fun C hC ↦ ?_⟩
        rw [hvar_eq, hme.comap_apply]
        exact (hC.image continuous_subtypeVal).measure_lt_top
      have := U.isOpen.locallyCompactSpace
      infer_instance
    exact continuous_const.locallyIntegrable
  refine TauCeti.ae_eq_polarDensity hloc hfin hloc_u fun φ ↦ ?_
  have hdiv : ∫ x, TestFunction.divergenceCLM φ x * H.indicator (1 : E → ℝ) x ∂volume =
      ∫ x in S, ⟪φ x, u⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
    rw [show (fun x ↦ TestFunction.divergenceCLM φ x * H.indicator (1 : E → ℝ) x) =
        H.indicator (fun x ↦ TestFunction.divergenceCLM φ x) by
        ext x; by_cases hx : x ∈ H <;> simp [hx],
      integral_indicator hH_meas]
    simp_rw [TestFunction.divergenceCLM_apply]
    exact TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hu c
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  rw [hdiv]
  have hsupp_zero : ∀ x ∉ (U : Set E), ⟪φ x, u⟫_ℝ = 0 := fun x hx ↦ by
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
    simp [this]
  have hrhs : ∫ x : U, ⟪φ x, -u⟫_ℝ ∂TauCeti.variationMeasure volume U
        (H.indicator (1 : E → ℝ)) =
      -∫ x in S, ⟪φ x, u⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
    have hmap_int : ∫ x : U, ⟪φ (x : E), -u⟫_ℝ ∂TauCeti.variationMeasure volume U
          (H.indicator (1 : E → ℝ)) =
        ∫ x, ⟪φ x, -u⟫_ℝ ∂((TauCeti.variationMeasure volume U
          (H.indicator (1 : E → ℝ))).map ((↑) : U → E)) := by
      rw [integral_map measurable_subtypeVal.aemeasurable
        ((φ.continuous.inner continuous_const).aestronglyMeasurable)]
    rw [hmap_int, hmap]
    simp_rw [inner_neg_right]
    rw [integral_neg]
    congr 1
    rw [← Measure.restrict_restrict U.isOpen.measurableSet,
      ← integral_indicator U.isOpen.measurableSet]
    refine setIntegral_congr_fun hS_meas fun x _ ↦ ?_
    by_cases hx : x ∈ (U : Set E)
    · simp [hx]
    · simp [hx, hsupp_zero x hx]
  rw [hrhs, neg_neg]

/-- **Polytope surface-area measure decomposition.** Let `K` be a convex body containing `0` in its
interior that is cut out by finitely many closed half-spaces `{x | ⟪x, u i⟫ ≤ h i}` with pairwise
distinct unit vectors `u i`. Then for every bounded Borel measurable function `g : E → ℝ`,
$$\int_{\partial^* K} g(\nu_K(x)) \, \mathrm{d}|D\chi_K|(x)
  = \sum_{i \in I} \mathcal{H}^{n - 1}(F_i) \, g(u_i),$$
where $F_i = K \cap \{x \in E \mid \langle x, u_i \rangle = h_i\}$ is the $i$-th facet of $K$. -/
theorem integral_outerNormal_of_polytope {ι : Type*} [Fintype ι]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (u : ι → E) (h : ι → ℝ)
    (hu_norm : ∀ i, ‖u i‖ = 1) (hu_inj : Function.Injective u)
    (hK_eq : (K : Set E) = ⋂ i : ι, {x : E | ⟪x, u i⟫_ℝ ≤ h i})
    {g : E → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x : (⊤ : Opens E), g (TauCeti.outerNormal volume ⊤ (K : Set E) x)
        ∂TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1) =
      ∑ i : ι, μHE[finrank ℝ E - 1].real ((K : Set E) ∩ {x : E | ⟪x, u i⟫_ℝ = h i}) * g (u i) := by
  classical
  set lam : Measure (⊤ : Opens E) :=
    TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator (1 : E → ℝ))
  have hper_lt : TauCeti.perimeter volume ⊤ (K : Set E) < ∞ :=
    K.convex.perimeter_lt_top K.isBounded
  have htv_ne : TauCeti.totalVariationOn volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) ≠ ∞ := by
    rw [← TauCeti.perimeter_def]; exact hper_lt.ne
  have hlocK : LocallyIntegrableOn ((K : Set E).indicator (1 : E → ℝ)) (⊤ : Opens E) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator K.isClosed.measurableSet).locallyIntegrableOn _
  have hfinK : ∀ C : Set E, IsCompact C → C ⊆ ((⊤ : Opens E) : Set E) →
      ∃ V : Opens E, C ⊆ (V : Set E) ∧
        TauCeti.totalVariationOn volume V ((K : Set E).indicator (1 : E → ℝ)) ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, subset_univ _, htv_ne⟩
  have : IsFiniteMeasure lam := ⟨by
    rw [TauCeti.variationMeasure_univ hlocK hfinK, ← TauCeti.perimeter_def]
    exact hper_lt⟩
  have hh_pos : ∀ i, 0 < h i := by
    intro i
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) hK
    have hmem : (r / 2) • u i ∈ (K : Set E) := interior_subset (hball (by
      rw [mem_ball_zero_iff, norm_smul, hu_norm i, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith))
    rw [hK_eq, mem_iInter] at hmem
    have hle := mem_ofPred_eq.mp (hmem i)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm i, one_pow, mul_one] at hle
    linarith
  let U : ι → Opens E := fun i ↦
    ⟨⋂ j ∈ Finset.univ.erase i, {x : E | ⟪x, u j⟫_ℝ < h j},
      isOpen_biInter_finset fun j _ ↦
        isOpen_lt (continuous_id.inner continuous_const) continuous_const⟩
  let H : ι → Set E := fun i ↦ {x : E | ⟪x, u i⟫_ℝ < h i}
  let S : ι → Set E := fun i ↦ {x : E | ⟪x, u i⟫_ℝ = h i}
  let F : ι → Set E := fun i ↦ (K : Set E) ∩ S i
  let R : Set E := ⋃ (i : ι) (j ∈ Finset.univ.erase i), (S i ∩ S j)
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hF_meas : ∀ i, MeasurableSet (F i) := fun i ↦
    K.isClosed.measurableSet.inter (hS_meas i)
  have hR_null : μHE[finrank ℝ E - 1] R = 0 := by
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    have huv : u i ≠ u j := fun hEq ↦ hij (hu_inj hEq.symm)
    by_cases hant : u i = -u j
    · have hempty : S i ∩ S j = ∅ := by
        ext x
        simp only [S, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        rw [hant, inner_neg_right] at h1
        linarith [hh_pos i, hh_pos j]
      rw [hempty, measure_empty]
    · exact euclideanHausdorffMeasure_inter_hyperplanes_eq_zero (hu_norm i) (hu_norm j) huv hant
        (h i) (h j)
  let W : ι → Set E := fun i ↦ (U i : Set E) ∩ S i
  have hW_meas : ∀ i, MeasurableSet (W i) := fun i ↦ (U i).isOpen.measurableSet.inter (hS_meas i)
  have hW_sub_F : ∀ i, W i ⊆ F i := by
    intro i x ⟨hxU, hxS⟩
    refine ⟨?_, hxS⟩
    rw [hK_eq, mem_iInter]
    intro j
    by_cases hji : j = i
    · subst hji; exact mem_ofPred_eq.mpr (le_of_eq (mem_ofPred_eq.mp hxS))
    · have hjU := mem_ofPred_eq.mp
        (mem_iInter₂.mp hxU j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      exact mem_ofPred_eq.mpr (le_of_lt hjU)
  have hF_diff_sub_R : ∀ i, F i \ W i ⊆ R := by
    intro i x ⟨⟨hxK, hxS⟩, hxnotW⟩
    have hxnotU : x ∉ (U i : Set E) := fun hU ↦ hxnotW ⟨hU, hxS⟩
    simp only [U, Opens.coe_mk, mem_iInter, not_forall] at hxnotU
    obtain ⟨j, hj, hnotlt⟩ := hxnotU
    rw [hK_eq, mem_iInter] at hxK
    have hj_eq : ⟪x, u j⟫_ℝ = h j :=
      le_antisymm (mem_ofPred_eq.mp (hxK j)) (not_lt.mp (by simpa using hnotlt))
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj, hxS, hj_eq⟩⟩
  have hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hlt := mem_ofPred_eq.mp
      (mem_iInter₂.mp hxi.1 j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    exact ne_of_lt hlt (mem_ofPred_eq.mp hxj.2)
  have hfr_sub : frontier (K : Set E) ⊆ (⋃ i : ι, W i) ∪ R := by
    intro x hx
    have hxK : x ∈ (K : Set E) := K.isClosed.closure_eq ▸ hx.1
    have hx_not_int : x ∉ interior (K : Set E) := hx.2
    have hex : ∃ i : ι, ⟪x, u i⟫_ℝ = h i := by
      by_contra hnone
      push Not at hnone
      have hstrict : x ∈ ⋂ i : ι, H i := by
        rw [mem_iInter]
        intro i
        rw [hK_eq, mem_iInter] at hxK
        exact mem_ofPred_eq.mpr (lt_of_le_of_ne (mem_ofPred_eq.mp (hxK i)) (hnone i))
      have hopen : IsOpen (⋂ i : ι, H i) :=
        isOpen_iInter_of_finite fun i ↦
          isOpen_lt (continuous_id.inner continuous_const) continuous_const
      have hsubK : (⋂ i : ι, H i) ⊆ (K : Set E) := by
        rw [hK_eq]
        exact iInter_mono fun i y hy ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hy))
      exact hx_not_int (interior_maximal hsubK hopen hstrict)
    obtain ⟨i, hi⟩ := hex
    by_cases hxW : x ∈ W i
    · exact Or.inl (mem_iUnion.mpr ⟨i, hxW⟩)
    · exact Or.inr (hF_diff_sub_R i ⟨⟨hxK, hi⟩, hxW⟩)
  have hK_ae_H : ∀ i, (K : Set E).indicator (1 : E → ℝ) =ᵐ[volume.restrict (U i : Set E)]
      (H i).indicator (1 : E → ℝ) := by
    intro i
    have hnull : volume (S i) = 0 :=
      volume_setOf_inner_eq_zero' (norm_ne_zero_iff.mp (by rw [hu_norm i]; exact one_ne_zero)) (h i)
    filter_upwards [ae_restrict_mem (U i).isOpen.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hxU hxnotS
    have hmem_iff : x ∈ (K : Set E) ↔ x ∈ H i := by
      rw [hK_eq, mem_iInter]
      constructor
      · intro hxK
        exact mem_ofPred_eq.mpr
          (lt_of_le_of_ne (mem_ofPred_eq.mp (hxK i)) (by simpa [S] using hxnotS))
      · intro hxH j
        by_cases hji : j = i
        · subst hji; exact mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hxH))
        · exact mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp
            (mem_iInter₂.mp hxU j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))))
    by_cases hxH : x ∈ H i
    · rw [indicator_of_mem (hmem_iff.mpr hxH), indicator_of_mem hxH]
    · rw [indicator_of_notMem (mt hmem_iff.mp hxH), indicator_of_notMem hxH]
  have hlocal : ∀ i : ι,
      (lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i))).map ((↑) : (⊤ : Opens E) → E) =
        μHE[finrank ℝ E - 1].restrict (W i) ∧
      (∀ᵐ x : (⊤ : Opens E) ∂lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i)),
        TauCeti.outerNormal volume ⊤ (K : Set E) x = u i) := by
    intro i
    set lamU : Measure (U i) :=
      TauCeti.variationMeasure volume (U i) ((K : Set E).indicator (1 : E → ℝ))
    have hmapU : lamU.map (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤))) =
        lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)) :=
      TauCeti.map_inclusion_variationMeasure hlocK hfinK le_top
    have hlamU_eq : lamU =
        TauCeti.variationMeasure volume (U i) ((H i).indicator (1 : E → ℝ)) :=
      TauCeti.variationMeasure_congr_ae (hK_ae_H i)
    obtain ⟨hHmap, hHpol⟩ := variationMeasure_and_polarDensity_halfSpace (hu_norm i) (h i) (U i)
    have hmap_val : (lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E))).map
          ((↑) : (⊤ : Opens E) → E) = μHE[finrank ℝ E - 1].restrict (W i) := by
      rw [← hmapU, Measure.map_map measurable_subtypeVal (continuous_inclusion _).measurable]
      change lamU.map ((↑) : U i → E) = _
      rw [hlamU_eq]
      exact hHmap
    have hW_restrict_eq : lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i)) =
        lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)) := by
      have hcompl_zero :
          lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E))
            ((((↑) : (⊤ : Opens E) → E) ⁻¹' (W i))ᶜ) = 0 := by
        rw [← preimage_compl,
          ← Measure.map_apply measurable_subtypeVal (hW_meas i).compl, hmap_val,
          Measure.restrict_apply (hW_meas i).compl, compl_inter_self, measure_empty]
      have hmem_ae : ∀ᵐ x ∂lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)),
          x ∈ ((↑) : (⊤ : Opens E) → E) ⁻¹' (W i) := ae_iff.mpr hcompl_zero
      calc lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i))
          = (lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E))).restrict
              (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i)) := by
              rw [Measure.restrict_restrict (measurable_subtypeVal (hW_meas i)), ← preimage_inter,
                inter_eq_left.mpr inter_subset_left]
        _ = lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)) :=
              Measure.restrict_eq_self_of_ae_mem hmem_ae
    refine ⟨by rw [hW_restrict_eq, hmap_val], ?_⟩
    rw [hW_restrict_eq]
    have hpol_K : (fun _ : U i ↦ -u i) =ᵐ[lamU]
        TauCeti.polarDensity volume (U i) ((K : Set E).indicator (1 : E → ℝ)) := by
      have hcongr := TauCeti.polarDensity_congr_ae (hK_ae_H i)
      rw [hlamU_eq]
      exact hHpol.trans (by rw [← hlamU_eq]; exact hcongr.symm)
    have hpol_top_eq :
        (fun x : U i ↦ TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ))
          (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤)) x)) =ᵐ[lamU]
        TauCeti.polarDensity volume (U i) ((K : Set E).indicator (1 : E → ℝ)) := by
      have hloc_top : LocallyIntegrable
          (fun x : U i ↦ TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ))
            (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤)) x)) lamU := by
        have hbd : ∀ᵐ x : U i ∂lamU, ‖TauCeti.polarDensity volume ⊤
            ((K : Set E).indicator (1 : E → ℝ))
            (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤)) x)‖ ≤ 1 := by
          have hae_top := TauCeti.ae_norm_polarDensity_eq_one hlocK hfinK
          have hae_res : ∀ᵐ y : (⊤ : Opens E) ∂lam.restrict
              (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)),
              ‖TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) y‖ = 1 :=
            ae_restrict_of_ae hae_top
          rw [← hmapU] at hae_res
          have hmeas_norm : MeasurableSet
              {y : (⊤ : Opens E) |
                ‖TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) y‖ = 1} :=
            measurableSet_eq_fun TauCeti.measurable_polarDensity.norm measurable_const
          filter_upwards [(ae_map_iff (continuous_inclusion _).measurable.aemeasurable
            hmeas_norm).mp hae_res] with x hx
          exact le_of_eq hx
        have hmeas_comp : AEStronglyMeasurable
            (fun x : U i ↦ TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ))
              (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤)) x)) lamU :=
          (TauCeti.measurable_polarDensity.comp
            (continuous_inclusion _).measurable).aestronglyMeasurable
        have : IsFiniteMeasure lamU := ⟨by
          have h1 : lamU univ =
              lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)) univ := by
            rw [← hmapU, Measure.map_apply (continuous_inclusion _).measurable MeasurableSet.univ,
              preimage_univ]
          rw [h1]
          exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (measure_lt_top lam univ)⟩
        exact (Integrable.of_bound hmeas_comp 1 hbd).locallyIntegrable
      refine TauCeti.ae_eq_polarDensity (hlocK.mono_set le_top)
        (fun C hC hCU ↦ hfinK C hC (hCU.trans le_top)) hloc_top fun φ ↦ ?_
      let φ_top : 𝓓((⊤ : Opens E), E) :=
        ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
      have hdiv_top := TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity
        hlocK hfinK φ_top
      have hdiv_eq : ∫ x, TestFunction.divergenceCLM φ x *
            (K : Set E).indicator (1 : E → ℝ) x ∂volume =
          ∫ x, TestFunction.divergenceCLM φ_top x *
            (K : Set E).indicator (1 : E → ℝ) x ∂volume := by
        simp only [TestFunction.divergenceCLM_apply]
        rfl
      rw [hdiv_eq, hdiv_top]
      congr 1
      have hsupp : ∀ y : (⊤ : Opens E), (y : E) ∉ (U i : Set E) → φ_top (y : E) = 0 := fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)
      have hint_res : ∫ y : (⊤ : Opens E),
            ⟪φ_top y, TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) y⟫_ℝ ∂lam =
          ∫ y : (⊤ : Opens E),
            ⟪φ_top y, TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) y⟫_ℝ
            ∂lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)) := by
        rw [← integral_indicator (measurable_subtypeVal (U i).isOpen.measurableSet)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : (y : E) ∈ (U i : Set E)
        · simp [hy]
        · simp [hy, hsupp y hy]
      have haesm : AEStronglyMeasurable
          (fun y : (⊤ : Opens E) ↦ ⟪φ_top (y : E),
            TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) y⟫_ℝ)
          (lamU.map (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤)))) :=
        (φ_top.continuous.comp continuous_subtypeVal).aestronglyMeasurable.inner
          TauCeti.measurable_polarDensity.aestronglyMeasurable
      rw [hint_res, ← hmapU]
      exact integral_map (continuous_inclusion _).measurable.aemeasurable haesm
    have hpol_const : ∀ᵐ x : U i ∂lamU,
        TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ))
          (inclusion (SetLike.coe_subset_coe.2 (le_top : U i ≤ ⊤)) x) = -u i := by
      filter_upwards [hpol_top_eq, hpol_K] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hpol_res : ∀ᵐ y : (⊤ : Opens E) ∂lam.restrict
        (((↑) : (⊤ : Opens E) → E) ⁻¹' (U i : Set E)),
        TauCeti.polarDensity volume ⊤ ((K : Set E).indicator (1 : E → ℝ)) y = -u i := by
      rw [← hmapU]
      exact (ae_map_iff (continuous_inclusion _).measurable.aemeasurable
        (measurableSet_eq_fun TauCeti.measurable_polarDensity measurable_const)).mpr hpol_const
    filter_upwards [ae_restrict_of_ae TauCeti.ae_outerNormal_eq, hpol_res] with y hy1 hy2
    rw [hy1, hy2, neg_neg]
  have hlam_R_zero : lam (((↑) : (⊤ : Opens E) → E) ⁻¹' R) = 0 := by
    have hR_meas : MeasurableSet R :=
      MeasurableSet.iUnion fun i ↦ MeasurableSet.biUnion (Finset.countable_toSet _)
        fun j _ ↦ (hS_meas i).inter (hS_meas j)
    have hac := TauCeti.map_variationMeasure_absolutelyContinuous_euclideanHausdorffMeasure
      (μ := volume) (Ω := ⊤) (s := (K : Set E))
    have h0 := hac hR_null
    rwa [Measure.map_apply measurable_subtypeVal hR_meas] at h0
  have hlam_compl_zero : lam ((⋃ i : ι, ((↑) : (⊤ : Opens E) → E) ⁻¹' (W i))ᶜ) = 0 := by
    have hsub : (⋃ i : ι, ((↑) : (⊤ : Opens E) → E) ⁻¹' (W i))ᶜ ⊆
        {x : (⊤ : Opens E) | (x : E) ∉ TauCeti.reducedBoundary volume ⊤ (K : Set E)} ∪
          (((↑) : (⊤ : Opens E) → E) ⁻¹' R) := by
      intro x hx
      by_cases hred : (x : E) ∈ TauCeti.reducedBoundary volume ⊤ (K : Set E)
      · right
        have hfr : (x : E) ∈ frontier (K : Set E) := TauCeti.reducedBoundary_subset_frontier hred
        rcases hfr_sub hfr with hxW | hxR
        · exfalso; exact hx (by simpa using hxW)
        · exact hxR
      · exact Or.inl hred
    exact measure_mono_null hsub (measure_union_null (ae_iff.mp TauCeti.ae_mem_reducedBoundary)
      hlam_R_zero)
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_int : Integrable (fun x : (⊤ : Opens E) ↦
      g (TauCeti.outerNormal volume ⊤ (K : Set E) x)) lam := by
    refine Integrable.of_bound
      ((hg_meas.comp (TauCeti.measurable_polarDensity (μ := volume) (Ω := ⊤)
        (u := (K : Set E).indicator 1)).neg).aestronglyMeasurable.congr
        (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ by simp [h])) C
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC _)
  have hset_int : ∫ x : (⊤ : Opens E), g (TauCeti.outerNormal volume ⊤ (K : Set E) x) ∂lam =
      ∫ x in ⋃ i : ι, ((↑) : (⊤ : Opens E) → E) ⁻¹' (W i),
        g (TauCeti.outerNormal volume ⊤ (K : Set E) x) ∂lam := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hlam_compl_zero)]
  rw [hset_int, integral_iUnion_fintype (fun i ↦ measurable_subtypeVal (hW_meas i))
    (fun i j hij ↦ (hW_disj hij).preimage _) (fun i ↦ hg_int.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hmap_i, hnorm_i⟩ := hlocal i
  calc ∫ x in ((↑) : (⊤ : Opens E) → E) ⁻¹' (W i),
        g (TauCeti.outerNormal volume ⊤ (K : Set E) x) ∂lam
      = ∫ _ in ((↑) : (⊤ : Opens E) → E) ⁻¹' (W i), g (u i) ∂lam :=
        integral_congr_ae (hnorm_i.mono fun _ hx ↦ congrArg g hx)
    _ = lam.real (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i)) * g (u i) := by
        rw [setIntegral_const, smul_eq_mul]
    _ = μHE[finrank ℝ E - 1].real (F i) * g (u i) := by
        congr 1
        have hW_eq_lam : lam (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i)) =
            μHE[finrank ℝ E - 1] (W i) := by
          have h1 : (lam.restrict (((↑) : (⊤ : Opens E) → E) ⁻¹' (W i))).map
              ((↑) : (⊤ : Opens E) → E) univ = μHE[finrank ℝ E - 1].restrict (W i) univ := by
            rw [hmap_i]
          rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
          exact h1
        have hF_eq_W : μHE[finrank ℝ E - 1] (F i) = μHE[finrank ℝ E - 1] (W i) := by
          have hdiff : μHE[finrank ℝ E - 1] (F i \ W i) = 0 :=
            measure_mono_null (hF_diff_sub_R i) hR_null
          have hunion : F i = W i ∪ (F i \ W i) := (union_sdiff_cancel (hW_sub_F i)).symm
          rw [hunion, measure_union disjoint_sdiff_self_right ((hF_meas i).diff (hW_meas i)),
            hdiff, add_zero]
        simp only [Measure.real, hW_eq_lam, hF_eq_W]

/-- **Polytope $L_p$-projection support formula.** For a finite convex polytope
$K = \bigcap_{i \in I} \{x \in E \mid \langle x, u_i \rangle \le h_i\}$ with
$0 \in \mathrm{int}(K)$, pairwise distinct unit outer normals $u_i$, and $p > 0$,
$$h_{\Pi_p K}^p(a) = \frac{1}{2} \sum_{i \in I} \mathcal{H}^{n - 1}(F_i) \,
  h_K(u_i)^{1 - p} |\langle a, u_i \rangle|^p.$$ -/
theorem lpProjectionSupport_rpow_of_polytope {ι : Type*} [Fintype ι]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (u : ι → E) (h : ι → ℝ)
    (hu_norm : ∀ i, ‖u i‖ = 1) (hu_inj : Function.Injective u)
    (hK_eq : (K : Set E) = ⋂ i : ι, {x : E | ⟪x, u i⟫_ℝ ≤ h i})
    {p : ℝ} (hp : 0 < p) (a : E) :
    K.lpProjectionSupport p a ^ p =
      (1 / 2 : ℝ) * ∑ i : ι,
        μHE[finrank ℝ E - 1].real ((K : Set E) ∩ {x : E | ⟪x, u i⟫_ℝ = h i}) *
          (K.innerSupportFun (u i)) ^ (1 - p) * |⟪a, u i⟫_ℝ| ^ p := by
  classical
  rw [K.lpProjectionSupport_rpow hK hp a]
  congr 1
  -- Truncate the integrand to the unit sphere so it is globally bounded on `E`.
  let g : E → ℝ := fun v ↦
    if ‖v‖ = 1 then |⟪a, v⟫_ℝ| ^ p * (K.innerSupportFun v) ^ (1 - p) else 0
  have hcont_h : Continuous K.innerSupportFun := by
    have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
        K.innerSupportFun :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm, K.innerSupportFun_eq_supportFun_toDual,
          K.innerSupportFun_eq_supportFun_toDual]
        have h := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E x)
          (InnerProductSpace.toDual ℝ E y)
        rwa [← map_sub, LinearIsometryEquiv.norm_map] at h
    exact hlip.continuous
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_eq_fun continuous_norm.measurable measurable_const)
      (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.pow_const p).mul
        (hcont_h.measurable.pow_const (1 - p)))
      measurable_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨R, hR, hKR⟩ := K.isBounded.exists_pos_norm_le
  have hbounds : ∀ v : E, ‖v‖ = 1 → r / 2 ≤ K.innerSupportFun v ∧ K.innerSupportFun v ≤ R := by
    intro v hv
    refine ⟨?_, ?_⟩
    · have hmem : (r / 2) • v ∈ (K : Set E) := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
          hv, mul_one]
        linarith)
      have hle := K.inner_le_innerSupportFun v hmem
      rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hle
    · refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
      calc ⟪x, v⟫_ℝ ≤ |⟪x, v⟫_ℝ| := le_abs_self _
        _ ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
        _ = ‖x‖ := by rw [hv, mul_one]
        _ ≤ R := hKR x hx
  have hg_bdd : ∃ C, ∀ v, |g v| ≤ C := by
    refine ⟨‖a‖ ^ p * max ((r / 2) ^ (1 - p)) (R ^ (1 - p)), fun v ↦ ?_⟩
    dsimp only [g]
    split_ifs with hv
    · obtain ⟨hlow, hhigh⟩ := hbounds v hv
      have hinner : |⟪a, v⟫_ℝ| ≤ ‖a‖ := by simpa [hv] using abs_real_inner_le_norm a v
      have h1 : |⟪a, v⟫_ℝ| ^ p ≤ ‖a‖ ^ p := Real.rpow_le_rpow (abs_nonneg _) hinner hp.le
      have h2 : (K.innerSupportFun v) ^ (1 - p) ≤ max ((r / 2) ^ (1 - p)) (R ^ (1 - p)) := by
        rcases le_or_gt 0 (1 - p) with h1p | h1p
        · exact (Real.rpow_le_rpow ((half_pos hr).le.trans hlow) hhigh h1p).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos hr) hlow h1p.le).trans (le_max_left _ _)
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg ((half_pos hr).le.trans hlow) _))]
      exact mul_le_mul h1 h2 (Real.rpow_nonneg ((half_pos hr).le.trans hlow) _)
        (Real.rpow_nonneg (norm_nonneg a) p)
    · rw [abs_zero]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg a) p)
        (le_trans (Real.rpow_nonneg hR.le _) (le_max_right _ _))
  have hae : (fun x : (⊤ : Opens E) ↦
      |⟪a, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
        (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)) =ᵐ[
      TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)]
      fun x : (⊤ : Opens E) ↦ g (TauCeti.outerNormal volume ⊤ (K : Set E) x) := by
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
    simp [g, TauCeti.norm_outerNormal hx]
  rw [integral_congr_ae hae, integral_outerNormal_of_polytope K hK u h hu_norm hu_inj hK_eq
    hg_meas hg_bdd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [g, hu_norm i, ↓reduceIte]
  ring

end PolytopeSurfaceArea

/-! ### Exact closed-form formulas for the cube, cross-polytope, and regular simplex -/

section ExactPolytopeFormulas

/-- **Exact $L_p$-projection formula for the unit cube $B_\infty^n$**: for every $n \in \mathbb{N}$,
$p > 0$, and $a \in \mathbb{R}^n$,
$$h_{\Pi_p B_\infty^n}^p(a) = 2^{n - 1} \sum_{i = 1}^n |a_i|^p.$$ -/
theorem lpProjectionSupport_rpow_linfUnitBall (n : ℕ) {p : ℝ} (hp : 0 < p)
    (a : EuclideanSpace ℝ (Fin n)) :
    (linfUnitBall n).lpProjectionSupport p a ^ p =
      (2 : ℝ) ^ (n - 1) * ∑ i : Fin n, |a i| ^ p := by
  cases n with
  | zero =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp [lpProjectionSupport_zero_right _ hp, Real.zero_rpow hp.ne']
  | succ m =>
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    let u : Fin (m + 1) × Bool → EuclideanSpace ℝ (Fin (m + 1)) := fun p ↦
      sgn p.2 • EuclideanSpace.single p.1 (1 : ℝ)
    have hu_norm : ∀ q : Fin (m + 1) × Bool, ‖u q‖ = 1 := fun ⟨i, b⟩ ↦ by
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [show u (i, b) = sgn b • EuclideanSpace.single i (1 : ℝ) from rfl, norm_smul, h1, mul_one,
        Real.norm_eq_abs]
      cases b <;> norm_num [sgn]
    have hu_inj : Function.Injective u := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hEq
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) hEq
      have hsi : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
      by_cases hij : i = j
      · subst hij
        simp only [u, PiLp.smul_apply, smul_eq_mul, hsi, mul_one] at hi
        cases b <;> cases c
        · rfl
        · exfalso; norm_num [sgn] at hi
        · exfalso; norm_num [sgn] at hi
        · rfl
      · exfalso
        have hsing : (EuclideanSpace.single j (1 : ℝ)) i = 0 := by simp [hij]
        simp only [u, PiLp.smul_apply, smul_eq_mul, hsi, mul_one, hsing, mul_zero] at hi
        cases b <;> norm_num [sgn] at hi
    have hK_eq : (linfUnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        ⋂ q : Fin (m + 1) × Bool, {x : EuclideanSpace ℝ (Fin (m + 1)) | ⟪x, u q⟫_ℝ ≤ 1} := by
      ext x
      simp only [coe_linfUnitBall, mem_ofPred_eq, mem_iInter, Prod.forall, u,
        real_inner_smul_right, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
        one_mul]
      refine forall_congr' fun i ↦ ?_
      rw [Bool.forall_bool, abs_le]
      simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hsupp : ∀ q : Fin (m + 1) × Bool, (linfUnitBall (m + 1)).innerSupportFun (u q) = 1 :=
      fun ⟨i, b⟩ ↦ by
        rw [innerSupportFun_linfUnitBall]
        rw [Finset.sum_eq_single i]
        · have hsi : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
          simp only [u, PiLp.smul_apply, smul_eq_mul, hsi, mul_one]
          cases b <;> norm_num [sgn]
        · intro j _ hji
          have hsing : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by simp [hji]
          simp only [u, PiLp.smul_apply, smul_eq_mul, hsing, mul_zero, abs_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hfacet : ∀ q : Fin (m + 1) × Bool,
        μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1].real
          ((linfUnitBall (m + 1) : Set _) ∩ {x | ⟪x, u q⟫_ℝ = 1}) = (2 : ℝ) ^ m := by
      rintro ⟨i, b⟩
      have hmeas_K : MeasurableSet (linfUnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
        (linfUnitBall (m + 1)).isClosed.measurableSet
      have hvol_eq : μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1]
          ((linfUnitBall (m + 1) : Set _) ∩ {x | ⟪x, u (i, b)⟫_ℝ = 1}) =
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (linfUnitBall m : Set _) := by
        rw [← Measure.restrict_apply hmeas_K,
          TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (hu_norm (i, b)) 1,
          Measure.map_apply (TauCeti.isometry_smul_add_coe 1).continuous.measurable hmeas_K]
        have hsgn_ne : sgn b ≠ 0 := by cases b <;> norm_num [sgn]
        have horth : (ℝ ∙ u (i, b))ᗮ = (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ := by
          dsimp only [u]
          rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hsgn_ne)]
        let e : (ℝ ∙ u (i, b))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
          (LinearIsometryEquiv.ofEq _ _ horth).trans
            { toFun := fun y ↦ WithLp.toLp 2 (fun j : Fin m ↦
                (y : EuclideanSpace ℝ (Fin (m + 1))) (i.succAbove j))
              map_add' := fun _ _ ↦ by ext j; rfl
              map_smul' := fun _ _ ↦ by ext j; rfl
              invFun := fun z ↦
                ⟨WithLp.toLp 2 (i.insertNth (0 : ℝ) (fun j : Fin m ↦ z j)), by
                  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
                    EuclideanSpace.inner_single_right]
                  simp⟩
              left_inv := fun y ↦ by
                ext k
                have hyi : (y : EuclideanSpace ℝ (Fin (m + 1))) i = 0 := by
                  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
                  rw [EuclideanSpace.inner_single_right] at h
                  simpa using h
                by_cases hk : k = i
                · subst hk; simp [hyi]
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp
              right_inv := fun z ↦ by ext j; simp
              norm_map' := fun y ↦ by
                have hyi : (y : EuclideanSpace ℝ (Fin (m + 1))) i = 0 := by
                  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
                  rw [EuclideanSpace.inner_single_right] at h
                  simpa using h
                change ‖WithLp.toLp 2 (fun j : Fin m ↦
                    (y : EuclideanSpace ℝ (Fin (m + 1))) (i.succAbove j))‖ =
                  ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖
                rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
                congr 1
                rw [Fin.sum_univ_succAbove _ i, hyi, norm_zero, zero_pow two_ne_zero, zero_add] }
        have hpre : e ⁻¹' (linfUnitBall m : Set (EuclideanSpace ℝ (Fin m))) =
            (fun y : (ℝ ∙ u (i, b))ᗮ ↦ (1 : ℝ) • u (i, b) + (y : EuclideanSpace ℝ (Fin (m + 1))))
              ⁻¹' (linfUnitBall (m + 1) : Set _) := by
          ext y
          have hyi : (y : EuclideanSpace ℝ (Fin (m + 1))) i = 0 := by
            have hy2 : (y : EuclideanSpace ℝ (Fin (m + 1))) ∈
                (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ := horth ▸ y.property
            have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy2
            rw [EuclideanSpace.inner_single_right] at h
            simpa using h
          simp only [mem_preimage, SetLike.mem_coe, mem_linfUnitBall, one_smul, PiLp.add_apply]
          constructor
          · intro hy k
            by_cases hk : k = i
            · rw [hk]
              have hsi : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
              simp only [u, PiLp.smul_apply, smul_eq_mul, hsi, mul_one, hyi, add_zero]
              cases b <;> norm_num [sgn]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              have hsing : (EuclideanSpace.single i (1 : ℝ)) (i.succAbove j) = 0 := by
                simp [Fin.succAbove_ne]
              simp only [u, PiLp.smul_apply, smul_eq_mul, hsing, mul_zero, zero_add]
              exact hy j
          · intro hy j
            have h := hy (i.succAbove j)
            have hsing : (EuclideanSpace.single i (1 : ℝ)) (i.succAbove j) = 0 := by
              simp [Fin.succAbove_ne]
            simp only [u, PiLp.smul_apply, smul_eq_mul, hsing, mul_zero, zero_add] at h
            exact h
        rw [← hpre]
        exact e.measurePreserving.measure_preimage
          (linfUnitBall m).isClosed.measurableSet.nullMeasurableSet
      rw [measureReal_def, hvol_eq, ← measureReal_def, volume_real_linfUnitBall]
    rw [lpProjectionSupport_rpow_of_polytope (linfUnitBall (m + 1))
      (zero_mem_interior_linfUnitBall (m + 1)) u (fun _ ↦ 1) hu_norm hu_inj hK_eq hp a]
    simp_rw [hfacet, hsupp, Real.one_rpow, mul_one]
    have hinner_abs : ∀ q : Fin (m + 1) × Bool, |⟪a, u q⟫_ℝ| = |a q.1| := fun ⟨i, b⟩ ↦ by
      simp only [u, real_inner_smul_right, EuclideanSpace.inner_single_right, starRingEnd_apply,
        star_trivial, one_mul, abs_mul, sgn]
      cases b <;> norm_num
    simp_rw [hinner_abs]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Nat.add_sub_cancel]
    simp_rw [← two_mul, ← mul_assoc]
    rw [← Finset.mul_sum]
    ring

/-- Expectation against the $n$-fold product of `TauCeti.Probability.rademacherMeasure` equals the
uniform average over `Fin n → Bool`. -/
theorem integral_pi_rademacherMeasure (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ∫ x : Fin n → ℝ, f x ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, f (fun i ↦ if ε i then 1 else -1) := by
  induction n with
  | zero =>
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique]
    rw [integral_congr_ae (ae_of_all _ fun x ↦ congrArg f (Subsingleton.elim x _)), integral_const]
    have hreal : (Measure.pi fun _ : Fin 0 ↦ TauCeti.Probability.rademacherMeasure).real univ =
        1 := by
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hreal, one_smul]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hsplit : (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.rademacherMeasure) =
        (TauCeti.Probability.rademacherMeasure.prod
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)).map e.symm :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ TauCeti.Probability.rademacherMeasure) 0).symm.map_eq.symm
    have hrad_null : TauCeti.Probability.rademacherMeasure ({(1 : ℝ), -1} : Set ℝ)ᶜ = 0 := by
      have hm : MeasurableSet ({(1 : ℝ), -1} : Set ℝ)ᶜ :=
        (MeasurableSet.insert (measurableSet_singleton (-1 : ℝ)) (1 : ℝ)).compl
      rw [TauCeti.Probability.rademacherMeasure_eq, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
        indicator_of_notMem (by simp), indicator_of_notMem (by simp)]
      simp
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ f (e.symm p))
        (TauCeti.Probability.rademacherMeasure.prod
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)) := by
      let S : Finset (Fin m → ℝ) :=
        Finset.univ.image (fun ε : Fin m → Bool ↦ fun i ↦ if ε i then (1 : ℝ) else -1)
      have hS : (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
          (S : Set (Fin m → ℝ))ᶜ = 0 := by
        refine measure_mono_null (t := ⋃ i : Fin m, {x : Fin m → ℝ | x i ∉ ({(1 : ℝ), -1} : Set ℝ)})
          (fun x hx ↦ ?_) (measure_iUnion_null fun i ↦ ?_)
        · rw [mem_compl_iff, Finset.mem_coe, Finset.mem_image] at hx
          rw [mem_iUnion]; by_contra hall; push Not at hall; apply hx
          refine ⟨fun i ↦ decide (x i = 1), Finset.mem_univ _, funext fun i ↦ ?_⟩
          by_cases h1 : x i = 1
          · simp [h1]
          · have h2 : x i = -1 := by simpa [h1] using hall i
            rw [ite_eq_right (by simpa using h1), h2]
        · have hcyl : {x : Fin m → ℝ | x i ∉ ({(1 : ℝ), -1} : Set ℝ)} = Set.univ.pi
              (fun j : Fin m ↦ if j = i then ({(1 : ℝ), -1} : Set ℝ)ᶜ else Set.univ) := by
            ext x; simp only [mem_ofPred_eq, Set.mem_univ_pi]
            exact ⟨fun hx j ↦ by by_cases h : j = i <;> simp [h, hx], fun h ↦ by simpa using h i⟩
          rw [hcyl, Measure.pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      let T : Finset (ℝ × (Fin m → ℝ)) := ({(1 : ℝ), -1} : Finset ℝ) ×ˢ S
      have hT_null : (TauCeti.Probability.rademacherMeasure.prod
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure))
          (T : Set (ℝ × (Fin m → ℝ)))ᶜ = 0 := by
        refine measure_mono_null
          (t := (({(1 : ℝ), -1} : Set ℝ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (S : Set (Fin m → ℝ))ᶜ))
          (fun p hp ↦ ?_)
          (measure_union_null (by rw [Measure.prod_prod, hrad_null, zero_mul])
            (by rw [Measure.prod_prod, hS, mul_zero]))
        rw [mem_compl_iff, Finset.mem_coe, Finset.mem_product, not_and_or] at hp
        exact hp.elim (fun h1 ↦ Or.inl ⟨by simpa using h1, trivial⟩)
          (fun h2 ↦ Or.inr ⟨trivial, by simpa using h2⟩)
      have hT_ae : ∀ᵐ p ∂(TauCeti.Probability.rademacherMeasure.prod
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)),
          p ∈ (T : Set (ℝ × (Fin m → ℝ))) := by rw [ae_iff]; exact hT_null
      refine Integrable.congr ?_ (hT_ae.mono fun p hp ↦
        indicator_of_mem (SetLike.mem_coe.mpr hp) (fun q ↦ f (e.symm q)))
      have hmeas_ind : StronglyMeasurable
          ((T : Set (ℝ × (Fin m → ℝ))).indicator (fun p ↦ f (e.symm p))) := by
        have hsum : (T : Set (ℝ × (Fin m → ℝ))).indicator (fun p ↦ f (e.symm p)) =
            ∑ q ∈ T, ({q} : Set (ℝ × (Fin m → ℝ))).indicator (fun _ ↦ f (e.symm q)) := by
          ext p; rw [Finset.sum_apply]
          by_cases hp : p ∈ T
          · rw [indicator_of_mem (Finset.mem_coe.mpr hp), Finset.sum_eq_single p]
            · simp
            · intro q _ hqp; simp [Ne.symm hqp]
            · intro h; exact absurd hp h
          · rw [indicator_of_notMem (by simpa using hp)]
            exact (Finset.sum_eq_zero fun q hq ↦ by simp [show p ≠ q from fun h ↦ hp (h ▸ hq)]).symm
        rw [hsum]
        exact Finset.stronglyMeasurable_sum T fun q _ ↦
          stronglyMeasurable_const.indicator (measurableSet_singleton q)
      by_cases hTne : T.Nonempty
      · set M : ℝ := T.sup' hTne fun q ↦ ‖f (e.symm q)‖
        refine Integrable.of_bound hmeas_ind.aestronglyMeasurable M (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ T
        · rw [indicator_of_mem (Finset.mem_coe.mpr hp)]
          exact Finset.le_sup' (fun q ↦ ‖f (e.symm q)‖) hp
        · rw [indicator_of_notMem (by simpa using hp), norm_zero]
          obtain ⟨q₀, hq₀⟩ := hTne
          exact le_trans (norm_nonneg _) (Finset.le_sup' (fun q ↦ ‖f (e.symm q)‖) hq₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]; simp
    rw [hsplit, e.symm.measurableEmbedding.integral_map, integral_prod _ hint_prod]
    have hrad : ∀ g : ℝ → ℝ,
        ∫ t : ℝ, g t ∂TauCeti.Probability.rademacherMeasure = (1 / 2 : ℝ) * (g 1 + g (-1)) :=
      fun g ↦ by
        rw [TauCeti.Probability.integral_rademacherMeasure]
        simp only [smul_eq_mul]
        ring
    rw [hrad]
    simp_rw [ih]
    have hsplit_sum : ∑ ε : Fin (m + 1) → Bool, f (fun i ↦ if ε i then 1 else -1) =
        (∑ ε' : Fin m → Bool, f (e.symm (1, fun i ↦ if ε' i then 1 else -1))) +
        (∑ ε' : Fin m → Bool, f (e.symm (-1, fun i ↦ if ε' i then 1 else -1))) := by
      let eqB := Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)
      rw [← eqB.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1 <;> refine Finset.sum_congr rfl fun ε' _ ↦ congrArg f ?_ <;>
        (ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
          simp [e, eqB, MeasurableEquiv.piFinSuccAbove_symm_apply])
    rw [hsplit_sum, pow_succ]
    ring

/-- **Exact $L_p$-projection formula for the cross-polytope $B_1^n$ (finite-sum form)**: for
$n \ge 1$, $p > 0$, and $a \in \mathbb{R}^n$,
$$h_{\Pi_p B_1^n}^p(a) = \frac{1}{2 (n - 1)!} \sum_{\varepsilon \in \{-1, 1\}^n}
  \left|\sum_{i = 1}^n \varepsilon_i a_i\right|^p.$$ -/
theorem lpProjectionSupport_rpow_l1UnitBall {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    (a : EuclideanSpace ℝ (Fin n)) :
    (l1UnitBall n).lpProjectionSupport p a ^ p =
      (1 / (2 * ((n - 1).factorial : ℝ))) *
        ∑ ε : Fin n → Bool, |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i| ^ p := by
  cases n with
  | zero => omega
  | succ m =>
    set N : ℝ := (m : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hsgn_sq : ∀ b, sgn b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [sgn]
    have hsgn_abs : ∀ b, |sgn b| = 1 := fun b ↦ by cases b <;> norm_num [sgn]
    let u : (Fin (m + 1) → Bool) → EuclideanSpace ℝ (Fin (m + 1)) := fun ε ↦
      (Real.sqrt N)⁻¹ • WithLp.toLp 2 (fun i ↦ sgn (ε i))
    have hu_norm : ∀ ε, ‖u ε‖ = 1 := fun ε ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrtN_pos), EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin (m + 1), ‖sgn (ε i)‖ ^ 2 = N := by
        simp [Real.norm_eq_abs, hsgn_abs, N, Nat.cast_add, Nat.cast_one]
      rw [hsum, inv_mul_cancel₀ hsqrtN_pos.ne']
    have hu_inj : Function.Injective u := by
      intro ε₁ ε₂ hEq
      ext i
      have hi : (Real.sqrt N)⁻¹ * sgn (ε₁ i) = (Real.sqrt N)⁻¹ * sgn (ε₂ i) :=
        congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) hEq
      have hcancel := mul_left_cancel₀ (inv_ne_zero hsqrtN_pos.ne') hi
      cases h1 : ε₁ i <;> cases h2 : ε₂ i
      · rfl
      · exfalso; rw [h1, h2] at hcancel; norm_num [sgn] at hcancel
      · exfalso; rw [h1, h2] at hcancel; norm_num [sgn] at hcancel
      · rfl
    have hinner_u : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (ε : Fin (m + 1) → Bool),
        ⟪x, u ε⟫_ℝ = (Real.sqrt N)⁻¹ * ∑ i : Fin (m + 1), sgn (ε i) * x i := fun x ε ↦ by
      rw [show u ε = (Real.sqrt N)⁻¹ • WithLp.toLp 2 (fun i ↦ sgn (ε i)) from rfl,
        real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      congr 1
    have hK_eq : (l1UnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        ⋂ ε : Fin (m + 1) → Bool, {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ⟪x, u ε⟫_ℝ ≤ (Real.sqrt N)⁻¹} := by
      ext x
      simp only [coe_l1UnitBall, mem_ofPred_eq, mem_iInter, hinner_u]
      constructor
      · intro hx ε
        have hle : ∑ i : Fin (m + 1), sgn (ε i) * x i ≤ 1 := by
          calc ∑ i : Fin (m + 1), sgn (ε i) * x i
              ≤ ∑ i : Fin (m + 1), |sgn (ε i) * x i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
            _ = ∑ i : Fin (m + 1), |x i| := by simp_rw [abs_mul, hsgn_abs, one_mul]
            _ ≤ 1 := hx
        calc (Real.sqrt N)⁻¹ * ∑ i : Fin (m + 1), sgn (ε i) * x i
            ≤ (Real.sqrt N)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrtN_pos.le)
          _ = (Real.sqrt N)⁻¹ := mul_one _
      · intro h
        let ε₀ : Fin (m + 1) → Bool := fun i ↦ decide (0 ≤ x i)
        have hε₀ := h ε₀
        have hle : ∑ i : Fin (m + 1), sgn (ε₀ i) * x i ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hε₀ hsqrtN_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hsqrtN_pos.ne', one_mul] at this
        have heq : ∑ i : Fin (m + 1), sgn (ε₀ i) * x i = ∑ i : Fin (m + 1), |x i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [ε₀, sgn]
          by_cases hxi : 0 ≤ x i
          · simp [hxi, abs_of_nonneg hxi]
          · simp [hxi, abs_of_neg (lt_of_not_ge hxi)]
        rwa [heq] at hle
    have hsupp : ∀ ε : Fin (m + 1) → Bool,
        (l1UnitBall (m + 1)).innerSupportFun (u ε) = (Real.sqrt N)⁻¹ := fun ε ↦ by
      rw [innerSupportFun_l1UnitBall]
      have hconst : ∀ i : Fin (m + 1), |(u ε) i| = (Real.sqrt N)⁻¹ := fun i ↦ by
        simp [u, abs_mul, abs_of_pos (inv_pos.mpr hsqrtN_pos), hsgn_abs]
      simp_rw [hconst]
      exact Finset.sup'_const Finset.univ_nonempty (Real.sqrt N)⁻¹
    have hfacet : ∀ ε : Fin (m + 1) → Bool,
        μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1].real
          ((l1UnitBall (m + 1) : Set _) ∩ {x | ⟪x, u ε⟫_ℝ = (Real.sqrt N)⁻¹}) =
          Real.sqrt N / (m.factorial : ℝ) := by
      intro ε
      have hmeas_K : MeasurableSet (l1UnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
        (l1UnitBall (m + 1)).isClosed.measurableSet
      let e : (ℝ ∙ u ε)ᗮ ≃ₗᵢ[ℝ] zeroSumSubspace (m + 1) :=
        { toFun := fun y ↦
            ⟨WithLp.toLp 2 (fun i ↦ sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i), by
              rw [mem_zeroSumSubspace]
              have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
              rw [hinner_u] at hy
              exact (mul_eq_zero.mp hy).resolve_left (inv_ne_zero hsqrtN_pos.ne')⟩
          map_add' := fun _ _ ↦ by ext i; simp [mul_add]
          map_smul' := fun _ _ ↦ by
            ext i
            simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring
          invFun := fun z ↦
            ⟨WithLp.toLp 2 (fun i ↦ sgn (ε i) * (z : EuclideanSpace ℝ (Fin (m + 1))) i), by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hinner_u]
              have hsum : ∑ i : Fin (m + 1), sgn (ε i) * (sgn (ε i) *
                  (z : EuclideanSpace ℝ (Fin (m + 1))) i) =
                  ∑ i : Fin (m + 1), (z : EuclideanSpace ℝ (Fin (m + 1))) i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
              change (Real.sqrt N)⁻¹ * ∑ i : Fin (m + 1),
                  sgn (ε i) * (sgn (ε i) * (z : EuclideanSpace ℝ (Fin (m + 1))) i) = 0
              rw [hsum, mem_zeroSumSubspace.mp z.property, mul_zero]⟩
          left_inv := fun y ↦ by
            ext i
            change sgn (ε i) * (sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i) = _
            rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
          right_inv := fun z ↦ by
            ext i
            change sgn (ε i) * (sgn (ε i) * (z : EuclideanSpace ℝ (Fin (m + 1))) i) = _
            rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
          norm_map' := fun y ↦ by
            change ‖WithLp.toLp 2 (fun i ↦ sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i)‖ =
              ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul] }
      have hvol_eq : μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1]
          ((l1UnitBall (m + 1) : Set _) ∩ {x | ⟪x, u ε⟫_ℝ = (Real.sqrt N)⁻¹}) =
          (volume : Measure (zeroSumSubspace (m + 1))) (centeredSimplex m : Set _) := by
        rw [← Measure.restrict_apply hmeas_K,
          TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (hu_norm ε) (Real.sqrt N)⁻¹,
          Measure.map_apply (TauCeti.isometry_smul_add_coe (Real.sqrt N)⁻¹).continuous.measurable
            hmeas_K]
        have hpre : e ⁻¹' (centeredSimplex m : Set (zeroSumSubspace (m + 1))) =
            (fun y : (ℝ ∙ u ε)ᗮ ↦ (Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1))))
              ⁻¹' (l1UnitBall (m + 1) : Set _) := by
          ext y
          have hsum_y : ∑ i : Fin (m + 1),
              sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i = 0 := by
            have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
            rw [hinner_u] at hy
            exact (mul_eq_zero.mp hy).resolve_left (inv_ne_zero hsqrtN_pos.ne')
          have hcoord : ∀ i : Fin (m + 1),
              sgn (ε i) * (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) =
                1 / N + sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i := fun i ↦ by
            simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]
            congr 1
            have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
            calc sgn (ε i) * ((Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * sgn (ε i)))
                = sgn (ε i) ^ 2 * ((Real.sqrt N * Real.sqrt N)⁻¹) := by ring
              _ = 1 / N := by rw [hsgn_sq, hsq, one_mul, one_div]
          have hsum_shifted : ∑ i : Fin (m + 1), sgn (ε i) *
              (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) = 1 := by
            simp_rw [hcoord, Finset.sum_add_distrib, hsum_y, add_zero, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hN_eq : ((m + 1 : ℕ) : ℝ) = N := by simp [N, Nat.cast_add, Nat.cast_one]
            rw [hN_eq, mul_one_div_cancel hN_pos.ne']
          simp only [mem_preimage, SetLike.mem_coe, mem_centeredSimplex, mem_l1UnitBall]
          constructor
          · intro hy
            have hnn : ∀ i : Fin (m + 1), 0 ≤ sgn (ε i) *
                (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) :=
              fun i ↦ by
                rw [hcoord i]
                have hi : -(1 / N) ≤ sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i := hy i
                linarith
            have habs : ∀ i : Fin (m + 1),
                |((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i| = sgn (ε i) *
                  (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) :=
              fun i ↦ by
                have h1 : |sgn (ε i) *
                    (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i)| =
                    sgn (ε i) *
                      (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) :=
                  abs_of_nonneg (hnn i)
                rw [abs_mul, hsgn_abs, one_mul] at h1
                exact h1
            simp_rw [habs, hsum_shifted]
            exact le_rfl
          · intro hx i
            have hle_abs : ∀ j : Fin (m + 1),
                sgn (ε j) * (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) j) ≤
                  |((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) j| := fun j ↦ by
              have h1 := le_abs_self
                (sgn (ε j) * (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) j))
              rwa [abs_mul, hsgn_abs, one_mul] at h1
            have heq_all : sgn (ε i) *
                (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) =
                |((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i| := by
              by_contra hne
              have hlt : sgn (ε i) *
                  (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i) <
                  |((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) i| :=
                lt_of_le_of_ne (hle_abs i) hne
              have hsum_lt : (∑ j : Fin (m + 1), sgn (ε j) *
                  (((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) j)) <
                  ∑ j : Fin (m + 1),
                    |((Real.sqrt N)⁻¹ • u ε + (y : EuclideanSpace ℝ (Fin (m + 1)))) j| :=
                Finset.sum_lt_sum (fun j _ ↦ hle_abs j) ⟨i, Finset.mem_univ i, hlt⟩
              linarith
            have hnn : 0 ≤ 1 / N + sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i := by
              rw [← hcoord i, heq_all]
              exact abs_nonneg _
            change -(1 / N) ≤ sgn (ε i) * (y : EuclideanSpace ℝ (Fin (m + 1))) i
            linarith
        rw [← hpre]
        exact e.measurePreserving.measure_preimage
          (centeredSimplex m).isClosed.measurableSet.nullMeasurableSet
      rw [measureReal_def, hvol_eq, ← measureReal_def, volume_real_centeredSimplex]
    rw [lpProjectionSupport_rpow_of_polytope (l1UnitBall (m + 1))
      (zero_mem_interior_l1UnitBall (m + 1)) u (fun _ ↦ (Real.sqrt N)⁻¹) hu_norm hu_inj hK_eq hp a]
    simp_rw [hfacet, hsupp, hinner_u, Nat.add_sub_cancel]
    have hterm : ∀ ε : Fin (m + 1) → Bool,
        Real.sqrt N / (m.factorial : ℝ) * ((Real.sqrt N)⁻¹) ^ (1 - p) *
            |(Real.sqrt N)⁻¹ * ∑ i : Fin (m + 1), sgn (ε i) * a i| ^ p =
          (1 / (m.factorial : ℝ)) * |∑ i : Fin (m + 1), sgn (ε i) * a i| ^ p := fun ε ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrtN_pos),
        Real.mul_rpow (inv_nonneg.mpr hsqrtN_pos.le) (abs_nonneg _)]
      have hpow : Real.sqrt N * ((Real.sqrt N)⁻¹) ^ (1 - p) * ((Real.sqrt N)⁻¹) ^ p = 1 := by
        rw [mul_assoc, ← Real.rpow_add (inv_pos.mpr hsqrtN_pos), sub_add_cancel, Real.rpow_one,
          mul_inv_cancel₀ hsqrtN_pos.ne']
      calc Real.sqrt N / (m.factorial : ℝ) * ((Real.sqrt N)⁻¹) ^ (1 - p) *
            (((Real.sqrt N)⁻¹) ^ p * |∑ i : Fin (m + 1), sgn (ε i) * a i| ^ p)
          = (Real.sqrt N * ((Real.sqrt N)⁻¹) ^ (1 - p) * ((Real.sqrt N)⁻¹) ^ p) *
              ((1 / (m.factorial : ℝ)) * |∑ i : Fin (m + 1), sgn (ε i) * a i| ^ p) := by ring
        _ = (1 / (m.factorial : ℝ)) * |∑ i : Fin (m + 1), sgn (ε i) * a i| ^ p := by
            rw [hpow, one_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    ring

/-- **Exact $L_p$-projection formula for the cross-polytope $B_1^n$ (Rademacher expectation form)**:
for $n \ge 1$, $p > 0$, and $a \in \mathbb{R}^n$,
$$h_{\Pi_p B_1^n}^p(a) = \frac{2^{n - 1}}{(n - 1)!}
  \mathbb{E}\left|\sum_{i = 1}^n a_i \varepsilon_i\right|^p,$$
where $\varepsilon_1, \dots, \varepsilon_n$ are i.i.d. Rademacher random variables distributed
according to `TauCeti.Probability.rademacherMeasure`. -/
theorem lpProjectionSupport_rpow_l1UnitBall_rademacher {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    (a : EuclideanSpace ℝ (Fin n)) :
    (l1UnitBall n).lpProjectionSupport p a ^ p =
      ((2 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        ∫ ε : Fin n → ℝ, |∑ i : Fin n, a i * ε i| ^ p
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [lpProjectionSupport_rpow_l1UnitBall hn hp a, integral_pi_rademacherMeasure]
    have hsum : (∑ ε : Fin (m + 1) → Bool,
          |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i| ^ p) =
        ∑ ε : Fin (m + 1) → Bool,
          |∑ i : Fin (m + 1), a i * (if ε i then (1 : ℝ) else -1)| ^ p := by
      refine Finset.sum_congr rfl fun ε _ ↦ congrArg (fun z ↦ |z| ^ p) ?_
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum, Nat.add_sub_cancel, pow_succ]
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp

/-- **Exact $L_p$-projection formula for the centered regular simplex $\Delta_c^n$**: for
$n \ge 1$, $p > 0$, and $a \in \mathcal{H}_0 \subset \mathbb{R}^{n + 1}$,
$$h_{\Pi_p \Delta_c^n}^p(a) = \frac{(n + 1)^{(2 p - 1) / 2}}{2 (n - 1)!}
  \sum_{i = 1}^{n + 1} |a_i|^p.$$ -/
theorem lpProjectionSupport_rpow_centeredSimplex {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    (a : zeroSumSubspace (n + 1)) :
    (centeredSimplex n).lpProjectionSupport p a ^ p =
      (((n : ℝ) + 1) ^ ((2 * p - 1) / 2) / (2 * ((n - 1).factorial : ℝ))) *
        ∑ i : Fin (n + 1), |(a : EuclideanSpace ℝ (Fin (n + 1))) i| ^ p := by
  cases n with
  | zero => omega
  | succ m =>
    set N : ℝ := (m : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    have hN1_pos : 0 < N + 1 := by positivity
    have hcast_m1 : ((m + 1 : ℕ) : ℝ) = N := by simp [N, Nat.cast_add, Nat.cast_one]
    let u : Fin (m + 2) → zeroSumSubspace (m + 2) := centeredSimplexNormal (m + 1)
    set hval : ℝ := 1 / Real.sqrt (N * (N + 1))
    have hval_eq : hval = Real.sqrt ((N + 1) / N) * (1 / (N + 1)) := by
      dsimp only [hval]
      rw [Real.sqrt_div hN1_pos.le, Real.sqrt_mul hN_pos.le]
      have hsq : Real.sqrt (N + 1) * Real.sqrt (N + 1) = N + 1 := Real.mul_self_sqrt hN1_pos.le
      field_simp
      linarith
    have hu_norm : ∀ i, ‖u i‖ = 1 :=
      fun i ↦ norm_centeredSimplexNormal (Nat.succ_le_succ (Nat.zero_le m)) i
    have hu_inj : Function.Injective u :=
      injective_centeredSimplexNormal (Nat.succ_le_succ (Nat.zero_le m))
    have hK_eq : (centeredSimplex (m + 1) : Set (zeroSumSubspace (m + 2))) =
        ⋂ i : Fin (m + 2), {x : zeroSumSubspace (m + 2) | ⟪x, u i⟫_ℝ ≤ hval} := by
      ext x
      simp only [coe_centeredSimplex, mem_ofPred_eq, mem_iInter, u, inner_centeredSimplexNormal,
        hcast_m1, hval_eq]
      refine forall_congr' fun i ↦ ?_
      have hsqrt_pos : 0 < Real.sqrt ((N + 1) / N) := Real.sqrt_pos.mpr (by positivity)
      constructor <;> intro hi
      · nlinarith
      · nlinarith
    have hsupp : ∀ i : Fin (m + 2), (centeredSimplex (m + 1)).innerSupportFun (u i) = hval :=
      fun i ↦ by
        simp [u, hval, hcast_m1]
    have hfacet : ∀ i : Fin (m + 2),
        μHE[finrank ℝ (zeroSumSubspace (m + 2)) - 1].real
          ((centeredSimplex (m + 1) : Set _) ∩ {x | ⟪x, u i⟫_ℝ = hval}) =
          Real.sqrt N / (m.factorial : ℝ) := by
      intro i
      have hmeas_K : MeasurableSet (centeredSimplex (m + 1) : Set (zeroSumSubspace (m + 2))) :=
        (centeredSimplex (m + 1)).isClosed.measurableSet
      have hy_zero : ∀ y : (ℝ ∙ u i)ᗮ,
          ((y : zeroSumSubspace (m + 2)) : EuclideanSpace ℝ (Fin (m + 2))) i = 0 := fun y ↦ by
        have h : ⟪(y : zeroSumSubspace (m + 2)), centeredSimplexNormal (m + 1) i⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
        rw [inner_centeredSimplexNormal, hcast_m1] at h
        have hne : -Real.sqrt ((N + 1) / N) ≠ 0 :=
          neg_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        exact (mul_eq_zero.mp h).resolve_left hne
      let e : (ℝ ∙ u i)ᗮ ≃ₗᵢ[ℝ] zeroSumSubspace (m + 1) :=
        { toFun := fun y ↦
            ⟨WithLp.toLp 2 (fun j : Fin (m + 1) ↦
              ((y : zeroSumSubspace (m + 2)) : EuclideanSpace ℝ (Fin (m + 2))) (i.succAbove j)), by
              rw [mem_zeroSumSubspace]
              have hsum := mem_zeroSumSubspace.mp (y : zeroSumSubspace (m + 2)).property
              rw [Fin.sum_univ_succAbove _ i, hy_zero y, zero_add] at hsum
              exact hsum⟩
          map_add' := fun _ _ ↦ by ext j; rfl
          map_smul' := fun _ _ ↦ by ext j; rfl
          invFun := fun z ↦
            ⟨⟨WithLp.toLp 2 (i.insertNth (0 : ℝ)
                (fun j : Fin (m + 1) ↦ (z : EuclideanSpace ℝ (Fin (m + 1))) j)), by
              rw [mem_zeroSumSubspace, Fin.sum_univ_succAbove _ i]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
              exact mem_zeroSumSubspace.mp z.property⟩, by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
                show u i = centeredSimplexNormal (m + 1) i from rfl, inner_centeredSimplexNormal]
              simp⟩
          left_inv := fun y ↦ by
            apply Subtype.ext; apply Subtype.ext; ext k
            by_cases hk : k = i
            · subst hk
              simp [hy_zero y]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              simp
          right_inv := fun z ↦ by
            apply Subtype.ext; ext j; simp
          norm_map' := fun y ↦ by
            change ‖WithLp.toLp 2 (fun j : Fin (m + 1) ↦
                ((y : zeroSumSubspace (m + 2)) :
                  EuclideanSpace ℝ (Fin (m + 2))) (i.succAbove j))‖ =
              ‖((y : zeroSumSubspace (m + 2)) : EuclideanSpace ℝ (Fin (m + 2)))‖
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
            congr 1
            rw [Fin.sum_univ_succAbove _ i, hy_zero y, norm_zero, zero_pow two_ne_zero, zero_add] }
      have hvol_eq : μHE[finrank ℝ (zeroSumSubspace (m + 2)) - 1]
          ((centeredSimplex (m + 1) : Set _) ∩ {x | ⟪x, u i⟫_ℝ = hval}) =
          (volume : Measure (zeroSumSubspace (m + 1))) (centeredSimplex m : Set _) := by
        rw [← Measure.restrict_apply hmeas_K,
          TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (hu_norm i) hval,
          Measure.map_apply (TauCeti.isometry_smul_add_coe hval).continuous.measurable hmeas_K]
        have hpre : e ⁻¹' (centeredSimplex m : Set (zeroSumSubspace (m + 1))) =
            (fun y : (ℝ ∙ u i)ᗮ ↦ hval • u i + (y : zeroSumSubspace (m + 2)))
              ⁻¹' (centeredSimplex (m + 1) : Set _) := by
          ext y
          have hu_i : ((hval • u i : zeroSumSubspace (m + 2)) :
              EuclideanSpace ℝ (Fin (m + 2))) i = -(1 / (N + 1)) := by
            rw [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul,
              show u i = centeredSimplexNormal (m + 1) i from rfl,
              coe_centeredSimplexNormal_self, hcast_m1, hval_eq]
            have hsq : Real.sqrt ((N + 1) / N) * Real.sqrt ((N + 1) / N) = (N + 1) / N :=
              Real.mul_self_sqrt (by positivity)
            calc Real.sqrt ((N + 1) / N) * (1 / (N + 1)) *
                  (Real.sqrt ((N + 1) / N) * (-1 + 1 / (N + 1)))
                = (Real.sqrt ((N + 1) / N) * Real.sqrt ((N + 1) / N)) *
                    ((1 / (N + 1)) * (-1 + 1 / (N + 1))) := by ring
              _ = ((N + 1) / N) * ((1 / (N + 1)) * (-1 + 1 / (N + 1))) := by rw [hsq]
              _ = -(1 / (N + 1)) := by field_simp; ring
          have hu_ne : ∀ j : Fin (m + 1), ((hval • u i : zeroSumSubspace (m + 2)) :
              EuclideanSpace ℝ (Fin (m + 2))) (i.succAbove j) = 1 / (N * (N + 1)) := fun j ↦ by
            rw [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul,
              show u i = centeredSimplexNormal (m + 1) i from rfl,
              coe_centeredSimplexNormal_of_ne _ (Fin.succAbove_ne i j), hcast_m1, hval_eq]
            have hsq : Real.sqrt ((N + 1) / N) * Real.sqrt ((N + 1) / N) = (N + 1) / N :=
              Real.mul_self_sqrt (by positivity)
            calc Real.sqrt ((N + 1) / N) * (1 / (N + 1)) *
                  (Real.sqrt ((N + 1) / N) * (1 / (N + 1)))
                = (Real.sqrt ((N + 1) / N) * Real.sqrt ((N + 1) / N)) *
                    ((1 / (N + 1)) * (1 / (N + 1))) := by ring
              _ = ((N + 1) / N) * ((1 / (N + 1)) * (1 / (N + 1))) := by rw [hsq]
              _ = 1 / (N * (N + 1)) := by field_simp
          have hshift : -(1 / (N + 1)) - 1 / (N * (N + 1)) = -(1 / N) := by field_simp; ring
          simp only [mem_preimage, SetLike.mem_coe, mem_centeredSimplex, Submodule.coe_add,
            PiLp.add_apply, hcast_m1]
          constructor
          · intro hy k
            by_cases hk : k = i
            · subst hk
              rw [hu_i, hy_zero y, add_zero]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              rw [hu_ne j]
              have hj : -(1 / N) ≤ ((y : zeroSumSubspace (m + 2)) :
                  EuclideanSpace ℝ (Fin (m + 2))) (i.succAbove j) := hy j
              linarith
          · intro hy j
            have hj := hy (i.succAbove j)
            rw [hu_ne j] at hj
            change -(1 / N) ≤
              ((y : zeroSumSubspace (m + 2)) : EuclideanSpace ℝ (Fin (m + 2))) (i.succAbove j)
            linarith
        rw [← hpre]
        exact (LinearIsometryEquiv.measurePreserving
          (E := (ℝ ∙ u i)ᗮ) (F := zeroSumSubspace (m + 1)) e).measure_preimage
          (centeredSimplex m).isClosed.measurableSet.nullMeasurableSet
      rw [measureReal_def, hvol_eq, ← measureReal_def, volume_real_centeredSimplex]
    rw [lpProjectionSupport_rpow_of_polytope (centeredSimplex (m + 1))
      (zero_mem_interior_centeredSimplex (m + 1)) u (fun _ ↦ hval) hu_norm hu_inj hK_eq hp a]
    simp_rw [hfacet, hsupp, u, inner_centeredSimplexNormal, hcast_m1, Nat.add_sub_cancel]
    have hterm : ∀ i : Fin (m + 2),
        Real.sqrt N / (m.factorial : ℝ) * hval ^ (1 - p) *
            |-Real.sqrt ((N + 1) / N) * (a : EuclideanSpace ℝ (Fin (m + 2))) i| ^ p =
          ((N + 1) ^ ((2 * p - 1) / 2) / (m.factorial : ℝ)) *
            |(a : EuclideanSpace ℝ (Fin (m + 2))) i| ^ p := fun i ↦ by
      have hsqrt_pos : 0 < Real.sqrt ((N + 1) / N) := Real.sqrt_pos.mpr (by positivity)
      rw [abs_mul, abs_neg, abs_of_pos hsqrt_pos,
        Real.mul_rpow hsqrt_pos.le (abs_nonneg _)]
      have hcoeff : Real.sqrt N * hval ^ (1 - p) * (Real.sqrt ((N + 1) / N)) ^ p =
          (N + 1) ^ ((2 * p - 1) / 2) := by
        have h1 : Real.sqrt N = N ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow N
        have h2 : hval = N ^ (-(1 : ℝ) / 2) * (N + 1) ^ (-(1 : ℝ) / 2) := by
          dsimp only [hval]
          rw [Real.sqrt_mul hN_pos.le, one_div, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_neg hN_pos.le, ← Real.rpow_neg hN1_pos.le, neg_div]
        have h3 : Real.sqrt ((N + 1) / N) = (N + 1) ^ ((1 : ℝ) / 2) * N ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_div hN1_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_neg hN_pos.le, neg_div]
        rw [h1, h2, h3,
          Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hN1_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hN1_pos.le _) (Real.rpow_nonneg hN_pos.le _),
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN1_pos.le,
          ← Real.rpow_mul hN1_pos.le, ← Real.rpow_mul hN_pos.le]
        have hN_pow : N ^ ((1 : ℝ) / 2) * N ^ (-(1 : ℝ) / 2 * (1 - p)) *
            N ^ (-(1 : ℝ) / 2 * p) = 1 := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          have hexp : (1 : ℝ) / 2 + -(1 : ℝ) / 2 * (1 - p) + -(1 : ℝ) / 2 * p = 0 := by ring
          rw [hexp, Real.rpow_zero]
        have hN1_pow : (N + 1) ^ (-(1 : ℝ) / 2 * (1 - p)) * (N + 1) ^ ((1 : ℝ) / 2 * p) =
            (N + 1) ^ ((2 * p - 1) / 2) := by
          rw [← Real.rpow_add hN1_pos]
          congr 1; ring
        calc N ^ ((1 : ℝ) / 2) *
              (N ^ (-(1 : ℝ) / 2 * (1 - p)) * (N + 1) ^ (-(1 : ℝ) / 2 * (1 - p))) *
              ((N + 1) ^ ((1 : ℝ) / 2 * p) * N ^ (-(1 : ℝ) / 2 * p))
            = (N ^ ((1 : ℝ) / 2) * N ^ (-(1 : ℝ) / 2 * (1 - p)) * N ^ (-(1 : ℝ) / 2 * p)) *
                ((N + 1) ^ (-(1 : ℝ) / 2 * (1 - p)) * (N + 1) ^ ((1 : ℝ) / 2 * p)) := by ring
          _ = (N + 1) ^ ((2 * p - 1) / 2) := by rw [hN_pow, hN1_pow, one_mul]
      calc Real.sqrt N / (m.factorial : ℝ) * hval ^ (1 - p) *
            (Real.sqrt ((N + 1) / N) ^ p * |(a : EuclideanSpace ℝ (Fin (m + 2))) i| ^ p)
          = (Real.sqrt N * hval ^ (1 - p) * Real.sqrt ((N + 1) / N) ^ p) /
              (m.factorial : ℝ) * |(a : EuclideanSpace ℝ (Fin (m + 2))) i| ^ p := by ring
        _ = ((N + 1) ^ ((2 * p - 1) / 2) / (m.factorial : ℝ)) *
              |(a : EuclideanSpace ℝ (Fin (m + 2))) i| ^ p := by rw [hcoeff]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    ring

/-- **Exact hyperplane projection volume formula for the centered regular simplex $\Delta_c^n$**:
for $n \ge 1$ and $a \in \mathcal{H}_0 \subset \mathbb{R}^{n + 1}$,
$$\mathrm{projArea}(\Delta_c^n, a) = \frac{\sqrt{n + 1}}{2 (n - 1)!}
  \sum_{i = 1}^{n + 1} |a_i|.$$ -/
theorem projArea_centeredSimplex {n : ℕ} (hn : 1 ≤ n) (a : zeroSumSubspace (n + 1)) :
    (centeredSimplex n).projArea a =
      (Real.sqrt ((n : ℝ) + 1) / (2 * ((n - 1).factorial : ℝ))) *
        ∑ i : Fin (n + 1), |(a : EuclideanSpace ℝ (Fin (n + 1))) i| := by
  have h := lpProjectionSupport_rpow_centeredSimplex hn one_pos a
  rw [Real.rpow_one, lpProjectionSupport_one_eq_projArea _ (zero_mem_interior_centeredSimplex n)]
    at h
  simpa only [Real.rpow_one, mul_one, show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] using h

end ExactPolytopeFormulas

end

end ConvexBody
