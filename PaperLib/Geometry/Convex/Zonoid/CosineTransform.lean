module

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.Zonoid.Basic
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import PaperLib.Geometry.Convex.OrthogonalGroup
import PaperLib.Geometry.Convex.StarBody
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Spherical Cosine Transforms, Random Zonoids, and Isometric $L_1$ Embeddings

Measure-theoretic representation and functional-analytic characterization of zonoids in
finite-dimensional real inner product spaces:

- Even spherical Borel measures (`ConvexBody.IsEvenSphereMeasure`) and spherical cosine transforms
  (`ConvexBody.sphereCosineTransform`).
- Spherical cosine representation (`ConvexBody.cosineZonoid`,
  `ConvexBody.isZonoid_iff_exists_even_measure_sphere`, `ConvexBody.isZonoid_closedBall`).
- Random-segment / Minkowski expectation zonoids (`ConvexBody.randomZonoid`,
  `ConvexBody.zero_mem_interior_randomZonoid_iff`).
- Lévy–Bolker isometric $L_1$ embedding theorem (`ConvexBody.isZonoid_of_linearIsometry_Lp_one`,
  `ConvexBody.isZonoid_iff_exists_linearIsometry_Lp_one`,
  `ConvexBody.isZonoid_iff_nonempty_linearIsometry_Lp_one_unitInterval`) and duals.

## Main declarations

- `ConvexBody.IsEvenSphereMeasure`, `ConvexBody.isEvenSphereMeasure_symmetrization`,
  `ConvexBody.isEvenSphereMeasure_iff_forall_continuousMap`, `ConvexBody.sphereCosineTransform`,
  `ConvexBody.abs_sphereCosineTransform_sub_le`.
- `ConvexBody.cosineZonoid`, `ConvexBody.isZonoid_cosineZonoid`,
  `ConvexBody.innerSupportFun_cosineZonoid`,
  `ConvexBody.existsUnique_isZonoid_innerSupportFun_eq_sphereCosineTransform`,
  `ConvexBody.isZonoid_iff_exists_even_measure_sphere`, `ConvexBody.isZonoid_closedBall`.
- `ConvexBody.randomZonoid`, `ConvexBody.isZonoid_randomZonoid`,
  `ConvexBody.innerSupportFun_randomZonoid`,
  `ConvexBody.existsUnique_isZonoid_innerSupportFun_eq_integral`,
  `ConvexBody.zero_mem_interior_randomZonoid_iff`,
  `ConvexBody.zero_mem_interior_randomZonoid_iff_measure_submodule_lt_one`.
- `ConvexBody.isCenteredSymmetricConvexBody_polarBody`,
  `ConvexBody.isZonoid_of_linearIsometry_Lp_one`,
  `ConvexBody.isZonoid_iff_exists_linearIsometry_Lp_one`,
  `ConvexBody.isZonoid_iff_nonempty_linearIsometry_Lp_one_unitInterval`,
  `ConvexBody.isZonoid_polarBody_iff_exists_linearIsometry_Lp_one`,
  `ConvexBody.isZonoid_polarBody_iff_nonempty_linearIsometry_Lp_one_unitInterval`,
  `ConvexBody.not_nonempty_linearIsometry_Lp_one_unitCubeBody_fin_three`.

## References

* Dmitry Ryabogin, Artem Zvavitch, *Zonoids whose polars are zonoids: the Banach--Mazur distance
  need not tend to one*, arXiv:2609.10852 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Private analytic and convex-geometric helpers -/

private noncomputable def unitSpherePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Metric.sphere (0 : E) 1 :=
  let x := (exists_ne (0 : E)).choose
  let hx : 0 < ‖x‖ := norm_pos_iff.mpr (exists_ne (0 : E)).choose_spec
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne'])⟩

private lemma le_iff_forall_innerSupportFun_le_of_complete {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K L : ConvexBody E} :
    K ≤ L ↔ ∀ u : E, K.innerSupportFun u ≤ L.innerSupportFun u := by
  rw [le_iff_forall_supportFun_le]
  refine ⟨fun h u ↦ K.innerSupportFun_eq_supportFun_toDual u ▸
    L.innerSupportFun_eq_supportFun_toDual u ▸ h (toDual ℝ E u), fun h f ↦ ?_⟩
  have hK := K.innerSupportFun_eq_supportFun_toDual ((toDual ℝ E).symm f)
  have hL := L.innerSupportFun_eq_supportFun_toDual ((toDual ℝ E).symm f)
  simp only [LinearIsometryEquiv.apply_symm_apply] at hK hL
  rw [← hK, ← hL]; exact h ((toDual ℝ E).symm f)

private lemma eq_iff_innerSupportFun_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K L : ConvexBody E} :
    K = L ↔ ∀ u : E, K.innerSupportFun u = L.innerSupportFun u := by
  rw [le_antisymm_iff, le_iff_forall_innerSupportFun_le_of_complete,
    le_iff_forall_innerSupportFun_le_of_complete]
  exact ⟨fun ⟨h1, h2⟩ u ↦ le_antisymm (h1 u) (h2 u), fun h ↦ ⟨fun u ↦ (h u).le, fun u ↦ (h u).ge⟩⟩

private lemma dist_le_of_forall_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K L : ConvexBody E} {C : ℝ}
    (h : ∀ u : E, ‖u‖ ≤ 1 → |K.innerSupportFun u - L.innerSupportFun u| ≤ C) : dist K L ≤ C := by
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩; let u : E := (toDual ℝ E).symm f
  have hK := K.innerSupportFun_eq_supportFun_toDual u
  have hL := L.innerSupportFun_eq_supportFun_toDual u
  simp only [u, LinearIsometryEquiv.apply_symm_apply] at hK hL; dsimp only; rw [← hK, ← hL]
  exact h u (by simpa [u, LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp hf)

private lemma abs_innerSupportFun_sub_le_dist_body {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K L : ConvexBody E) (u : E) :
    |K.innerSupportFun u - L.innerSupportFun u| ≤ ‖u‖ * dist K L := by
  have hdir : ∀ A B : ConvexBody E, A.innerSupportFun u - B.innerSupportFun u ≤ ‖u‖ * dist A B :=
    fun A B ↦ sub_le_iff_le_add'.mpr <| A.innerSupportFun_le_iff.mpr fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      have hdist : ‖x - y‖ ≤ dist A B :=
        (dist_eq_norm x y ▸ hxy) ▸ infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top
      rw [show ⟪x, u⟫_ℝ = ⟪y, u⟫_ℝ + ⟪x - y, u⟫_ℝ by rw [inner_sub_left, add_sub_cancel]]
      exact add_le_add (B.inner_le_innerSupportFun u hy) ((real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdist (norm_nonneg u)))
  rw [abs_sub_le_iff]; exact ⟨hdir K L, by simpa [dist_comm] using hdir L K⟩

private lemma innerSupportFun_closedBall_zero_body {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (closedBall (0 : E) _ hr).innerSupportFun u = r * ‖u‖ := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall, map_zero, zero_add,
    LinearIsometryEquiv.norm_map]

private lemma sphereCosineIntegrand_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    Continuous (fun v : Metric.sphere (0 : E) 1 ↦ |⟪(v : E), u⟫_ℝ|) :=
  (continuous_subtypeVal.inner continuous_const).abs

private lemma sphereCosineIntegrand_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] (u : E) :
    Integrable (fun v : Metric.sphere (0 : E) 1 ↦ |⟪(v : E), u⟫_ℝ|) μ :=
  Integrable.of_bound (sphereCosineIntegrand_continuous u).aestronglyMeasurable ‖u‖
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_real_inner_le_norm (v : E) u).trans_eq (by rw [norm_eq_of_mem_sphere v, one_mul]))

private lemma zero_mem_interior_iff_forall_innerSupportFun_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : ConvexBody E) :
    (0 : E) ∈ interior (K : Set E) ↔ ∀ u : E, u ≠ 0 → 0 < K.innerSupportFun u := by
  constructor
  · intro h0 u hu
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmem : (r / ‖u‖) • u ∈ K := hr_sub (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr_pos hu_pos).le,
        div_mul_cancel₀ _ hu_pos.ne'])
    have hle := K.inner_le_innerSupportFun u hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    have hnz : ‖u‖ ≠ 0 := hu_pos.ne'
    exact lt_of_lt_of_le (mul_pos hr_pos hu_pos)
      ((by field_simp [hnz] : (r / ‖u‖) * ‖u‖ ^ 2 = r * ‖u‖) ▸ hle)
  · intro hpos
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · obtain ⟨x₀, hx₀⟩ := K.nonempty
      have huniv : (K : Set E) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x₀ x ▸ hx₀
      rw [huniv, interior_univ]; exact Set.mem_univ 0
    · let C : ℝ≥0 := ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
      have hcont : Continuous K.innerSupportFun := (LipschitzWith.of_dist_le_mul (K := C)
        fun u v ↦ by
          rw [Real.dist_eq, K.innerSupportFun_eq_supportFun_toDual,
            K.innerSupportFun_eq_supportFun_toDual, dist_eq_norm]
          exact (K.abs_supportFun_sub_le (toDual ℝ E u) (toDual ℝ E v)).trans_eq
            (by rw [← map_sub, LinearIsometryEquiv.norm_map]; rfl)).continuous
      obtain ⟨u₀, hu₀_S, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
        ⟨(unitSpherePoint (E := E)).val, (unitSpherePoint (E := E)).property⟩ hcont.continuousOn
      have hm_pos : 0 < K.innerSupportFun u₀ :=
        hpos u₀ (fun h0 ↦ by simpa [h0] using mem_sphere_zero_iff_norm.mp hu₀_S)
      have hball_le : closedBall (0 : E) _ hm_pos.le ≤ K := by
        rw [le_iff_forall_innerSupportFun_le_of_complete]; intro u
        rw [innerSupportFun_closedBall_zero_body hm_pos.le]
        by_cases hu : u = 0
        · simp [hu]
        · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have hmin : K.innerSupportFun u₀ ≤ K.innerSupportFun (‖u‖⁻¹ • u) :=
            hu₀_min (mem_sphere_zero_iff_norm.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
                inv_mul_cancel₀ hupos.ne']))
          rwa [K.innerSupportFun_smul_of_nonneg u (inv_nonneg.mpr hupos.le),
            le_inv_mul_iff₀ hupos, mul_comm] at hmin
      exact interior_mono hball_le (mem_interior_iff_mem_nhds.mpr
        (coe_closedBall (0 : E) _ hm_pos.le ▸ Metric.closedBall_mem_nhds (0 : E) hm_pos))

/-! ### Even spherical Borel measures and the spherical cosine transform -/

section EvenSphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Borel measure $\mu$ on $\mathbb{S}(E)$ is *even* if it is invariant under $v \mapsto -v$. -/
def IsEvenSphereMeasure (μ : Measure (Metric.sphere (0 : E) 1)) : Prop := Measure.map Neg.neg μ = μ

/-- Definitional unfolding of `ConvexBody.IsEvenSphereMeasure`. -/
theorem isEvenSphereMeasure_def (μ : Measure (Metric.sphere (0 : E) 1)) :
    IsEvenSphereMeasure μ ↔ Measure.map Neg.neg μ = μ := Iff.rfl

/-- Characterization of `ConvexBody.IsEvenSphereMeasure`. -/
@[simp, grind =] theorem isEvenSphereMeasure_iff {μ : Measure (Metric.sphere (0 : E) 1)} :
    IsEvenSphereMeasure μ ↔ Measure.map Neg.neg μ = μ := Iff.rfl

/-- The zero measure on the unit sphere is even. -/
theorem isEvenSphereMeasure_zero : IsEvenSphereMeasure (0 : Measure (Metric.sphere (0 : E) 1)) := by
  simp [IsEvenSphereMeasure]

variable [BorelSpace E]

/-- The sum of two even spherical measures is even. -/
theorem IsEvenSphereMeasure.add {μ ν : Measure (Metric.sphere (0 : E) 1)}
    (hμ : IsEvenSphereMeasure μ) (hν : IsEvenSphereMeasure ν) : IsEvenSphereMeasure (μ + ν) := by
  rw [isEvenSphereMeasure_iff, Measure.map_add μ ν measurable_neg, hμ, hν]

/-- Scaling an even spherical measure by a nonnegative extended real yields an even measure. -/
theorem IsEvenSphereMeasure.smul {μ : Measure (Metric.sphere (0 : E) 1)}
    (hμ : IsEvenSphereMeasure μ) (c : ℝ≥0∞) : IsEvenSphereMeasure (c • μ) := by
  rw [isEvenSphereMeasure_iff, Measure.map_smul c measurable_neg.aemeasurable, hμ]

/-- The even symmetrization $\frac{1}{2}(\mu + (-1)_* \mu)$ is an even spherical measure. -/
theorem isEvenSphereMeasure_symmetrization (μ : Measure (Metric.sphere (0 : E) 1)) :
    IsEvenSphereMeasure ((2 : ℝ≥0∞)⁻¹ • (μ + Measure.map Neg.neg μ)) := by
  rw [isEvenSphereMeasure_iff, Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_add μ _ measurable_neg, Measure.map_map measurable_neg measurable_neg,
    show (Neg.neg ∘ Neg.neg : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) = id from
      funext neg_neg, Measure.map_id, add_comm]

/-- An even spherical measure assigns equal measure to any measurable set and its antipode. -/
theorem IsEvenSphereMeasure.measure_neg_preimage {μ : Measure (Metric.sphere (0 : E) 1)}
    (hμ : IsEvenSphereMeasure μ) {s : Set (Metric.sphere (0 : E) 1)} (hs : MeasurableSet s) :
    μ (Neg.neg ⁻¹' s) = μ s := by rw [← Measure.map_apply measurable_neg hs, hμ]

/-- A finite spherical Borel measure is even iff every bounded continuous test function has the
same integral at $-v$ and at $v$. -/
theorem isEvenSphereMeasure_iff_forall_boundedContinuous
    {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] :
    IsEvenSphereMeasure μ ↔ ∀ φ : BoundedContinuousFunction (Metric.sphere (0 : E) 1) ℝ,
      ∫ v, φ (-v) ∂μ = ∫ v, φ v ∂μ := by
  have : IsFiniteMeasure (Measure.map Neg.neg μ) := ⟨by
    rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ Set.univ⟩
  refine ⟨fun hμ φ ↦ ?_, fun h ↦ ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_⟩
  · have hmap := (Homeomorph.neg (Metric.sphere (0 : E) 1)).measurableEmbedding.integral_map
      (μ := μ) φ
    change ∫ v, φ v ∂(Measure.map Neg.neg μ) = ∫ v, φ (-v) ∂μ at hmap; rw [← hmap, hμ]
  · have hmap := (Homeomorph.neg (Metric.sphere (0 : E) 1)).measurableEmbedding.integral_map
      (μ := μ) φ
    change ∫ v, φ v ∂(Measure.map Neg.neg μ) = ∫ v, φ (-v) ∂μ at hmap; rw [hmap]; exact h φ

/-- In a finite-dimensional space, a finite spherical Borel measure is even iff
$\int_{\mathbb{S}(E)} \varphi(-v)\,\mathrm{d}\mu(v) =
\int_{\mathbb{S}(E)} \varphi(v)\,\mathrm{d}\mu(v)$ for every $\varphi \in C(\mathbb{S}(E))$. -/
theorem isEvenSphereMeasure_iff_forall_continuousMap [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] :
    IsEvenSphereMeasure μ ↔ ∀ φ : C(Metric.sphere (0 : E) 1, ℝ),
      ∫ v, φ (-v) ∂μ = ∫ v, φ v ∂μ := by
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  rw [isEvenSphereMeasure_iff_forall_boundedContinuous]
  exact ⟨fun h φ ↦ h (BoundedContinuousFunction.mkOfCompact φ), fun h φ ↦ h φ.toContinuousMap⟩

end EvenSphereMeasure

section SphereCosineTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **spherical cosine transform** of a Borel measure $\mu$ on $\mathbb{S}(E)$:
$T_\mu(u) = \int_{\mathbb{S}(E)} |\langle v, u \rangle|\,\mathrm{d}\mu(v)$. -/
noncomputable def sphereCosineTransform (μ : Measure (Metric.sphere (0 : E) 1)) (u : E) : ℝ :=
  ∫ v : Metric.sphere (0 : E) 1, |⟪(v : E), u⟫_ℝ| ∂μ

/-- Definitional unfolding of `ConvexBody.sphereCosineTransform`. -/
theorem sphereCosineTransform_def (μ : Measure (Metric.sphere (0 : E) 1)) (u : E) :
    sphereCosineTransform μ u = ∫ v : Metric.sphere (0 : E) 1, |⟪(v : E), u⟫_ℝ| ∂μ := (rfl)

/-- The spherical cosine transform vanishes at `0`. -/
@[simp, grind =] theorem sphereCosineTransform_zero (μ : Measure (Metric.sphere (0 : E) 1)) :
    sphereCosineTransform μ 0 = 0 := by simp [sphereCosineTransform_def]

/-- The spherical cosine transform is even: $T_\mu(-u) = T_\mu(u)$. -/
@[simp, grind =] theorem sphereCosineTransform_neg (μ : Measure (Metric.sphere (0 : E) 1))
    (u : E) : sphereCosineTransform μ (-u) = sphereCosineTransform μ u := by
  simp [sphereCosineTransform_def]

/-- The spherical cosine transform takes nonnegative values. -/
theorem sphereCosineTransform_nonneg (μ : Measure (Metric.sphere (0 : E) 1)) (u : E) :
    0 ≤ sphereCosineTransform μ u := integral_nonneg fun _ ↦ abs_nonneg _

/-- Absolute homogeneity of the spherical cosine transform: $T_\mu(c u) = |c| \, T_\mu(u)$. -/
theorem sphereCosineTransform_smul (μ : Measure (Metric.sphere (0 : E) 1)) (c : ℝ) (u : E) :
    sphereCosineTransform μ (c • u) = |c| * sphereCosineTransform μ u := by
  rw [sphereCosineTransform_def, sphereCosineTransform_def, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [real_inner_smul_right, abs_mul])

/-- Positive homogeneity of the spherical cosine transform for $c \ge 0$. -/
theorem sphereCosineTransform_smul_of_nonneg (μ : Measure (Metric.sphere (0 : E) 1))
    {c : ℝ} (hc : 0 ≤ c) (u : E) :
    sphereCosineTransform μ (c • u) = c * sphereCosineTransform μ u :=
  (sphereCosineTransform_smul μ c u).trans (by rw [abs_of_nonneg hc])

variable [BorelSpace E]

/-- Subadditivity of the spherical cosine transform of a finite spherical Borel measure. -/
theorem sphereCosineTransform_add_le {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (u w : E) :
    sphereCosineTransform μ (u + w) ≤ sphereCosineTransform μ u + sphereCosineTransform μ w := by
  rw [sphereCosineTransform_def, sphereCosineTransform_def, sphereCosineTransform_def,
    ← integral_add (sphereCosineIntegrand_integrable μ u) (sphereCosineIntegrand_integrable μ w)]
  refine integral_mono (sphereCosineIntegrand_integrable μ (u + w))
    ((sphereCosineIntegrand_integrable μ u).add (sphereCosineIntegrand_integrable μ w)) fun v ↦ ?_
  rw [inner_add_right]; exact abs_add_le _ _

/-- Lipschitz bound for the spherical cosine transform of a finite spherical Borel measure:
$|T_\mu(u) - T_\mu(w)| \le \mu(\mathbb{S}(E)) \, \|u - w\|$. -/
theorem abs_sphereCosineTransform_sub_le {μ : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] (u w : E) :
    |sphereCosineTransform μ u - sphereCosineTransform μ w| ≤ μ.real Set.univ * ‖u - w‖ := by
  have hu := sphereCosineIntegrand_integrable μ u; have hw := sphereCosineIntegrand_integrable μ w
  rw [sphereCosineTransform_def, sphereCosineTransform_def, ← integral_sub hu hw,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono (hu.sub hw).norm
    (integrable_const _) fun v ↦ by
      rw [Real.norm_eq_abs]
      exact ((abs_abs_sub_abs_le _ _).trans_eq (by rw [← inner_sub_right])).trans
        ((abs_real_inner_le_norm (v : E) (u - w)).trans_eq
          (by rw [norm_eq_of_mem_sphere v, one_mul]))).trans_eq
    (by rw [integral_const, smul_eq_mul])

/-- The spherical cosine transform of a finite spherical Borel measure is continuous on $E$. -/
theorem continuous_sphereCosineTransform {μ : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] : Continuous (sphereCosineTransform μ) :=
  (LipschitzWith.of_dist_le_mul (f := sphereCosineTransform μ)
    (K := ⟨μ.real Set.univ, measureReal_nonneg⟩) fun u w ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact abs_sphereCosineTransform_sub_le u w).continuous

/-- Pushing a spherical measure forward by antipodal negation preserves its cosine transform. -/
theorem sphereCosineTransform_map_neg (μ : Measure (Metric.sphere (0 : E) 1)) (u : E) :
    sphereCosineTransform (Measure.map Neg.neg μ) u = sphereCosineTransform μ u := by
  rw [sphereCosineTransform_def, sphereCosineTransform_def]
  have hmap := (Homeomorph.neg (Metric.sphere (0 : E) 1)).measurableEmbedding.integral_map
    (μ := μ) (fun v ↦ |⟪(v : E), u⟫_ℝ|)
  change ∫ v, |⟪(v : E), u⟫_ℝ| ∂(Measure.map Neg.neg μ) =
      ∫ v, |⟪((-v : Metric.sphere (0 : E) 1) : E), u⟫_ℝ| ∂μ at hmap
  rw [hmap]; exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [inner_neg_left])

/-- Even symmetrization preserves the spherical cosine transform of any finite spherical Borel
measure. -/
theorem sphereCosineTransform_symmetrization (μ : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure μ] (u : E) :
    sphereCosineTransform ((2 : ℝ≥0∞)⁻¹ • (μ + Measure.map Neg.neg μ)) u =
      sphereCosineTransform μ u := by
  have : IsFiniteMeasure (Measure.map Neg.neg μ) := ⟨by
    rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ Set.univ⟩
  rw [sphereCosineTransform_def, integral_smul_measure,
    integral_add_measure (sphereCosineIntegrand_integrable μ u)
      (sphereCosineIntegrand_integrable (Measure.map Neg.neg μ) u)]
  change ((2 : ℝ≥0∞)⁻¹).toReal • (sphereCosineTransform μ u +
      sphereCosineTransform (Measure.map Neg.neg μ) u) = sphereCosineTransform μ u
  rw [sphereCosineTransform_map_neg, ENNReal.toReal_inv, show ((2 : ℝ≥0∞)).toReal = 2 by norm_num,
    smul_eq_mul]; ring

end SphereCosineTransform

/-! ### Spherical cosine representation of zonoids and Euclidean closed balls -/

section CosineRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_fin_partition_sphere_diam_le (k : ℕ) :
    ∃ (m : ℕ) (B : Fin m → Set (Metric.sphere (0 : E) 1)),
      (∀ j, MeasurableSet (B j)) ∧ Pairwise (Disjoint on B) ∧ (⋃ j, B j) = Set.univ ∧
      ∀ j, ∀ v ∈ B j, ∀ w ∈ B j, dist (v : E) (w : E) ≤ ((k : ℝ) + 1)⁻¹ := by
  classical
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let r : ℝ := (2 * ((k : ℝ) + 1))⁻¹
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Metric.sphere (0 : E) 1 ↦ Metric.ball x r) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (inv_pos.mpr (by positivity))⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  let U : Fin t.card → Set (Metric.sphere (0 : E) 1) := fun j ↦ Metric.ball (e j).val r
  let B : Fin t.card → Set (Metric.sphere (0 : E) 1) := fun j ↦ U j \ ⋃ i ∈ Finset.Iio j, U i
  refine ⟨t.card, B, fun _ ↦ measurableSet_ball.diff
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball), fun i j hij ↦ ?_, ?_, ?_⟩
  · dsimp only [Function.onFun]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        h2.2 (Set.mem_biUnion (Finset.mem_Iio.mpr hlt) h1.1)
    · exact Set.disjoint_right.mpr fun _ h2 h1 ↦
        h1.2 (Set.mem_biUnion (Finset.mem_Iio.mpr hgt) h2.1)
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx_cov := ht (Set.mem_univ x); simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨c, hc_mem, hxc⟩ := hx_cov
    let s := Finset.univ.filter (fun j : Fin t.card ↦ x ∈ U j)
    have hs_ne : s.Nonempty := ⟨e.symm ⟨c, hc_mem⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [U] using hxc⟩⟩
    refine ⟨s.min' hs_ne, (Finset.mem_filter.mp (s.min'_mem hs_ne)).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun i hi hxi ↦ (Finset.min'_le s i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hxi⟩)).not_gt (Finset.mem_Iio.mp hi)
  · intro j v hv w hw
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    calc dist (v : E) (w : E) = dist v w := rfl
      _ ≤ dist v (e j).val + dist w (e j).val := by rw [dist_comm w]; exact dist_triangle _ _ _
      _ ≤ r + r := (add_lt_add hv.1 hw.1).le
      _ = ((k : ℝ) + 1)⁻¹ := by dsimp [r]; field_simp [hk]; ring

private lemma exists_symmZonotope_approx_sphereCosineTransform [Nontrivial E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] (k : ℕ) :
    ∃ P : ConvexBody E, P.IsZonoid ∧
      ∀ u : E, |sphereCosineTransform μ u - P.innerSupportFun u| ≤
        ((k : ℝ) + 1)⁻¹ * ‖u‖ * μ.real Set.univ := by
  classical
  obtain ⟨m, B, hBm, hBdisj, hBuniv, hBdiam⟩ := exists_fin_partition_sphere_diam_le (E := E) k
  let w : Fin m → Metric.sphere (0 : E) 1 :=
    fun j ↦ if h : (B j).Nonempty then h.some else unitSpherePoint
  let P : ConvexBody E := symmZonotope Finset.univ (fun j ↦ μ.real (B j) • (w j : E))
  refine ⟨P, isZonoid_symmZonotope _ _, fun u ↦ ?_⟩
  have hT : sphereCosineTransform μ u = ∑ j : Fin m, ∫ v in B j, |⟪(v : E), u⟫_ℝ| ∂μ :=
    setIntegral_univ.symm.trans (hBuniv ▸ integral_iUnion_fintype hBm hBdisj
      fun _ ↦ (sphereCosineIntegrand_integrable μ u).integrableOn)
  have hP : P.innerSupportFun u = ∑ j : Fin m, ∫ _ in B j, |⟪(w j : E), u⟫_ℝ| ∂μ := by
    rw [innerSupportFun_symmZonotope]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [setIntegral_const, smul_eq_mul, real_inner_smul_left, abs_mul,
        abs_of_nonneg measureReal_nonneg]
  rw [hT, hP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, ← measureReal_iUnion_fintype (μ := μ) hBdisj hBm, hBuniv])
  by_cases hj : (B j).Nonempty
  · have hwj : w j ∈ B j := by simpa [w, hj] using hj.some_mem
    have hint_sub : IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦
        |⟪(v : E), u⟫_ℝ| - |⟪(w j : E), u⟫_ℝ|) (B j) μ :=
      (sphereCosineIntegrand_integrable μ u).integrableOn.sub
        (integrableOn_const (measure_ne_top μ (B j)))
    rw [← integral_sub (sphereCosineIntegrand_integrable μ u).integrableOn
      (integrableOn_const (measure_ne_top μ (B j))), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on hint_sub.norm
      (integrableOn_const (C := ((k : ℝ) + 1)⁻¹ * ‖u‖) (hs := measure_ne_top μ (B j)))
      (hBm j) fun v hv ↦ by
        rw [Real.norm_eq_abs]
        exact ((abs_abs_sub_abs_le _ _).trans_eq (by rw [← inner_sub_left])).trans
          (((abs_real_inner_le_norm _ _).trans_eq (by rw [dist_eq_norm])).trans
            (mul_le_mul_of_nonneg_right (hBdiam j v hv (w j) hwj) (norm_nonneg u)))).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  · rw [Set.not_nonempty_iff_eq_empty.mp hj]; simp [measureReal_empty]

/-- **Cosine-transform existence and uniqueness**: every finite Borel measure $\mu$ on
$\mathbb{S}(E)$ determines a unique zonoid $Z \in \mathcal{K}(E)$ whose inner-product support
function is the spherical cosine transform $T_\mu$. -/
theorem existsUnique_isZonoid_innerSupportFun_eq_sphereCosineTransform
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    ∃! Z : ConvexBody E, Z.IsZonoid ∧ ∀ u : E, Z.innerSupportFun u = sphereCosineTransform μ u := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨0, ⟨isZonoid_zero, fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩,
      fun Z ⟨_, hZ⟩ ↦ eq_iff_innerSupportFun_eq.mpr fun u ↦ by
        rw [Subsingleton.elim u 0, hZ 0, sphereCosineTransform_zero, innerSupportFun_zero]⟩
  · choose P hP_zon hP_bound using fun k ↦
      exists_symmZonotope_approx_sphereCosineTransform (E := E) μ k
    have hPcauchy : CauchySeq P := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let M : ℝ := μ.real Set.univ + 1; have hM_pos : 0 < M := by positivity
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt
        (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hM_pos))
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      have hdist : dist (P k) (P m) ≤ (((k : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) * μ.real Set.univ :=
        dist_le_of_forall_norm_le_one fun u hu ↦ by
          have hbd : ∀ n, |sphereCosineTransform μ u - (P n).innerSupportFun u| ≤
              ((n : ℝ) + 1)⁻¹ * μ.real Set.univ := fun n ↦ (hP_bound n u).trans (by
            rw [mul_assoc, mul_comm ‖u‖, ← mul_assoc]
            exact mul_le_of_le_one_right (by positivity) hu)
          calc |(P k).innerSupportFun u - (P m).innerSupportFun u|
              ≤ |sphereCosineTransform μ u - (P k).innerSupportFun u| +
                  |sphereCosineTransform μ u - (P m).innerSupportFun u| := by
                rw [abs_sub_comm (sphereCosineTransform μ u)]; exact abs_sub_le _ _ _
            _ ≤ (((k : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) * μ.real Set.univ := by linarith [hbd k, hbd m]
      have hinv : ∀ n ≥ N, ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := fun n hn ↦
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      calc dist (P k) (P m) ≤ (2 * ((N : ℝ) + 1)⁻¹) * μ.real Set.univ :=
            hdist.trans (by gcongr; linarith [hinv k hk, hinv m hm])
        _ < (2 * (ε / (2 * M))) * M := mul_lt_mul_of_nonneg_of_pos
            (by simpa [one_div] using mul_lt_mul_of_pos_left hN (by norm_num : (0 : ℝ) < 2))
            (by linarith : μ.real Set.univ ≤ M) (by positivity) hM_pos
        _ = ε := by field_simp [hM_pos.ne']
    obtain ⟨Z, hZ_lim⟩ := cauchySeq_tendsto_of_complete hPcauchy
    have hZ_eq : ∀ u : E, Z.innerSupportFun u = sphereCosineTransform μ u := fun u ↦ by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have h1 := ((by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          ‖u‖).mul_const (μ.real Set.univ) : Tendsto (fun k : ℕ ↦
            ((k : ℝ) + 1)⁻¹ * ‖u‖ * μ.real Set.univ) atTop (𝓝 0)).eventually
        (gt_mem_nhds (half_pos hε))).mono fun k hk ↦
          (hP_bound k u).trans_lt (by simpa [one_div] using hk)
      have h2 := ((by simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hZ_lim) :
          Tendsto (fun k : ℕ ↦ ‖u‖ * dist (P k) Z) atTop (𝓝 0)).eventually
        (gt_mem_nhds (half_pos hε))).mono fun k hk ↦
          (abs_innerSupportFun_sub_le_dist_body (P k) Z u).trans_lt hk
      obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists; rw [Real.dist_eq, abs_sub_comm]
      exact ((abs_sub_le _ ((P k).innerSupportFun u) _).trans_lt (by linarith [add_halves ε])).le
    exact ⟨Z, ⟨IsZonoid.of_tendsto (Filter.Eventually.of_forall hP_zon) hZ_lim, hZ_eq⟩,
      fun Z' ⟨_, hZ'⟩ ↦ eq_iff_innerSupportFun_eq.mpr fun u ↦ (hZ' u).trans (hZ_eq u).symm⟩

/-- The unique zonoid in $E$ whose inner-product support function equals the spherical cosine
transform $T_\mu$ of a finite spherical Borel measure $\mu$. -/
noncomputable def cosineZonoid (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    ConvexBody E := (existsUnique_isZonoid_innerSupportFun_eq_sphereCosineTransform μ).choose

/-- Definitional unfolding of `ConvexBody.cosineZonoid`. -/
theorem cosineZonoid_def (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    cosineZonoid μ = (existsUnique_isZonoid_innerSupportFun_eq_sphereCosineTransform μ).choose :=
  (rfl)

/-- Every `ConvexBody.cosineZonoid μ` is a zonoid. -/
theorem isZonoid_cosineZonoid (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    (cosineZonoid μ).IsZonoid :=
  (existsUnique_isZonoid_innerSupportFun_eq_sphereCosineTransform μ).choose_spec.1.1

/-- The inner-product support function of `ConvexBody.cosineZonoid μ` equals
`sphereCosineTransform μ`. -/
@[simp, grind =]
theorem innerSupportFun_cosineZonoid (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ]
    (u : E) : (cosineZonoid μ).innerSupportFun u = sphereCosineTransform μ u :=
  (existsUnique_isZonoid_innerSupportFun_eq_sphereCosineTransform μ).choose_spec.1.2 u

/-- Any convex body whose inner-product support function agrees with `sphereCosineTransform μ`
equals `ConvexBody.cosineZonoid μ`. -/
theorem eq_cosineZonoid_of_forall_innerSupportFun_eq {μ : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] {Z : ConvexBody E}
    (hZ : ∀ u : E, Z.innerSupportFun u = sphereCosineTransform μ u) : Z = cosineZonoid μ :=
  eq_iff_innerSupportFun_eq.mpr fun u ↦ (hZ u).trans (innerSupportFun_cosineZonoid μ u).symm

private lemma exists_pos_const_sphereCosineTransform_volume [Nontrivial E] :
    ∃ c : ℝ, 0 < c ∧
      ∀ u : E, sphereCosineTransform (volume : Measure E).toSphere u = c * ‖u‖ := by
  let sphVol : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let e₀ : Metric.sphere (0 : E) 1 := unitSpherePoint
  let c : ℝ := sphereCosineTransform sphVol e₀.val
  have hsphVol_inv := Convex.toSphere_volume_isGroupInvariantMeasure (E := E) ⊤
  have hc_pos : 0 < c := by
    let U : Set (Metric.sphere (0 : E) 1) := {v | (1 / 2 : ℝ) < ⟪(v : E), (e₀ : E)⟫_ℝ}
    have hUo : IsOpen U :=
      isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)
    have he₀U : e₀ ∈ U := by
      change (1 / 2 : ℝ) < ⟪(e₀ : E), (e₀ : E)⟫_ℝ
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]; norm_num
    have h1 := (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
        (1 / 2 : ℝ) * sphVol.real U = ∫ _ in U, (1 / 2 : ℝ) ∂sphVol).trans_le
      (setIntegral_mono_on (integrableOn_const (measure_ne_top sphVol U))
        (sphereCosineIntegrand_integrable sphVol e₀.val).integrableOn hUo.measurableSet
        fun _ hv ↦ (hv : (1 / 2 : ℝ) < _).le.trans (le_abs_self _))
    exact lt_of_lt_of_le (mul_pos (by norm_num) (ENNReal.toReal_pos
      (hUo.measure_pos sphVol ⟨e₀, he₀U⟩).ne' (measure_ne_top sphVol U)))
      (h1.trans (setIntegral_le_integral (sphereCosineIntegrand_integrable sphVol e₀.val)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)))
  refine ⟨c, hc_pos, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu; let w : E := ‖u‖⁻¹ • u
    obtain ⟨T, hT⟩ := Convex.exists_linearIsometryEquiv_apply_eq (u := (e₀ : E)) (v := w) (by
      rw [norm_eq_of_mem_sphere e₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
        inv_mul_cancel₀ hupos.ne'])
    have hTw : sphereCosineTransform sphVol w = c := by
      rw [sphereCosineTransform_def, ← hT, show (fun v : Metric.sphere (0 : E) 1 ↦
          |⟪(v : E), T e₀.val⟫_ℝ|) = fun v ↦
            |⟪(Convex.toHomeomorphSphere T.symm v : E), e₀.val⟫_ℝ| from funext fun v ↦ by
          rw [Convex.toHomeomorphSphere_apply, ← T.symm.inner_map_map v.val (T e₀.val),
            T.symm_apply_apply]]
      exact hsphVol_inv.integral_comp_toHomeomorphSphere (g := T.symm) trivial
        (fun v : Metric.sphere (0 : E) 1 ↦ |⟪(v : E), (e₀ : E)⟫_ℝ|)
    rw [show u = ‖u‖ • w by simp [w, smul_smul, mul_inv_cancel₀ hupos.ne'],
      sphereCosineTransform_smul_of_nonneg sphVol hupos.le, hTw, norm_smul,
      Real.norm_of_nonneg hupos.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
      inv_mul_cancel₀ hupos.ne', mul_one, mul_comm c ‖u‖]

/-- **Spherical cosine representation of Euclidean balls**: for every radius $r \ge 0$, the closed
Euclidean ball $\overline{B}(0, r) \subseteq E$ is a zonoid. -/
theorem isZonoid_closedBall {r : ℝ} (hr : 0 ≤ r) : (closedBall (0 : E) _ hr).IsZonoid := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have h0 : closedBall (0 : E) _ hr = 0 := ConvexBody.ext <| by
      rw [(closedBall (0 : E) _ hr).nonempty.eq_zero, (0 : ConvexBody E).nonempty.eq_zero]
    exact h0 ▸ isZonoid_zero
  · obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_const_sphereCosineTransform_volume (E := E)
    let μ := ENNReal.ofReal (r / c) • (volume : Measure E).toSphere
    have : IsFiniteMeasure μ := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hsup : ∀ u : E, (closedBall (0 : E) _ hr).innerSupportFun u = sphereCosineTransform μ u :=
      fun u ↦ by
        rw [innerSupportFun_closedBall_zero_body hr, sphereCosineTransform_def,
          integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg hr hc_pos.le), smul_eq_mul,
          ← sphereCosineTransform_def, hc_eq u]
        have hne := hc_pos.ne'; field_simp [hne]
    exact eq_cosineZonoid_of_forall_innerSupportFun_eq hsup ▸ isZonoid_cosineZonoid μ

private lemma exists_bounded_zonotope_sphere_measures [Nontrivial E] {Z : ConvexBody E}
    (hZ : Z.IsZonoid) :
    ∃ (P : ℕ → ConvexBody E) (ν : ℕ → Measure (Metric.sphere (0 : E) 1)) (C : ℝ≥0),
      Tendsto P atTop (𝓝 Z) ∧ (∀ k, IsFiniteMeasure (ν k)) ∧
      (∀ k, (ν k) Set.univ ≤ (C : ENNReal)) ∧
      ∀ k u, sphereCosineTransform (ν k) u = (P k).innerSupportFun u := by
  classical
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hP_exists : ∀ k : ℕ, ∃ (N : ℕ) (v : Fin N → E),
      dist (symmZonotope Finset.univ v) Z < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨_, ⟨N, v, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (isZonoid_iff.mp hZ)
      ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨N, v, by simpa [dist_comm] using hdist⟩
  choose N v hdist_lt using hP_exists
  let P : ℕ → ConvexBody E := fun k ↦ symmZonotope Finset.univ (v k)
  have hP_lim : Tendsto P atTop (𝓝 Z) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ (hdist_lt k).trans (lt_of_le_of_lt ?_ hK)⟩
    simpa [one_div] using inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  let ν : ℕ → Measure (Metric.sphere (0 : E) 1) := fun k ↦
    Measure.sum fun j : Fin (N k) ↦ if h : v k j = 0 then 0 else ENNReal.ofReal ‖v k j‖ •
      Measure.dirac ⟨‖v k j‖⁻¹ • v k j, mem_sphere_zero_iff_norm.mpr (by
        have hp := norm_pos_iff.mpr h
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])⟩
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦ ⟨by
    dsimp [ν]; rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ by
      split_ifs
      · simp
      · rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hν_transform : ∀ k u, sphereCosineTransform (ν k) u = (P k).innerSupportFun u := fun k u ↦ by
    have := hν_fin k; rw [sphereCosineTransform_def, innerSupportFun_symmZonotope]; dsimp [ν]
    rw [integral_sum_measure (sphereCosineIntegrand_integrable (ν k) u), tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : v k j = 0
    · simp [hj]
    · have hp := norm_pos_iff.mpr hj
      simp only [hj, ↓reduceDIte, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
      rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), ← mul_assoc,
        mul_inv_cancel₀ hp.ne', one_mul]
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_const_sphereCosineTransform_volume (E := E)
  let sphVol : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let B : ℝ := sSup ((‖·‖) '' (Z : Set E)) + 1
  have hP_bound : ∀ k (u : Metric.sphere (0 : E) 1), (P k).innerSupportFun (u : E) ≤ B :=
    fun k u ↦ by
    have hZ_bd : Z.innerSupportFun (u : E) ≤ sSup ((‖·‖) '' (Z : Set E)) := by
      obtain ⟨x, hx, hxu⟩ := Z.exists_mem_inner_eq_innerSupportFun (u : E)
      exact hxu ▸ ((real_inner_le_norm x u.val).trans_eq (by
        rw [norm_eq_of_mem_sphere u, mul_one])).trans
          (le_csSup (Z.isCompact.image continuous_norm).bddAbove ⟨x, hx, rfl⟩)
    have hdiff := abs_innerSupportFun_sub_le_dist_body (P k) Z (u : E)
    rw [norm_eq_of_mem_sphere u, one_mul] at hdiff
    have hlt : dist (P k) Z < 1 :=
      (hdist_lt k).trans_le (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k))
    linarith [(abs_le.mp hdiff).2, hZ_bd]
  let C : ℝ≥0 := ⟨(B * sphVol.real Set.univ) / c, div_nonneg (mul_nonneg
    (add_nonneg Z.sSup_norm_image_nonneg zero_le_one) measureReal_nonneg) hc_pos.le⟩
  refine ⟨P, ν, C, hP_lim, hν_fin, fun k ↦ ?_, hν_transform⟩
  have := hν_fin k
  let F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ := fun v u ↦ |⟪(v : E), (u : E)⟫_ℝ|
  have hF_int : Integrable (uncurry F) ((ν k).prod sphVol) := Integrable.of_bound
    ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)).abs.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [uncurry, F]; rw [Real.norm_eq_abs, abs_abs]
      exact (abs_real_inner_le_norm _ _).trans_eq
        (by rw [norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere p.2, mul_one]))
  have hlhs : ∫ v, (∫ u, F v u ∂sphVol) ∂(ν k) = c * (ν k).real Set.univ := by
    rw [show (fun v : Metric.sphere (0 : E) 1 ↦ ∫ u, F v u ∂sphVol) = fun _ ↦ c from
      funext fun v ↦ by
        rw [show (fun u : Metric.sphere (0 : E) 1 ↦ F v u) = fun u : Metric.sphere (0 : E) 1 ↦
            |⟪(u : E), (v : E)⟫_ℝ| from funext fun u ↦ by dsimp [F]; rw [real_inner_comm],
          ← sphereCosineTransform_def, hc_eq (v : E), norm_eq_of_mem_sphere v, mul_one],
      integral_const, smul_eq_mul, mul_comm]
  have hrhs : ∫ u, (∫ v, F v u ∂(ν k)) ∂sphVol ≤ B * sphVol.real Set.univ := by
    have hcont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ (P k).innerSupportFun (u : E)) := by
      rw [show (fun u : Metric.sphere (0 : E) 1 ↦ (P k).innerSupportFun (u : E)) =
          fun u : Metric.sphere (0 : E) 1 ↦ sphereCosineTransform (ν k) (u : E) from
        funext fun u ↦ (hν_transform k (u : E)).symm]
      exact continuous_sphereCosineTransform.comp continuous_subtypeVal
    rw [show (fun u : Metric.sphere (0 : E) 1 ↦ ∫ v, F v u ∂(ν k)) =
        fun u : Metric.sphere (0 : E) 1 ↦ (P k).innerSupportFun (u : E) from
      funext fun u ↦ by dsimp [F]; rw [← sphereCosineTransform_def, hν_transform k (u : E)]]
    exact (integral_mono
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const B) fun u ↦ hP_bound k u).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ν k) Set.univ), ← measureReal_def,
    ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by
    change (ν k).real Set.univ ≤ (B * sphVol.real Set.univ) / c
    rw [le_div_iff₀ hc_pos, mul_comm]
    linarith [integral_integral_swap hF_int, hlhs, hrhs])

/-- **Spherical Cosine Representation of Zonoids**: a convex body $Z \subseteq E$ is a zonoid if
and only if there exists a finite even Borel measure $\mu$ on $\mathbb{S}(E)$ such that
$H_Z(u) = \int_{\mathbb{S}(E)} |\langle v, u \rangle|\,\mathrm{d}\mu(v)$ for all $u \in E$. -/
theorem isZonoid_iff_exists_even_measure_sphere {Z : ConvexBody E} :
    Z.IsZonoid ↔
      ∃ μ : Measure (Metric.sphere (0 : E) 1),
        IsFiniteMeasure μ ∧ IsEvenSphereMeasure μ ∧
          ∀ u : E, Z.innerSupportFun u = sphereCosineTransform μ u := by
  classical
  refine ⟨fun hZ ↦ ?_, fun ⟨μ, _, _, hZ⟩ ↦
    eq_cosineZonoid_of_forall_innerSupportFun_eq hZ ▸ isZonoid_cosineZonoid μ⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨0, inferInstance, isEvenSphereMeasure_zero, fun u ↦ ?_⟩
    rw [Subsingleton.elim u 0, innerSupportFun_zero, sphereCosineTransform_zero]
  · have : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    obtain ⟨P, ν, C, hP_lim, hν_fin, hν_mass, hν_transform⟩ :=
      exists_bounded_zonotope_sphere_measures hZ
    let νFM : ℕ → FiniteMeasure (Metric.sphere (0 : E) 1) := fun k ↦ ⟨ν k, hν_fin k⟩
    let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
    have hUle : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨μ₀FM, _, hweakU⟩ :=
      TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero (U := U)
        (μs := νFM) (C := (C : ℝ)) isCompact_univ
        (Eventually.of_forall fun k ↦ ⟨by simp, by
          have := hν_fin k
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg
            (by simpa [νFM, ENNReal.ofReal_coe_nnreal] using hν_mass k)⟩)
    let μ₀ : Measure (Metric.sphere (0 : E) 1) := μ₀FM.toMeasure
    let μ := (2 : ℝ≥0∞)⁻¹ • (μ₀ + Measure.map Neg.neg μ₀)
    have : IsFiniteMeasure (Measure.map Neg.neg μ₀) := ⟨by
      rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top μ₀ Set.univ⟩
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      rw [smul_apply, add_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (by simp)
        (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩
    refine ⟨μ, hμ_fin, isEvenSphereMeasure_symmetrization μ₀, fun u ↦ ?_⟩
    rw [sphereCosineTransform_symmetrization μ₀ u]
    let g_u : BoundedContinuousFunction (Metric.sphere (0 : E) 1) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, sphereCosineIntegrand_continuous u⟩
    have h1 : Tendsto (fun k ↦ (P k).innerSupportFun u) (U : Filter ℕ)
        (𝓝 (Z.innerSupportFun u)) := Tendsto.mono_left (Metric.tendsto_atTop.mpr fun ε hε ↦ by
      by_cases hu : u = 0
      · exact ⟨0, fun k _ ↦ by simp [hu, hε]⟩
      · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hP_lim (ε / ‖u‖) (div_pos hε hupos)
        refine ⟨K, fun k hk ↦ (Real.dist_eq _ _ ▸
          abs_innerSupportFun_sub_le_dist_body (P k) Z u).trans_lt (by
            simpa [mul_div_cancel₀ ε hupos.ne'] using
              mul_lt_mul_of_pos_left (hK k hk) hupos)⟩) hUle
    have h2 : Tendsto (fun k ↦ (P k).innerSupportFun u) (U : Filter ℕ)
        (𝓝 (sphereCosineTransform μ₀ u)) := by
      have hw := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweakU g_u
      change Tendsto (fun k ↦ ∫ x : Metric.sphere (0 : E) 1, g_u x ∂(ν k)) (U : Filter ℕ)
          (𝓝 (sphereCosineTransform μ₀ u)) at hw
      rwa [show (fun k ↦ ∫ x : Metric.sphere (0 : E) 1, g_u x ∂(ν k)) =
          fun k ↦ (P k).innerSupportFun u from funext fun k ↦ hν_transform k u] at hw
    exact tendsto_nhds_unique h1 h2

end CosineRepresentation

/-! ### Random-segment and Minkowski expectation zonoids -/

section RandomZonoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Random-segment zonoid existence and uniqueness**: for any Bochner-integrable map
$V \colon \Omega \to E$ on a measure space $(\Omega, P)$, there exists a unique zonoid
$Z \in \mathcal{K}(E)$ with $H_Z(u) = \int_\Omega |\langle V(\omega), u \rangle|\,\mathrm{d}P$. -/
theorem existsUnique_isZonoid_innerSupportFun_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (V : Ω → E) (hV : Integrable V P) :
    ∃! Z : ConvexBody E, Z.IsZonoid ∧ ∀ u : E, Z.innerSupportFun u = ∫ ω, |⟪V ω, u⟫_ℝ| ∂P := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨0, ⟨isZonoid_zero, fun u ↦ ?_⟩,
      fun Z ⟨_, hZ⟩ ↦ eq_iff_innerSupportFun_eq.mpr fun u ↦ ?_⟩
    · rw [Subsingleton.elim u 0]; simp
    · rw [Subsingleton.elim u 0, hZ 0, innerSupportFun_zero]; simp
  · let V' : Ω → E := hV.1.mk V
    have hV'_meas : Measurable V' := hV.1.stronglyMeasurable_mk.measurable
    have hV'_ae : V =ᵐ[P] V' := hV.1.ae_eq_mk
    let Ωpos : Set Ω := {ω : Ω | V' ω ≠ 0}
    have hΩpos_meas : MeasurableSet Ωpos := (hV'_meas (measurableSet_singleton (0 : E))).compl
    let ν_Ω : Measure Ω := (P.withDensity (fun ω ↦ (‖V' ω‖₊ : ℝ≥0∞))).restrict Ωpos
    have : IsFiniteMeasure ν_Ω := ⟨by
      rw [Measure.restrict_apply_univ]
      calc (P.withDensity fun ω ↦ (‖V' ω‖₊ : ℝ≥0∞)) Ωpos
          ≤ (P.withDensity fun ω ↦ (‖V' ω‖₊ : ℝ≥0∞)) Set.univ := measure_mono (Set.subset_univ _)
        _ = ∫⁻ ω, (‖V' ω‖₊ : ℝ≥0∞) ∂P := by
            rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        _ = ∫⁻ ω, ‖V ω‖ₑ ∂P := lintegral_congr_ae (hV'_ae.symm.mono fun ω hω ↦ by
            simp [hω, eNorm_eq_nnNorm])
        _ < ⊤ := hV.2⟩
    let πVal : Ω → E :=
      fun ω ↦ if ω ∈ Ωpos then ‖V' ω‖⁻¹ • V' ω else (unitSpherePoint (E := E) : E)
    have hπVal_mem : ∀ ω, πVal ω ∈ Metric.sphere (0 : E) 1 := fun ω ↦ by
      dsimp only [πVal]; split_ifs with h
      · have hp : 0 < ‖V' ω‖ := norm_pos_iff.mpr h
        exact mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])
      · exact (unitSpherePoint (E := E)).property
    let π : Ω → Metric.sphere (0 : E) 1 := fun ω ↦ ⟨πVal ω, hπVal_mem ω⟩
    have hπ_meas : Measurable π := Measurable.subtype_mk
      (Measurable.ite hΩpos_meas (hV'_meas.norm.inv.smul hV'_meas) measurable_const)
    let μ : Measure (Metric.sphere (0 : E) 1) := Measure.map π ν_Ω
    have : IsFiniteMeasure μ := ⟨by
      rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top ν_Ω Set.univ⟩
    have hcos_eq : ∀ u : E, sphereCosineTransform μ u = ∫ ω, |⟪V ω, u⟫_ℝ| ∂P := fun u ↦ by
      rw [sphereCosineTransform_def,
        integral_map hπ_meas.aemeasurable (sphereCosineIntegrand_continuous u).aestronglyMeasurable]
      change ∫ ω in Ωpos, |⟪(π ω : E), u⟫_ℝ| ∂(P.withDensity fun ω ↦ (‖V' ω‖₊ : ℝ≥0∞)) =
          ∫ ω, |⟪V ω, u⟫_ℝ| ∂P
      rw [setIntegral_withDensity_eq_setIntegral_smul hV'_meas.nnNorm
        (fun ω ↦ |⟪(π ω : E), u⟫_ℝ|) hΩpos_meas, ← integral_indicator hΩpos_meas]
      refine integral_congr_ae (hV'_ae.mono fun ω hω ↦ ?_); dsimp only; rw [hω]
      by_cases hω_pos : ω ∈ Ωpos
      · have hp : 0 < ‖V' ω‖ := norm_pos_iff.mpr hω_pos
        rw [Set.indicator_of_mem hω_pos, NNReal.smul_def, coe_nnNorm, smul_eq_mul]
        simp only [π, πVal, hω_pos, ↓reduceIte, real_inner_smul_left, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hp.le), ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      · rw [Set.indicator_of_notMem hω_pos, not_not.mp hω_pos, inner_zero_left, abs_zero]
    refine ⟨cosineZonoid μ, ⟨isZonoid_cosineZonoid μ, fun u ↦ ?_⟩, fun Z ⟨_, hZ⟩ ↦ ?_⟩
    · rw [innerSupportFun_cosineZonoid, hcos_eq u]
    · exact eq_cosineZonoid_of_forall_innerSupportFun_eq fun u ↦ (hZ u).trans (hcos_eq u).symm

/-- The **random-segment / Minkowski expectation zonoid** $\mathbb{E}[-V, V]$ of a
Bochner-integrable vector-valued map $V \colon \Omega \to E$ on a measure space $(\Omega, P)$. -/
noncomputable def randomZonoid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → E) (hV : Integrable V P) : ConvexBody E :=
  (existsUnique_isZonoid_innerSupportFun_eq_integral V hV).choose

/-- Definitional unfolding of `ConvexBody.randomZonoid`. -/
theorem randomZonoid_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → E) (hV : Integrable V P) :
    randomZonoid V hV = (existsUnique_isZonoid_innerSupportFun_eq_integral V hV).choose := (rfl)

/-- Every `ConvexBody.randomZonoid V hV` is a zonoid. -/
theorem isZonoid_randomZonoid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → E) (hV : Integrable V P) : (randomZonoid V hV).IsZonoid :=
  (existsUnique_isZonoid_innerSupportFun_eq_integral V hV).choose_spec.1.1

/-- The inner-product support function of `ConvexBody.randomZonoid V hV` equals
$\int_\Omega |\langle V(\omega), u \rangle|\,\mathrm{d}P(\omega)$. -/
@[simp, grind =]
theorem innerSupportFun_randomZonoid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → E) (hV : Integrable V P) (u : E) :
    (randomZonoid V hV).innerSupportFun u = ∫ ω, |⟪V ω, u⟫_ℝ| ∂P :=
  (existsUnique_isZonoid_innerSupportFun_eq_integral V hV).choose_spec.1.2 u

/-- Any convex body whose inner-product support function agrees with
`u ↦ ∫ ω, |⟪V ω, u⟫_ℝ| ∂P` equals `ConvexBody.randomZonoid V hV`. -/
theorem eq_randomZonoid_of_forall_innerSupportFun_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → E} {hV : Integrable V P} {Z : ConvexBody E}
    (hZ : ∀ u : E, Z.innerSupportFun u = ∫ ω, |⟪V ω, u⟫_ℝ| ∂P) : Z = randomZonoid V hV :=
  eq_iff_innerSupportFun_eq.mpr fun u ↦ (hZ u).trans (innerSupportFun_randomZonoid V hV u).symm

/-- **Full-dimensionality criterion for random zonoids**: the origin lies in the interior of
`randomZonoid V hV` if and only if no nonzero vector $u \in E$ is $P$-almost surely orthogonal to
$V$. -/
theorem zero_mem_interior_randomZonoid_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → E) (hV : Integrable V P) :
    (0 : E) ∈ interior (randomZonoid V hV : Set E) ↔
      ∀ u : E, u ≠ 0 → ¬ (∀ᵐ ω ∂P, ⟪V ω, u⟫_ℝ = 0) := by
  rw [zero_mem_interior_iff_forall_innerSupportFun_pos]
  refine forall₂_congr fun u _ ↦ ?_; rw [innerSupportFun_randomZonoid]
  have hint : Integrable (fun ω ↦ |⟪V ω, u⟫_ℝ|) P := Integrable.mono' (hV.norm.mul_const ‖u‖)
    ((continuous_id.inner continuous_const).abs.comp_aestronglyMeasurable hV.1)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_real_inner_le_norm (V ω) u)
  rw [lt_iff_le_and_ne, and_iff_right (integral_nonneg fun _ ↦ abs_nonneg _), ne_comm]
  refine not_congr ?_; rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ abs_eq_zero)

/-- **Hyperplane-concentration criterion for random zonoids on a probability space**: when $P$ is
a probability measure, $0 \in \mathrm{int}(\mathbb{E}[-V, V])$ if and only if
$P(V \in H) < 1$ for every proper linear subspace $H \subsetneq E$. -/
theorem zero_mem_interior_randomZonoid_iff_measure_submodule_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (V : Ω → E) (hV : Integrable V P) :
    (0 : E) ∈ interior (randomZonoid V hV : Set E) ↔
      ∀ H : Submodule ℝ E, H ≠ ⊤ → P {ω | V ω ∈ H} < 1 := by
  rw [zero_mem_interior_randomZonoid_iff]
  let V' : Ω → E := hV.1.mk V
  have hV'_meas : Measurable V' := hV.1.stronglyMeasurable_mk.measurable
  have hV'_ae : V =ᵐ[P] V' := hV.1.ae_eq_mk
  have hP_sub : ∀ H : Submodule ℝ E, P {ω | V ω ∈ H} = P {ω | V' ω ∈ H} := fun H ↦
    measure_congr (hV'_ae.mono fun ω hω ↦ by simp [hω])
  constructor
  · intro h H hH_ne
    have hH_orth_ne : Hᗮ ≠ ⊥ := fun hbot ↦
      hH_ne (by rw [← H.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top])
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_orth_ne
    refine lt_of_le_of_ne ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) fun hP1 ↦
      h u hu_ne ?_
    have hP1' : P {ω | V' ω ∈ H} = 1 := by rwa [← hP_sub H]
    have hH_meas : MeasurableSet {ω | V' ω ∈ H} :=
      H.isClosed_of_finiteDimensional.measurableSet.preimage hV'_meas
    have hcompl0 : P {ω | V' ω ∈ H}ᶜ = 0 := by
      rw [measure_compl hH_meas (measure_ne_top P _), hP1', measure_univ, tsub_self]
    filter_upwards [hV'_ae, ae_iff.mpr hcompl0] with ω hω hV'ω
    rw [hω]; exact (Submodule.mem_orthogonal H u).mp hu_mem (V' ω) hV'ω
  · intro h u hu_ne hae; let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hu_mem : u ∈ H := htop.symm ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hu_mem
      exact hu_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hu_mem))
    have hH_meas : MeasurableSet {ω | V' ω ∈ H} :=
      H.isClosed_of_finiteDimensional.measurableSet.preimage hV'_meas
    have hae' : ∀ᵐ ω ∂P, V' ω ∈ H := by
      filter_upwards [hV'_ae, hae] with ω hω hinner
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, ← hω]; exact hinner
    have hcompl0 : P {ω | V' ω ∈ H}ᶜ = 0 := by
      simpa only [Set.compl_def, Set.mem_ofPred_eq] using ae_iff.mp hae'
    have hsum := measure_add_measure_compl hH_meas (μ := P)
    rw [hcompl0, add_zero, measure_univ, ← hP_sub H] at hsum; exact (h H hH_ne).ne hsum

end RandomZonoid

/-! ### Lévy–Bolker isometric $L_1$ embedding theorem -/

section LevyBolkerPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polar body `Z.polarBody hZ0` of an origin-symmetric convex body $Z \subseteq E$ with
$0 \in \mathrm{int}(Z)$ is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_polarBody {Z : ConvexBody E}
    (hZ_symm : ∀ x ∈ Z, -x ∈ Z) (hZ0 : (0 : E) ∈ interior (Z : Set E)) :
    Convex.IsCenteredSymmetricConvexBody (Z.polarBody hZ0 : Set E) := by
  refine (Convex.isCenteredSymmetricConvexBody_iff _).mpr
    ⟨(Z.polarBody hZ0).convex, (Z.polarBody hZ0).isClosed, (Z.polarBody hZ0).isBounded,
      Z.zero_mem_interior_polarBody hZ0, fun y hy ↦ ?_⟩
  rw [SetLike.mem_coe, mem_polarBody] at hy ⊢
  intro x hx; rw [inner_neg_right, ← inner_neg_left]; exact hy (-x) (hZ_symm x hx)

private lemma isCenteredSymmetricConvexBody_polarPolarBody {Z : ConvexBody E}
    (hZ : Convex.IsCenteredSymmetricConvexBody (Z : Set E)) :
    Convex.IsCenteredSymmetricConvexBody
      ((Z.polarBody hZ.zero_mem_interior).polarBody
        (Z.zero_mem_interior_polarBody hZ.zero_mem_interior) : Set E) :=
  let hZp := isCenteredSymmetricConvexBody_polarBody (fun _ hx ↦ hZ.neg_mem hx) hZ.zero_mem_interior
  isCenteredSymmetricConvexBody_polarBody (fun _ hx ↦ hZp.neg_mem hx)
    (Z.zero_mem_interior_polarBody hZ.zero_mem_interior)

end LevyBolkerPolar

section LevyBolker

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lévy–Bolker $L_1$ sufficiency (arbitrary measure universe)**: if the Minkowski normed space
$(E, \|\cdot\|_{Z^\circ})$ embeds linearly and isometrically into $L_1(\nu)$ for any measure space
$(\alpha, \nu)$, then $Z$ is a zonoid. -/
theorem isZonoid_of_linearIsometry_Lp_one {Z : ConvexBody E}
    {hZ0 : (0 : E) ∈ interior (Z : Set E)}
    (hZpolar : Convex.IsCenteredSymmetricConvexBody (Z.polarBody hZ0 : Set E))
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (J : Convex.MinkowskiNormedSpace (Z.polarBody hZ0 : Set E) hZpolar →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 ν) : Z.IsZonoid := by
  let b := stdOrthonormalBasis ℝ E
  let e := (Convex.MinkowskiNormedSpace.linearEquiv (Z.polarBody hZ0 : Set E) hZpolar).symm
  let F : α → E := fun a ↦ ∑ i, (J (e (b i)) a) • b i
  have hF_int : Integrable F ν := integrable_finsetSum Finset.univ fun i _ ↦
    (MeasureTheory.L1.integrable_coeFn (J (e (b i)))).smul_const (b i)
  have hZ_eq : ∀ u : E, Z.innerSupportFun u = ∫ a, |⟪F a, u⟫_ℝ| ∂ν := fun u ↦ by
    rw [← Z.gauge_polarBody_eq_innerSupportFun hZ0 u,
      ← Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski (K := (Z.polarBody hZ0 : Set E))
        (hK := hZpolar) u, ← Convex.MinkowskiNormedSpace.norm_eq_gauge, ← J.norm_map,
      MeasureTheory.L1.norm_eq_integral_norm]
    have hJu_eq : J (e u) = ∑ i, ⟪b i, u⟫_ℝ • J (e (b i)) := by
      conv_lhs => rw [← b.sum_repr' u, map_sum, map_sum]
      simp only [map_smul]
    have hae : (J (e u) : α → ℝ) =ᵐ[ν] fun a ↦ ⟪F a, u⟫_ℝ := by
      have h1 := MeasureTheory.Lp.coeFn_finsetSum Finset.univ (fun i ↦ ⟪b i, u⟫_ℝ • J (e (b i)))
      have h2 : ∀ i, ∀ᵐ a ∂ν, ⇑(⟪b i, u⟫_ℝ • J (e (b i))) a = (J (e (b i)) a) * ⟪b i, u⟫_ℝ :=
        fun i ↦ (MeasureTheory.Lp.coeFn_smul (⟪b i, u⟫_ℝ) (J (e (b i)))).mono fun a ha ↦ by
          rw [ha, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hJu_eq]; filter_upwards [h1, Filter.eventually_all.mpr h2] with a ha1 ha2
      simp only [Finset.sum_apply] at ha1; rw [ha1]; simp only [F, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun i _ ↦ ha2 i
    refine integral_congr_ae (hae.mono fun a ha ↦ ?_)
    change ‖(J (e u) : α → ℝ) a‖ = |⟪F a, u⟫_ℝ|; rw [Real.norm_eq_abs, ha]
  exact eq_randomZonoid_of_forall_innerSupportFun_eq hZ_eq ▸ isZonoid_randomZonoid F hF_int

private lemma nonempty_linearIsometry_Lp_one_unitInterval_of_sphere_measure [Nontrivial E]
    {Z : ConvexBody E} {hZ0 : (0 : E) ∈ interior (Z : Set E)}
    (hZpolar : Convex.IsCenteredSymmetricConvexBody (Z.polarBody hZ0 : Set E))
    {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hZ_eq : ∀ u : E, Z.innerSupportFun u = sphereCosineTransform μ u) :
    Nonempty (Convex.MinkowskiNormedSpace (Z.polarBody hZ0 : Set E) hZpolar →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  have hμ_pos : 0 < μ.real Set.univ := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
    have hpos_Z := (zero_mem_interior_iff_forall_innerSupportFun_pos Z).mp hZ0 u₀ hu₀
    have hle : Z.innerSupportFun u₀ ≤ μ.real Set.univ * ‖u₀‖ := by
      rw [hZ_eq u₀, sphereCosineTransform_def]
      exact (integral_mono (sphereCosineIntegrand_integrable μ u₀) (integrable_const ‖u₀‖)
        fun v ↦ (abs_real_inner_le_norm (v : E) u₀).trans_eq
          (by rw [norm_eq_of_mem_sphere v, one_mul])).trans_eq (by rw [integral_const, smul_eq_mul])
    by_contra! hle0; rw [le_antisymm hle0 measureReal_nonneg, zero_mul] at hle; linarith
  have hμ_ne_zero : μ Set.univ ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hμ_pos; exact lt_irrefl 0 hμ_pos
  let μ_prob := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure μ_prob :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne_zero (measure_ne_top μ _)]⟩
  let Ω := Metric.sphere (0 : E) 1 × unitInterval
  let ρ : Measure Ω := μ_prob.prod (MeasureTheory.volume : Measure unitInterval)
  have : PolishSpace (Metric.sphere (0 : E) 1) := isClosed_sphere.polishSpace
  have : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have : StandardBorelSpace (Metric.sphere (0 : E) 1) := inferInstance
  have : StandardBorelSpace unitInterval := inferInstance
  have : StandardBorelSpace Ω := inferInstance
  have : NullSingletonClass ρ := MeasureTheory.Measure.prod.instNullSingletonClass_snd
  obtain ⟨_, g, _, hg_mp, _, _⟩ := MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval ρ
  let φ : Convex.MinkowskiNormedSpace (Z.polarBody hZ0 : Set E) hZpolar → Ω → ℝ :=
    fun u p ↦ μ.real Set.univ * ⟪(p.1 : E), u.ofMinkowski⟫_ℝ
  have hφ_int : ∀ u, Integrable (φ u) ρ := fun u ↦ Integrable.of_bound
    ((continuous_const.mul ((continuous_subtypeVal.comp continuous_fst).inner
      continuous_const)).aestronglyMeasurable) (μ.real Set.univ * ‖u.ofMinkowski‖)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [norm_eq_of_mem_sphere p.1, one_mul])) measureReal_nonneg)
  let J₁ : Convex.MinkowskiNormedSpace (Z.polarBody hZ0 : Set E) hZpolar →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 ρ :=
    { toFun := fun u ↦ (hφ_int u).toL1 (φ u)
      map_add' := fun u w ↦ by
        rw [← Integrable.toL1_add]; exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
          (Filter.Eventually.of_forall fun p ↦ by simp [φ, inner_add_right, mul_add])
      map_smul' := fun c u ↦ by
        rw [← Integrable.toL1_smul]; exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
          (Filter.Eventually.of_forall fun p ↦ by
            simp only [φ, Convex.MinkowskiNormedSpace.ofMinkowski_smul,
              real_inner_smul_right, RingHom.id_apply]; ring)
      norm_map' := fun u ↦ by
        change ‖(hφ_int u).toL1 (φ u)‖ = ‖u‖; rw [MeasureTheory.L1.norm_eq_integral_norm]
        calc ∫ p : Ω, ‖((hφ_int u).toL1 (φ u) : Ω → ℝ) p‖ ∂ρ
            = ∫ p : Ω, |φ u p| ∂ρ := integral_congr_ae ((hφ_int u).coeFn_toL1.mono fun p hp ↦ by
                dsimp only at hp ⊢; rw [hp, Real.norm_eq_abs])
          _ = μ.real Set.univ * ∫ p : Ω, |⟪(p.1 : E), u.ofMinkowski⟫_ℝ| ∂ρ := by
              rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall
                fun p ↦ by dsimp only [φ]; rw [abs_mul, abs_of_nonneg measureReal_nonneg])
          _ = μ.real Set.univ *
                ∫ v : Metric.sphere (0 : E) 1, |⟪(v : E), u.ofMinkowski⟫_ℝ| ∂μ_prob := by
              congr 1; rw [← Measure.fst_prod (μ := μ_prob)
                (ν := (MeasureTheory.volume : Measure unitInterval)), Measure.fst,
                integral_map measurable_fst.aemeasurable
                  (sphereCosineIntegrand_continuous u.ofMinkowski).aestronglyMeasurable]
          _ = μ.real Set.univ * ((μ.real Set.univ)⁻¹ * sphereCosineTransform μ u.ofMinkowski) := by
              congr 1; dsimp [μ_prob]
              rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
                sphereCosineTransform_def]
          _ = ‖u‖ := by
              rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul, ← hZ_eq u.ofMinkowski,
                ← Z.gauge_polarBody_eq_innerSupportFun hZ0 u.ofMinkowski,
                ← Convex.MinkowskiNormedSpace.norm_eq_gauge] }
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  exact ⟨(MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ g hg_mp).comp J₁⟩

/-- **Lévy–Bolker Isometric $L_1([0, 1])$ Embedding Theorem**: an origin-symmetric convex body
$Z \subseteq E$ with $0 \in \mathrm{int}(Z)$ is a zonoid if and only if the Minkowski normed space
$(E, \|\cdot\|_{Z^\circ})$ embeds linearly and isometrically into $L_1([0, 1], \lambda)$. -/
theorem isZonoid_iff_nonempty_linearIsometry_Lp_one_unitInterval {Z : ConvexBody E}
    {hZ0 : (0 : E) ∈ interior (Z : Set E)}
    (hZpolar : Convex.IsCenteredSymmetricConvexBody (Z.polarBody hZ0 : Set E)) :
    Z.IsZonoid ↔
      Nonempty (Convex.MinkowskiNormedSpace (Z.polarBody hZ0 : Set E) hZpolar →ₗᵢ[ℝ]
        MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  refine ⟨fun hZ ↦ ?_, fun ⟨J⟩ ↦ isZonoid_of_linearIsometry_Lp_one hZpolar J⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨{
      toFun := 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      norm_map' := fun x ↦ by
        have hx0 : x = 0 := Convex.MinkowskiNormedSpace.ext (Subsingleton.elim _ _)
        simp [hx0] }⟩
  · obtain ⟨μ, _, _, hZ_eq⟩ := isZonoid_iff_exists_even_measure_sphere.mp hZ
    exact nonempty_linearIsometry_Lp_one_unitInterval_of_sphere_measure hZpolar hZ_eq

/-- **Lévy–Bolker Isometric $L_1$ Embedding Theorem (general $L_1$ form)**: an origin-symmetric
convex body $Z \subseteq E$ with $0 \in \mathrm{int}(Z)$ is a zonoid if and only if
$(E, \|\cdot\|_{Z^\circ})$ embeds linearly and isometrically into $L_1(\nu)$ for some measure
space $(\alpha, \nu)$. -/
theorem isZonoid_iff_exists_linearIsometry_Lp_one {Z : ConvexBody E}
    {hZ0 : (0 : E) ∈ interior (Z : Set E)}
    (hZpolar : Convex.IsCenteredSymmetricConvexBody (Z.polarBody hZ0 : Set E)) :
    Z.IsZonoid ↔
      ∃ (α : Type) (_ : MeasurableSpace α) (ν : Measure α),
        Nonempty (Convex.MinkowskiNormedSpace (Z.polarBody hZ0 : Set E) hZpolar →ₗᵢ[ℝ]
          MeasureTheory.Lp ℝ 1 ν) :=
  ⟨fun hZ ↦ ⟨unitInterval, inferInstance, MeasureTheory.volume,
      (isZonoid_iff_nonempty_linearIsometry_Lp_one_unitInterval hZpolar).mp hZ⟩,
    fun ⟨_, _, _, ⟨J⟩⟩ ↦ isZonoid_of_linearIsometry_Lp_one hZpolar J⟩

private noncomputable def minkowskiPolarPolarLIE {Z : ConvexBody E}
    (hZ : Convex.IsCenteredSymmetricConvexBody (Z : Set E)) :
    Convex.MinkowskiNormedSpace (Z : Set E) hZ ≃ₗᵢ[ℝ]
      Convex.MinkowskiNormedSpace
        ((Z.polarBody hZ.zero_mem_interior).polarBody
          (Z.zero_mem_interior_polarBody hZ.zero_mem_interior) : Set E)
        (isCenteredSymmetricConvexBody_polarPolarBody hZ) where
  toFun u := Convex.MinkowskiNormedSpace.toMinkowski _ _ u.ofMinkowski
  invFun u := Convex.MinkowskiNormedSpace.toMinkowski _ _ u.ofMinkowski
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' u := by
    change gauge ((Z.polarBody hZ.zero_mem_interior).polarBody
        (Z.zero_mem_interior_polarBody hZ.zero_mem_interior) : Set E) u.ofMinkowski =
      gauge (Z : Set E) u.ofMinkowski
    rw [Z.polarBody_polarBody hZ.zero_mem_interior]

/-- **Dual Lévy–Bolker $L_1([0, 1])$ Embedding Theorem**: for any centered symmetric convex body
$Z \subseteq E$, its polar body $Z^\circ$ is a zonoid if and only if $(E, \|\cdot\|_Z)$ embeds
linearly and isometrically into $L_1([0, 1], \lambda)$. -/
theorem isZonoid_polarBody_iff_nonempty_linearIsometry_Lp_one_unitInterval {Z : ConvexBody E}
    (hZ : Convex.IsCenteredSymmetricConvexBody (Z : Set E)) :
    (Z.polarBody hZ.zero_mem_interior).IsZonoid ↔
      Nonempty (Convex.MinkowskiNormedSpace (Z : Set E) hZ →ₗᵢ[ℝ]
        MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  rw [isZonoid_iff_nonempty_linearIsometry_Lp_one_unitInterval
    (isCenteredSymmetricConvexBody_polarPolarBody hZ)]
  let e := minkowskiPolarPolarLIE hZ
  exact ⟨fun ⟨J⟩ ↦ ⟨J.comp e.toLinearIsometry⟩, fun ⟨J⟩ ↦ ⟨J.comp e.symm.toLinearIsometry⟩⟩

/-- **Dual Lévy–Bolker $L_1$ Embedding Theorem (general $L_1$ form)**: for any centered symmetric
convex body $Z \subseteq E$, its polar body $Z^\circ$ is a zonoid if and only if
$(E, \|\cdot\|_Z)$ embeds linearly and isometrically into $L_1(\nu)$ for some measure space
$(\alpha, \nu)$. -/
theorem isZonoid_polarBody_iff_exists_linearIsometry_Lp_one {Z : ConvexBody E}
    (hZ : Convex.IsCenteredSymmetricConvexBody (Z : Set E)) :
    (Z.polarBody hZ.zero_mem_interior).IsZonoid ↔
      ∃ (α : Type) (_ : MeasurableSpace α) (ν : Measure α),
        Nonempty (Convex.MinkowskiNormedSpace (Z : Set E) hZ →ₗᵢ[ℝ]
          MeasureTheory.Lp ℝ 1 ν) := by
  rw [isZonoid_iff_exists_linearIsometry_Lp_one (isCenteredSymmetricConvexBody_polarPolarBody hZ)]
  let e := minkowskiPolarPolarLIE hZ
  refine exists₃_congr fun α _ ν ↦ ?_
  exact ⟨fun ⟨J⟩ ↦ ⟨J.comp e.toLinearIsometry⟩, fun ⟨J⟩ ↦ ⟨J.comp e.symm.toLinearIsometry⟩⟩

/-- Negative witness: the three-dimensional $\ell_\infty^3$ Minkowski space associated to
`unitCubeBody 3` admits no linear isometric embedding into $L_1([0, 1], \lambda)$ (since its polar
body `euclideanCrossPolytope 3` is not a zonoid). -/
theorem not_nonempty_linearIsometry_Lp_one_unitCubeBody_fin_three :
    ∀ hCube : Convex.IsCenteredSymmetricConvexBody
        (unitCubeBody 3 : Set (EuclideanSpace ℝ (Fin 3))),
      ¬ Nonempty (Convex.MinkowskiNormedSpace
          (unitCubeBody 3 : Set (EuclideanSpace ℝ (Fin 3))) hCube →ₗᵢ[ℝ]
          MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  intro hCube
  rw [← isZonoid_polarBody_iff_nonempty_linearIsometry_Lp_one_unitInterval hCube,
    ← euclideanCrossPolytope_def 3]
  exact not_isZonoid_euclideanCrossPolytope_fin_three

end LevyBolker

end ConvexBody

