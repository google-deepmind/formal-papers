module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Convex.DirectionalDerivative
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Projection Areas and Polar Projection Bodies

This module develops the projection-area functional `ConvexBody.projArea`, Cauchy's
right-derivative formula for self-overlap volumes, the two-body line-slice overlap lower bound,
sublinearity of `projArea`, and the polar projection body `ConvexBody.polarProjectionBody` for
convex bodies in a finite-dimensional real inner product space `E`.

## Main declarations

- `ConvexBody.projArea`: the homogeneous projection-area functional
  `u ↦ ‖u‖ * volume.real (P_{uᗮ}(K))` (vanishing at `u = 0`).
- `ConvexBody.projArea_def`, `ConvexBody.projArea_zero_right`, `ConvexBody.projArea_nonneg`,
  `ConvexBody.projArea_neg`, `ConvexBody.projArea_smul`, `ConvexBody.projArea_mono`,
  `ConvexBody.projArea_vadd`, `ConvexBody.projArea_smul_left`, `ConvexBody.projArea_neg_one_smul`,
  `ConvexBody.projArea_pos_of_nonempty_interior`, `ConvexBody.projArea_closedBall`,
  `ConvexBody.projArea_le_norm_mul`,
  `ConvexBody.projArea_bounds_of_closedBall_subset_of_subset_closedBall`: core calculus and
  geometric bounds for projection areas.
- `ConvexBody.hasDerivWithinAt_volume_real_inter_vadd`: Cauchy's right-derivative formula
  `d⁺/dt|_{t=0} volume.real (K ∩ (t • u +ᵥ K)) = -K.projArea u` for any convex body `K` with
  nonempty interior.
- `ConvexBody.volume_real_inter_sub_mul_min_projArea_le`: unconditional two-body line-slice lower
  bound `vol(K ∩ L) - t * min (K.projArea u) (L.projArea u) ≤ vol(K ∩ (t • u +ᵥ L))`
  for all convex bodies `K, L` and `0 ≤ t`.
- `ConvexBody.projArea_add_le`, `ConvexBody.continuous_projArea`,
  `ConvexBody.convex_setOf_projArea_le_one`, `ConvexBody.isCompact_setOf_projArea_le_one`:
  subadditivity, continuity, convexity, and compactness of sublevel sets for `projArea`.
- `ConvexBody.polarProjectionBody`, `ConvexBody.polarProjectionBody_def`,
  `ConvexBody.coe_polarProjectionBody`, `ConvexBody.mem_polarProjectionBody`,
  `ConvexBody.zero_mem_interior_polarProjectionBody`,
  `ConvexBody.gauge_polarProjectionBody_eq_projArea`, `ConvexBody.polarProjectionBody_neg`,
  `ConvexBody.polarProjectionBody_smul`: the polar projection body
  `Π*(K) = {x | K.projArea x ≤ 1}` and its gauge and symmetry laws.
- `ConvexBody.projArea_unitBall_euclideanFinTwo`,
  `ConvexBody.polarProjectionBody_unitBall_euclideanFinTwo`,
  `ConvexBody.unitSegmentEuclideanFinTwo`,
  `ConvexBody.not_isBounded_setOf_projArea_le_one_unitSegmentEuclideanFinTwo`,
  `ConvexBody.not_hasDerivWithinAt_volume_real_inter_vadd_unitSegmentEuclideanFinTwo`:
  nontrivial two-dimensional positive and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace ConvexBody

section ProjShadow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal shadow of a set `S ⊆ E` inside the hyperplane `(ℝ ∙ u)ᗮ`, viewed via
`Submodule.starProjection`. -/
private def projShadow (S : Set E) (u : E) : Set (ℝ ∙ u)ᗮ :=
  Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' S)

private lemma mem_projShadow_iff {S : Set E} {u : E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ projShadow S u ↔ ∃ x ∈ S, (ℝ ∙ u)ᗮ.starProjection x = (y : E) :=
  Iff.rfl

private lemma starProjection_congr {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (x : E) :
    U.starProjection x = V.starProjection x := by
  subst h; rfl

private lemma mem_projShadow_iff_exists_line {S : Set E} {u : E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ projShadow S u ↔ ∃ t : ℝ, (y : E) + t • u ∈ S := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hdiff : x - (y : E) ∈ ℝ ∙ u := by
      rw [← hxy]
      have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
    exact ⟨t, by rwa [show (y : E) + t • u = x by rw [ht]; abel]⟩
  · rintro ⟨t, ht⟩
    refine ⟨(y : E) + t • u, ht, ?_⟩
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]

private lemma projShadow_eq_image_proj (S : Set E) (u : E) :
    projShadow S u = (fun x : E ↦ (⟨(ℝ ∙ u)ᗮ.starProjection x,
      Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ u)ᗮ)) '' S := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩

private lemma convex_projShadow {S : Set E} (hS : Convex ℝ S) (u : E) :
    Convex ℝ (projShadow S u) := by
  rw [projShadow_eq_image_proj]
  exact hS.linear_image (((ℝ ∙ u)ᗮ.starProjection.toLinearMap).codRestrict (ℝ ∙ u)ᗮ
    (Submodule.starProjection_apply_mem _))

private lemma isCompact_projShadow {S : Set E} (hS : IsCompact S) (u : E) :
    IsCompact (projShadow S u) := by
  rw [projShadow_eq_image_proj]
  exact hS.image ((ℝ ∙ u)ᗮ.starProjection.continuous.subtype_mk _)

private lemma projShadow_closedBall (x : E) (r : ℝ) (u : E) :
    projShadow (Metric.closedBall x r) u =
      Metric.closedBall (⟨(ℝ ∙ u)ᗮ.starProjection x,
        Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ u)ᗮ) r := by
  ext y
  simp only [mem_projShadow_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hnorm : ‖(y : E) - (ℝ ∙ u)ᗮ.starProjection x‖ ≤ ‖z - x‖ := by
      rw [← hzy, ← map_sub]
      exact (ℝ ∙ u)ᗮ.norm_starProjection_apply_le (z - x)
    exact hnorm.trans hz
  · intro hy
    refine ⟨x + ((y : E) - (ℝ ∙ u)ᗮ.starProjection x),
      by simpa [add_sub_cancel_left] using hy, ?_⟩
    rw [map_add, map_sub, Submodule.starProjection_eq_self_iff.mpr y.property,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)]
    abel

private lemma isCompact_lineSection {S : Set E} (hS : IsCompact S) {e : E} (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) : IsCompact {t : ℝ | (y : E) + t • e ∈ S} := by
  have hiso : Isometry (fun t : ℝ ↦ (y : E) + t • e) :=
    Isometry.of_dist_eq fun s t ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
        Real.norm_eq_abs, Real.dist_eq]
  exact hiso.isClosedEmbedding.isCompact_preimage hS

private lemma convex_lineSection {S : Set E} (hS : Convex ℝ S) (e : E) (y : (ℝ ∙ e)ᗮ) :
    Convex ℝ {t : ℝ | (y : E) + t • e ∈ S} := by
  intro s hs t ht a b ha hb hab
  have hcomb : (y : E) + (a * s + b * t) • e =
      a • ((y : E) + s • e) + b • ((y : E) + t • e) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    calc (y : E) + ((a * s) • e + (b * t) • e)
        = (a + b) • (y : E) + ((a * s) • e + (b * t) • e) := by rw [hab, one_smul]
      _ = a • (y : E) + (a * s) • e + (b • (y : E) + (b * t) • e) := by rw [add_smul]; abel
  change (y : E) + (a * s + b * t) • e ∈ S
  rw [hcomb]
  exact hS hs ht ha hb hab

private lemma lineSection_inter_vadd (A B : Set E) (e : E) (s : ℝ) (y : (ℝ ∙ e)ᗮ) :
    {t : ℝ | (y : E) + t • e ∈ A ∩ (s • e +ᵥ B)} =
      {t : ℝ | (y : E) + t • e ∈ A} ∩ (s +ᵥ {t : ℝ | (y : E) + t • e ∈ B}) := by
  ext t
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add]
  have heq : -(s • e) + ((y : E) + t • e) = (y : E) + (-s + t) • e := by
    rw [add_smul, neg_smul]; abel
  simp [heq]

private lemma lineSection_eq_empty_of_notMem_projShadow {S : Set E} {e : E}
    {y : (ℝ ∙ e)ᗮ} (hy : y ∉ projShadow S e) :
    {t : ℝ | (y : E) + t • e ∈ S} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ht
  exact hy (mem_projShadow_iff_exists_line.mpr ⟨t, ht⟩)

end ProjShadow

section ProjArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isOpen_projShadow_of_isOpen {U : Set E} (hU : IsOpen U) (u : E) :
    IsOpen (projShadow U u) := by
  rw [projShadow_eq_image_proj]
  let L : E →ₗ[ℝ] (ℝ ∙ u)ᗮ :=
    ((ℝ ∙ u)ᗮ.starProjection.toLinearMap).codRestrict (ℝ ∙ u)ᗮ
      (Submodule.starProjection_apply_mem _)
  have hsurj : Function.Surjective L := fun y ↦
    ⟨(y : E), Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.property)⟩
  exact L.isOpenMap_of_finiteDimensional hsurj U hU

private lemma volume_projShadow_congr_span {S : Set E} {u v : E}
    (hspan : (ℝ ∙ u) = (ℝ ∙ v)) :
    volume.real (projShadow S u) = volume.real (projShadow S v) := by
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ v)ᗮ := congrArg Submodule.orthogonal hspan
  let e : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
  have hpre : e.symm.toMeasurableEquiv ⁻¹' projShadow S u = projShadow S v := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      change (ℝ ∙ v)ᗮ.starProjection x = (y : E)
      rw [← starProjection_congr horth x, hxy]; rfl
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      change (ℝ ∙ u)ᗮ.starProjection x = (y : E)
      rw [starProjection_congr horth x, hxy]
  rw [← hpre, measureReal_def, measureReal_def,
    e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv)]

/-- The homogeneous projection-area functional of a convex body `K : ConvexBody E` at a vector
`u : E`, defined as `‖u‖ * volume.real (P_{uᗮ}(K))`, where `P_{uᗮ}(K)` is the orthogonal
projection of `K` onto `(ℝ ∙ u)ᗮ`. At `u = 0`, `‖0‖ = 0`, so the value is `0`. -/
def projArea (K : ConvexBody E) (u : E) : ℝ :=
  ‖u‖ * volume.real
    (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set E)) : Set (ℝ ∙ u)ᗮ)

/-- Definitional unfolding of `ConvexBody.projArea`. -/
theorem projArea_def (K : ConvexBody E) (u : E) :
    K.projArea u =
      ‖u‖ * volume.real
        (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set E)) : Set (ℝ ∙ u)ᗮ) :=
  (rfl)

private lemma projArea_eq_norm_mul_projShadow (K : ConvexBody E) (u : E) :
    K.projArea u = ‖u‖ * volume.real (projShadow (K : Set E) u) := rfl

/-- Evaluating `ConvexBody.projArea` at `0` yields `0`. -/
@[simp, grind =]
theorem projArea_zero_right (K : ConvexBody E) : K.projArea 0 = 0 := by
  rw [projArea_def, norm_zero, zero_mul]

/-- Projection area is always nonnegative. -/
theorem projArea_nonneg (K : ConvexBody E) (u : E) : 0 ≤ K.projArea u :=
  mul_nonneg (norm_nonneg u) measureReal_nonneg

/-- Projection area is positively `1`-homogeneous with absolute value:
`K.projArea (c • u) = |c| * K.projArea u`. -/
@[simp, grind =]
theorem projArea_smul (K : ConvexBody E) (c : ℝ) (u : E) :
    K.projArea (c • u) = |c| * K.projArea u := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [projArea_eq_norm_mul_projShadow, projArea_eq_norm_mul_projShadow, norm_smul,
      Real.norm_eq_abs, mul_assoc]
    congr 1
    have hspan : (ℝ ∙ (c • u)) = (ℝ ∙ u) :=
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) u
    exact congrArg (‖u‖ * ·) (volume_projShadow_congr_span hspan)

/-- Projection area is even in the direction vector: `K.projArea (-u) = K.projArea u`. -/
@[simp, grind =]
theorem projArea_neg (K : ConvexBody E) (u : E) : K.projArea (-u) = K.projArea u := by
  simpa using K.projArea_smul (-1) u

/-- Projection area is monotone with respect to inclusion of convex bodies. -/
theorem projArea_mono {K L : ConvexBody E} (hKL : K ≤ L) (u : E) :
    K.projArea u ≤ L.projArea u := by
  rw [projArea_eq_norm_mul_projShadow, projArea_eq_norm_mul_projShadow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
  exact measureReal_mono (fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hKL hx, hxy⟩)
    (isCompact_projShadow L.isCompact u).measure_lt_top.ne

/-- Projection area is invariant under translating the convex body by a singleton `{v}`. -/
@[simp, grind =]
theorem projArea_vadd (K : ConvexBody E) (v u : E) :
    (singleton v + K).projArea u = K.projArea u := by
  rw [projArea_eq_norm_mul_projShadow, projArea_eq_norm_mul_projShadow]
  congr 1
  let w : (ℝ ∙ u)ᗮ :=
    ⟨(ℝ ∙ u)ᗮ.starProjection v, Submodule.starProjection_apply_mem _ v⟩
  have htrans : projShadow ((singleton v + K : ConvexBody E) : Set E) u =
      w +ᵥ projShadow (K : Set E) u := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rw [coe_add, coe_singleton, Set.singleton_add] at hz
      rcases hz with ⟨x, hx, rfl⟩
      refine ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
        ⟨x, hx, rfl⟩, Subtype.ext ?_⟩
      simpa [w, map_add] using hzy
    · rintro ⟨z, ⟨x, hx, hxz⟩, rfl⟩
      refine ⟨v + x, ?_, by simp [w, map_add, hxz]⟩
      rw [coe_add, coe_singleton, Set.singleton_add]
      exact ⟨x, hx, rfl⟩
  rw [htrans, measureReal_def, measureReal_def, measure_vadd]

/-- Projection area scales by `|c| ^ (finrank ℝ E - 1)` when the convex body is scaled by
`c : ℝ`. In dimension `0`, the unique direction is `0`, so both sides vanish. -/
theorem projArea_smul_left (K : ConvexBody E) (c : ℝ) (u : E) :
    (c • K).projArea u = |c| ^ (finrank ℝ E - 1) * K.projArea u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [projArea_eq_norm_mul_projShadow, projArea_eq_norm_mul_projShadow]
    have hsmul : projShadow ((c • K : ConvexBody E) : Set E) u =
        c • projShadow (K : Set E) u := by
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, hzy⟩
        refine ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
          ⟨x, hx, rfl⟩, Subtype.ext ?_⟩
        simpa [map_smul] using hzy
      · rintro ⟨z, ⟨x, hx, hxz⟩, rfl⟩
        exact ⟨c • x, smul_mem_smul_set hx, by simp [map_smul, hxz]⟩
    rw [hsmul, measureReal_def, measureReal_def,
      Measure.addHaar_smul volume c (projShadow (K : Set E) u),
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_pow]
    ring

/-- Projection area is invariant under central reflection `(-1 : ℝ) • K`. -/
theorem projArea_neg_one_smul (K : ConvexBody E) (u : E) :
    ((-1 : ℝ) • K).projArea u = K.projArea u := by
  rw [projArea_smul_left, abs_neg, abs_one, one_pow, one_mul]

/-- A convex body with nonempty interior has strictly positive projection area in every nonzero
direction `u ≠ 0`. -/
theorem projArea_pos_of_nonempty_interior {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ≠ 0) :
    0 < K.projArea u := by
  rw [projArea_eq_norm_mul_projShadow]
  refine mul_pos (norm_pos_iff.mpr hu) ?_
  have hsub : projShadow (interior (K : Set E)) u ⊆ projShadow (K : Set E) u :=
    fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, interior_subset hx, hxy⟩
  obtain ⟨x, hx⟩ := hK
  have hne : (projShadow (interior (K : Set E)) u).Nonempty :=
    ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩, x, hx, rfl⟩
  have hpos : 0 < volume (projShadow (K : Set E) u) :=
    ((isOpen_projShadow_of_isOpen isOpen_interior u).measure_pos volume hne).trans_le
      (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (isCompact_projShadow K.isCompact u).measure_lt_top.ne

/-- Exact projection area of a closed ball `ConvexBody.closedBall x hr`:
for every `u : E`, it equals
`‖u‖ * (r ^ (d - 1) * (π ^ ((d - 1) / 2) / Γ((d - 1) / 2 + 1)))` with `d = finrank ℝ E`. -/
theorem projArea_closedBall (x : E) {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (closedBall x _ hr).projArea u =
      ‖u‖ * (r ^ (finrank ℝ E - 1) *
        (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [projArea_eq_norm_mul_projShadow, coe_closedBall, projShadow_closedBall x r u]
    congr 1
    rw [Measure.addHaar_real_closedBall volume _ hr, TauCeti.volume_real_unitBall,
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu]

/-- Upper norm-Lipschitz-style bound on projection area: for any convex body `K` contained in
`Metric.closedBall y R` (`0 ≤ R`), `K.projArea u` is bounded above by the projection area of
`closedBall y R`. -/
theorem projArea_le_norm_mul {K : ConvexBody E} {y : E} {R : ℝ} (hR : 0 ≤ R)
    (hKR : (K : Set E) ⊆ Metric.closedBall y R) (u : E) :
    K.projArea u ≤ ‖u‖ * (R ^ (finrank ℝ E - 1) *
      (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))) := by
  have hK_le : K ≤ closedBall y _ hR := by
    change (K : Set E) ⊆ (closedBall y _ hR : Set E)
    rwa [coe_closedBall]
  exact (projArea_mono hK_le u).trans_eq (projArea_closedBall y hR u)

/-- Two-sided ball comparison bounds for `ConvexBody.projArea`: if
`closedBall x r ⊆ K ⊆ closedBall y R` with `0 ≤ r` and `0 ≤ R`, then `K.projArea u` lies
between the explicit projection areas of the inner and outer balls. -/
theorem projArea_bounds_of_closedBall_subset_of_subset_closedBall {K : ConvexBody E}
    {x y : E} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hlow : Metric.closedBall x r ⊆ (K : Set E)) (hhigh : (K : Set E) ⊆ Metric.closedBall y R)
    (u : E) :
    ‖u‖ * (r ^ (finrank ℝ E - 1) *
        (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))) ≤ K.projArea u ∧
      K.projArea u ≤
        ‖u‖ * (R ^ (finrank ℝ E - 1) *
          (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
            Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))) := by
  refine ⟨?_, projArea_le_norm_mul hR hhigh u⟩
  have hle : closedBall x _ hr ≤ K := by
    change (closedBall x _ hr : Set E) ⊆ (K : Set E)
    rwa [coe_closedBall]
  exact (projArea_closedBall x hr u).symm.trans_le (projArea_mono hle u)

end ProjArea

/-! ### Line-slice overlap formulas and Cauchy's right-derivative theorem -/

section OverlapAndCauchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_Icc_of_isCompact_convex {I : Set ℝ} (hIc : IsCompact I) (hIv : Convex ℝ I)
    (hIne : I.Nonempty) : ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b := by
  obtain ⟨a, ha, hamin⟩ := hIc.exists_isLeast hIne
  obtain ⟨b, hb, hbmax⟩ := hIc.exists_isGreatest hIne
  exact ⟨a, b, hamin hb, Subset.antisymm (fun _ hx ↦ ⟨hamin hx, hbmax hx⟩)
    ((hIv.isConnected hIne).Icc_subset ha hb)⟩

private lemma vadd_Icc (a b s : ℝ) : s +ᵥ Set.Icc a b = Set.Icc (a + s) (b + s) := by
  ext t
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_Icc, mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma toReal_ofReal_eq_max (x : ℝ) : (ENNReal.ofReal x).toReal = max x 0 := by
  rcases le_total 0 x with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_right h]

private lemma volume_real_sub_inter_vadd_eq_min {I : Set ℝ}
    (hIc : IsCompact I) (hIv : Convex ℝ I) {s : ℝ} (hs : 0 ≤ s) :
    volume.real I - volume.real (I ∩ (s +ᵥ I)) = min (volume.real I) s := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp [hs]
  · obtain ⟨a, b, hab, rfl⟩ := exists_Icc_of_isCompact_convex hIc hIv hIne
    rw [vadd_Icc, Icc_inter_Icc, max_eq_right (by linarith : a ≤ a + s),
      min_eq_left (by linarith : b ≤ b + s), measureReal_def, measureReal_def,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      toReal_ofReal_eq_max]
    rcases le_total (b - a) s with hle | hle
    · rw [max_eq_right (by linarith), sub_zero, min_eq_left hle]
    · rw [max_eq_left (by linarith), min_eq_right hle]; ring

private lemma volume_real_inter_sub_inter_vadd_le {I J : Set ℝ}
    (hIc : IsCompact I) (hIv : Convex ℝ I) (hJc : IsCompact J) (hJv : Convex ℝ J)
    {s : ℝ} (hs : 0 ≤ s) :
    volume.real (I ∩ J) - volume.real (I ∩ (s +ᵥ J)) ≤ s := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp [hs]
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp [hs]
  obtain ⟨a, b, _, rfl⟩ := exists_Icc_of_isCompact_convex hIc hIv hIne
  obtain ⟨c, d, _, rfl⟩ := exists_Icc_of_isCompact_convex hJc hJv hJne
  rw [vadd_Icc, Icc_inter_Icc, Icc_inter_Icc, measureReal_def, measureReal_def,
    Real.volume_Icc, Real.volume_Icc, toReal_ofReal_eq_max, toReal_ofReal_eq_max]
  have hmin : min b d ≤ min b (d + s) := min_le_min_left b (by linarith)
  have hmax : max a (c + s) ≤ max a c + s :=
    max_le ((le_max_left a c).trans (by linarith)) (by linarith [le_max_right a c])
  have hdiff : min b d - max a c ≤ (min b (d + s) - max a (c + s)) + s := by linarith
  have hge1 := le_max_left (min b (d + s) - max a (c + s)) 0
  have hge2 := le_max_right (min b (d + s) - max a (c + s)) 0
  exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

private lemma volume_real_eq_integral_lineSection {S : Set E} (hS : IsCompact S)
    {e : E} (he : ‖e‖ = 1) :
    Integrable (fun y : (ℝ ∙ e)ᗮ ↦
        volume.real {t : ℝ | (y : E) + t • e ∈ S}) volume ∧
      volume.real S = ∫ y : (ℝ ∙ e)ᗮ, volume.real {t : ℝ | (y : E) + t • e ∈ S} := by
  have hmeas :=
    TauCeti.aemeasurable_volume_lineSection e he hS.isClosed.measurableSet.nullMeasurableSet
  have hvol :=
    TauCeti.volume_eq_lintegral_volume_lineSection e he hS.isClosed.measurableSet.nullMeasurableSet
  have hlt : ∫⁻ y : (ℝ ∙ e)ᗮ, volume {t : ℝ | (y : E) + t • e ∈ S} ≠ ∞ :=
    hvol ▸ hS.measure_lt_top.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hlt, ?_⟩
  rw [measureReal_def, hvol, ← integral_toReal hmeas (ae_lt_top' hmeas hlt)]
  rfl

/-- **Two-body line-slice overlap lower bound** (valid for ALL convex bodies `K, L` without any
nonempty-interior assumption): for every `u : E` and `0 ≤ t`,
`vol(K ∩ L) - t * min (K.projArea u) (L.projArea u) ≤ vol(K ∩ (t • u +ᵥ L))`. -/
theorem volume_real_inter_sub_mul_min_projArea_le (K L : ConvexBody E) (u : E)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((K : Set E) ∩ (L : Set E)) - t * min (K.projArea u) (L.projArea u) ≤
      volume.real ((K : Set E) ∩ (t • u +ᵥ (L : Set E))) := by
  by_cases hu : u = 0
  · subst hu; simp
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  set s : ℝ := t * ‖u‖
  have hs : 0 ≤ s := mul_nonneg ht hnorm_pos.le
  have htu : t • u = s • e := by
    dsimp [s, e]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  obtain ⟨hI1, hvol1⟩ :=
    volume_real_eq_integral_lineSection (K.isCompact.inter_right L.isClosed) he
  obtain ⟨hI2, hvol2⟩ :=
    volume_real_eq_integral_lineSection (K.isCompact.inter_right (L.isClosed.vadd (s • e))) he
  rw [htu, sub_le_iff_le_add, ← sub_le_iff_le_add', hvol1, hvol2, ← integral_sub hI1 hI2]
  have hPK_cpt : IsCompact (projShadow (K : Set E) e) := isCompact_projShadow K.isCompact e
  have hPL_cpt : IsCompact (projShadow (L : Set E) e) := isCompact_projShadow L.isCompact e
  have hPKL_cpt : IsCompact (projShadow (K : Set E) e ∩ projShadow (L : Set E) e) :=
    hPK_cpt.inter_right hPL_cpt.isClosed
  let g : (ℝ ∙ e)ᗮ → ℝ :=
    (projShadow (K : Set E) e ∩ projShadow (L : Set E) e).indicator (fun _ ↦ s)
  have hg_int : Integrable g volume :=
    (integrableOn_const hPKL_cpt.measure_lt_top.ne).integrable_indicator
      hPKL_cpt.isClosed.measurableSet
  have hle_int : ∫ y : (ℝ ∙ e)ᗮ,
      (volume.real {r : ℝ | (y : E) + r • e ∈ (K : Set E) ∩ (L : Set E)} -
        volume.real
          {r : ℝ | (y : E) + r • e ∈ (K : Set E) ∩ (s • e +ᵥ (L : Set E))}) ≤
      ∫ y : (ℝ ∙ e)ᗮ, g y := by
    refine integral_mono (hI1.sub hI2) hg_int fun y ↦ ?_
    dsimp only [g]
    by_cases hy : y ∈ projShadow (K : Set E) e ∩ projShadow (L : Set E) e
    · rw [indicator_of_mem hy, lineSection_inter_vadd]
      exact volume_real_inter_sub_inter_vadd_le
        (isCompact_lineSection K.isCompact he y) (convex_lineSection K.convex e y)
        (isCompact_lineSection L.isCompact he y) (convex_lineSection L.convex e y) hs
    · rw [indicator_of_notMem hy]
      have hempty : {r : ℝ | (y : E) + r • e ∈ (K : Set E) ∩ (L : Set E)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro r hr
        exact hy ⟨mem_projShadow_iff_exists_line.mpr ⟨r, hr.1⟩,
          mem_projShadow_iff_exists_line.mpr ⟨r, hr.2⟩⟩
      rw [hempty, measureReal_empty, zero_sub]
      exact neg_nonpos.mpr measureReal_nonneg
  have hint_g : ∫ y : (ℝ ∙ e)ᗮ, g y =
      s * volume.real (projShadow (K : Set E) e ∩ projShadow (L : Set E) e) := by
    dsimp only [g]
    rw [integral_indicator_const _ hPKL_cpt.isClosed.measurableSet, smul_eq_mul, mul_comm]
  have hspan : (ℝ ∙ e) = (ℝ ∙ u) :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hnorm_pos.ne')) u
  have hvol_min : volume.real (projShadow (K : Set E) e ∩ projShadow (L : Set E) e) ≤
      min (volume.real (projShadow (K : Set E) u)) (volume.real (projShadow (L : Set E) u)) := by
    rw [← volume_projShadow_congr_span hspan, ← volume_projShadow_congr_span hspan]
    exact le_min (measureReal_mono inter_subset_left hPK_cpt.measure_lt_top.ne)
      (measureReal_mono inter_subset_right hPL_cpt.measure_lt_top.ne)
  calc ∫ y : (ℝ ∙ e)ᗮ,
        (volume.real {r : ℝ | (y : E) + r • e ∈ (K : Set E) ∩ (L : Set E)} -
          volume.real
            {r : ℝ | (y : E) + r • e ∈ (K : Set E) ∩ (s • e +ᵥ (L : Set E))})
      ≤ s * volume.real (projShadow (K : Set E) e ∩ projShadow (L : Set E) e) :=
        hle_int.trans_eq hint_g
    _ ≤ s * min (volume.real (projShadow (K : Set E) u))
          (volume.real (projShadow (L : Set E) u)) := mul_le_mul_of_nonneg_left hvol_min hs
    _ = t * min (K.projArea u) (L.projArea u) := by
        rw [projArea_eq_norm_mul_projShadow, projArea_eq_norm_mul_projShadow,
          ← mul_min_of_nonneg _ _ hnorm_pos.le]
        dsimp [s]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma interior_projShadow_subset_projShadow_interior {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (e : E) :
    interior (projShadow (K : Set E) e) ⊆ projShadow (interior (K : Set E)) e := by
  intro y hy
  by_contra hy_not
  let L : Set E := {(y : E) + t • e | t : ℝ}
  have hL_conv : Convex ℝ L := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b _ _ hab
    refine ⟨a * s + b * t, ?_⟩
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    calc (y : E) + ((a * s) • e + (b * t) • e)
        = (a + b) • (y : E) + ((a * s) • e + (b * t) • e) := by rw [hab, one_smul]
      _ = a • (y : E) + (a * s) • e + (b • (y : E) + (b * t) • e) := by rw [add_smul]; abel
  have hdisj : Disjoint (interior (K : Set E)) L := by
    rw [Set.disjoint_left]
    rintro x hx ⟨t, rfl⟩
    exact hy_not (mem_projShadow_iff_exists_line.mpr ⟨t, hx⟩)
  obtain ⟨f, c, hf_int, hf_L⟩ :=
    geometric_hahn_banach_open K.convex.interior isOpen_interior hL_conv hdisj
  have hfe : f e = 0 := by
    by_contra hfe_ne
    have hval := hf_L _ ⟨(c - 1 - f (y : E)) / f e, rfl⟩
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfe_ne] at hval
    linarith
  obtain ⟨x₀, hx₀⟩ := hK
  have hfx₀ : f x₀ < c := hf_int x₀ hx₀
  have hfy : c ≤ f (y : E) := hf_L (y : E) ⟨0, by simp⟩
  have hf_le_c : ∀ z ∈ (K : Set E), f z ≤ c := fun z hz ↦
    closure_minimal (fun w hw ↦ (hf_int w hw).le) (isClosed_le f.continuous continuous_const)
      (by
        rw [K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩]
        exact subset_closure hz)
  have hf_proj : ∀ z : E, f ((ℝ ∙ e)ᗮ.starProjection z) = f z := by
    intro z
    have hdiff : z - (ℝ ∙ e)ᗮ.starProjection z ∈ ℝ ∙ e := by
      have hsub := (ℝ ∙ e)ᗮ.sub_starProjection_mem_orthogonal z
      rwa [Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
    conv_rhs => rw [show z = (ℝ ∙ e)ᗮ.starProjection z + t • e by rw [ht]; abel,
      map_add, map_smul, hfe, smul_zero, add_zero]
  have hf_shadow : ∀ w ∈ projShadow (K : Set E) e, f (w : E) ≤ c := by
    rintro w ⟨z, hz, hzw⟩
    rw [← hzw, hf_proj]; exact hf_le_c z hz
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let v : (ℝ ∙ e)ᗮ :=
    ⟨(ℝ ∙ e)ᗮ.starProjection ((y : E) - x₀), Submodule.starProjection_apply_mem _ _⟩
  have hfv : 0 < f (v : E) := by
    change 0 < f ((ℝ ∙ e)ᗮ.starProjection ((y : E) - x₀))
    rw [hf_proj, map_sub]; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hfv
  let w : (ℝ ∙ e)ᗮ := y + ((δ / 2) / ‖v‖) • v
  have hw_mem : w ∈ projShadow (K : Set E) e := hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hδ) hv_pos), div_mul_cancel₀ _ hv_pos.ne']
    linarith
  have hfw := hf_shadow w hw_mem
  have hfw_gt : c < f (w : E) := by
    change c < f ((y : E) + ((δ / 2) / ‖v‖) • (v : E))
    rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_pos (div_pos (half_pos hδ) hv_pos) hfv]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma volume_real_lineSection_pos_of_mem_projShadow_interior {K : ConvexBody E}
    {e : E} (he : ‖e‖ = 1) {y : (ℝ ∙ e)ᗮ}
    (hy : y ∈ projShadow (interior (K : Set E)) e) :
    0 < volume.real {t : ℝ | (y : E) + t • e ∈ (K : Set E)} := by
  obtain ⟨t₀, ht₀⟩ := mem_projShadow_iff_exists_line.mp hy
  have hU_open : IsOpen {t : ℝ | (y : E) + t • e ∈ interior (K : Set E)} :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hsub : {t : ℝ | (y : E) + t • e ∈ interior (K : Set E)} ⊆
      {t : ℝ | (y : E) + t • e ∈ (K : Set E)} := fun _ ht ↦
    interior_subset (s := (K : Set E)) ht
  have hpos : 0 < volume {t : ℝ | (y : E) + t • e ∈ (K : Set E)} :=
    (hU_open.measure_pos volume ⟨t₀, ht₀⟩).trans_le (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (isCompact_lineSection K.isCompact he y).measure_lt_top.ne

/-- **Cauchy's right-derivative formula** for self-overlap volumes: for a convex body
`K : ConvexBody E` with nonempty interior and any direction `u : E`,
`t ↦ volume.real (K ∩ (t • u +ᵥ K))` has right derivative `-K.projArea u` at `0`. -/
theorem hasDerivWithinAt_volume_real_inter_vadd (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    HasDerivWithinAt (fun t : ℝ ↦ volume.real ((K : Set E) ∩ (t • u +ᵥ (K : Set E))))
      (-K.projArea u) (Ici 0) 0 := by
  by_cases hu : u = 0
  · subst hu
    simpa using hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (volume.real (K : Set E))
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  have hu_eq : ‖u‖ • e = u := smul_inv_smul₀ hnorm_pos.ne' u
  have hspan : (ℝ ∙ e) = (ℝ ∙ u) :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hnorm_pos.ne')) u
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) by ext t; simp]
  let P : Set (ℝ ∙ e)ᗮ := projShadow (K : Set E) e
  have hP_cpt : IsCompact P := isCompact_projShadow K.isCompact e
  let L : (ℝ ∙ e)ᗮ → ℝ :=
    fun y ↦ volume.real {r : ℝ | (y : E) + r • e ∈ (K : Set E)}
  obtain ⟨hL_int, hvolK⟩ := volume_real_eq_integral_lineSection K.isCompact he
  let F : ℝ → (ℝ ∙ e)ᗮ → ℝ := fun t y ↦ -min (L y / t) ‖u‖
  let f : (ℝ ∙ e)ᗮ → ℝ := P.indicator (fun _ ↦ -‖u‖)
  let bound : (ℝ ∙ e)ᗮ → ℝ := P.indicator (fun _ ↦ ‖u‖)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hP_cpt.measure_lt_top.ne).integrable_indicator
      hP_cpt.isClosed.measurableSet
  have hF_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (((hL_int.div_const t).aestronglyMeasurable).inf aestronglyMeasurable_const).neg
  have hF_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ‖F t y‖ ≤ bound y := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine Eventually.of_forall fun y ↦ ?_
    have hmin_nonneg : 0 ≤ min (L y / t) ‖u‖ :=
      le_min (div_nonneg measureReal_nonneg ht.le) hnorm_pos.le
    dsimp only [F, bound]
    rw [norm_neg, Real.norm_of_nonneg hmin_nonneg]
    by_cases hy : y ∈ P
    · rw [indicator_of_mem hy]; exact min_le_right _ _
    · rw [indicator_of_notMem hy,
        show L y = 0 by dsimp only [L]; rw [lineSection_eq_empty_of_notMem_projShadow hy,
          measureReal_empty],
        zero_div, min_eq_left hnorm_pos.le]
  have hF_tendsto :
      ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, Tendsto (fun t ↦ F t y) (𝓝[>] 0) (𝓝 (f y)) := by
    have hfront : volume (frontier P) = 0 := (convex_projShadow K.convex e).addHaar_frontier volume
    refine mem_of_superset (compl_mem_ae_iff.mpr hfront) fun y hy_nf ↦ ?_
    by_cases hyP : y ∈ P
    · have hy_int : y ∈ interior P := by_contra fun hni ↦ hy_nf ⟨subset_closure hyP, hni⟩
      have hLy_pos : 0 < L y := volume_real_lineSection_pos_of_mem_projShadow_interior he
        (interior_projShadow_subset_projShadow_interior hK e hy_int)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos hLy_pos hnorm_pos)] with t ht
      dsimp only [F, f]
      rw [indicator_of_mem hyP, min_eq_right ((le_div_iff₀ ht.1).mpr
        (by linarith [(lt_div_iff₀ hnorm_pos).mp ht.2]))]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [F, f]
      rw [indicator_of_notMem hyP,
        show L y = 0 by dsimp only [L]; rw [lineSection_eq_empty_of_notMem_projShadow hyP,
          measureReal_empty],
        zero_div, min_eq_left hnorm_pos.le, neg_zero]
  have hdom := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int
    hF_tendsto
  have hint_f : ∫ y : (ℝ ∙ e)ᗮ, f y = -K.projArea u := by
    dsimp only [f]
    rw [integral_indicator_const _ hP_cpt.isClosed.measurableSet, smul_eq_mul,
      projArea_eq_norm_mul_projShadow, ← volume_projShadow_congr_span hspan]
    ring
  rw [hint_f] at hdom
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, sub_zero, zero_smul, zero_vadd, inter_self,
    show t • u = (t * ‖u‖) • e by rw [mul_smul, hu_eq]]
  have hKt_cpt : IsCompact ((K : Set E) ∩ ((t * ‖u‖) • e +ᵥ (K : Set E))) :=
    K.isCompact.inter_right (K.isClosed.vadd ((t * ‖u‖) • e))
  obtain ⟨hIt_int, hvolKt⟩ := volume_real_eq_integral_lineSection hKt_cpt he
  rw [hvolKt, hvolK, ← integral_sub hIt_int hL_int, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [F]
  have hsec := volume_real_sub_inter_vadd_eq_min (isCompact_lineSection K.isCompact he y)
    (convex_lineSection K.convex e y) (mul_nonneg ht.le hnorm_pos.le)
  have hsub : volume.real
        {r : ℝ | (y : E) + r • e ∈ (K : Set E) ∩ ((t * ‖u‖) • e +ᵥ (K : Set E))} -
      volume.real {r : ℝ | (y : E) + r • e ∈ (K : Set E)} = -min (L y) (t * ‖u‖) := by
    rw [lineSection_inter_vadd]; dsimp only [L]; linarith
  rw [hsub, neg_div]
  congr 1
  rcases le_total (L y) (t * ‖u‖) with hle | hle
  · rw [min_eq_left hle, min_eq_left ((div_le_iff₀ ht).mpr (by linarith))]
  · rw [min_eq_right hle, mul_div_cancel_left₀ ‖u‖ ht.ne',
      min_eq_right ((le_div_iff₀ ht).mpr (by linarith))]

end OverlapAndCauchy

/-! ### Sublinearity of `projArea` and the polar projection body `Π*(K)` -/

section PolarProjectionBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma concaveOn_selfOverlap_rpow (K : ConvexBody E) :
    ConcaveOn ℝ ((K : Set E) - (K : Set E))
      (fun y : E ↦
        volume.real ((K : Set E) ∩ (y +ᵥ (K : Set E))) ^ (finrank ℝ E : ℝ)⁻¹) := by
  let S : Set (E × E) := {p : E × E | p.2 ∈ (K : Set E) ∧ p.2 - p.1 ∈ (K : Set E)}
  have hS_conv : Convex ℝ S := by
    rintro ⟨y₁, x₁⟩ ⟨hx₁, hxy₁⟩ ⟨y₂, x₂⟩ ⟨hx₂, hxy₂⟩ a b ha hb hab
    refine ⟨K.convex hx₁ hx₂ ha hb hab, ?_⟩
    change (a • x₁ + b • x₂) - (a • y₁ + b • y₂) ∈ (K : Set E)
    have hdiff : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) =
        a • (x₁ - y₁) + b • (x₂ - y₂) := by rw [smul_sub, smul_sub]; abel
    rw [hdiff]
    exact K.convex hxy₁ hxy₂ ha hb hab
  have hfib (y : E) : Prod.mk y ⁻¹' S = (K : Set E) ∩ (y +ᵥ (K : Set E)) := by
    ext x
    simp only [S, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    exact and_congr_right fun _ ↦ by rw [sub_eq_add_neg, add_comm]
  have hfst : Prod.fst '' S = (K : Set E) - (K : Set E) := by
    ext y
    exact ⟨fun ⟨⟨y', x⟩, ⟨hx, hxy⟩, h⟩ ↦
        h ▸ ⟨x, hx, x - y', hxy, sub_sub_cancel x y'⟩,
      fun ⟨x, hx, z, hz, h⟩ ↦ h ▸ ⟨(x - z, x), ⟨hx, by simpa using hz⟩, rfl⟩⟩
  have hfin (y : E) : volume (Prod.mk y ⁻¹' S) ≠ ∞ := by
    rw [hfib y]; exact (K.isCompact.inter_right (K.isClosed.vadd y)).measure_lt_top.ne
  have hconc := hS_conv.concaveOn_volume_real_preimage_prodMk_rpow hfin
  rw [hfst] at hconc
  exact hconc.congr fun y _ ↦ by dsimp only; rw [hfib y]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma zero_mem_interior_sub_self {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    (0 : E) ∈ interior ((K : Set E) - (K : Set E)) := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hopen : IsOpen (interior (K : Set E) - {x₀}) := by
    have heq : interior (K : Set E) - {x₀} = (-x₀) +ᵥ interior (K : Set E) := by
      ext z
      simp only [Set.mem_sub, mem_singleton_iff, mem_vadd_set_iff_neg_vadd_mem, neg_neg,
        vadd_eq_add]
      exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by subst hb; convert ha using 1; rw [← hab]; abel,
        fun hz ↦ ⟨x₀ + z, hz, x₀, rfl, by abel⟩⟩
    rw [heq]; exact isOpen_interior.vadd (-x₀)
  exact interior_maximal (sub_subset_sub interior_subset (singleton_subset_iff.mpr
    (interior_subset hx₀))) hopen ⟨x₀, hx₀, x₀, rfl, sub_self x₀⟩

/-- **Subadditivity of `ConvexBody.projArea`**: for any convex body `K : ConvexBody E` with
nonempty interior, `K.projArea (u + v) ≤ K.projArea u + K.projArea v`. -/
theorem projArea_add_le (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) (u v : E) :
    K.projArea (u + v) ≤ K.projArea u + K.projArea v := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    rw [Subsingleton.elim (u + v) 0, Subsingleton.elim u 0, Subsingleton.elim v 0]; simp
  have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hvol_pos : 0 < volume.real (K : Set E) :=
    ENNReal.toReal_pos (K.convex.addHaar_pos_iff_interior_nonempty.mpr hK).ne'
      K.isCompact.measure_lt_top.ne
  let S : Set E := (K : Set E) - (K : Set E)
  let φ : E → ℝ :=
    fun y ↦ -(volume.real ((K : Set E) ∩ (y +ᵥ (K : Set E))) ^ (finrank ℝ E : ℝ)⁻¹)
  have hφ_conv : ConvexOn ℝ S φ := (concaveOn_selfOverlap_rpow K).neg
  have h0_int : (0 : E) ∈ interior S := zero_mem_interior_sub_self hK
  have hrad := TauCeti.radially_internal_of_mem_interior h0_int
  have hright_eq : ∀ w : E,
      TauCeti.rightDirDerivOn φ S 0 w =
        (finrank ℝ E : ℝ)⁻¹ * (volume.real (K : Set E)) ^ ((finrank ℝ E : ℝ)⁻¹ - 1) *
          K.projArea w := by
    intro w
    obtain ⟨δ, hδ, hmem⟩ := hrad w
    have hseg :
        ∃ δ' : ℝ, 0 < δ' ∧ (0 : E) - δ' • w ∈ S ∧ (0 : E) + δ' • w ∈ S :=
      ⟨δ, hδ,
        by simpa [sub_eq_add_neg, neg_smul] using hmem (-δ) (by rw [abs_neg, abs_of_pos hδ]),
        hmem δ (by rw [abs_of_pos hδ])⟩
    have hlim1 := TauCeti.tendsto_rightDirDerivOn hφ_conv (interior_subset h0_int) hseg
    have hvol0 : volume.real ((K : Set E) ∩ ((0 : ℝ) • w +ᵥ (K : Set E))) =
        volume.real (K : Set E) := by simp
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (finrank ℝ E : ℝ)⁻¹)
        ((finrank ℝ E : ℝ)⁻¹ * (volume.real (K : Set E)) ^ ((finrank ℝ E : ℝ)⁻¹ - 1))
        (volume.real ((K : Set E) ∩ ((0 : ℝ) • w +ᵥ (K : Set E)))) := by
      rw [hvol0]
      exact Real.hasDerivAt_rpow_const (Or.inl hvol_pos.ne')
    have hd_comp : HasDerivWithinAt (fun t : ℝ ↦ φ (t • w))
        ((finrank ℝ E : ℝ)⁻¹ * (volume.real (K : Set E)) ^ ((finrank ℝ E : ℝ)⁻¹ - 1) *
          K.projArea w) (Ici 0) 0 := by
      have h1 :=
        (hd_rpow.comp_hasDerivWithinAt (0 : ℝ)
          (hasDerivWithinAt_volume_real_inter_vadd K hK w)).neg
      convert h1 using 1
      · rfl
      · ring
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) by ext t; simp] at hd_comp
    have hlim2 : Tendsto (fun t : ℝ ↦ (φ ((0 : E) + t • w) - φ 0) / t) (𝓝[>] 0)
        (𝓝 ((finrank ℝ E : ℝ)⁻¹ *
          (volume.real (K : Set E)) ^ ((finrank ℝ E : ℝ)⁻¹ - 1) * K.projArea w)) :=
      hd_comp.congr' (Eventually.of_forall fun t ↦ by simp [slope_def_field])
    exact tendsto_nhds_unique hlim1 hlim2
  have hsubadd := TauCeti.rightDirDerivOn_add_le hφ_conv hrad u v
  rw [hright_eq (u + v), hright_eq u, hright_eq v, ← mul_add] at hsubadd
  exact le_of_mul_le_mul_left hsubadd
    (mul_pos (inv_pos.mpr hn_pos) (Real.rpow_pos_of_pos hvol_pos _))

/-- Continuity of `ConvexBody.projArea` on `E` for any convex body `K` with nonempty interior. -/
theorem continuous_projArea (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    Continuous K.projArea := by
  obtain ⟨R, hR_pos, hKR⟩ := K.isBounded.exists_pos_norm_le
  have hKR' : (K : Set E) ⊆ Metric.closedBall (0 : E) R :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr (hKR x hx)
  set C : ℝ := R ^ (finrank ℝ E - 1) *
    (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))
  have hC_nonneg : 0 ≤ C := mul_nonneg (pow_nonneg hR_pos.le _)
    (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le)
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk C hC_nonneg) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := K.projArea_add_le hK (x - y) y
    rw [sub_add_cancel] at h1
    have h2 : K.projArea (x - y) ≤ ‖x - y‖ * C := projArea_le_norm_mul hR_pos.le hKR' (x - y)
    linarith
  · have h1 := K.projArea_add_le hK (y - x) x
    rw [sub_add_cancel] at h1
    have h2 : K.projArea (y - x) ≤ ‖y - x‖ * C := projArea_le_norm_mul hR_pos.le hKR' (y - x)
    rw [norm_sub_rev] at h2
    linarith

/-- The unit sublevel set `{x : E | K.projArea x ≤ 1}` of `ConvexBody.projArea` is convex whenever
`K` has nonempty interior. -/
theorem convex_setOf_projArea_le_one (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    Convex ℝ {x : E | K.projArea x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  change K.projArea (a • x + b • y) ≤ 1
  calc K.projArea (a • x + b • y)
      ≤ K.projArea (a • x) + K.projArea (b • y) := K.projArea_add_le hK _ _
    _ = a * K.projArea x + b * K.projArea y := by
        rw [K.projArea_smul, K.projArea_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- The unit sublevel set `{x : E | K.projArea x ≤ 1}` of `ConvexBody.projArea` is compact
whenever `K` has nonempty interior. -/
theorem isCompact_setOf_projArea_le_one (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    IsCompact {x : E | K.projArea x ≤ 1} := by
  have hclosed : IsClosed {x : E | K.projArea x ≤ 1} :=
    isClosed_le (K.continuous_projArea hK) continuous_const
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hcb : Metric.closedBall x₀ (r / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  set c : ℝ := (r / 2) ^ (finrank ℝ E - 1) *
    (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))
  have hc_pos : 0 < c := mul_pos (pow_pos (half_pos hr_pos) _)
    (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity)))
  have hsub : {x : E | K.projArea x ≤ 1} ⊆ Metric.closedBall (0 : E) c⁻¹ := by
    intro x hx
    rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ hc_pos]
    obtain ⟨R, hR_pos, hKR⟩ := K.isBounded.exists_pos_norm_le
    exact (projArea_bounds_of_closedBall_subset_of_subset_closedBall (half_pos hr_pos).le hR_pos.le
      hcb (fun z hz ↦ mem_closedBall_zero_iff.mpr (hKR z hz)) x).1.trans hx
  exact (isCompact_closedBall (0 : E) c⁻¹).of_isClosed_subset hclosed hsub

/-- The **polar projection body** `Π*(K) = {x : E | K.projArea x ≤ 1}` of a convex body
`K : ConvexBody E` with nonempty interior, bundled as a `ConvexBody E`. -/
def polarProjectionBody (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    ConvexBody E where
  carrier := {x : E | K.projArea x ≤ 1}
  convex' := convex_setOf_projArea_le_one K hK
  isCompact' := isCompact_setOf_projArea_le_one K hK
  nonempty' := ⟨0, by simp⟩

/-- Definitional unfolding of `ConvexBody.polarProjectionBody`. -/
theorem polarProjectionBody_def (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    K.polarProjectionBody hK = ⟨{x : E | K.projArea x ≤ 1},
      convex_setOf_projArea_le_one K hK,
      isCompact_setOf_projArea_le_one K hK,
      ⟨0, by simp⟩⟩ := (rfl)

/-- The underlying set of `K.polarProjectionBody hK` is `{x : E | K.projArea x ≤ 1}`. -/
@[simp, grind =]
theorem coe_polarProjectionBody (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (K.polarProjectionBody hK : Set E) = {x : E | K.projArea x ≤ 1} := (rfl)

/-- Membership criterion for `ConvexBody.polarProjectionBody`:
`x ∈ K.polarProjectionBody hK` if and only if `K.projArea x ≤ 1`. -/
@[simp, grind =]
theorem mem_polarProjectionBody {K : ConvexBody E} {hK : (interior (K : Set E)).Nonempty} {x : E} :
    x ∈ K.polarProjectionBody hK ↔ K.projArea x ≤ 1 := Iff.rfl

/-- The origin `0` lies in the interior of the polar projection body `K.polarProjectionBody hK`. -/
theorem zero_mem_interior_polarProjectionBody (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (0 : E) ∈ interior (K.polarProjectionBody hK : Set E) := by
  have hopen : IsOpen {x : E | K.projArea x < 1} :=
    isOpen_lt (K.continuous_projArea hK) continuous_const
  have hsub : {x : E | K.projArea x < 1} ⊆ (K.polarProjectionBody hK : Set E) := fun x hx ↦
    (mem_polarProjectionBody.mpr (le_of_lt hx))
  exact interior_maximal hsub hopen (by simp : K.projArea 0 < 1)

/-- The Minkowski gauge of the polar projection body `K.polarProjectionBody hK` equals
`K.projArea`. -/
theorem gauge_polarProjectionBody_eq_projArea (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (x : E) :
    gauge (K.polarProjectionBody hK : Set E) x = K.projArea x := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := K.projArea x + ε
    have ht : 0 < t := add_pos_of_nonneg_of_pos (K.projArea_nonneg x) hε
    rw [ConvexBody.gauge_le_iff_mem_smul (K.zero_mem_interior_polarProjectionBody hK) ht,
      mem_smul_set_iff_inv_smul_mem₀ ht.ne', coe_polarProjectionBody, mem_ofPred_eq,
      K.projArea_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := gauge (K.polarProjectionBody hK : Set E) x + ε
    have ht : 0 < t := add_pos_of_nonneg_of_pos (gauge_nonneg x) hε
    have hmem : x ∈ t • (K.polarProjectionBody hK : Set E) :=
      (ConvexBody.gauge_le_iff_mem_smul (K.zero_mem_interior_polarProjectionBody hK) ht).mp
        (by linarith)
    rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', coe_polarProjectionBody, mem_ofPred_eq,
      K.projArea_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one] at hmem
    exact hmem

/-- Polar projection bodies are invariant under central reflection `(-1 : ℝ) • K`. -/
theorem polarProjectionBody_neg (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    ((-1 : ℝ) • K).polarProjectionBody (by
      obtain ⟨x, hx⟩ := hK
      refine ⟨-x, ?_⟩
      rw [coe_smul, interior_smul₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      exact ⟨x, hx, by simp⟩) = K.polarProjectionBody hK := by
  ext x
  simp [projArea_neg_one_smul]

/-- Scaling a convex body by `c ≠ 0` scales its polar projection body by
`|c|⁻¹ ^ (finrank ℝ E - 1)`. -/
theorem polarProjectionBody_smul (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    {c : ℝ} (hc : c ≠ 0) :
    (c • K).polarProjectionBody (by
      obtain ⟨x, hx⟩ := hK
      refine ⟨c • x, ?_⟩
      rw [coe_smul, interior_smul₀ hc]
      exact smul_mem_smul_set hx) =
      (|c|⁻¹ ^ (finrank ℝ E - 1)) • K.polarProjectionBody hK := by
  have hpos : 0 < |c| ^ (finrank ℝ E - 1) := pow_pos (abs_pos.mpr hc) _
  have hinv : |c|⁻¹ ^ (finrank ℝ E - 1) = (|c| ^ (finrank ℝ E - 1))⁻¹ := inv_pow |c| _
  ext x
  rw [coe_smul, mem_smul_set_iff_inv_smul_mem₀
      (pow_ne_zero _ (inv_ne_zero (abs_ne_zero.mpr hc))),
    SetLike.mem_coe, SetLike.mem_coe, mem_polarProjectionBody, mem_polarProjectionBody,
    projArea_smul_left, hinv, inv_inv, projArea_smul, abs_of_pos hpos]

end PolarProjectionBody

/-! ### Nontrivial two-dimensional witnesses and sharpness counterexamples -/

section Witnesses

/-- In `EuclideanSpace ℝ (Fin 2)`, the projection area of the closed unit ball along any vector
`u` equals `2 * ‖u‖`. -/
theorem projArea_unitBall_euclideanFinTwo (u : EuclideanSpace ℝ (Fin 2)) :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).projArea u = 2 * ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [projArea_eq_norm_mul_projShadow, coe_closedBall, projShadow_closedBall]
    have hdim : finrank ℝ (ℝ ∙ u)ᗮ = 1 := by
      rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu,
        finrank_euclideanSpace_fin]
    rw [TauCeti.volume_real_closedBall_of_finrank_eq_one hdim _ zero_le_one]
    ring

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the polar projection body of the closed unit
ball `closedBall 0 1` is the closed ball `closedBall 0 (1 / 2)`. -/
theorem polarProjectionBody_unitBall_euclideanFinTwo :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).polarProjectionBody (by
        refine ⟨0, ?_⟩
        rw [coe_closedBall]
        exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)) =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 1 / 2) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_polarProjectionBody, projArea_unitBall_euclideanFinTwo,
    mem_closedBall, dist_zero_right]
  constructor <;> intro h <;> linarith

private lemma unitSegmentEuclideanFinTwo_props :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0} ∧
      IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0} ∧
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0}.Nonempty := by
  let f : Fin 2 → Set ℝ := ![Icc (-1 : ℝ) 1, Icc (0 : ℝ) 0]
  have hS : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0} =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm '' (univ.pi f) := by
    ext x
    refine ⟨fun hx ↦ ⟨x, fun i _ ↦ ?_, by simp⟩,
      fun ⟨y, hy, hxy⟩ ↦
        hxy ▸ ⟨hy 0 trivial, le_antisymm (hy 1 trivial).2 (hy 1 trivial).1⟩⟩
    fin_cases i
    · exact hx.1
    · exact ⟨hx.2.ge, hx.2.le⟩
  refine ⟨?_, ?_, ⟨0, ⟨⟨by norm_num, by norm_num⟩, rfl⟩⟩⟩
  · rw [hS]
    exact (convex_pi fun i _ ↦ by fin_cases i <;> exact convex_Icc _ _).linear_image _
  · rw [hS]
    exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- The degenerate unit segment `[-1, 1] × {0}` in `EuclideanSpace ℝ (Fin 2)`, bundled as a
`ConvexBody` with empty interior. -/
def unitSegmentEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0}
  convex' := unitSegmentEuclideanFinTwo_props.1
  isCompact' := unitSegmentEuclideanFinTwo_props.2.1
  nonempty' := unitSegmentEuclideanFinTwo_props.2.2

/-- The underlying set of `ConvexBody.unitSegmentEuclideanFinTwo`. -/
@[simp, grind =]
theorem coe_unitSegmentEuclideanFinTwo :
    (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0} := (rfl)

/-- Membership criterion for `ConvexBody.unitSegmentEuclideanFinTwo`. -/
@[simp, grind =]
theorem mem_unitSegmentEuclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSegmentEuclideanFinTwo ↔ x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 = 0 := Iff.rfl

/-- Sharpness witness 1: the degenerate segment `[-1, 1] × {0} ⊆ ℝ²` has empty interior and
unbounded sublevel set `{x | projArea x ≤ 1}`, because `projArea` vanishes along the horizontal
axis `ℝ ∙ e₀`. -/
theorem not_isBounded_setOf_projArea_le_one_unitSegmentEuclideanFinTwo :
    interior (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
      ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) |
        unitSegmentEuclideanFinTwo.projArea x ≤ 1} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm ▸ one_ne_zero)
  have hproj_e₀ : unitSegmentEuclideanFinTwo.projArea e₀ = 0 := by
    rw [projArea_eq_norm_mul_projShadow]
    have hsub : projShadow (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) e₀ ⊆
        {(0 : (ℝ ∙ e₀)ᗮ)} := by
      rintro y ⟨x, hx, hxy⟩
      rw [mem_singleton_iff]
      apply Subtype.ext
      have hx_span : x ∈ ℝ ∙ e₀ := by
        rw [Submodule.mem_span_singleton]
        refine ⟨x 0, ?_⟩
        ext i
        fin_cases i
        · simp [e₀]
        · simpa [e₀, PiLp.single_apply] using hx.2.symm
      have h0 : (ℝ ∙ e₀)ᗮ.starProjection x = 0 := by
        rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr hx_span, sub_self]
      rw [← hxy, h0]; rfl
    have hvol0 : volume (projShadow (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))
        e₀) = 0 := by
      refine measure_mono_null hsub ?_
      have hdim : finrank ℝ (ℝ ∙ e₀)ᗮ = 1 := by
        rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he₀_ne,
          finrank_euclideanSpace_fin]
      have : Nontrivial (ℝ ∙ e₀)ᗮ :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ (ℝ ∙ e₀)ᗮ)
      exact measure_singleton 0
    rw [measureReal_def, hvol0, ENNReal.toReal_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let z : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • EuclideanSpace.single 1 1
    have hz_ball : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr),
        PiLp.norm_single, norm_one, mul_one]
      linarith
    have h1 : z 1 = 0 := (hball hz_ball).2
    have hx1 : x 1 = 0 := (interior_subset hx).2
    simp only [z, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, smul_eq_mul, mul_one, hx1, zero_add] at h1
    linarith
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    have hw_mem : (|R| + 1) • e₀ ∈ {x : EuclideanSpace ℝ (Fin 2) |
        unitSegmentEuclideanFinTwo.projArea x ≤ 1} := by
      change unitSegmentEuclideanFinTwo.projArea ((|R| + 1) • e₀) ≤ 1
      rw [unitSegmentEuclideanFinTwo.projArea_smul, hproj_e₀, mul_zero]
      exact zero_le_one
    have hw_norm := mem_closedBall_zero_iff.mp (hR hw_mem)
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at hw_norm
    linarith [le_abs_self R]

/-- Sharpness witness 2: for the empty-interior segment `[-1, 1] × {0} ⊆ ℝ²` along the normal
direction `e₁ = (0, 1)`, Cauchy's right-derivative formula fails because the self-overlap volume
is identically `0` while `projArea e₁ = 2 > 0`. -/
theorem not_hasDerivWithinAt_volume_real_inter_vadd_unitSegmentEuclideanFinTwo :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    unitSegmentEuclideanFinTwo.projArea e₁ = 2 ∧
      ¬ HasDerivWithinAt
          (fun t : ℝ ↦
            volume.real ((unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∩
              (t • e₁ +ᵥ (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))))))
          (-unitSegmentEuclideanFinTwo.projArea e₁) (Ici 0) 0 := by
  intro e₁
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (he₁_norm ▸ one_ne_zero)
  have hproj_e₁ : unitSegmentEuclideanFinTwo.projArea e₁ = 2 := by
    rw [projArea_eq_norm_mul_projShadow, he₁_norm, one_mul]
    have hshadow : projShadow (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) e₁ =
        Metric.closedBall (0 : (ℝ ∙ e₁)ᗮ) 1 := by
      ext y
      rw [mem_projShadow_iff, mem_closedBall_zero_iff]
      have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
        have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
        simpa [e₁, EuclideanSpace.inner_single_left] using horth
      have hnorm_y : ‖y‖ = |(y : EuclideanSpace ℝ (Fin 2)) 0| := by
        have hsq : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
            ((y : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hy1, Real.norm_eq_abs, sq_abs,
            norm_zero, zero_pow two_ne_zero, add_zero]
        have := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hx_orth : x ∈ (ℝ ∙ e₁)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          simpa [e₁, EuclideanSpace.inner_single_left] using hx.2
        rw [Submodule.starProjection_eq_self_iff.mpr hx_orth] at hxy
        rw [hnorm_y, ← hxy]
        exact abs_le.mpr hx.1
      · intro hy_le
        exact ⟨(y : EuclideanSpace ℝ (Fin 2)), ⟨abs_le.mp (hnorm_y ▸ hy_le), hy1⟩,
          Submodule.starProjection_eq_self_iff.mpr y.property⟩
    have hdim : finrank ℝ (ℝ ∙ e₁)ᗮ = 1 := by
      rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he₁_ne,
        finrank_euclideanSpace_fin]
    rw [hshadow, TauCeti.volume_real_closedBall_of_finrank_eq_one hdim 0 zero_le_one, mul_one]
  refine ⟨hproj_e₁, fun hd ↦ ?_⟩
  have hzero : (fun t : ℝ ↦ volume.real
      ((unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (t • e₁ +ᵥ (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))))) =
      fun _ ↦ 0 := by
    ext t
    have hvol0 : volume (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      unitSegmentEuclideanFinTwo.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr
        not_isBounded_setOf_projArea_le_one_unitSegmentEuclideanFinTwo.1
    have hsub0 : volume ((unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (t • e₁ +ᵥ (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))))) = 0 :=
      measure_mono_null inter_subset_left hvol0
    rw [measureReal_def, hsub0, ENNReal.toReal_zero]
  rw [hzero] at hd
  have h1 := hd.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
  have h2 := (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).derivWithin
    (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
  linarith

end Witnesses

end ConvexBody

end

end
