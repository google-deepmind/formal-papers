module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kissing Spherical Cap Packings, Edge Energy, and Planar Skewness on the Unit Two-Sphere

This module develops kissing spherical cap packings of simple graphs on the unit two-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, proves the unconditional surface-area and squared
chordal-radius packing bound via three-dimensional radial spherical sectors in the unit ball, bounds
the Euclidean Dirichlet edge energy of kissing cap centers in terms of maximum vertex degree and
spanning subgraph edge excess, defines planar skewness (`SimpleGraph.planarSkewness`) relative to
canonical topological planarity (`SimpleGraph.IsTopologicallyPlanar`), formulates the centered
Koebe–Andreev–Thurston spherical cap packing property as a (under standard Lean axioms) `Prop`, and
constructs explicit
centered kissing cap packings for all two-vertex simple graphs and for the triangle graph
`completeGraph (Fin 3)` alongside non-vacuity and Kuratowski non-planarity separation witnesses.

## Main declarations

* `Metric.sphericalCapArea`, `Metric.sphericalCapArea_def`, `Metric.sphericalCapArea_zero`,
  `Metric.sphericalCapArea_two`, `Metric.sphericalCapArea_neg`, `Metric.sphericalCapArea_nonneg`,
  `Metric.sphericalCapArea_pos`: surface area `π * r ^ 2` of a spherical cap of chordal radius
  `r ∈ [0, 2]` on `S²`.
* `Metric.sphericalSector`, `Metric.sphericalSector_def`, `Metric.mem_sphericalSector`,
  `Metric.isOpen_sphericalSector`, `Metric.measurableSet_sphericalSector`,
  `Metric.disjoint_sphericalSector_of_disjoint_openSphericalCap`,
  `Metric.volume_sphericalSector_eq_of_mem_sphere`,
  `Metric.volume_sphericalSector_of_mem_Icc`,
  `Metric.volume_sphericalSector_one_sub_sq_div_two`: open three-dimensional radial spherical
  sectors over `Metric.openSphericalCap` and their exact Lebesgue volume `(2 / 3) * π * (1 - t)`.
* `Metric.sum_sq_radius_le_four_of_pairwise_disjoint`,
  `Metric.sum_sphericalCapArea_le_four_mul_pi_of_pairwise_disjoint`: unconditional cap packing
  bounds `∑ x, radius x ^ 2 ≤ 4` and `∑ x, sphericalCapArea (radius x) ≤ 4 * π` for finite
  families of pairwise disjoint open spherical caps on `S²`.
* `SimpleGraph.KissingCapPacking`, `SimpleGraph.CenteredKissingCapPacking`,
  `SimpleGraph.AdmitsKissingCapPacking`, `SimpleGraph.AdmitsCenteredKissingCapPacking`: kissing
  spherical cap packings and boundary-centered kissing cap packings of `G : SimpleGraph V` on `S²`.
* `SimpleGraph.sym2NormSubSq`, `SimpleGraph.KissingCapPacking.sum_sq_radius_le_four`,
  `SimpleGraph.KissingCapPacking.norm_sub_sq_le_two_mul_add_sq`,
  `SimpleGraph.KissingCapPacking.norm_sub_sq_le_four`,
  `SimpleGraph.KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul`,
  `SimpleGraph.KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul_of_nonneg`,
  `SimpleGraph.KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul`,
  `SimpleGraph.KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_of_nonneg`,
  `SimpleGraph.KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul_add_four_mul`,
  `SimpleGraph.KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul_add_four_mul_of_nonneg`,
  `SimpleGraph.KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul`,
  `SimpleGraph.KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul_of_nonneg`:
  unconditional squared-radius, adjacent/general chordal-distance, and `8 * Δ` / `8 * Δ + 4 * X`
  Dirichlet edge-energy bounds (both `ℕ`-parameter and `ℝ`-parameter forms).
* `SimpleGraph.planarSkewness`, `SimpleGraph.exists_isTopologicallyPlanar_le_of_planarSkewness_le`,
  `SimpleGraph.planarSkewness_eq_zero_iff_isTopologicallyPlanar`,
  `SimpleGraph.planarSkewness_le_of_le_isTopologicallyPlanar`,
  `SimpleGraph.KoebeAndreevThurstonCapPacking`: planar skewness (minimum edge deletion to achieve
  `SimpleGraph.IsTopologicallyPlanar`) and the centered Koebe–Andreev–Thurston cap-packing
  predicate, together with conditional edge-energy corollaries.
* `SimpleGraph.admitsCenteredKissingCapPacking_of_card_eq_two`,
  `SimpleGraph.centeredKissingCapPackingCompleteGraphFinThree`,
  `SimpleGraph.admitsCenteredKissingCapPacking_completeGraph_fin_three`,
  `SimpleGraph.planarSkewness_completeGraph_fin5_pos`: concrete unconditional centered packings on
  two-vertex graphs and `K₃`, plus positive/negative separation witnesses (`K₂`, `K₃`, `K₅`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open MeasureTheory Metric Set

/-! ### 1. Spherical Cap Surface Area and 3D Radial Sector Volume Packing Bound -/

namespace Metric

/-- The surface area `π * r ^ 2` of a spherical cap of chordal radius `r` on the unit two-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
noncomputable def sphericalCapArea (r : ℝ) : ℝ :=
  Real.pi * r ^ 2

/-- Definitional unfolding of `Metric.sphericalCapArea`. -/
theorem sphericalCapArea_def (r : ℝ) :
    sphericalCapArea r = Real.pi * r ^ 2 :=
  (rfl)

/-- At chordal radius `0`, `Metric.sphericalCapArea` vanishes. -/
@[simp, grind =]
theorem sphericalCapArea_zero : sphericalCapArea 0 = 0 := by
  simp [sphericalCapArea]

/-- At chordal radius `2` (the full unit-sphere diameter), `Metric.sphericalCapArea` equals
`4 * π`. -/
@[simp, grind =]
theorem sphericalCapArea_two : sphericalCapArea 2 = 4 * Real.pi := by
  rw [sphericalCapArea]
  ring

/-- `Metric.sphericalCapArea` is invariant under negating the radius parameter. -/
@[simp, grind =]
theorem sphericalCapArea_neg (r : ℝ) : sphericalCapArea (-r) = sphericalCapArea r := by
  simp [sphericalCapArea]

/-- `Metric.sphericalCapArea r` is nonnegative for every real `r`. -/
theorem sphericalCapArea_nonneg (r : ℝ) : 0 ≤ sphericalCapArea r :=
  mul_nonneg Real.pi_nonneg (sq_nonneg r)

/-- `Metric.sphericalCapArea r` is strictly positive whenever `r ≠ 0`. -/
theorem sphericalCapArea_pos {r : ℝ} (hr : r ≠ 0) : 0 < sphericalCapArea r :=
  mul_pos Real.pi_pos (sq_pos_of_ne_zero hr)

section Sector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open radial spherical sector in the open unit ball `Metric.ball (0 : E) 1` subtended by the
open spherical cap in direction `c` at inner-product threshold `t`, consisting of nonzero vectors
`x ∈ ball 0 1` satisfying `t * ‖x‖ < ⟪x, c⟫`. -/
def sphericalSector (c : E) (t : ℝ) : Set E :=
  {x | x ∈ ball (0 : E) 1 ∧ x ≠ 0 ∧ t * ‖x‖ < ⟪x, c⟫}

/-- Definitional unfolding of `Metric.sphericalSector`. -/
theorem sphericalSector_def (c : E) (t : ℝ) :
    sphericalSector c t = {x : E | x ∈ ball (0 : E) 1 ∧ x ≠ 0 ∧ t * ‖x‖ < ⟪x, c⟫} :=
  (rfl)

/-- Membership characterization for `Metric.sphericalSector`. -/
@[simp, grind =]
theorem mem_sphericalSector {c : E} {t : ℝ} {x : E} :
    x ∈ sphericalSector c t ↔ x ∈ ball (0 : E) 1 ∧ x ≠ 0 ∧ t * ‖x‖ < ⟪x, c⟫ :=
  Iff.rfl

/-- Every radial spherical sector lies inside the open unit ball `Metric.ball (0 : E) 1`. -/
theorem sphericalSector_subset_ball (c : E) (t : ℝ) :
    sphericalSector c t ⊆ ball (0 : E) 1 :=
  fun _ hx ↦ hx.1

/-- Every radial spherical sector `Metric.sphericalSector c t` is an open subset of `E`. -/
theorem isOpen_sphericalSector (c : E) (t : ℝ) :
    IsOpen (sphericalSector c t) := by
  change IsOpen (ball (0 : E) 1 ∩ ({(0 : E)}ᶜ ∩ {x : E | t * ‖x‖ < ⟪x, c⟫}))
  refine isOpen_ball.inter ((isClosed_singleton (x := (0 : E))).isOpen_compl.inter ?_)
  exact isOpen_lt (continuous_const.mul continuous_norm) (by fun_prop)

/-- Radial normalization sends every vector `x ∈ sphericalSector c t` into
`openSphericalCap c t`. -/
theorem norm_inv_smul_mem_openSphericalCap {c : E} {t : ℝ} {x : E}
    (hx : x ∈ sphericalSector c t) :
    (⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2.1)]⟩ : sphere (0 : E) 1) ∈
      openSphericalCap c t := by
  rw [mem_openSphericalCap]
  change t < ⟪‖x‖⁻¹ • x, c⟫
  rw [real_inner_smul_left]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx.2.1
  exact (lt_inv_mul_iff₀' hnorm).mpr hx.2.2

/-- Disjoint open spherical caps on the unit sphere subtend disjoint radial spherical sectors in
the open unit ball. -/
theorem disjoint_sphericalSector_of_disjoint_openSphericalCap {c₁ c₂ : E} {t₁ t₂ : ℝ}
    (hd : Disjoint (openSphericalCap c₁ t₁) (openSphericalCap c₂ t₂)) :
    Disjoint (sphericalSector c₁ t₁) (sphericalSector c₂ t₂) := by
  rw [Set.disjoint_left] at hd ⊢
  intro x hx₁ hx₂
  exact hd (norm_inv_smul_mem_openSphericalCap hx₁) (norm_inv_smul_mem_openSphericalCap hx₂)

/-- Preimage of `Metric.sphericalSector` under a real linear isometric equivalence `e` is the
spherical sector around `e.symm c`. -/
theorem preimage_linearIsometryEquiv_sphericalSector {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : F ≃ₗᵢ[ℝ] E) (c : E) (t : ℝ) :
    e ⁻¹' sphericalSector c t = sphericalSector (e.symm c) t := by
  ext x
  simp only [mem_preimage, mem_sphericalSector, mem_ball_zero_iff, e.norm_map, ne_eq,
    map_eq_zero_iff e e.injective, ← e.inner_map_eq_flip]

end Sector

section EuclideanThree

/-- Measurability of `Metric.sphericalSector` in a Borel-measurable inner product space. -/
theorem measurableSet_sphericalSector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : E) (t : ℝ) :
    MeasurableSet (sphericalSector c t) :=
  (isOpen_sphericalSector c t).measurableSet

/-- Rotational invariance of the Lebesgue volume of `Metric.sphericalSector` for unit directions
in `EuclideanSpace ℝ (Fin 3)`. -/
theorem volume_sphericalSector_eq_of_mem_sphere
    {c₁ c₂ : EuclideanSpace ℝ (Fin 3)}
    (hc₁ : c₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hc₂ : c₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    volume (sphericalSector c₁ t) = volume (sphericalSector c₂ t) := by
  obtain ⟨e, he⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
    (𝕜 := ℝ) hc₂ hc₁
  have hsymm : e.symm c₁ = c₂ := e.symm_apply_eq.mpr he.symm
  rw [← e.measurePreserving.measure_preimage
    (measurableSet_sphericalSector c₁ t).nullMeasurableSet,
    preimage_linearIsometryEquiv_sphericalSector, hsymm]

private def fin3SplitMeasurableEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_fin3SplitMeasurableEquiv :
    MeasurePreserving fin3SplitMeasurableEquiv volume volume := by
  unfold fin3SplitMeasurableEquiv
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))

private lemma norm_sq_fin3SplitMeasurableEquiv_symm (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖fin3SplitMeasurableEquiv.symm (z, w)‖ ^ 2 = z ^ 2 + ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  change ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 + ‖z‖ ^ 2 = z ^ 2 + (‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2)
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private lemma inner_single_two_fin3SplitMeasurableEquiv_symm
    (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪fin3SplitMeasurableEquiv.symm (z, w), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = z := by
  rw [EuclideanSpace.inner_single_right]
  have h2 : (fin3SplitMeasurableEquiv.symm (z, w)).ofLp 2 = z := rfl
  rw [h2]
  simp

private lemma fin3SplitMeasurableEquiv_symm_eq_zero_iff (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    fin3SplitMeasurableEquiv.symm (z, w) = 0 ↔ z = 0 ∧ w = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_fin3SplitMeasurableEquiv_symm]
  refine ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z, sq_nonneg ‖w‖]),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z, sq_nonneg ‖w‖]))⟩,
    fun ⟨hz, hw⟩ ↦ by simp [hz, hw]⟩

private noncomputable def posSectorSliceRadiusSq (t z : ℝ) : ℝ :=
  if 0 < z ∧ z < 1 then if z ≤ t then ((1 - t ^ 2) / t ^ 2) * z ^ 2 else 1 - z ^ 2 else 0

private lemma posSectorSliceRadiusSq_nonneg {t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t < 1) (z : ℝ) :
    0 ≤ posSectorSliceRadiusSq t z := by
  unfold posSectorSliceRadiusSq
  split_ifs with hz hzt
  · exact mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg t)) (sq_nonneg z)
  · nlinarith [hz.1, hz.2]
  · exact le_rfl

private lemma posSectorSliceRadiusSq_eq_indicator_add (t : ℝ) (ht_lo : 0 ≤ t) (ht_hi : t < 1)
    (z : ℝ) :
    posSectorSliceRadiusSq t z =
      (Ioc 0 t).indicator (fun x ↦ ((1 - t ^ 2) / t ^ 2) * x ^ 2) z +
        (Ioo t 1).indicator (fun x ↦ 1 - x ^ 2) z := by
  unfold posSectorSliceRadiusSq
  simp only [indicator_apply, mem_Ioc, mem_Ioo]
  by_cases hz0 : 0 < z
  · by_cases hz1 : z < 1
    · by_cases hzt : z ≤ t
      · simp [hz0, hz1, hzt, not_lt_of_ge hzt]
      · simp [hz0, hz1, hzt, lt_of_not_ge hzt]
    · simp [hz0, hz1, show ¬z ≤ t from fun h ↦ hz1 (lt_of_le_of_lt h ht_hi)]
  · simp [hz0, show ¬t < z from fun h ↦ hz0 (lt_of_le_of_lt ht_lo h)]

private lemma preimage_sphericalSector_single_two_of_nonneg
    {t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t < 1) (z : ℝ) :
    Prod.mk z ⁻¹' (fin3SplitMeasurableEquiv.symm ⁻¹'
        sphericalSector (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t) =
      ball (0 : EuclideanSpace ℝ (Fin 2)) √(posSectorSliceRadiusSq t z) := by
  ext w
  simp only [mem_preimage, mem_sphericalSector, mem_ball_zero_iff,
    inner_single_two_fin3SplitMeasurableEquiv_symm, ne_eq,
    fin3SplitMeasurableEquiv_symm_eq_zero_iff]
  set u := fin3SplitMeasurableEquiv.symm (z, w)
  have hu_sq : ‖u‖ ^ 2 = z ^ 2 + ‖w‖ ^ 2 := norm_sq_fin3SplitMeasurableEquiv_symm z w
  rw [← sq_lt_sq₀ (norm_nonneg w) (Real.sqrt_nonneg _),
    Real.sq_sqrt (posSectorSliceRadiusSq_nonneg ht_lo ht_hi z),
    ← sq_lt_sq₀ (norm_nonneg u) zero_le_one, one_pow, hu_sq]
  unfold posSectorSliceRadiusSq
  by_cases hz : 0 < z ∧ z < 1
  · simp only [hz, and_self, ↓reduceIte, show ¬(z = 0 ∧ w = 0) from fun h ↦ hz.1.ne' h.1,
      not_false_eq_true, true_and]
    by_cases hzt : z ≤ t
    · simp only [hzt, ↓reduceIte]
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hz.1 hzt)
      rw [show (1 - t ^ 2) / t ^ 2 * z ^ 2 = (1 - t ^ 2) * z ^ 2 / t ^ 2 by ring,
        lt_div_iff₀' ht2_pos]
      refine ⟨fun ⟨_, hcone⟩ ↦ ?_, fun hw ↦ ?_⟩
      · have hsq := (sq_lt_sq₀ (mul_nonneg ht_lo (norm_nonneg u)) hz.1.le).mpr hcone
        rw [mul_pow, hu_sq] at hsq; linarith
      · refine ⟨by nlinarith [(sq_le_sq₀ hz.1.le ht_lo).mpr hzt], ?_⟩
        exact (sq_lt_sq₀ (mul_nonneg ht_lo (norm_nonneg u)) hz.1.le).mp
          (by rw [mul_pow, hu_sq]; linarith)
    · simp only [hzt, ↓reduceIte]
      refine ⟨fun ⟨hball, _⟩ ↦ by linarith, fun hw ↦ ⟨by linarith, ?_⟩⟩
      have hu1 : ‖u‖ < 1 := by nlinarith [norm_nonneg u]
      nlinarith [lt_of_not_ge hzt]
  · simp only [hz, ↓reduceIte]
    exact ⟨fun ⟨hball, _, hcone⟩ ↦ (hz ⟨lt_of_le_of_lt (mul_nonneg ht_lo (norm_nonneg u)) hcone,
      by nlinarith [sq_nonneg ‖w‖]⟩).elim, fun hw ↦ (not_lt_of_ge (sq_nonneg ‖w‖) hw).elim⟩

private lemma integrable_posSectorSliceRadiusSq {t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t < 1) :
    Integrable (posSectorSliceRadiusSq t) volume := by
  rw [funext (posSectorSliceRadiusSq_eq_indicator_add t ht_lo ht_hi)]
  have hint1 : IntegrableOn (fun z : ℝ ↦ 1 - z ^ 2) (Ioo t 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_hi.le).mp
      (intervalIntegrable_const.sub ((continuous_pow 2).intervalIntegrable t 1))).mono_set
      Ioo_subset_Ioc_self
  have hint0 : IntegrableOn (fun z : ℝ ↦ ((1 - t ^ 2) / t ^ 2) * z ^ 2) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_lo).mp
      (((continuous_pow 2).intervalIntegrable 0 t).const_mul _)
  exact (integrable_indicator_iff measurableSet_Ioc |>.mpr hint0).add
    (integrable_indicator_iff measurableSet_Ioo |>.mpr hint1)

private lemma integral_posSectorSliceRadiusSq {t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t < 1) :
    ∫ z : ℝ, posSectorSliceRadiusSq t z = 2 / 3 * (1 - t) := by
  have hint_sq1 : IntervalIntegrable (fun z : ℝ ↦ z ^ 2) volume t 1 :=
    (continuous_pow 2).intervalIntegrable t 1
  have hint_oo : IntegrableOn (fun z : ℝ ↦ 1 - z ^ 2) (Ioo t 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_hi.le).mp
      (intervalIntegrable_const.sub hint_sq1)).mono_set Ioo_subset_Ioc_self
  have hint0 : IntegrableOn (fun z : ℝ ↦ ((1 - t ^ 2) / t ^ 2) * z ^ 2) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_lo).mp
      (((continuous_pow 2).intervalIntegrable 0 t).const_mul _)
  simp_rw [posSectorSliceRadiusSq_eq_indicator_add t ht_lo ht_hi]
  rw [integral_add (integrable_indicator_iff measurableSet_Ioc |>.mpr hint0)
    (integrable_indicator_iff measurableSet_Ioo |>.mpr hint_oo),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht_lo,
    ← intervalIntegral.integral_of_le ht_hi.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint_sq1,
    intervalIntegral.integral_const, integral_pow, integral_pow]
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  · simp only [smul_eq_mul]; field_simp [pow_ne_zero 2 ht0]; ring

private lemma volume_fin2_ball_sqrt_eq {r : ℝ} (hr : 0 ≤ r) :
    volume (ball (0 : EuclideanSpace ℝ (Fin 2)) √r) = ENNReal.ofReal (Real.pi * r) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hr, ← ENNReal.ofReal_mul hr, mul_comm]

private lemma volume_fin2_closedBall_sqrt_eq {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) √r) = ENNReal.ofReal (Real.pi * r) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hr, ← ENNReal.ofReal_mul hr, mul_comm]

private lemma measurableSet_closedSectorAux (c : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    MeasurableSet
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ ball 0 1 ∧ x ≠ 0 ∧ s * ‖x‖ ≤ ⟪x, c⟫} := by
  change MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
    ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ ∩ {x | s * ‖x‖ ≤ ⟪x, c⟫}))
  exact measurableSet_ball.inter ((MeasurableSet.singleton 0).compl.inter
    (isClosed_le (continuous_const.mul continuous_norm) (by fun_prop)).measurableSet)

private lemma volume_sphericalSector_single_two_of_nonneg
    {t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t < 1) :
    volume (sphericalSector (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t) =
      ENNReal.ofReal (2 / 3 * Real.pi * (1 - t)) := by
  have hmeas := fin3SplitMeasurableEquiv.symm.measurable
    (measurableSet_sphericalSector (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t)
  rw [← measurePreserving_fin3SplitMeasurableEquiv.symm.measure_preimage
    (measurableSet_sphericalSector _ t).nullMeasurableSet]
  change Measure.prod (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) _ = _
  rw [Measure.prod_apply hmeas]
  simp_rw [preimage_sphericalSector_single_two_of_nonneg ht_lo ht_hi,
    fun z ↦ volume_fin2_ball_sqrt_eq (posSectorSliceRadiusSq_nonneg ht_lo ht_hi z)]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_posSectorSliceRadiusSq ht_lo ht_hi).const_mul Real.pi)
      (Filter.Eventually.of_forall fun z ↦
        mul_nonneg Real.pi_nonneg (posSectorSliceRadiusSq_nonneg ht_lo ht_hi z)),
    integral_const_mul, integral_posSectorSliceRadiusSq ht_lo ht_hi]
  congr 1; ring

private lemma volume_closedSphericalSector_single_two_of_nonneg
    {t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t ≤ 1) :
    volume {x : EuclideanSpace ℝ (Fin 3) |
        x ∈ ball 0 1 ∧ x ≠ 0 ∧
          t * ‖x‖ ≤ ⟪x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫} =
      ENNReal.ofReal (2 / 3 * Real.pi * (1 - t)) := by
  rcases eq_or_lt_of_le ht_hi with rfl | ht_lt_one
  · rw [sub_self, mul_zero, ENNReal.ofReal_zero]
    have hmeas1 := measurableSet_closedSectorAux (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1
    rw [← measurePreserving_fin3SplitMeasurableEquiv.symm.measure_preimage hmeas1.nullMeasurableSet]
    change Measure.prod (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fin3SplitMeasurableEquiv.symm ⁻¹'
        {x | x ∈ ball 0 1 ∧ x ≠ 0 ∧ 1 * ‖x‖ ≤ ⟪x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫}) = 0
    rw [Measure.prod_apply (fin3SplitMeasurableEquiv.symm.measurable hmeas1)]
    refine (lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans lintegral_zero
    refine measure_mono_null (fun w ⟨_, _, hcone⟩ ↦ ?_) (measure_singleton 0)
    rw [one_mul, inner_single_two_fin3SplitMeasurableEquiv_symm] at hcone
    have hsq := (sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) hcone)).mpr hcone
    rw [norm_sq_fin3SplitMeasurableEquiv_symm] at hsq
    exact mem_singleton_iff.mpr
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖])))
  · set S_closed : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x ∈ ball 0 1 ∧ x ≠ 0 ∧ t * ‖x‖ ≤ ⟪x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫}
    have hmeas_closed :=
      measurableSet_closedSectorAux (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t
    rw [← measurePreserving_fin3SplitMeasurableEquiv.symm.measure_preimage
      hmeas_closed.nullMeasurableSet]
    change Measure.prod (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fin3SplitMeasurableEquiv.symm ⁻¹' S_closed) = _
    rw [Measure.prod_apply (fin3SplitMeasurableEquiv.symm.measurable hmeas_closed)]
    have hslice_ae :
        (fun z : ℝ ↦ volume (Prod.mk z ⁻¹' (fin3SplitMeasurableEquiv.symm ⁻¹' S_closed))) =ᵐ[volume]
          fun z : ℝ ↦ ENNReal.ofReal (Real.pi * posSectorSliceRadiusSq t z) := by
      have hnot_zero : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hnot_zero] with z hz_ne0
      have hr_nn := posSectorSliceRadiusSq_nonneg ht_lo ht_lt_one z
      have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) √(posSectorSliceRadiusSq t z) ⊆
          Prod.mk z ⁻¹' (fin3SplitMeasurableEquiv.symm ⁻¹' S_closed) := by
        rw [← preimage_sphericalSector_single_two_of_nonneg ht_lo ht_lt_one z]
        exact fun _ hw ↦ ⟨hw.1, hw.2.1, hw.2.2.le⟩
      by_cases hz_in : 0 < z ∧ z < 1
      · have hsup : Prod.mk z ⁻¹' (fin3SplitMeasurableEquiv.symm ⁻¹' S_closed) ⊆
            closedBall (0 : EuclideanSpace ℝ (Fin 2)) √(posSectorSliceRadiusSq t z) := by
          intro w ⟨hball, _, hcone⟩
          rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg _),
            Real.sq_sqrt hr_nn]
          rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
            norm_sq_fin3SplitMeasurableEquiv_symm] at hball
          rw [inner_single_two_fin3SplitMeasurableEquiv_symm] at hcone
          unfold posSectorSliceRadiusSq; simp only [hz_in, and_self, ↓reduceIte]
          by_cases hzt : z ≤ t
          · simp only [hzt, ↓reduceIte]
            rw [show (1 - t ^ 2) / t ^ 2 * z ^ 2 = (1 - t ^ 2) * z ^ 2 / t ^ 2 by ring,
              le_div_iff₀' (sq_pos_of_pos (lt_of_lt_of_le hz_in.1 hzt))]
            have hsq := (sq_le_sq₀ (mul_nonneg ht_lo (norm_nonneg _)) hz_in.1.le).mpr hcone
            rw [mul_pow, norm_sq_fin3SplitMeasurableEquiv_symm] at hsq; linarith
          · simp only [hzt, ↓reduceIte]; linarith
        exact le_antisymm
          ((measure_mono hsup).trans_eq (volume_fin2_closedBall_sqrt_eq hr_nn))
          ((volume_fin2_ball_sqrt_eq hr_nn).symm.trans_le (measure_mono hsub))
      · have hempty : Prod.mk z ⁻¹' (fin3SplitMeasurableEquiv.symm ⁻¹' S_closed) = ∅ := by
          ext w
          simp only [mem_preimage, S_closed, mem_ofPred_eq, mem_ball_zero_iff,
            inner_single_two_fin3SplitMeasurableEquiv_symm, mem_empty_iff_false, iff_false]
          rintro ⟨hball, _, hcone⟩
          have hz_pos := lt_of_le_of_ne (le_trans (mul_nonneg ht_lo (norm_nonneg _)) hcone)
            (Ne.symm hz_ne0)
          have hsq : z ^ 2 + ‖w‖ ^ 2 < 1 := by
            rw [← norm_sq_fin3SplitMeasurableEquiv_symm]
            simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hball
          exact hz_in ⟨hz_pos, by nlinarith [sq_nonneg ‖w‖]⟩
        rw [hempty, measure_empty, show posSectorSliceRadiusSq t z = 0 by
          unfold posSectorSliceRadiusSq; simp [hz_in], mul_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hslice_ae,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_posSectorSliceRadiusSq ht_lo ht_lt_one).const_mul Real.pi)
        (Filter.Eventually.of_forall fun z ↦
          mul_nonneg Real.pi_nonneg (posSectorSliceRadiusSq_nonneg ht_lo ht_lt_one z)),
      integral_const_mul, integral_posSectorSliceRadiusSq ht_lo ht_lt_one]
    congr 1; ring

/-- The Lebesgue volume of the radial spherical sector `sphericalSector c t` in
`EuclideanSpace ℝ (Fin 3)` around any unit vector `c` at threshold `t ∈ [-1, 1]` equals
`ENNReal.ofReal (2 / 3 * π * (1 - t))`. -/
theorem volume_sphericalSector_of_mem_Icc
    {c : EuclideanSpace ℝ (Fin 3)} (hc : c ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {t : ℝ} (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    volume (sphericalSector c t) = ENNReal.ofReal (2 / 3 * Real.pi * (1 - t)) := by
  have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
  rw [volume_sphericalSector_eq_of_mem_sphere hc he2 t]
  rcases eq_or_lt_of_le ht_hi with rfl | ht_lt_one
  · have hempty : sphericalSector (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = ∅ := by
      ext x; simp only [mem_sphericalSector, one_mul, mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hcone⟩
      have hle := real_inner_le_norm x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      rw [mem_sphere_zero_iff_norm.mp he2, mul_one] at hle; linarith
    simp [hempty]
  · by_cases ht0 : 0 ≤ t
    · exact volume_sphericalSector_single_two_of_nonneg ht0 ht_lt_one
    · push Not at ht0
      set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      set S_opp : Set (EuclideanSpace ℝ (Fin 3)) :=
        {x | x ∈ ball 0 1 ∧ x ≠ 0 ∧ (-t) * ‖x‖ ≤ ⟪x, e₂⟫}
      have hneg_pre : Neg.neg ⁻¹' S_opp =
          {x : EuclideanSpace ℝ (Fin 3) | x ∈ ball 0 1 ∧ x ≠ 0 ∧ (-t) * ‖x‖ ≤ ⟪x, -e₂⟫} := by
        ext x
        simp only [mem_preimage, S_opp, mem_ofPred_eq, mem_ball_zero_iff, norm_neg, ne_eq,
          neg_eq_zero, inner_neg_left, inner_neg_right]
      have hpart : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0} =
          sphericalSector e₂ t ∪ (Neg.neg ⁻¹' S_opp) := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff, mem_union, mem_sphericalSector, hneg_pre,
          mem_ofPred_eq, inner_neg_right]
        refine ⟨fun ⟨hball, hne⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hlt : t * ‖x‖ < ⟪x, e₂⟫
          · exact Or.inl ⟨hball, hne, hlt⟩
          · exact Or.inr ⟨hball, hne, by linarith⟩
        · rcases h with ⟨hball, hne, _⟩ | ⟨hball, hne, _⟩ <;> exact ⟨hball, hne⟩
      have hdisj : Disjoint (sphericalSector e₂ t) (Neg.neg ⁻¹' S_opp) := by
        rw [Set.disjoint_left]; intro x hx₁ hx₂
        rw [mem_sphericalSector] at hx₁; rw [hneg_pre, mem_ofPred_eq, inner_neg_right] at hx₂
        linarith [hx₁.2.2, hx₂.2.2]
      have hvol_opp : volume (Neg.neg ⁻¹' S_opp) =
          ENNReal.ofReal (2 / 3 * Real.pi * (1 + t)) := by
        change volume ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))) ⁻¹' S_opp) = _
        rw [(LinearIsometryEquiv.measurePreserving _).measure_preimage
            (measurableSet_closedSectorAux e₂ (-t)).nullMeasurableSet,
          volume_closedSphericalSector_single_two_of_nonneg (by linarith) (by linarith)]
        congr 1; ring
      have hsum : volume (sphericalSector e₂ t) + ENNReal.ofReal (2 / 3 * Real.pi * (1 + t)) =
          ENNReal.ofReal (4 / 3 * Real.pi) := by
        rw [← hvol_opp, ← measure_union hdisj (hneg_pre ▸ measurableSet_closedSectorAux (-e₂) (-t)),
          ← hpart, measure_sdiff_null (measure_singleton 0), EuclideanSpace.volume_ball_fin_three]
        simp only [ENNReal.ofReal_one, one_pow, one_mul]; congr 1; ring
      have hsplit : ENNReal.ofReal (4 / 3 * Real.pi) =
          ENNReal.ofReal (2 / 3 * Real.pi * (1 - t)) +
            ENNReal.ofReal (2 / 3 * Real.pi * (1 + t)) := by
        rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (by linarith))]
        congr 1; ring
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hsplit ▸ hsum)

/-- Volume of the 3D radial spherical sector subtended by a cap of chordal radius `r ∈ [0, 2]`
around a unit vector `c` in `EuclideanSpace ℝ (Fin 3)`, equal to `ENNReal.ofReal (π / 3 * r ^ 2)`.
-/
theorem volume_sphericalSector_one_sub_sq_div_two
    {c : EuclideanSpace ℝ (Fin 3)} (hc : c ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    volume (sphericalSector c (1 - r ^ 2 / 2)) =
      ENNReal.ofReal (Real.pi / 3 * r ^ 2) := by
  rw [volume_sphericalSector_of_mem_Icc hc (by nlinarith) (by nlinarith [sq_nonneg r])]
  congr 1; ring

/-- **Spherical Cap Area Packing Bound on `S²`**: for any finite family of unit vectors
`center : V → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and chordal radii `radius : V → ℝ`
satisfying `0 < radius x`, `radius x ≤ 2`, and pairwise disjoint open spherical caps
`openSphericalCap (center x) (1 - radius x ^ 2 / 2)`, the sum of squared chordal radii satisfies
`∑ x : V, radius x ^ 2 ≤ 4`. -/
theorem sum_sq_radius_le_four_of_pairwise_disjoint {V : Type*} [Fintype V]
    (center : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (radius : V → ℝ)
    (hr_pos : ∀ x, 0 < radius x) (hr_le : ∀ x, radius x ≤ 2)
    (hdisj : Pairwise fun x y ↦
      Disjoint (openSphericalCap (center x : EuclideanSpace ℝ (Fin 3)) (1 - radius x ^ 2 / 2))
        (openSphericalCap (center y : EuclideanSpace ℝ (Fin 3)) (1 - radius y ^ 2 / 2))) :
    ∑ x : V, radius x ^ 2 ≤ 4 := by
  let S : V → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun x ↦ sphericalSector (center x : EuclideanSpace ℝ (Fin 3)) (1 - radius x ^ 2 / 2)
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V)) S :=
    fun x _ y _ hxy ↦ disjoint_sphericalSector_of_disjoint_openSphericalCap (hdisj hxy)
  have hS_meas : ∀ x ∈ (Finset.univ : Finset V), MeasurableSet (S x) :=
    fun x _ ↦ measurableSet_sphericalSector _ _
  have hS_sub : (⋃ x ∈ (Finset.univ : Finset V), S x) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    iUnion₂_subset fun x _ ↦ sphericalSector_subset_ball _ _
  have hvol_le : ∑ x : V, volume (S x) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← measure_biUnion_finset hS_disj hS_meas]
    exact measure_mono hS_sub
  have hvol_eq : ∀ x : V, volume (S x) = ENNReal.ofReal (Real.pi / 3 * radius x ^ 2) :=
    fun x ↦ volume_sphericalSector_one_sub_sq_div_two (center x).property (hr_pos x).le (hr_le x)
  simp_rw [hvol_eq] at hvol_le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by positivity),
    EuclideanSpace.volume_ball_fin_three] at hvol_le
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at hvol_le
  have hreal_le :
      ∑ x : V, Real.pi / 3 * radius x ^ 2 ≤ Real.pi * 4 / 3 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  rw [← Finset.mul_sum] at hreal_le
  have hpi3_pos : 0 < Real.pi / 3 := by positivity
  nlinarith

/-- **Spherical Cap Surface-Area Packing Bound on `S²`**: under the hypotheses of
`Metric.sum_sq_radius_le_four_of_pairwise_disjoint`, the total cap area satisfies
`∑ x : V, sphericalCapArea (radius x) ≤ 4 * Real.pi`. -/
theorem sum_sphericalCapArea_le_four_mul_pi_of_pairwise_disjoint {V : Type*} [Fintype V]
    (center : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (radius : V → ℝ)
    (hr_pos : ∀ x, 0 < radius x) (hr_le : ∀ x, radius x ≤ 2)
    (hdisj : Pairwise fun x y ↦
      Disjoint (openSphericalCap (center x : EuclideanSpace ℝ (Fin 3)) (1 - radius x ^ 2 / 2))
        (openSphericalCap (center y : EuclideanSpace ℝ (Fin 3)) (1 - radius y ^ 2 / 2))) :
    ∑ x : V, sphericalCapArea (radius x) ≤ 4 * Real.pi := by
  have hsq := sum_sq_radius_le_four_of_pairwise_disjoint center radius hr_pos hr_le hdisj
  simp_rw [sphericalCapArea_def, ← Finset.mul_sum]
  nlinarith [Real.pi_pos]

end EuclideanThree

end Metric

/-! ### 2. Kissing Cap Packings, Centered Packings, and Dirichlet Edge-Energy Bounds -/

namespace SimpleGraph

section Definitions

variable {V : Type*}

/-- A **kissing spherical cap packing** of a simple graph `G` on the unit two-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` assigns to each vertex `x : V` a unit-sphere
center `center x` and a chordal radius `radius x ∈ (0, 2]` such that distinct vertices have
disjoint open spherical caps `openSphericalCap (center x) (1 - radius x ^ 2 / 2)` and adjacent
vertices in `G` have intersecting closed spherical caps
`closedSphericalCap (center x) (1 - radius x ^ 2 / 2)`. -/
structure KissingCapPacking (G : SimpleGraph V) where
  /-- Unit-sphere center `v_x ∈ S²` of the spherical cap assigned to vertex `x`. -/
  center : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Chordal radius `r_x ∈ (0, 2]` of the spherical cap assigned to vertex `x`. -/
  radius : V → ℝ
  /-- Every vertex cap has strictly positive chordal radius. -/
  radius_pos : ∀ x, 0 < radius x
  /-- Every vertex cap has chordal radius at most `2` (the diameter of `S²`). -/
  radius_le_two : ∀ x, radius x ≤ 2
  /-- Distinct vertices have disjoint open spherical caps on `S²`. -/
  pairwise_disjoint : Pairwise fun x y ↦
    Disjoint (openSphericalCap (center x : EuclideanSpace ℝ (Fin 3)) (1 - radius x ^ 2 / 2))
      (openSphericalCap (center y : EuclideanSpace ℝ (Fin 3)) (1 - radius y ^ 2 / 2))
  /-- Adjacent vertices in `G` have intersecting closed spherical caps on `S²`. -/
  kissing : ∀ {x y}, G.Adj x y →
    (closedSphericalCap (center x : EuclideanSpace ℝ (Fin 3)) (1 - radius x ^ 2 / 2) ∩
      closedSphericalCap (center y : EuclideanSpace ℝ (Fin 3)) (1 - radius y ^ 2 / 2)).Nonempty

/-- Extensionality for `SimpleGraph.KissingCapPacking` by center and radius functions. -/
@[ext]
theorem KissingCapPacking.ext {G : SimpleGraph V} {P Q : KissingCapPacking G}
    (hc : P.center = Q.center) (hr : P.radius = Q.radius) : P = Q := by
  cases P; cases Q; subst hc; subst hr; rfl

/-- A **boundary-centered kissing spherical cap packing** of `G` with respect to a finite boundary
vertex set `B : Finset V` is a kissing cap packing whose boundary cap centers have centroid at the
origin: `∑ x ∈ B, (center x : EuclideanSpace ℝ (Fin 3)) = 0`. -/
structure CenteredKissingCapPacking (G : SimpleGraph V) (B : Finset V) extends
    KissingCapPacking G where
  /-- The sum of the ambient cap centers over `B` vanishes in `ℝ³`. -/
  sum_center_boundary : ∑ x ∈ B, (center x : EuclideanSpace ℝ (Fin 3)) = 0

/-- Extensionality for `SimpleGraph.CenteredKissingCapPacking`. -/
@[ext]
theorem CenteredKissingCapPacking.ext {G : SimpleGraph V} {B : Finset V}
    {P Q : CenteredKissingCapPacking G B} (h : P.toKissingCapPacking = Q.toKissingCapPacking) :
    P = Q := by
  cases P; cases Q; cases h; rfl

/-- Predicate asserting that `G` admits a kissing spherical cap packing on `S²`. -/
def AdmitsKissingCapPacking (G : SimpleGraph V) : Prop :=
  Nonempty (KissingCapPacking G)

/-- Definitional unfolding of `SimpleGraph.AdmitsKissingCapPacking`. -/
theorem admitsKissingCapPacking_def (G : SimpleGraph V) :
    G.AdmitsKissingCapPacking ↔ Nonempty (KissingCapPacking G) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.AdmitsKissingCapPacking` via `Nonempty`. -/
@[simp, grind =]
theorem admitsKissingCapPacking_iff {G : SimpleGraph V} :
    G.AdmitsKissingCapPacking ↔ Nonempty (KissingCapPacking G) :=
  Iff.rfl

/-- Predicate asserting that `G` admits a kissing spherical cap packing on `S²` centered on `B`. -/
def AdmitsCenteredKissingCapPacking (G : SimpleGraph V) (B : Finset V) : Prop :=
  Nonempty (CenteredKissingCapPacking G B)

/-- Definitional unfolding of `SimpleGraph.AdmitsCenteredKissingCapPacking`. -/
theorem admitsCenteredKissingCapPacking_def (G : SimpleGraph V) (B : Finset V) :
    G.AdmitsCenteredKissingCapPacking B ↔ Nonempty (CenteredKissingCapPacking G B) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.AdmitsCenteredKissingCapPacking` via `Nonempty`. -/
@[simp, grind =]
theorem admitsCenteredKissingCapPacking_iff {G : SimpleGraph V} {B : Finset V} :
    G.AdmitsCenteredKissingCapPacking B ↔ Nonempty (CenteredKissingCapPacking G B) :=
  Iff.rfl

/-- Every boundary-centered kissing cap packing induces an uncentered kissing cap packing. -/
theorem AdmitsCenteredKissingCapPacking.admitsKissingCapPacking {G : SimpleGraph V} {B : Finset V}
    (h : G.AdmitsCenteredKissingCapPacking B) : G.AdmitsKissingCapPacking :=
  let ⟨P⟩ := h
  ⟨P.toKissingCapPacking⟩

/-- Restricting a kissing cap packing from `G` to a spanning subgraph `H ≤ G` preserves all cap
disjointness and kissing conditions. -/
def KissingCapPacking.mono {H G : SimpleGraph V} (hle : H ≤ G) (P : KissingCapPacking G) :
    KissingCapPacking H where
  center := P.center
  radius := P.radius
  radius_pos := P.radius_pos
  radius_le_two := P.radius_le_two
  pairwise_disjoint := P.pairwise_disjoint
  kissing hadj := P.kissing (hle hadj)

/-- Restricting a kissing cap packing along `H ≤ G` preserves `center`. -/
@[simp, grind =]
theorem KissingCapPacking.mono_center {H G : SimpleGraph V} (hle : H ≤ G)
    (P : KissingCapPacking G) : (P.mono hle).center = P.center :=
  (rfl)

/-- Restricting a kissing cap packing along `H ≤ G` preserves `radius`. -/
@[simp, grind =]
theorem KissingCapPacking.mono_radius {H G : SimpleGraph V} (hle : H ≤ G)
    (P : KissingCapPacking G) : (P.mono hle).radius = P.radius :=
  (rfl)

/-- Restricting a boundary-centered kissing cap packing from `G` to `H ≤ G`. -/
def CenteredKissingCapPacking.mono {H G : SimpleGraph V} {B : Finset V} (hle : H ≤ G)
    (P : CenteredKissingCapPacking G B) : CenteredKissingCapPacking H B where
  toKissingCapPacking := P.toKissingCapPacking.mono hle
  sum_center_boundary := P.sum_center_boundary

/-- Subgraph monotonicity of `SimpleGraph.AdmitsKissingCapPacking`. -/
theorem AdmitsKissingCapPacking.mono {H G : SimpleGraph V} (hle : H ≤ G)
    (hG : G.AdmitsKissingCapPacking) : H.AdmitsKissingCapPacking :=
  let ⟨P⟩ := hG
  ⟨P.mono hle⟩

/-- Subgraph monotonicity of `SimpleGraph.AdmitsCenteredKissingCapPacking`. -/
theorem AdmitsCenteredKissingCapPacking.mono {H G : SimpleGraph V} {B : Finset V} (hle : H ≤ G)
    (hG : G.AdmitsCenteredKissingCapPacking B) : H.AdmitsCenteredKissingCapPacking B :=
  let ⟨P⟩ := hG
  ⟨P.mono hle⟩

/-- Unordered-pair squared norm difference `‖v x - v y‖ ^ 2` lifted to `Sym2 V` for any map
`v : V → E` into a seminormed additive commutative group. -/
def sym2NormSubSq {E : Type*} [SeminormedAddCommGroup E] (v : V → E) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ ‖v x - v y‖ ^ 2, fun x y ↦ by dsimp only; rw [norm_sub_rev]⟩

/-- Definitional unfolding of `SimpleGraph.sym2NormSubSq`. -/
theorem sym2NormSubSq_def {E : Type*} [SeminormedAddCommGroup E] (v : V → E) :
    sym2NormSubSq v =
      Sym2.lift ⟨fun x y ↦ ‖v x - v y‖ ^ 2, fun x y ↦ by dsimp only; rw [norm_sub_rev]⟩ :=
  (rfl)

/-- Evaluating `SimpleGraph.sym2NormSubSq v` on `s(x, y)` gives `‖v x - v y‖ ^ 2`. -/
@[simp, grind =]
theorem sym2NormSubSq_mk {E : Type*} [SeminormedAddCommGroup E] (v : V → E) (x y : V) :
    sym2NormSubSq v s(x, y) = ‖v x - v y‖ ^ 2 :=
  (rfl)

/-- Every value of `SimpleGraph.sym2NormSubSq v` is nonnegative. -/
theorem sym2NormSubSq_nonneg {E : Type*} [SeminormedAddCommGroup E] (v : V → E) (e : Sym2 V) :
    0 ≤ sym2NormSubSq v e := by
  refine Sym2.ind (fun x y ↦ ?_) e
  exact sq_nonneg _

end Definitions

section EnergyBounds

variable {V : Type*}

/-- Every cap center in a `KissingCapPacking` has unit Euclidean norm. -/
theorem KissingCapPacking.norm_center {G : SimpleGraph V} (P : KissingCapPacking G) (x : V) :
    ‖(P.center x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  norm_eq_of_mem_sphere (P.center x)

/-- For any two vertices `x, y : V`, the squared Euclidean distance between their cap centers on
`S²` is at most `4`. -/
theorem KissingCapPacking.norm_sub_sq_le_four {G : SimpleGraph V} (P : KissingCapPacking G)
    (x y : V) :
    ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤
      4 := by
  have hle :
      ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
    calc ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖
        ≤ ‖(P.center x : EuclideanSpace ℝ (Fin 3))‖ +
            ‖(P.center y : EuclideanSpace ℝ (Fin 3))‖ := norm_sub_le _ _
      _ = 2 := by rw [P.norm_center x, P.norm_center y]; norm_num
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
  linarith

/-- Unordered-pair form of `KissingCapPacking.norm_sub_sq_le_four`: for every `e : Sym2 V`,
`sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤ 4`. -/
theorem KissingCapPacking.sym2NormSubSq_center_le_four {G : SimpleGraph V}
    (P : KissingCapPacking G) (e : Sym2 V) :
    sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤ 4 := by
  refine Sym2.ind (fun x y ↦ ?_) e
  exact P.norm_sub_sq_le_four x y

/-- For adjacent vertices `G.Adj x y` in a kissing cap packing, the Euclidean distance between
their cap centers is at most `P.radius x + P.radius y`. -/
theorem KissingCapPacking.norm_sub_le_add_radius {G : SimpleGraph V} (P : KissingCapPacking G)
    {x y : V} (hadj : G.Adj x y) :
    ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ ≤
      P.radius x + P.radius y := by
  obtain ⟨u, hux, huy⟩ := P.kissing hadj
  rw [← closedBall_unitSphere_eq_closedSphericalCap (P.center x) (P.radius_pos x).le,
    mem_closedBall, Subtype.dist_eq, dist_eq_norm] at hux
  rw [← closedBall_unitSphere_eq_closedSphericalCap (P.center y) (P.radius_pos y).le,
    mem_closedBall, Subtype.dist_eq, dist_eq_norm] at huy
  calc ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖
      = ‖((P.center x : EuclideanSpace ℝ (Fin 3)) - (u : EuclideanSpace ℝ (Fin 3))) +
          ((u : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3)))‖ := by
        congr 1; abel
    _ ≤ ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (u : EuclideanSpace ℝ (Fin 3))‖ +
          ‖(u : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_add_le _ _
    _ = ‖(u : EuclideanSpace ℝ (Fin 3)) - (P.center x : EuclideanSpace ℝ (Fin 3))‖ +
          ‖(u : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ := by
        rw [norm_sub_rev]
    _ ≤ P.radius x + P.radius y := add_le_add hux huy

/-- For adjacent vertices `G.Adj x y` in a kissing cap packing, the squared Euclidean distance
between their cap centers satisfies
`‖(P.center x : _) - (P.center y : _)‖ ^ 2 ≤ 2 * (P.radius x ^ 2 + P.radius y ^ 2)`. -/
theorem KissingCapPacking.norm_sub_sq_le_two_mul_add_sq {G : SimpleGraph V}
    (P : KissingCapPacking G) {x y : V} (hadj : G.Adj x y) :
    ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤
      2 * (P.radius x ^ 2 + P.radius y ^ 2) := by
  have hdist := P.norm_sub_le_add_radius hadj
  have hr_nn : 0 ≤ P.radius x + P.radius y :=
    add_nonneg (P.radius_pos x).le (P.radius_pos y).le
  have hsq :
      ‖(P.center x : EuclideanSpace ℝ (Fin 3)) - (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤
        (P.radius x + P.radius y) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hr_nn).mpr hdist
  nlinarith [sq_nonneg (P.radius x - P.radius y)]

/-- For any finite simple graph `G` and any `P : KissingCapPacking G`, the sum of squared chordal
radii satisfies `∑ x : V, P.radius x ^ 2 ≤ 4`. -/
theorem KissingCapPacking.sum_sq_radius_le_four [Fintype V] {G : SimpleGraph V}
    (P : KissingCapPacking G) :
    ∑ x : V, P.radius x ^ 2 ≤ 4 :=
  Metric.sum_sq_radius_le_four_of_pairwise_disjoint P.center P.radius P.radius_pos P.radius_le_two
    P.pairwise_disjoint

/-- For any finite simple graph `G` and any `P : KissingCapPacking G`, the sum of spherical cap
areas satisfies `∑ x : V, sphericalCapArea (P.radius x) ≤ 4 * π`. -/
theorem KissingCapPacking.sum_sphericalCapArea_le_four_mul_pi [Fintype V] {G : SimpleGraph V}
    (P : KissingCapPacking G) :
    ∑ x : V, sphericalCapArea (P.radius x) ≤ 4 * Real.pi :=
  Metric.sum_sphericalCapArea_le_four_mul_pi_of_pairwise_disjoint P.center P.radius P.radius_pos
    P.radius_le_two P.pairwise_disjoint

/-- Relation between unordered edge sums over `G.edgeFinset` and ordered adjacency sums: for any
finite simple graph `G` and map `v : V → E` into a seminormed group,
`∑ e ∈ G.edgeFinset, sym2NormSubSq v e` equals half the ordered adjacency sum. -/
theorem sum_edgeFinset_sym2NormSubSq_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {E : Type*} [SeminormedAddCommGroup E] (v : V → E) :
    ∑ e ∈ G.edgeFinset, sym2NormSubSq v e =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then ‖v x - v y‖ ^ 2 else 0 := by
  classical
  have hdart_prod :
      ∑ d : G.Dart, sym2NormSubSq v d.edge =
        ∑ x : V, ∑ y : V, if G.Adj x y then ‖v x - v y‖ ^ 2 else 0 := by
    rw [← Fintype.sum_prod_type' (fun x y ↦ if G.Adj x y then ‖v x - v y‖ ^ 2 else 0),
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d.toProd) (fun d _ ↦ by simp [d.adj])
      (fun d₁ _ d₂ _ h ↦ Dart.toProd_injective h)
      (fun xy hxy ↦ ⟨⟨xy, (Finset.mem_filter.mp hxy).2⟩, Finset.mem_univ _, rfl⟩)
      fun d _ ↦ ?_
    change sym2NormSubSq v s(d.fst, d.snd) = ‖v d.fst - v d.snd‖ ^ 2
    exact sym2NormSubSq_mk v d.fst d.snd
  have hdart_edge :
      ∑ d : G.Dart, sym2NormSubSq v d.edge = 2 * ∑ e ∈ G.edgeFinset, sym2NormSubSq v e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hcongr :
        (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), sym2NormSubSq v d.edge) =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), sym2NormSubSq v e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hcongr, Finset.sum_const, G.dart_edge_fiber_card e (mem_edgeFinset.mp he), nsmul_eq_mul,
      Nat.cast_ofNat]
  linarith

/-- **Kissing-Cap Dirichlet Edge-Energy Bound (Ordered Sum, Real Bound)**: if
`P : KissingCapPacking G` on a finite vertex type `V` and every vertex has degree
`(G.degree x : ℝ) ≤ Δ` with `0 ≤ Δ`, then
`(1 / 2) * ∑ x, ∑ y, (if G.Adj x y then ‖P.center x - P.center y‖ ^ 2 else 0) ≤ 8 * Δ`. -/
theorem KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul_of_nonneg [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : KissingCapPacking G) {Δ : ℝ} (hΔ_nn : 0 ≤ Δ)
    (hΔ : ∀ x : V, (G.degree x : ℝ) ≤ Δ) :
    (1 / 2 : ℝ) *
        (∑ x : V, ∑ y : V,
          if G.Adj x y then
            ‖(P.center x : EuclideanSpace ℝ (Fin 3)) -
              (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          else 0) ≤
      8 * Δ := by
  classical
  have hsum1 :
      (∑ x : V, ∑ y : V,
          if G.Adj x y then
            ‖(P.center x : EuclideanSpace ℝ (Fin 3)) -
              (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          else 0) ≤
        ∑ x : V, ∑ y : V, if G.Adj x y then 2 * (P.radius x ^ 2 + P.radius y ^ 2) else 0 :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
      split_ifs with hadj
      · exact P.norm_sub_sq_le_two_mul_add_sq hadj
      · exact le_rfl
  have hsymm :
      (∑ x : V, ∑ y : V, if G.Adj x y then P.radius y ^ 2 else 0) =
        ∑ x : V, ∑ y : V, if G.Adj x y then P.radius x ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp only [adj_comm]
  have hsplit :
      (∑ x : V, ∑ y : V, if G.Adj x y then 2 * (P.radius x ^ 2 + P.radius y ^ 2) else 0) =
        4 * ∑ x : V, (G.degree x : ℝ) * P.radius x ^ 2 := by
    have hlin : ∀ x y : V,
        (if G.Adj x y then 2 * (P.radius x ^ 2 + P.radius y ^ 2) else 0) =
          2 * (if G.Adj x y then P.radius x ^ 2 else 0) +
            2 * (if G.Adj x y then P.radius y ^ 2 else 0) := by
      intro x y; split_ifs <;> ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, hsymm]
    have hdeg_eq : ∀ x : V,
        (∑ y : V, if G.Adj x y then P.radius x ^ 2 else 0) =
          (G.degree x : ℝ) * P.radius x ^ 2 := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun y : V ↦ G.Adj x y)).card = G.degree x := by
        rw [← G.card_neighborFinset_eq_degree x]
        congr 1; ext y; simp [mem_neighborFinset]
      rw [hcard]
    simp_rw [hdeg_eq]
    ring
  have hdeg_le :
      ∑ x : V, (G.degree x : ℝ) * P.radius x ^ 2 ≤ Δ * ∑ x : V, P.radius x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hΔ x) (sq_nonneg _)
  have hrad := P.sum_sq_radius_le_four
  nlinarith

/-- **Kissing-Cap Dirichlet Edge-Energy Bound (Ordered Sum)**: if `P : KissingCapPacking G` on a
finite vertex type `V` and `∀ x, G.degree x ≤ Δ`, then
`(1 / 2) * ∑ x, ∑ y, (if G.Adj x y then ‖P.center x - P.center y‖ ^ 2 else 0) ≤ 8 * Δ`. -/
theorem KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : KissingCapPacking G) {Δ : ℕ} (hΔ : ∀ x : V, G.degree x ≤ Δ) :
    (1 / 2 : ℝ) *
        (∑ x : V, ∑ y : V,
          if G.Adj x y then
            ‖(P.center x : EuclideanSpace ℝ (Fin 3)) -
              (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          else 0) ≤
      8 * (Δ : ℝ) :=
  P.sum_edge_norm_sub_sq_le_eight_mul_of_nonneg (Nat.cast_nonneg Δ) fun x ↦ Nat.cast_le.mpr (hΔ x)

/-- **Kissing-Cap Dirichlet Edge-Energy Bound (Unordered `edgeFinset` Sum, Real Bound)**: for any
finite simple graph `G`, packing `P : KissingCapPacking G`, and `0 ≤ Δ` bounding all vertex
degrees, `∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : _)) e ≤ 8 * Δ`. -/
theorem KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_of_nonneg [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : KissingCapPacking G) {Δ : ℝ} (hΔ_nn : 0 ≤ Δ)
    (hΔ : ∀ x : V, (G.degree x : ℝ) ≤ Δ) :
    ∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤
      8 * Δ := by
  rw [sum_edgeFinset_sym2NormSubSq_eq]
  exact P.sum_edge_norm_sub_sq_le_eight_mul_of_nonneg hΔ_nn hΔ

/-- **Kissing-Cap Dirichlet Edge-Energy Bound (Unordered `edgeFinset` Sum)**: if
`∀ x, G.degree x ≤ Δ`, then
`∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : _)) e ≤ 8 * Δ`. -/
theorem KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : KissingCapPacking G) {Δ : ℕ}
    (hΔ : ∀ x : V, G.degree x ≤ Δ) :
    ∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤
      8 * (Δ : ℝ) :=
  P.sum_edgeFinset_sym2NormSubSq_le_eight_mul_of_nonneg (Nat.cast_nonneg Δ) fun x ↦
    Nat.cast_le.mpr (hΔ x)

/-- **Spanning-Subgraph Kissing-Cap Edge-Energy Bound (`edgeFinset` Form, Real Bounds)**: if
`G₁ ≤ G` is a spanning subgraph with `P : KissingCapPacking G₁`, every vertex of `G` has degree at
most `Δ` (`0 ≤ Δ`), and `((G.edgeFinset \ G₁.edgeFinset).card : ℝ) ≤ X`, then the total squared
chordal edge length of `P.center` across `G` is at most `8 * Δ + 4 * X`. -/
theorem KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul_of_nonneg
    [Fintype V] [DecidableEq V] {G G₁ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    (hle : G₁ ≤ G) (P : KissingCapPacking G₁) {Δ X : ℝ} (hΔ_nn : 0 ≤ Δ)
    (hΔ : ∀ x : V, (G.degree x : ℝ) ≤ Δ)
    (hX : ((G.edgeFinset \ G₁.edgeFinset).card : ℝ) ≤ X) :
    ∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤
      8 * Δ + 4 * X := by
  have hsplit := Finset.sum_sdiff (edgeFinset_mono hle)
    (f := sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))))
  have hE₁ := P.sum_edgeFinset_sym2NormSubSq_le_eight_mul_of_nonneg hΔ_nn fun x ↦
    (Nat.cast_le.mpr (G₁.degree_le_of_le (v := x) hle)).trans (hΔ x)
  have hE₂ :
      ∑ e ∈ G.edgeFinset \ G₁.edgeFinset,
          sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤ 4 * X := by
    calc ∑ e ∈ G.edgeFinset \ G₁.edgeFinset,
            sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e
        ≤ ∑ _e ∈ G.edgeFinset \ G₁.edgeFinset, (4 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ P.sym2NormSubSq_center_le_four e
      _ = ((G.edgeFinset \ G₁.edgeFinset).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * X := by linarith
  linarith

/-- **Spanning-Subgraph Kissing-Cap Edge-Energy Bound (`edgeFinset` Form)**: if `G₁ ≤ G` with
`P : KissingCapPacking G₁`, `∀ x, G.degree x ≤ Δ`, and `(G.edgeFinset \ G₁.edgeFinset).card ≤ X`,
then `∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : _)) e ≤ 8 * Δ + 4 * X`. -/
theorem KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul [Fintype V]
    [DecidableEq V] {G G₁ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    (hle : G₁ ≤ G) (P : KissingCapPacking G₁) {Δ X : ℕ}
    (hΔ : ∀ x : V, G.degree x ≤ Δ) (hX : (G.edgeFinset \ G₁.edgeFinset).card ≤ X) :
    ∑ e ∈ G.edgeFinset, sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤
      8 * (Δ : ℝ) + 4 * (X : ℝ) :=
  P.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul_of_nonneg hle (Nat.cast_nonneg Δ)
    (fun x ↦ Nat.cast_le.mpr (hΔ x)) (Nat.cast_le.mpr hX)

/-- **Spanning-Subgraph Kissing-Cap Edge-Energy Bound (Ordered Sum, Real Bounds)**: ordered-pair
counterpart of
`KissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul_of_nonneg`. -/
theorem KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul_add_four_mul_of_nonneg [Fintype V]
    [DecidableEq V] {G G₁ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    (hle : G₁ ≤ G) (P : KissingCapPacking G₁) {Δ X : ℝ} (hΔ_nn : 0 ≤ Δ)
    (hΔ : ∀ x : V, (G.degree x : ℝ) ≤ Δ)
    (hX : ((G.edgeFinset \ G₁.edgeFinset).card : ℝ) ≤ X) :
    (1 / 2 : ℝ) *
        (∑ x : V, ∑ y : V,
          if G.Adj x y then
            ‖(P.center x : EuclideanSpace ℝ (Fin 3)) -
              (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          else 0) ≤
      8 * Δ + 4 * X := by
  rw [← sum_edgeFinset_sym2NormSubSq_eq]
  exact P.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul_of_nonneg hle hΔ_nn hΔ hX

/-- **Spanning-Subgraph Kissing-Cap Edge-Energy Bound (Ordered Sum)**: if `G₁ ≤ G` with
`P : KissingCapPacking G₁`, `∀ x, G.degree x ≤ Δ`, and `(G.edgeFinset \ G₁.edgeFinset).card ≤ X`,
then `(1 / 2) * ∑ x, ∑ y, (if G.Adj x y then ‖P.center x - P.center y‖ ^ 2 else 0)` is at most
`8 * Δ + 4 * X`. -/
theorem KissingCapPacking.sum_edge_norm_sub_sq_le_eight_mul_add_four_mul [Fintype V]
    [DecidableEq V] {G G₁ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    (hle : G₁ ≤ G) (P : KissingCapPacking G₁) {Δ X : ℕ}
    (hΔ : ∀ x : V, G.degree x ≤ Δ) (hX : (G.edgeFinset \ G₁.edgeFinset).card ≤ X) :
    (1 / 2 : ℝ) *
        (∑ x : V, ∑ y : V,
          if G.Adj x y then
            ‖(P.center x : EuclideanSpace ℝ (Fin 3)) -
              (P.center y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
          else 0) ≤
      8 * (Δ : ℝ) + 4 * (X : ℝ) := by
  rw [← sum_edgeFinset_sym2NormSubSq_eq]
  exact P.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul hle hΔ hX

end EnergyBounds

/-! ### 3. Planar Skewness and Centered Koebe–Andreev–Thurston Cap Packings -/

section PlanarSkewness

variable {V : Type*}

/-- Every finite simple graph has topologically planar empty spanning subgraph `⊥`. -/
theorem isTopologicallyPlanar_bot [Finite V] : (⊥ : SimpleGraph V).IsTopologicallyPlanar := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  rw [isTopologicallyPlanar_iff]
  refine ⟨fun v ↦ ((e v : ℕ) : ℂ), fun _ _ h ↦ h.elim, ?_⟩
  rw [isPlanarDrawing_iff]
  exact ⟨fun u v huv ↦ e.injective (Fin.ext (Nat.cast_injective huv)),
    fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim⟩

/-- The **planar skewness** `G.planarSkewness` of a finite simple graph `G` is the minimum number of
edges whose deletion from `G` yields a topologically planar spanning subgraph `G₁ ≤ G`. -/
noncomputable def planarSkewness (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ G₁ : SimpleGraph V,
    G₁ ≤ G ∧ G₁.IsTopologicallyPlanar ∧ (G.edgeSet \ G₁.edgeSet).ncard ≤ k}

/-- Definitional unfolding of `SimpleGraph.planarSkewness`. -/
theorem planarSkewness_def (G : SimpleGraph V) :
    G.planarSkewness =
      sInf {k : ℕ | ∃ G₁ : SimpleGraph V,
        G₁ ≤ G ∧ G₁.IsTopologicallyPlanar ∧ (G.edgeSet \ G₁.edgeSet).ncard ≤ k} :=
  (rfl)

/-- If `G₁ ≤ G` is a topologically planar spanning subgraph with
`(G.edgeSet \ G₁.edgeSet).ncard ≤ k`, then `G.planarSkewness ≤ k`. -/
theorem planarSkewness_le_of_le_isTopologicallyPlanar {G G₁ : SimpleGraph V} (hle : G₁ ≤ G)
    (hplan : G₁.IsTopologicallyPlanar) {k : ℕ} (hk : (G.edgeSet \ G₁.edgeSet).ncard ≤ k) :
    G.planarSkewness ≤ k :=
  Nat.sInf_le ⟨G₁, hle, hplan, hk⟩

/-- `G.planarSkewness` is always at most `#G.edgeFinset` (attained at `G₁ = ⊥`). -/
theorem planarSkewness_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.planarSkewness ≤ G.edgeFinset.card := by
  classical
  refine planarSkewness_le_of_le_isTopologicallyPlanar bot_le isTopologicallyPlanar_bot ?_
  rw [edgeSet_bot, sdiff_empty, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- Attainment of `SimpleGraph.planarSkewness`: whenever `G.planarSkewness ≤ X`, there exists a
topologically planar spanning subgraph `G₁ ≤ G` with `(G.edgeSet \ G₁.edgeSet).ncard ≤ X`. -/
theorem exists_isTopologicallyPlanar_le_of_planarSkewness_le [Finite V] (G : SimpleGraph V)
    {X : ℕ} (hX : G.planarSkewness ≤ X) :
    ∃ G₁ : SimpleGraph V,
      G₁ ≤ G ∧ G₁.IsTopologicallyPlanar ∧ (G.edgeSet \ G₁.edgeSet).ncard ≤ X := by
  have hfin : G.edgeSet.Finite := Set.toFinite _
  have hne : {k : ℕ | ∃ G₁ : SimpleGraph V,
      G₁ ≤ G ∧ G₁.IsTopologicallyPlanar ∧ (G.edgeSet \ G₁.edgeSet).ncard ≤ k}.Nonempty :=
    ⟨G.edgeSet.ncard, ⊥, bot_le, isTopologicallyPlanar_bot, by rw [edgeSet_bot, sdiff_empty]⟩
  obtain ⟨G₁, hle, hplan, hk⟩ := Nat.sInf_mem hne
  exact ⟨G₁, hle, hplan, hk.trans hX⟩

/-- `G.planarSkewness = 0` if and only if `G` is topologically planar. -/
@[simp, grind =]
theorem planarSkewness_eq_zero_iff_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) :
    G.planarSkewness = 0 ↔ G.IsTopologicallyPlanar := by
  constructor
  · intro h0
    obtain ⟨G₁, hle, hplan, hncard⟩ :=
      exists_isTopologicallyPlanar_le_of_planarSkewness_le G (Nat.le_of_eq h0)
    have hempty : G.edgeSet \ G₁.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hncard)
    have hG_le : G ≤ G₁ := edgeSet_subset_edgeSet.mp (Set.sdiff_eq_empty.mp hempty)
    exact (le_antisymm hle hG_le) ▸ hplan
  · intro hplan
    refine Nat.eq_zero_of_le_zero
      (planarSkewness_le_of_le_isTopologicallyPlanar le_rfl hplan ?_)
    simp

private lemma ncard_edgeSet_sdiff_eq_card_edgeFinset_sdiff [Fintype V] [DecidableEq V]
    (G G₁ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₁.Adj] :
    (G.edgeSet \ G₁.edgeSet).ncard = (G.edgeFinset \ G₁.edgeFinset).card := by
  rw [← coe_edgeFinset G, ← coe_edgeFinset G₁, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- The **centered Koebe–Andreev–Thurston spherical cap packing property** on a vertex type `V`:
every topologically planar simple graph `G` on `V` and every boundary subset `B : Finset V` with
`2 ≤ B.card` admits a boundary-centered kissing spherical cap packing on `S²`. -/
def KoebeAndreevThurstonCapPacking (V : Type*) : Prop :=
  ∀ (G : SimpleGraph V) (B : Finset V),
    2 ≤ B.card → G.IsTopologicallyPlanar → G.AdmitsCenteredKissingCapPacking B

/-- Definitional unfolding of `SimpleGraph.KoebeAndreevThurstonCapPacking`. -/
theorem koebeAndreevThurstonCapPacking_def (V : Type*) :
    KoebeAndreevThurstonCapPacking V ↔
      ∀ (G : SimpleGraph V) (B : Finset V),
        2 ≤ B.card → G.IsTopologicallyPlanar → G.AdmitsCenteredKissingCapPacking B :=
  Iff.rfl

/-- Quantified characterization of `SimpleGraph.KoebeAndreevThurstonCapPacking`. -/
@[simp, grind =]
theorem koebeAndreevThurstonCapPacking_iff {V : Type*} :
    KoebeAndreevThurstonCapPacking V ↔
      ∀ (G : SimpleGraph V) (B : Finset V),
        2 ≤ B.card → G.IsTopologicallyPlanar → G.AdmitsCenteredKissingCapPacking B :=
  Iff.rfl

/-- Under `KoebeAndreevThurstonCapPacking V`, for any graph `G` on `V`, boundary `B` with
`2 ≤ B.card`, and degree bound `∀ x, (G.degree x : ℝ) ≤ Δ`, there exists a centered cap-packing
map on `B` whose unordered Dirichlet edge energy on `G` is at most
`8 * Δ + 4 * (G.planarSkewness : ℝ)`. -/
theorem KoebeAndreevThurstonCapPacking.exists_centered_edge_energy_le [Fintype V]
    (hKAT : KoebeAndreevThurstonCapPacking V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : 2 ≤ B.card) {Δ : ℝ} (hΔ : ∀ x : V, (G.degree x : ℝ) ≤ Δ) :
    ∃ P : CenteredKissingCapPacking ⊥ B,
      ∑ e ∈ G.edgeFinset,
          sym2NormSubSq (fun x ↦ (P.center x : EuclideanSpace ℝ (Fin 3))) e ≤
        8 * Δ + 4 * (G.planarSkewness : ℝ) := by
  classical
  obtain ⟨x₀, _⟩ : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hB)
  have hΔ_nn : 0 ≤ Δ := le_trans (Nat.cast_nonneg (G.degree x₀)) (hΔ x₀)
  obtain ⟨G₁, hle, hplan, hncard⟩ :=
    exists_isTopologicallyPlanar_le_of_planarSkewness_le G le_rfl
  obtain ⟨P₁⟩ := hKAT G₁ B hB hplan
  refine ⟨P₁.mono bot_le, ?_⟩
  rw [ncard_edgeSet_sdiff_eq_card_edgeFinset_sdiff] at hncard
  exact P₁.toKissingCapPacking.sum_edgeFinset_sym2NormSubSq_le_eight_mul_add_four_mul_of_nonneg hle
    hΔ_nn hΔ (Nat.cast_le.mpr hncard)

end PlanarSkewness

/-! ### 4. Concrete Centered Packings on Two-Vertex Graphs and `K₃` & Separation Witnesses -/

section ConcretePackingsAndWitnesses

/-- Every simple graph `G` on a finite type `V` of cardinality `2` admits an unconditional
`CenteredKissingCapPacking G Finset.univ` (using antipodal poles `±e₂` on `S²` with chordal radius
`√2`, i.e. disjoint open hemispheres whose closed hemispheres kiss along the equator). -/
theorem admitsCenteredKissingCapPacking_of_card_eq_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V = 2) :
    G.AdmitsCenteredKissingCapPacking Finset.univ := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hV
  let north : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  let eqPoint : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
  let c : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x ↦ if e x = 0 then north else -north
  have hthresh : 1 - (√(2 : ℝ)) ^ 2 / 2 = 0 := by rw [Real.sq_sqrt (by positivity)]; ring
  refine ⟨{
    center := c
    radius := fun _ ↦ √(2 : ℝ)
    radius_pos := fun _ ↦ Real.sqrt_pos.mpr two_pos
    radius_le_two := fun _ ↦ by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    pairwise_disjoint := fun x y hxy ↦ by
      change Disjoint (openSphericalCap (c x : EuclideanSpace ℝ (Fin 3)) (1 - (√(2 : ℝ)) ^ 2 / 2))
        (openSphericalCap (c y : EuclideanSpace ℝ (Fin 3)) (1 - (√(2 : ℝ)) ^ 2 / 2))
      rw [hthresh, Set.disjoint_left]
      intro u hux huy
      rw [mem_openSphericalCap] at hux huy
      have hex_ne : e x ≠ e y := e.injective.ne hxy
      dsimp only [c] at hux huy
      by_cases hx0 : e x = 0
      · have hy0 : e y ≠ 0 := hx0 ▸ hex_ne.symm
        simp only [hx0, hy0, ↓reduceIte, coe_neg_sphere, inner_neg_right] at hux huy
        linarith
      · have hy0 : e y = 0 := by have := (e x).isLt; have := (e y).isLt; omega
        simp only [hx0, hy0, ↓reduceIte, coe_neg_sphere, inner_neg_right] at hux huy
        linarith
    kissing := fun {x y} _ ↦ ⟨eqPoint, by
      rw [hthresh]
      have horth : ⟪(eqPoint : EuclideanSpace ℝ (Fin 3)),
          (north : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
        simp [eqPoint, north, EuclideanSpace.inner_single_right]
      simp only [Set.mem_inter_iff, mem_closedSphericalCap, c]
      constructor <;> split_ifs <;> simp [horth]⟩
    sum_center_boundary := by
      rw [← e.symm.sum_comp (fun x : V ↦ (c x : EuclideanSpace ℝ (Fin 3))), Fin.sum_univ_two]
      simp [c]
  }⟩

/-- Consequence: `KoebeAndreevThurstonCapPacking V` holds unconditionally whenever
`Fintype.card V = 2`. -/
theorem koebeAndreevThurstonCapPacking_of_card_eq_two {V : Type*} [Fintype V]
    (hV : Fintype.card V = 2) : KoebeAndreevThurstonCapPacking V := by
  intro G B hB _
  have hB_eq : B = Finset.univ :=
    Finset.eq_univ_of_card B (le_antisymm (Finset.card_le_univ B) (hV ▸ hB))
  exact hB_eq ▸ admitsCenteredKissingCapPacking_of_card_eq_two G hV

/-- Equatorial vertex placement of `Fin 3` on the unit sphere `S² ⊆ ℝ³` at angles `0`, `2π / 3`,
and `4π / 3` along the `(e₀, e₁)`-great circle. -/
noncomputable def k3SphereCenter (i : Fin 3) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  TauCeti.greatCircle
    (⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩)
    (⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ), by simp⟩)
    (by simp [EuclideanSpace.inner_single_right])
    (2 * Real.pi * (i.val : ℝ) / 3)

/-- Definitional unfolding of `SimpleGraph.k3SphereCenter`. -/
theorem k3SphereCenter_def (i : Fin 3) :
    k3SphereCenter i =
      TauCeti.greatCircle
        (⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩)
        (⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ), by simp⟩)
        (by simp [EuclideanSpace.inner_single_right])
        (2 * Real.pi * (i.val : ℝ) / 3) :=
  (rfl)

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2 : ℝ) := by
  rw [show (2 * Real.pi * 2 / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

/-- Distinct vertices of `SimpleGraph.k3SphereCenter` have pairwise inner product `-1 / 2`. -/
theorem inner_k3SphereCenter_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪(k3SphereCenter i : EuclideanSpace ℝ (Fin 3)),
      (k3SphereCenter j : EuclideanSpace ℝ (Fin 3))⟫ = -(1 / 2 : ℝ) := by
  have hval : (i.val : ℝ) - (j.val : ℝ) = -1 ∨ (i.val : ℝ) - (j.val : ℝ) = 1 ∨
      (i.val : ℝ) - (j.val : ℝ) = -2 ∨ (i.val : ℝ) - (j.val : ℝ) = 2 := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact (hij rfl).elim
    · left; norm_num
    · right; right; left; norm_num
    · right; left; norm_num
    · exact (hij rfl).elim
    · left; norm_num
    · right; right; right; norm_num
    · right; left; norm_num
    · exact (hij rfl).elim
  rw [k3SphereCenter_def, k3SphereCenter_def, TauCeti.inner_greatCircle,
    show 2 * Real.pi * (i.val : ℝ) / 3 - 2 * Real.pi * (j.val : ℝ) / 3 =
      2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / 3 by ring]
  rcases hval with h | h | h | h <;> rw [h]
  · rw [show 2 * Real.pi * (-1 : ℝ) / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg,
      cos_two_pi_div_three]
  · rw [mul_one, cos_two_pi_div_three]
  · rw [show 2 * Real.pi * (-2 : ℝ) / 3 = -(2 * Real.pi * 2 / 3) by ring, Real.cos_neg,
      cos_four_pi_div_three]
  · exact cos_four_pi_div_three

/-- The three equatorial centers `SimpleGraph.k3SphereCenter` sum to `0` in `ℝ³`. -/
@[simp, grind =]
theorem sum_k3SphereCenter :
    ∑ i : Fin 3, (k3SphereCenter i : EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [Fin.sum_univ_three, k3SphereCenter_def, k3SphereCenter_def, k3SphereCenter_def]
  simp only [TauCeti.coe_greatCircle_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, mul_one,
    Real.cos_zero, Real.sin_zero, cos_two_pi_div_three, cos_four_pi_div_three]
  have hs1 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have hs2 : Real.sin (2 * Real.pi * 2 / 3) = -Real.sin (Real.pi / 3) := by
    rw [show (2 * Real.pi * 2 / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi]
  rw [hs1, hs2]
  module

private lemma k3_third_ne :
    ∀ i j : Fin 3, i ≠ j →
      -(i + j) ≠ i ∧ -(i + j) ≠ j ∧ ({i, j, -(i + j)} : Finset (Fin 3)) = Finset.univ := by
  decide

/-- Explicit boundary-centered kissing spherical cap packing of the triangle graph
`completeGraph (Fin 3)` with boundary `Finset.univ`, placing cap centers at angles `0`, `2π / 3`,
and `4π / 3` on the equatorial great circle in the `(x, y)`-plane with chordal radius `1`
(angular radius `π / 3`, kissing at `-k3SphereCenter (-(i + j))`). -/
noncomputable def centeredKissingCapPackingCompleteGraphFinThree :
    CenteredKissingCapPacking (completeGraph (Fin 3)) Finset.univ where
  center := k3SphereCenter
  radius := fun _ ↦ 1
  radius_pos := fun _ ↦ zero_lt_one
  radius_le_two := fun _ ↦ by norm_num
  pairwise_disjoint := fun i j hij ↦
    Set.disjoint_left.mpr fun u hui huj ↦ by
      rw [mem_openSphericalCap] at hui huj
      obtain ⟨hki, hkj, hperm⟩ := k3_third_ne i j hij
      set k : Fin 3 := -(i + j)
      have hsum0 : (k3SphereCenter i : EuclideanSpace ℝ (Fin 3)) +
          (k3SphereCenter j : EuclideanSpace ℝ (Fin 3)) +
          (k3SphereCenter k : EuclideanSpace ℝ (Fin 3)) = 0 := by
        have h1 := sum_k3SphereCenter
        rw [← hperm, Finset.sum_insert (by simp [hij, hki.symm]),
          Finset.sum_insert (by simp [hkj.symm]), Finset.sum_singleton, ← add_assoc] at h1
        exact h1
      have hinner0 :
          ⟪(u : EuclideanSpace ℝ (Fin 3)), (k3SphereCenter i : EuclideanSpace ℝ (Fin 3))⟫ +
            ⟪(u : EuclideanSpace ℝ (Fin 3)), (k3SphereCenter j : EuclideanSpace ℝ (Fin 3))⟫ +
            ⟪(u : EuclideanSpace ℝ (Fin 3)),
              (k3SphereCenter k : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
        rw [← inner_add_right, ← inner_add_right, hsum0, inner_zero_right]
      have hcs := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin 3))
        (k3SphereCenter k : EuclideanSpace ℝ (Fin 3))
      rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (k3SphereCenter k), mul_one] at hcs
      have hlo := (abs_le.mp hcs).1
      norm_num at hui huj
      linarith
  kissing := fun {i j} hij ↦ by
    obtain ⟨hki, hkj, _⟩ := k3_third_ne i j hij
    refine ⟨-k3SphereCenter (-(i + j)), ?_⟩
    simp only [Set.mem_inter_iff, mem_closedSphericalCap, coe_neg_sphere, inner_neg_left,
      inner_k3SphereCenter_of_ne hki, inner_k3SphereCenter_of_ne hkj]
    norm_num
  sum_center_boundary := sum_k3SphereCenter

/-- `completeGraph (Fin 3)` admits a boundary-centered kissing spherical cap packing on `S²` with
respect to `Finset.univ`. -/
theorem admitsCenteredKissingCapPacking_completeGraph_fin_three :
    (completeGraph (Fin 3)).AdmitsCenteredKissingCapPacking Finset.univ :=
  ⟨centeredKissingCapPackingCompleteGraphFinThree⟩

/-- Positive `[Nontrivial]` witness on `Fin 2`: `completeGraph (Fin 2)` admits a centered kissing
cap packing on `Finset.univ` and has zero planar skewness. -/
theorem admitsCenteredKissingCapPacking_and_planarSkewness_zero_completeGraph_fin2 :
    (completeGraph (Fin 2)).AdmitsCenteredKissingCapPacking Finset.univ ∧
      (completeGraph (Fin 2)).planarSkewness = 0 :=
  ⟨admitsCenteredKissingCapPacking_of_card_eq_two (completeGraph (Fin 2)) (Fintype.card_fin 2),
    (planarSkewness_eq_zero_iff_isTopologicallyPlanar _).mpr
      (isTopologicallyPlanar_of_card_le_four _ (by simp))⟩

/-- Negative `[Nontrivial]` separation witness on `Fin 3`: `completeGraph (Fin 3)` does NOT admit
a centered kissing cap packing with respect to a singleton boundary `{0}`, since every cap center
lies on the unit sphere `S²` and therefore has norm `1 ≠ 0`. -/
theorem not_admitsCenteredKissingCapPacking_singleton_fin3 :
    ¬ (completeGraph (Fin 3)).AdmitsCenteredKissingCapPacking {(0 : Fin 3)} := by
  rintro ⟨P⟩
  have hsum := P.sum_center_boundary
  rw [Finset.sum_singleton] at hsum
  have hnorm : ‖(P.center 0 : EuclideanSpace ℝ (Fin 3))‖ = 1 := P.norm_center 0
  rw [hsum, norm_zero] at hnorm
  norm_num at hnorm

/-- Negative `[Nontrivial]` planarity / positive planar-skewness separation witness on `Fin 5`:
by Kuratowski's theorem (`SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5`), the complete
graph `completeGraph (Fin 5)` ($K_5$) is not topologically planar and therefore has strictly
positive planar skewness `0 < (completeGraph (Fin 5)).planarSkewness`. -/
theorem planarSkewness_completeGraph_fin5_pos :
    0 < (completeGraph (Fin 5)).planarSkewness := by
  rw [Nat.pos_iff_ne_zero, ne_eq, planarSkewness_eq_zero_iff_isTopologicallyPlanar]
  exact not_isTopologicallyPlanar_completeGraph_fin5

end ConcretePackingsAndWitnesses

end SimpleGraph

end
