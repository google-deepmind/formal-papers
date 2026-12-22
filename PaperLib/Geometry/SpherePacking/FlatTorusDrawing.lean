module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Basic
public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Path

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Flat Square Torus Area Bounds and Geodesic Graph Drawings

Pushforward Lebesgue area measure on the two-dimensional flat square torus
`Dynamics.EuclideanTorus 2` (`ℝ² / ℤ²`), exact open-ball area for radius `τ ≤ 1 / 4`, the
packing-area inequality `(S.ncard : ℝ) * Real.pi * (min r (1 / 4)) ^ 2 ≤ 1`, and crossing-free
straight-line geodesic graph drawings on `Dynamics.EuclideanTorus 2`.

## Main declarations

- **Flat square torus measure & packing bounds**:
  `EuclideanGeometry.euclideanTorusFundamentalDomain`,
  `EuclideanGeometry.euclideanTorusMeasure`, `EuclideanGeometry.euclideanTorusMeasure_univ`,
  `EuclideanGeometry.euclideanTorusMeasure_image_eq_volume`,
  `EuclideanGeometry.euclideanTorusMeasure_ball`,
  `EuclideanGeometry.IsSpherePacking.ncard_mul_pi_le_one_euclideanTorus`,
  `EuclideanGeometry.IsSpherePacking.lt_quarter_of_six_le_ncard_euclideanTorus`,
  `EuclideanGeometry.IsSpherePacking.diameter_sq_le_two_div_three_pi_of_six_le`.
- **Geodesic graph drawings on `EuclideanTorus 2`**: `EuclideanGeometry.torusSegmentPath`,
  `EuclideanGeometry.IsTorusGeodesicDrawing`, `EuclideanGeometry.IsToroidalGeodesicEmbeddable`,
  `EuclideanGeometry.IsTorusGeodesicDrawing.mono`,
  `EuclideanGeometry.IsTorusGeodesicDrawing.comap_copy`,
  `EuclideanGeometry.IsTorusGeodesicDrawing.isGeodesic_of_lifts`,
  `EuclideanGeometry.exists_nontrivial_isToroidalGeodesicEmbeddable`,
  `EuclideanGeometry.exists_not_isTorusGeodesicDrawing`.

## References

* Cédric Lorand, *K5 and K3,3 are Toroidal Penny Graphs*, arXiv:2410.10673 (2024) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Dynamics Function MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise Real unitInterval

/-! ### 1. Flat square torus area measure and sphere-packing area bounds -/

section TorusMeasure

/-- The unit square fundamental domain `[0, 1)²` for `euclideanIntLattice 2` in `ℝ²`. -/
noncomputable def euclideanTorusFundamentalDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- Explicit unfolding of `EuclideanGeometry.euclideanTorusFundamentalDomain`. -/
theorem euclideanTorusFundamentalDomain_def :
    euclideanTorusFundamentalDomain =
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := rfl

/-- Membership characterization for `EuclideanGeometry.euclideanTorusFundamentalDomain`. -/
@[simp, grind =]
theorem mem_euclideanTorusFundamentalDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ euclideanTorusFundamentalDomain ↔ ∀ i : Fin 2, x i ∈ Set.Ico (0 : ℝ) 1 := by
  change (∀ i : Fin 2, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr x i ∈ Set.Ico (0 : ℝ) 1) ↔
    _
  simp

/-- `euclideanTorusFundamentalDomain` is measurable in `ℝ²`. -/
theorem measurableSet_euclideanTorusFundamentalDomain :
    MeasurableSet euclideanTorusFundamentalDomain :=
  ZSpan.fundamentalDomain_measurableSet (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private lemma span_euclideanIntLattice_eq :
    (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).toAddSubgroup =
      euclideanIntLattice 2 := by
  ext x
  simp only [AddSubgroup.mem_mk, mem_euclideanIntLattice_iff]
  change x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ↔ _
  constructor
  · intro hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [euclideanIntCastHom_apply, Fin.sum_univ_two]
  · rintro ⟨k, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨k, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [euclideanIntCastHom_apply, Fin.sum_univ_two]

/-- `euclideanTorusFundamentalDomain` is an additive fundamental domain for
`euclideanIntLattice 2` with respect to Lebesgue measure on `ℝ²`. -/
theorem isAddFundamentalDomain_euclideanTorusFundamentalDomain :
    IsAddFundamentalDomain (euclideanIntLattice 2) euclideanTorusFundamentalDomain volume := by
  rw [← span_euclideanIntLattice_eq]
  exact ZSpan.isAddFundamentalDomain' (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis volume

/-- The Lebesgue area of the unit square fundamental domain `[0, 1)²` is `1`. -/
theorem volume_euclideanTorusFundamentalDomain :
    volume euclideanTorusFundamentalDomain = 1 := by
  let bPi : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  have hpre : WithLp.toLp 2 ⁻¹' euclideanTorusFundamentalDomain = ZSpan.fundamentalDomain bPi := by
    ext c
    simp only [Set.mem_preimage, mem_euclideanTorusFundamentalDomain_iff,
      ZSpan.mem_fundamentalDomain, bPi, Module.Basis.map_repr, LinearEquiv.trans_apply,
      WithLp.linearEquiv_symm_apply]
    simp
  have hvol : volume euclideanTorusFundamentalDomain = volume (ZSpan.fundamentalDomain bPi) := by
    rw [← hpre]
    exact ((PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_euclideanTorusFundamentalDomain.nullMeasurableSet).symm
  rw [hvol, ZSpan.volume_fundamentalDomain bPi]
  have hdet : (Matrix.of bPi).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [bPi]
  rw [hdet, abs_one, ENNReal.ofReal_one]

/-- The canonical pushforward Lebesgue area measure on `Dynamics.EuclideanTorus 2`. -/
noncomputable def euclideanTorusMeasure : Measure (EuclideanTorus 2) :=
  (volume.restrict euclideanTorusFundamentalDomain).map (euclideanTorusMk 2)

/-- Definitional unfolding of `EuclideanGeometry.euclideanTorusMeasure`. -/
theorem euclideanTorusMeasure_def :
    euclideanTorusMeasure =
      (volume.restrict euclideanTorusFundamentalDomain).map (euclideanTorusMk 2) := rfl

private lemma measurable_euclideanTorusMk : Measurable (euclideanTorusMk 2) :=
  QuotientAddGroup.measurable_coe

/-- Evaluation of `EuclideanGeometry.euclideanTorusMeasure` on a measurable subset of
`EuclideanTorus 2`. -/
theorem euclideanTorusMeasure_apply {s : Set (EuclideanTorus 2)} (hs : MeasurableSet s) :
    euclideanTorusMeasure s =
      volume (euclideanTorusMk 2 ⁻¹' s ∩ euclideanTorusFundamentalDomain) := by
  rw [euclideanTorusMeasure_def, Measure.map_apply measurable_euclideanTorusMk hs,
    Measure.restrict_apply (measurable_euclideanTorusMk hs)]

private lemma preimage_euclideanTorusMk_image (s : Set (EuclideanSpace ℝ (Fin 2))) :
    euclideanTorusMk 2 ⁻¹' (euclideanTorusMk 2 '' s) =
      ⋃ g : euclideanIntLattice 2, g +ᵥ s := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_vadd_set,
    AddSubgroup.vadd_def, vadd_eq_add, euclideanTorusMk_eq_iff]
  constructor
  · rintro ⟨y, hy, hdiff⟩
    exact ⟨⟨x - y, by simpa using (euclideanIntLattice 2).neg_mem hdiff⟩, y, hy,
      sub_add_cancel x y⟩
  · rintro ⟨g, y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [show y - ((g : EuclideanSpace ℝ (Fin 2)) + y) = -(g : EuclideanSpace ℝ (Fin 2)) by abel]
    exact (euclideanIntLattice 2).neg_mem g.property

/-- The image under `euclideanTorusMk 2` of any measurable set in `ℝ²` is measurable in
`EuclideanTorus 2`. -/
theorem measurableSet_image_euclideanTorusMk {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) : MeasurableSet (euclideanTorusMk 2 '' s) := by
  change MeasurableSet (euclideanTorusMk 2 ⁻¹' (euclideanTorusMk 2 '' s))
  rw [preimage_euclideanTorusMk_image]
  have _ : Countable (euclideanIntLattice 2) :=
    Function.Surjective.countable
      (f := fun k : Fin 2 → ℤ ↦ (⟨euclideanIntCastHom 2 k, ⟨k, rfl⟩⟩ : euclideanIntLattice 2))
      fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  exact MeasurableSet.iUnion fun g ↦ hs.const_vadd g

/-- The total Lebesgue area of `Dynamics.EuclideanTorus 2` is `1`. -/
theorem euclideanTorusMeasure_univ : euclideanTorusMeasure Set.univ = 1 := by
  rw [euclideanTorusMeasure_apply MeasurableSet.univ, Set.preimage_univ, Set.univ_inter,
    volume_euclideanTorusFundamentalDomain]

/-- `EuclideanGeometry.euclideanTorusMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEuclideanTorusMeasure :
    IsProbabilityMeasure euclideanTorusMeasure where
  measure_univ := euclideanTorusMeasure_univ

/-- If the integer-lattice translates of a measurable set `s ⊆ ℝ²` are pairwise a.e.-disjoint,
then its projection to `EuclideanTorus 2` has torus measure equal to `volume s`. -/
theorem euclideanTorusMeasure_image_eq_volume {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun g : euclideanIntLattice 2 ↦ g +ᵥ s)) :
    euclideanTorusMeasure (euclideanTorusMk 2 '' s) = volume s := by
  have _ : Countable (euclideanIntLattice 2) :=
    Function.Surjective.countable
      (f := fun k : Fin 2 → ℤ ↦ (⟨euclideanIntCastHom 2 k, ⟨k, rfl⟩⟩ : euclideanIntLattice 2))
      fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  rw [euclideanTorusMeasure_apply (measurableSet_image_euclideanTorusMk hs),
    preimage_euclideanTorusMk_image, Set.iUnion_inter]
  have hdisj' : Pairwise (Function.onFun (AEDisjoint volume)
      fun g : euclideanIntLattice 2 ↦ (g +ᵥ s) ∩ euclideanTorusFundamentalDomain) :=
    fun g₁ g₂ hne ↦ (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_iUnion₀ hdisj' fun g ↦
    (hs.const_vadd g).nullMeasurableSet.inter
      measurableSet_euclideanTorusFundamentalDomain.nullMeasurableSet]
  exact (isAddFundamentalDomain_euclideanTorusFundamentalDomain.measure_eq_tsum s).symm

/-- Every open ball `Metric.ball p τ` of radius `0 ≤ τ ≤ 1 / 4` on `Dynamics.EuclideanTorus 2`
has torus measure `π * τ ^ 2`. -/
theorem euclideanTorusMeasure_ball (p : EuclideanTorus 2) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ4 : τ ≤ 1 / 4) :
    euclideanTorusMeasure (Metric.ball p τ) = ENNReal.ofReal (Real.pi * τ ^ 2) := by
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  have hball_eq : Metric.ball (euclideanTorusMk 2 x) τ = euclideanTorusMk 2 '' Metric.ball x τ :=
    (bijOn_euclideanTorusMk_ball x hτ4).image_eq.symm
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun g : euclideanIntLattice 2 ↦ g +ᵥ Metric.ball x τ) := by
    intro g₁ g₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    rcases Set.mem_vadd_set.mp hz₁ with ⟨y₁, hy₁, rfl⟩
    rcases Set.mem_vadd_set.mp hz₂ with ⟨y₂, hy₂, heq⟩
    change (g₂ : EuclideanSpace ℝ (Fin 2)) + y₂ = (g₁ : EuclideanSpace ℝ (Fin 2)) + y₁ at heq
    have hdiff : (g₁ : EuclideanSpace ℝ (Fin 2)) - (g₂ : EuclideanSpace ℝ (Fin 2)) = y₂ - y₁ := by
      calc (g₁ : EuclideanSpace ℝ (Fin 2)) - (g₂ : EuclideanSpace ℝ (Fin 2))
          = ((g₁ : EuclideanSpace ℝ (Fin 2)) + y₁) - ((g₂ : EuclideanSpace ℝ (Fin 2)) + y₁) := by
            abel
        _ = ((g₂ : EuclideanSpace ℝ (Fin 2)) + y₂) - ((g₂ : EuclideanSpace ℝ (Fin 2)) + y₁) := by
            rw [heq]
        _ = y₂ - y₁ := by abel
    have hge : 1 ≤ ‖(g₁ : EuclideanSpace ℝ (Fin 2)) - (g₂ : EuclideanSpace ℝ (Fin 2))‖ :=
      one_le_norm_of_mem_euclideanIntLattice_ne_zero
        ((euclideanIntLattice 2).sub_mem g₁.property g₂.property)
        fun h0 ↦ hne (Subtype.ext (sub_eq_zero.mp h0))
    have hlt : ‖y₂ - y₁‖ < 1 := by
      rw [← dist_eq_norm]
      have h1 := Metric.mem_ball.mp hy₁
      have h2 := Metric.mem_ball.mp hy₂
      linarith [dist_triangle y₂ x y₁, dist_comm x y₁]
    linarith [hdiff ▸ hge]
  rw [hball_eq, euclideanTorusMeasure_image_eq_volume measurableSet_ball hdisj]
  have hvol_eq : volume (Metric.ball x τ) = volume (Metric.closedBall x τ) := by
    have hsub : Metric.closedBall x τ = Metric.ball x τ ∪ Metric.sphere x τ := by
      ext z; simp [Metric.mem_closedBall, le_iff_lt_or_eq]
    have hdisj_bs : Disjoint (Metric.ball x τ) (Metric.sphere x τ) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ (Metric.mem_ball.mp hz1).ne (Metric.mem_sphere.mp hz2)
    rw [hsub, measure_union hdisj_bs isClosed_sphere.measurableSet,
      Measure.addHaar_sphere volume x τ, add_zero]
  rw [hvol_eq, EuclideanSpace.volume_closedBall_fin_two x τ, mul_comm,
    ← ENNReal.ofReal_pow hτ0, ← ENNReal.ofReal_mul Real.pi_nonneg]

/-- Packing area bound on `Dynamics.EuclideanTorus 2`: for any finite radius-`r` sphere packing `S`
on the flat square torus, `(S.ncard : ℝ) * Real.pi * (min r (1 / 4)) ^ 2 ≤ 1`. -/
theorem IsSpherePacking.ncard_mul_pi_le_one_euclideanTorus {r : ℝ}
    {S : Set (EuclideanTorus 2)} (hS : IsSpherePacking r S) (hfin : S.Finite) :
    (S.ncard : ℝ) * Real.pi * (min r (1 / 4)) ^ 2 ≤ 1 := by
  let τ : ℝ := min r (1 / 4)
  have hτ0 : 0 ≤ τ := le_min hS.pos.le (by norm_num)
  have hτ4 : τ ≤ 1 / 4 := min_le_right r (1 / 4)
  have hτr : τ ≤ r := min_le_left r (1 / 4)
  let _ : Fintype S := hfin.fintype
  have hdisj : (hfin.toFinset : Set (EuclideanTorus 2)).PairwiseDisjoint
      (fun p ↦ Metric.ball p τ) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro z hzp hzq
    have hdpq : 2 * r ≤ dist p q :=
      hS.dist_le (hfin.mem_toFinset.mp hp) (hfin.mem_toFinset.mp hq) hpq
    have hzp' : dist p z < τ := by simpa [dist_comm] using Metric.mem_ball.mp hzp
    have hzq' : dist z q < τ := Metric.mem_ball.mp hzq
    linarith [dist_triangle p z q]
  have hmeas : ∀ p ∈ S, MeasurableSet (Metric.ball p τ) := fun _ _ ↦ measurableSet_ball
  have hsum : ∑ p ∈ hfin.toFinset, euclideanTorusMeasure (Metric.ball p τ) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj fun p hp ↦ hmeas p (hfin.mem_toFinset.mp hp),
      ← euclideanTorusMeasure_univ]
    exact measure_mono (Set.subset_univ _)
  have hterm : ∀ p ∈ hfin.toFinset,
      euclideanTorusMeasure (Metric.ball p τ) = ENNReal.ofReal (Real.pi * τ ^ 2) :=
    fun p _ ↦ euclideanTorusMeasure_ball p hτ0 hτ4
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hsum
  rw [Set.ncard_eq_toFinset_card S hfin]
  linarith

/-- Any radius-`r` sphere packing on `Dynamics.EuclideanTorus 2` with at least `6` centers must
satisfy `r < 1 / 4`. -/
theorem IsSpherePacking.lt_quarter_of_six_le_ncard_euclideanTorus {r : ℝ}
    {S : Set (EuclideanTorus 2)} (hS : IsSpherePacking r S) (hfin : S.Finite)
    (hcard : 6 ≤ S.ncard) : r < 1 / 4 := by
  by_contra hge
  push Not at hge
  have harea := hS.ncard_mul_pi_le_one_euclideanTorus hfin
  rw [min_eq_right hge] at harea
  have h6 : (6 : ℝ) ≤ S.ncard := by exact_mod_cast hcard
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- Any radius-`r` sphere packing on `Dynamics.EuclideanTorus 2` with at least `6` centers has
packing diameter squared `(2 * r) ^ 2 ≤ 2 / (3 * Real.pi)`. -/
theorem IsSpherePacking.diameter_sq_le_two_div_three_pi_of_six_le {r : ℝ}
    {S : Set (EuclideanTorus 2)} (hS : IsSpherePacking r S) (hfin : S.Finite)
    (hcard : 6 ≤ S.ncard) : (2 * r) ^ 2 ≤ 2 / (3 * Real.pi) := by
  have hr4 := hS.lt_quarter_of_six_le_ncard_euclideanTorus hfin hcard
  have harea := hS.ncard_mul_pi_le_one_euclideanTorus hfin
  rw [min_eq_left hr4.le] at harea
  have h6 : (6 : ℝ) ≤ S.ncard := by exact_mod_cast hcard
  have h6pi : 6 * Real.pi * r ^ 2 ≤ 1 := by
    have hnn : 0 ≤ Real.pi * r ^ 2 := by positivity
    nlinarith
  have h3pi : 0 < 3 * Real.pi := by positivity [Real.pi_pos]
  rw [le_div_iff₀ h3pi]
  nlinarith

end TorusMeasure

/-! ### 2. Straight-line geodesic graph drawings on `EuclideanTorus 2` -/

section TorusGeodesicDrawing

variable {V W : Type*}

/-- The straight-line geodesic path on `Dynamics.EuclideanTorus 2` starting at `p` with lift
displacement vector `w ∈ ℝ²`. -/
def torusSegmentPath (p : EuclideanTorus 2) (w : EuclideanSpace ℝ (Fin 2)) :
    _root_.Path p (p + euclideanTorusMk 2 w) where
  toFun t := p + euclideanTorusMk 2 ((t : ℝ) • w)
  continuous_toFun := continuous_const.add
    ((continuous_euclideanTorusMk 2).comp (continuous_subtypeVal.smul continuous_const))
  source' := by simp
  target' := by simp

/-- Definitional unfolding of `EuclideanGeometry.torusSegmentPath`. -/
theorem torusSegmentPath_def (p : EuclideanTorus 2) (w : EuclideanSpace ℝ (Fin 2)) :
    torusSegmentPath p w =
      { toFun := fun t ↦ p + euclideanTorusMk 2 ((t : ℝ) • w)
        continuous_toFun := continuous_const.add
          ((continuous_euclideanTorusMk 2).comp (continuous_subtypeVal.smul continuous_const))
        source' := by simp
        target' := by simp } := rfl

/-- Evaluation of `EuclideanGeometry.torusSegmentPath`. -/
@[simp, grind =]
theorem torusSegmentPath_apply (p : EuclideanTorus 2) (w : EuclideanSpace ℝ (Fin 2)) (t : I) :
    torusSegmentPath p w t = p + euclideanTorusMk 2 ((t : ℝ) • w) := rfl

/-- A **crossing-free geodesic drawing** of a simple graph `G` on `Dynamics.EuclideanTorus 2`
consists of an injective vertex placement `ν : V → EuclideanTorus 2` and geodesic paths `γ h`
lifting to straight line segments in `ℝ²` (`t ↦ ν u + euclideanTorusMk 2 (t • w)`) such that
each `γ h` is injective, reversal-symmetric in trace, misses all placed vertices on its open
interior, and distinct unoriented edges have disjoint open interiors. -/
def IsTorusGeodesicDrawing (G : SimpleGraph V) (ν : V → EuclideanTorus 2)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v),
      ∃ w : EuclideanSpace ℝ (Fin 2),
        w ≠ 0 ∧ ∀ t : I, γ h t = ν u + euclideanTorusMk 2 ((t : ℝ) • w)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (x : V), ν x ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

/-- Explicit unfolding of `EuclideanGeometry.IsTorusGeodesicDrawing`. -/
theorem isTorusGeodesicDrawing_def (G : SimpleGraph V) (ν : V → EuclideanTorus 2)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsTorusGeodesicDrawing G ν γ ↔
      Injective ν ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v),
          ∃ w : EuclideanSpace ℝ (Fin 2),
            w ≠ 0 ∧ ∀ t : I, γ h t = ν u + euclideanTorusMk 2 ((t : ℝ) • w)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (x : V), ν x ∉ γ h '' Ioo (0 : I) 1) ∧
        ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
          s(u, v) ≠ s(u', v') →
            Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := Iff.rfl

/-- A simple graph `G` is **geodesically embeddable on the flat torus** when it admits a
crossing-free geodesic drawing on `Dynamics.EuclideanTorus 2`. -/
def IsToroidalGeodesicEmbeddable (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → EuclideanTorus 2) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsTorusGeodesicDrawing G ν γ

/-- Explicit unfolding of `EuclideanGeometry.IsToroidalGeodesicEmbeddable`. -/
theorem isToroidalGeodesicEmbeddable_def (G : SimpleGraph V) :
    IsToroidalGeodesicEmbeddable G ↔
      ∃ (ν : V → EuclideanTorus 2) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsTorusGeodesicDrawing G ν γ := Iff.rfl

/-- Every crossing-free geodesic drawing on `EuclideanTorus 2` restricts to any spanning
subgraph. -/
theorem IsTorusGeodesicDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {ν : V → EuclideanTorus 2} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsTorusGeodesicDrawing G ν γ) :
    IsTorusGeodesicDrawing H ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.1, fun _ _ h ↦ hD.2.1 (hle h), fun _ _ h ↦ hD.2.2.1 (hle h),
    fun _ _ h ↦ hD.2.2.2.1 (hle h), fun _ _ h x ↦ hD.2.2.2.2.1 (hle h) x,
    fun _ _ _ _ h h' hne ↦ hD.2.2.2.2.2 (hle h) (hle h') hne⟩

/-- Spanning-subgraph monotonicity of `EuclideanGeometry.IsToroidalGeodesicEmbeddable`. -/
theorem IsToroidalGeodesicEmbeddable.mono {H G : SimpleGraph V} (hle : H ≤ G)
    (hG : IsToroidalGeodesicEmbeddable G) : IsToroidalGeodesicEmbeddable H :=
  let ⟨ν, γ, hD⟩ := hG
  ⟨ν, fun _ _ h ↦ γ (hle h), hD.mono hle⟩

/-- Pullback of a crossing-free geodesic drawing along a graph copy `f : H ↪g G`. -/
theorem IsTorusGeodesicDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) {ν : V → EuclideanTorus 2}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsTorusGeodesicDrawing G ν γ) :
    IsTorusGeodesicDrawing H (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) :=
  ⟨hD.1.comp f.injective, fun _ _ h ↦ hD.2.1 (f.toHom.map_adj h),
    fun _ _ h ↦ hD.2.2.1 (f.toHom.map_adj h), fun _ _ h ↦ hD.2.2.2.1 (f.toHom.map_adj h),
    fun _ _ h x ↦ hD.2.2.2.2.1 (f.toHom.map_adj h) (f x),
    fun _ _ _ _ h h' hne ↦ hD.2.2.2.2.2 (f.toHom.map_adj h) (f.toHom.map_adj h') fun heq ↦
      hne (by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [f.injective h1, f.injective h2]
        · rw [f.injective h1, f.injective h2, Sym2.eq_swap])⟩

/-- Induced-subgraph permanence of `EuclideanGeometry.IsToroidalGeodesicEmbeddable`. -/
theorem IsToroidalGeodesicEmbeddable.induce {G : SimpleGraph V}
    (hG : IsToroidalGeodesicEmbeddable G) (s : Set V) :
    IsToroidalGeodesicEmbeddable (G.induce s) :=
  let ⟨ν, _, hD⟩ := hG
  ⟨ν ∘ (SimpleGraph.Copy.induce G s), _, hD.comap_copy (SimpleGraph.Copy.induce G s)⟩

/-- Construct a crossing-free geodesic drawing on `Dynamics.EuclideanTorus 2` from vertex lifts
`nuLift : V → ℝ²` and skew-symmetric edge displacement vectors `vec h` whose open interiors avoid
integer-lattice translates of vertices and other edges. -/
theorem IsTorusGeodesicDrawing.isGeodesic_of_lifts (G : SimpleGraph V)
    (nuLift : V → EuclideanSpace ℝ (Fin 2))
    (vec : ∀ ⦃u v : V⦄, G.Adj u v → EuclideanSpace ℝ (Fin 2))
    (hinj : Injective (fun v ↦ euclideanTorusMk 2 (nuLift v)))
    (hvec_ne : ∀ ⦃u v : V⦄ (h : G.Adj u v), vec h ≠ 0)
    (hvec_eq : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      euclideanTorusMk 2 (nuLift u) + euclideanTorusMk 2 (vec h) = euclideanTorusMk 2 (nuLift v))
    (hvec_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), vec h.symm = -vec h)
    (harc_inj : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      Injective fun t : I ↦ euclideanTorusMk 2 (nuLift u + (t : ℝ) • vec h))
    (havoidV : ∀ ⦃u v : V⦄ (h : G.Adj u v) (x : V) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      ∀ m : Fin 2 → ℤ, nuLift u + t • vec h ≠ nuLift x + euclideanIntCastHom 2 m)
    (hdisjE : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → ∀ (t s : ℝ), t ∈ Ioo (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 →
        ∀ m : Fin 2 → ℤ,
          nuLift u + t • vec h ≠ nuLift u' + s • vec h' + euclideanIntCastHom 2 m) :
    IsTorusGeodesicDrawing G (fun v ↦ euclideanTorusMk 2 (nuLift v))
      (fun u _ h ↦ (torusSegmentPath (euclideanTorusMk 2 (nuLift u)) (vec h)).cast rfl
        (hvec_eq h).symm) := by
  let ν : V → EuclideanTorus 2 := fun v ↦ euclideanTorusMk 2 (nuLift v)
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    (torusSegmentPath (ν u) (vec h)).cast rfl (hvec_eq h).symm
  refine ⟨hinj, fun u v h ↦ ⟨vec h, hvec_ne h, fun _ ↦ rfl⟩,
    fun u v h ↦ ?_, fun u v h ↦ ?_, fun u v h x ↦ ?_, fun u v u' v' h h' hne ↦ ?_⟩
  · have hfn : (fun t : I ↦ γ h t) =
        fun t : I ↦ euclideanTorusMk 2 (nuLift u + (t : ℝ) • vec h) := by
      ext t
      change euclideanTorusMk 2 (nuLift u) + euclideanTorusMk 2 ((t : ℝ) • vec h) = _
      rw [← map_add]
    change Injective (fun t : I ↦ γ h t)
    rw [hfn]
    exact harc_inj h
  · have hsymm : ∀ t : I, γ h.symm t = γ h (σ t) := fun t ↦ by
      change euclideanTorusMk 2 (nuLift v) + euclideanTorusMk 2 ((t : ℝ) • vec h.symm) =
        euclideanTorusMk 2 (nuLift u) + euclideanTorusMk 2 (((1 - (t : ℝ)) • vec h))
      rw [hvec_symm h, smul_neg, map_neg, ← hvec_eq h, sub_smul, one_smul, map_sub]
      abel
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨σ t, (hsymm t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨σ t, (hsymm (σ t)).trans (congrArg (γ h) (Subtype.ext (by simp)))⟩
  · rintro ⟨t, ht, hEq⟩
    have ht' : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Subtype.mk_lt_mk.mp ht.1, Subtype.mk_lt_mk.mp ht.2⟩
    have hmk : euclideanTorusMk 2 (nuLift u + (t : ℝ) • vec h) =
        euclideanTorusMk 2 (nuLift x) := by
      simpa [γ, ν, map_add] using hEq
    obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hmk)
    exact havoidV h x (t : ℝ) ht' m (by rw [hm]; abel)
  · rw [Set.disjoint_left]
    rintro z ⟨t, ht, htEq⟩ ⟨s, hs, hsEq⟩
    have ht' : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Subtype.mk_lt_mk.mp ht.1, Subtype.mk_lt_mk.mp ht.2⟩
    have hs' : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Subtype.mk_lt_mk.mp hs.1, Subtype.mk_lt_mk.mp hs.2⟩
    have hmk : euclideanTorusMk 2 (nuLift u + (t : ℝ) • vec h) =
        euclideanTorusMk 2 (nuLift u' + (s : ℝ) • vec h') := by
      have h1 : γ h t = euclideanTorusMk 2 (nuLift u + (t : ℝ) • vec h) := by
        change ν u + euclideanTorusMk 2 ((t : ℝ) • vec h) = _; rw [← map_add]
      have h2 : γ h' s = euclideanTorusMk 2 (nuLift u' + (s : ℝ) • vec h') := by
        change ν u' + euclideanTorusMk 2 ((s : ℝ) • vec h') = _; rw [← map_add]
      rw [← h1, ← h2, htEq, hsEq]
    obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hmk)
    exact hdisjE h h' hne (t : ℝ) (s : ℝ) ht' hs' m (by rw [hm]; abel)

/-- Positive witness: `K₂` (`SimpleGraph.completeGraph (Fin 2)`) is geodesically embeddable on
`Dynamics.EuclideanTorus 2`. -/
theorem exists_nontrivial_isToroidalGeodesicEmbeddable :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), IsToroidalGeodesicEmbeddable G := by
  let nuLift : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | 1 => WithLp.toLp 2 ![1 / 2, 0]
  let vec : ∀ ⦃u v : Fin 2⦄,
      (SimpleGraph.completeGraph (Fin 2)).Adj u v → EuclideanSpace ℝ (Fin 2)
    | 0, 1, _ => WithLp.toLp 2 ![1 / 2, 0]
    | 1, 0, _ => WithLp.toLp 2 ![-1 / 2, 0]
    | 0, 0, h | 1, 1, h => (h rfl).elim
  have hD : IsTorusGeodesicDrawing (SimpleGraph.completeGraph (Fin 2))
      (fun v ↦ euclideanTorusMk 2 (nuLift v))
      (fun u v h ↦ (torusSegmentPath (euclideanTorusMk 2 (nuLift u)) (vec h)).cast rfl
        (by
          fin_cases u <;> fin_cases v
          · exact absurd rfl h
          · simp [nuLift, vec]
          · simp only [nuLift, vec]
            exact euclideanTorusMk_eq_iff.mpr
              ⟨![0, 0], by ext i; fin_cases i <;> simp; norm_num⟩
          · exact absurd rfl h)) := by
    refine IsTorusGeodesicDrawing.isGeodesic_of_lifts (SimpleGraph.completeGraph (Fin 2))
      nuLift vec ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hab)
        have hm0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hm
        simp only [euclideanIntCastHom_apply, nuLift, zero_sub] at hm0
        have hmEq : (m 0 : ℝ) = -(1 / 2 : ℝ) := by simpa using hm0
        have hlt : |(m 0 : ℝ)| < 1 := by rw [hmEq]; norm_num
        have hz : m 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
        rw [hz] at hmEq; norm_num at hmEq
      · exfalso
        obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hab)
        have hm0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hm
        simp only [euclideanIntCastHom_apply, nuLift, sub_zero] at hm0
        have hmEq : (m 0 : ℝ) = (1 / 2 : ℝ) := by simpa using hm0
        have hlt : |(m 0 : ℝ)| < 1 := by rw [hmEq]; norm_num
        have hz : m 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
        rw [hz] at hmEq; norm_num at hmEq
      · rfl
    · intro u v h
      fin_cases u <;> fin_cases v
      · exact absurd rfl h
      · intro h0
        have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
        norm_num [vec] at this
      · intro h0
        have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
        norm_num [vec] at this
      · exact absurd rfl h
    · intro u v h
      fin_cases u <;> fin_cases v
      · exact absurd rfl h
      · simp [nuLift, vec]
      · simp only [nuLift, vec]
        exact euclideanTorusMk_eq_iff.mpr
          ⟨![0, 0], by ext i; fin_cases i <;> simp; norm_num⟩
      · exact absurd rfl h
    · intro u v h
      fin_cases u <;> fin_cases v
      · exact absurd rfl h
      · ext i; fin_cases i <;> simp [vec]; norm_num
      · ext i; fin_cases i <;> simp [vec]; norm_num
      · exact absurd rfl h
    · intro u v h t₁ t₂ hEq
      obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hEq)
      have hm0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hm
      fin_cases u <;> fin_cases v
      · exact absurd rfl h
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          euclideanIntCastHom_apply, nuLift, vec, zero_add] at hm0
        have ht1 : (0 : ℝ) ≤ (t₁ : ℝ) := t₁.property.1
        have ht1' : (t₁ : ℝ) ≤ 1 := t₁.property.2
        have ht2 : (0 : ℝ) ≤ (t₂ : ℝ) := t₂.property.1
        have ht2' : (t₂ : ℝ) ≤ 1 := t₂.property.2
        have hlt : |(m 0 : ℝ)| < 1 := by
          rw [hm0]; simp only [Matrix.cons_val_zero]; rw [abs_lt]; constructor <;> linarith
        have hm0z : m 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
        rw [hm0z] at hm0; simp only [Int.cast_zero, Matrix.cons_val_zero] at hm0
        exact Subtype.ext (by linarith)
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          euclideanIntCastHom_apply, nuLift, vec] at hm0
        have ht1 : (0 : ℝ) ≤ (t₁ : ℝ) := t₁.property.1
        have ht1' : (t₁ : ℝ) ≤ 1 := t₁.property.2
        have ht2 : (0 : ℝ) ≤ (t₂ : ℝ) := t₂.property.1
        have ht2' : (t₂ : ℝ) ≤ 1 := t₂.property.2
        have hlt : |(m 0 : ℝ)| < 1 := by
          rw [hm0]; simp only [Matrix.cons_val_zero]; rw [abs_lt]; constructor <;> linarith
        have hm0z : m 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
        rw [hm0z] at hm0; simp only [Int.cast_zero, Matrix.cons_val_zero] at hm0
        exact Subtype.ext (by linarith)
      · exact absurd rfl h
    · intro u v h x t ht m hEq
      have hEq0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hEq
      rcases ht with ⟨ht0, ht1⟩
      fin_cases u <;> fin_cases v <;> fin_cases x
      · exact absurd rfl h
      · exact absurd rfl h
      · simp only [PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply,
          nuLift, vec, zero_add, Matrix.cons_val_zero] at hEq0
        have : (m 0 : ℝ) = t * (1 / 2) := by linarith
        have hm0_lt : 0 < m 0 := by exact_mod_cast (by linarith : (0 : ℝ) < m 0)
        have hm0_lt1 : m 0 < 1 := by exact_mod_cast (by linarith : (m 0 : ℝ) < 1)
        omega
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply,
          nuLift, vec, zero_add, Matrix.cons_val_zero] at hEq0
        have : (m 0 : ℝ) = (t - 1) * (1 / 2) := by linarith
        have hm0_gt : -1 < m 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < m 0)
        have hm0_lt0 : m 0 < 0 := by exact_mod_cast (by linarith : (m 0 : ℝ) < 0)
        omega
      · simp only [PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
          euclideanIntCastHom_apply, nuLift, vec, Matrix.cons_val_zero] at hEq0
        have : (m 0 : ℝ) = (1 - t) * (1 / 2) := by linarith
        have hm0_gt : 0 < m 0 := by exact_mod_cast (by linarith : (0 : ℝ) < m 0)
        have hm0_lt1 : m 0 < 1 := by exact_mod_cast (by linarith : (m 0 : ℝ) < 1)
        omega
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply,
          nuLift, vec, Matrix.cons_val_zero] at hEq0
        have : (m 0 : ℝ) = -t * (1 / 2) := by linarith
        have hm0_gt : -1 < m 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < m 0)
        have hm0_lt0 : m 0 < 0 := by exact_mod_cast (by linarith : (m 0 : ℝ) < 0)
        omega
      · exact absurd rfl h
      · exact absurd rfl h
    · intro u v u' v' h h' hne
      exfalso
      fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
        first
        | exact absurd rfl h
        | exact absurd rfl h'
        | exact hne rfl
        | exact hne (Sym2.eq_swap)
  exact ⟨Fin 2, inferInstance, SimpleGraph.completeGraph (Fin 2), _, _, hD⟩

/-- Negative witness: a constant vertex map on `Fin 2` cannot support a crossing-free geodesic
drawing of `SimpleGraph.completeGraph (Fin 2)`. -/
theorem exists_not_isTorusGeodesicDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → EuclideanTorus 2)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      ¬ IsTorusGeodesicDrawing G ν γ :=
  ⟨Fin 2, inferInstance, SimpleGraph.completeGraph (Fin 2), fun _ ↦ 0,
    fun _ _ _ ↦ _root_.Path.refl 0,
    fun hD ↦ absurd (@hD.1 0 1 rfl) (by decide)⟩

end TorusGeodesicDrawing

end EuclideanGeometry
