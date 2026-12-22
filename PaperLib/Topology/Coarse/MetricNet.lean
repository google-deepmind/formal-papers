module

public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.MetricCover
public import PaperLib.Topology.MetricSpace.Doubling
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Metric Nets, Discrete Nets, Zorn Subset Extraction, and Finite Step Exhaustion

This module develops metric nets (`Metric.IsNet`) and uniformly separated discrete nets
(`Metric.IsDiscreteNet`) on pseudometric spaces, extending the closed-thickening operator
`Metric.thicken` from `PaperLib.Topology.Coarse.MetricCover` and building directly on
`Metric.IsSeparatedBy`, `Metric.IsUniformlySeparated`, and `Metric.exists_maximal_isSeparatedBy`
from `PaperLib.Topology.MetricSpace.SeparatedSet`, together with coarse density, Delone nets,
uniform local finiteness, and bounded geometry from `PaperLib.Topology.Coarse.BoundedGeometry`.

We establish:
1. **Closed-thickening calculus (`Metric.thicken`)**: negative-radius emptiness, closed-ball union
   formula, binary union, full-space thickening, comparisons with Mathlib's `Metric.thickening` and
   `Metric.cthickening`, triangle-inequality composition, and closedness/Borel measurability under
   local finiteness of the closed-ball family.
2. **Metric nets (`Metric.IsNet`) and finite step exhaustion**: characterization via open
   thickenings (`Metric.isNet_iff_exists_thickening_eq_univ`) and coarse density
   (`Metric.isNet_iff_isCoarselyDense`), upward monotonicity, thickening stability, and finite
   linear-step exhaustion (`Metric.IsNet.exists_nat_thicken_iter`,
   `Metric.IsNet.exists_nat_thickening_iter`).
3. **Discrete nets (`Metric.IsDiscreteNet`) and Delone-net bridges**: exact characterizations of
   `Metric.IsSeparatedBy` and `Metric.IsDiscreteNet` via `CoarseSpace.IsDeloneNet`.
4. **Uniform local finiteness and bounded geometry**: ball-counting characterization of
   `CoarseSpace.IsUniformlyLocallyFiniteSet` on `CoarseSpace.ofPseudoMetricSpace X`, closedness
   and Borel measurability of closed thickenings of uniformly locally finite sets, large-scale
   separation threshold under `CoarseSpace.HasBoundedGeometry`, all-scale uniform local finiteness
   under uniform ball covering and `Metric.IsDoubling`, and bounded geometry of doubling spaces.
5. **Zorn discrete-net extraction and geometric applications**: extracting a `δ`-separated discrete
   net inside any metric net (`Metric.IsNet.exists_isSeparatedBy_isDiscreteNet_subset`,
   `Metric.IsNet.exists_isDiscreteNet_subset`, and bounded-geometry uniformly locally finite
   extraction), Lipschitz superlevel-set thickening upgrade
   (`Metric.IsNet.exists_isSeparatedBy_thicken_ge_of_lipschitzWith`,
   `Metric.IsNet.exists_isDiscreteNet_thicken_ge_of_lipschitzWith`), and cocompact isometric-orbit
   open-set net extraction (`Metric.exists_cobounded_orbit_of_isCompact_fundamentalDomain`,
   `Metric.exists_isDiscreteNet_thicken_subset_of_isOpen_isInvariant`,
   `Metric.exists_isDiscreteNet_thicken_subset_of_isCompact_fundamentalDomain`).
6. **Non-vacuity and sharpness witnesses**: concrete positive and negative witnesses on `ℝ` and a
   bounded discrete-metric counterexample on `ℕ` showing that coarse bounded geometry alone does
   not force every uniformly separated discrete net to be uniformly locally finite.

## Main declarations

- `Metric.thicken_of_neg`, `Metric.thicken_eq_biUnion_closedBall`, `Metric.thicken_union`,
  `Metric.thicken_univ`, `Metric.thickening_subset_thicken`, `Metric.thicken_subset_thickening`,
  `Metric.thicken_subset_cthickening`, `Metric.thicken_thicken_subset`,
  `Metric.isClosed_thicken_of_locallyFinite`, `Metric.measurableSet_thicken_of_locallyFinite`.
- `Metric.IsNet`, `Metric.isNet_def`, `Metric.isNet_iff`, `Metric.isNet_univ`,
  `Metric.isNet_empty_iff`, `Metric.IsNet.mono`, `Metric.isNet_iff_exists_thickening_eq_univ`,
  `Metric.isNet_iff_isCoarselyDense`, `Metric.IsNet.of_thicken`, `Metric.isNet_thicken_iff`,
  `Metric.IsNet.exists_nat_thicken_iter`, `Metric.IsNet.exists_nat_thickening_iter`.
- `Metric.IsDiscreteNet`, `Metric.isDiscreteNet_def`, `Metric.isDiscreteNet_iff`,
  `Metric.IsDiscreteNet.isNet`, `Metric.IsDiscreteNet.isUniformlySeparated`,
  `Metric.isSeparatedBy_iff_setRel_isSeparated`, `Metric.thicken_eq_setRel_image`,
  `Metric.isDeloneNet_metric_iff`, `Metric.isDiscreteNet_iff_exists_isDeloneNet`,
  `Metric.isDiscreteNet_iff_exists_isDeloneNet_isControlled`.
- `CoarseSpace.isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet.exists_finite_ncard_le_ofPseudoMetricSpace`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet.locallyFinite_closedBall_ofPseudoMetricSpace`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet.isClosed_thicken_ofPseudoMetricSpace`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet.measurableSet_thicken_ofPseudoMetricSpace`,
  `Metric.IsSeparatedBy.isUniformlyLocallyFiniteSet_of_thicken_eq_univ`,
  `CoarseSpace.HasBoundedGeometry.exists_threshold_isUniformlyLocallyFiniteSet`,
  `Metric.IsUniformlySeparated.isUniformlyLocallyFiniteSet_of_forall_ball_cover`,
  `Metric.IsUniformlySeparated.isUniformlyLocallyFiniteSet_of_isDoubling`,
  `Metric.IsDoubling.hasBoundedGeometry`.
- `Metric.IsNet.exists_isSeparatedBy_isDiscreteNet_subset`,
  `Metric.IsNet.exists_isDiscreteNet_subset`, `Metric.exists_isDiscreteNet`,
  `Metric.IsNet.exists_isDiscreteNet_isUniformlyLocallyFinite_subset`,
  `Metric.IsNet.exists_isSeparatedBy_thicken_ge_of_lipschitzWith`,
  `Metric.IsNet.exists_isDiscreteNet_thicken_ge_of_lipschitzWith`,
  `CoarseSpace.HasBoundedGeometry.exists_isDiscreteNet_thicken_ge_of_lipschitzWith`,
  `Metric.exists_cobounded_orbit_of_isCompact_fundamentalDomain`,
  `Metric.isNet_orbit_of_cobounded_action`, `Metric.isNet_of_isInvariant_of_cobounded_action`,
  `Metric.exists_isDiscreteNet_thicken_subset_of_isOpen_isInvariant`,
  `Metric.exists_isDiscreteNet_thicken_subset_of_isCompact_fundamentalDomain`.
- `Metric.isNet_range_intCast_real`, `Metric.isDiscreteNet_range_intCast_real`,
  `Metric.not_isUniformlySeparated_univ_real`, `Metric.not_isDiscreteNet_univ_real`,
  `Metric.not_isNet_singleton_real`, `Metric.not_isDiscreteNet_singleton_real`,
  `Metric.exists_hasBoundedGeometry_isDiscreteNet_not_isUniformlyLocallyFiniteSet`.

## References

* Jingming Zhu, Jiawen Zhang, *Characterisations for uniform amenability*, arXiv:2208.04755
  (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set
open scoped SetRel NNReal ENNReal

namespace Metric

section ThickenAPI

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {Y Y₁ Y₂ : Set X}

/-- For strictly negative radius `a < 0`, the closed `a`-thickening `Metric.thicken a Y` is
empty. -/
theorem thicken_of_neg (ha : a < 0) (Y : Set X) : thicken a Y = ∅ := by
  ext x
  simp only [mem_thicken, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
  intro y _
  exact ha.trans_le dist_nonneg

/-- The closed `a`-thickening `Metric.thicken a Y` equals the union of closed balls `closedBall y a`
centered at points `y ∈ Y`. -/
theorem thicken_eq_biUnion_closedBall (a : ℝ) (Y : Set X) :
    thicken a Y = ⋃ y ∈ Y, closedBall y a := by
  ext x
  simp only [mem_thicken, mem_iUnion₂, mem_closedBall, exists_prop]

/-- Closed thickening distributes over binary union. -/
theorem thicken_union (a : ℝ) (Y₁ Y₂ : Set X) :
    thicken a (Y₁ ∪ Y₂) = thicken a Y₁ ∪ thicken a Y₂ := by
  ext x
  simp only [mem_thicken, mem_union]
  constructor
  · rintro ⟨y, hy | hy, hxy⟩
    · exact Or.inl ⟨y, hy, hxy⟩
    · exact Or.inr ⟨y, hy, hxy⟩
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · exact ⟨y, Or.inl hy, hxy⟩
    · exact ⟨y, Or.inr hy, hxy⟩

/-- For nonnegative radius `0 ≤ a`, the closed `a`-thickening of `Set.univ` is `Set.univ`. -/
theorem thicken_univ (ha : 0 ≤ a) : thicken a (Set.univ : Set X) = Set.univ :=
  univ_subset_iff.mp (subset_thicken ha Set.univ)

/-- The open `a`-thickening `Metric.thickening a Y` is contained in the closed `a`-thickening
`Metric.thicken a Y`. -/
theorem thickening_subset_thicken (a : ℝ) (Y : Set X) :
    thickening a Y ⊆ thicken a Y := by
  intro x hx
  rcases mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
  exact ⟨y, hy, hxy.le⟩

/-- For strictly larger radius `a < b`, the closed `a`-thickening `Metric.thicken a Y` is contained
in the open `b`-thickening `Metric.thickening b Y`. -/
theorem thicken_subset_thickening (hab : a < b) (Y : Set X) :
    thicken a Y ⊆ thickening b Y := by
  intro x ⟨y, hy, hxy⟩
  exact mem_thickening_iff.mpr ⟨y, hy, hxy.trans_lt hab⟩

/-- Every closed `a`-thickening `Metric.thicken a Y` is contained in Mathlib's closed thickening
`Metric.cthickening a Y`. -/
theorem thicken_subset_cthickening (a : ℝ) (Y : Set X) :
    thicken a Y ⊆ cthickening a Y := by
  intro x ⟨y, hy, hxy⟩
  rw [mem_cthickening_iff]
  exact (infEDist_le_edist_of_mem hy).trans (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy)

/-- Triangle-inequality composition for closed thickenings:
`thicken a (thicken b Y) ⊆ thicken (a + b) Y`. -/
theorem thicken_thicken_subset (a b : ℝ) (Y : Set X) :
    thicken a (thicken b Y) ⊆ thicken (a + b) Y := by
  rintro x ⟨z, ⟨y, hy, hzy⟩, hxz⟩
  exact ⟨y, hy, (dist_triangle x z y).trans (add_le_add hxz hzy)⟩

/-- If the family of closed `a`-balls centered at points of `Y` is locally finite, then
`Metric.thicken a Y` is closed. -/
theorem isClosed_thicken_of_locallyFinite
    (h : LocallyFinite fun y : Y ↦ closedBall (y : X) a) : IsClosed (thicken a Y) := by
  rw [thicken_eq_biUnion_closedBall, biUnion_eq_iUnion]
  exact h.isClosed_iUnion fun _ ↦ isClosed_closedBall

/-- If `[MeasurableSpace X] [BorelSpace X]` and the family of closed `a`-balls centered at points
of `Y` is locally finite, then `Metric.thicken a Y` is Borel measurable. -/
theorem measurableSet_thicken_of_locallyFinite [MeasurableSpace X] [BorelSpace X]
    (h : LocallyFinite fun y : Y ↦ closedBall (y : X) a) : MeasurableSet (thicken a Y) :=
  (isClosed_thicken_of_locallyFinite h).measurableSet

end ThickenAPI

section MetricNets

variable {X : Type*} [PseudoMetricSpace X] {Y Z : Set X}

/-- A subset `Y ⊆ X` of a pseudometric space is a **metric net** if some closed `r`-thickening
(`r > 0`) covers `X`, i.e., `Metric.thicken r Y = Set.univ`. -/
def IsNet (Y : Set X) : Prop :=
  ∃ r > 0, thicken r Y = Set.univ

/-- Definitional unfolding of `Metric.IsNet`. -/
theorem isNet_def (Y : Set X) : IsNet Y ↔ ∃ r > 0, thicken r Y = Set.univ := Iff.rfl

/-- Characterization of `Metric.IsNet Y`. -/
@[simp, grind =]
theorem isNet_iff : IsNet Y ↔ ∃ r > 0, thicken r Y = Set.univ := Iff.rfl

/-- The whole space `Set.univ` is a metric net. -/
theorem isNet_univ : IsNet (Set.univ : Set X) :=
  ⟨1, zero_lt_one, thicken_univ zero_le_one⟩

/-- The empty set is a metric net if and only if `X` is empty. -/
theorem isNet_empty_iff : IsNet (∅ : Set X) ↔ IsEmpty X := by
  simp only [isNet_iff, thicken_empty, eq_comm (a := (∅ : Set X)), univ_eq_empty_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨1, zero_lt_one, h⟩⟩

/-- Every superset of a metric net is a metric net. -/
theorem IsNet.mono (hY : IsNet Y) (hYZ : Y ⊆ Z) : IsNet Z := by
  rcases hY with ⟨r, hr, hcov⟩
  exact ⟨r, hr, univ_subset_iff.mp (hcov.symm.subset.trans (thicken_mono_set hYZ))⟩

/-- A subset `Y ⊆ X` is a metric net if and only if some open `r`-thickening (`r > 0`) covers
`X`. -/
theorem isNet_iff_exists_thickening_eq_univ :
    IsNet Y ↔ ∃ r > 0, thickening r Y = Set.univ := by
  constructor
  · rintro ⟨r, hr, hcov⟩
    refine ⟨r + 1, by linarith, univ_subset_iff.mp ?_⟩
    exact hcov.symm.subset.trans (thicken_subset_thickening (lt_add_one r) Y)
  · rintro ⟨r, hr, hcov⟩
    refine ⟨r, hr, univ_subset_iff.mp ?_⟩
    exact hcov.symm.subset.trans (thickening_subset_thicken r Y)

/-- A subset `Y ⊆ X` is a metric net if and only if it is coarsely dense in the bounded metric
coarse structure `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem isNet_iff_isCoarselyDense :
    IsNet Y ↔ @CoarseSpace.IsCoarselyDense X (CoarseSpace.ofPseudoMetricSpace X) Y := by
  rw [@CoarseSpace.isCoarselyDense_def X (CoarseSpace.ofPseudoMetricSpace X)]
  constructor
  · rintro ⟨r, hr, hcov⟩
    refine ⟨{p : X × X | dist p.1 p.2 ≤ r}, ⟨r, hr.le, fun _ hp ↦ hp⟩, ?_⟩
    refine eq_univ_of_forall fun x ↦ ?_
    rcases mem_thicken.mp (hcov.symm.subset (mem_univ x)) with ⟨y, hy, hxy⟩
    exact ⟨y, hy, by change dist y x ≤ r; rw [dist_comm]; exact hxy⟩
  · rintro ⟨V, ⟨R, hR, hVR⟩, hcov⟩
    refine ⟨R + 1, by linarith, eq_univ_of_forall fun x ↦ ?_⟩
    rcases SetRel.mem_image.mp (hcov.symm.subset (mem_univ x)) with ⟨y, hy, hyx⟩
    refine mem_thicken.mpr ⟨y, hy, ?_⟩
    rw [dist_comm]
    exact (hVR (y, x) hyx).trans (le_add_of_nonneg_right zero_le_one)

/-- If a closed `a`-thickening `Metric.thicken a Y` is a metric net, then `Y` is a metric net. -/
theorem IsNet.of_thicken {a : ℝ} (h : IsNet (thicken a Y)) : IsNet Y := by
  rcases h with ⟨r, hr, hcov⟩
  refine ⟨max (r + a) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), univ_subset_iff.mp ?_⟩
  exact hcov.symm.subset.trans ((thicken_thicken_subset r a Y).trans
    (thicken_mono_radius (le_max_left _ _) Y))

/-- Thickening stability of metric nets: for `0 ≤ a`, `Metric.thicken a Y` is a metric net if and
only if `Y` is a metric net. -/
theorem isNet_thicken_iff {a : ℝ} (ha : 0 ≤ a) : IsNet (thicken a Y) ↔ IsNet Y :=
  ⟨IsNet.of_thicken, fun hY ↦ hY.mono (subset_thicken ha Y)⟩

/-- **Finite step exhaustion (closed thickenings)**: if `Y` is a metric net, then for any initial
radius `a₁ : ℝ` and positive increment `ε > 0`, finitely many `ε`-steps exhaust `X`. -/
theorem IsNet.exists_nat_thicken_iter (hY : IsNet Y) (a₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, thicken (a₁ + (N : ℝ) * ε) Y = Set.univ := by
  rcases hY with ⟨r, _, hcov⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((r - a₁) / ε)
  have hle : r ≤ a₁ + (N : ℝ) * ε := by
    have hmul : r - a₁ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    linarith
  exact ⟨N, univ_subset_iff.mp (hcov.symm.subset.trans (thicken_mono_radius hle Y))⟩

/-- **Finite step exhaustion (open thickenings)**: if `Y` is a metric net, then for any initial
radius `a₁ : ℝ` and positive increment `ε > 0`, finitely many `ε`-steps exhaust `X` via open
thickenings `Metric.thickening`. -/
theorem IsNet.exists_nat_thickening_iter (hY : IsNet Y) (a₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, thickening (a₁ + (N : ℝ) * ε) Y = Set.univ := by
  rcases isNet_iff_exists_thickening_eq_univ.mp hY with ⟨r, _, hcov⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((r - a₁) / ε)
  have hle : r ≤ a₁ + (N : ℝ) * ε := by
    have hmul : r - a₁ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    linarith
  exact ⟨N, univ_subset_iff.mp (hcov.symm.subset.trans (thickening_mono hle Y))⟩

end MetricNets

section DiscreteNets

variable {X : Type*} [PseudoMetricSpace X] {Y : Set X}

/-- A subset `Y ⊆ X` of a pseudometric space is a **discrete net** if it is both a metric net
(`Metric.IsNet Y`) and uniformly separated (`Metric.IsUniformlySeparated Y`). -/
def IsDiscreteNet (Y : Set X) : Prop :=
  IsNet Y ∧ IsUniformlySeparated Y

/-- Definitional unfolding of `Metric.IsDiscreteNet`. -/
theorem isDiscreteNet_def (Y : Set X) : IsDiscreteNet Y ↔ IsNet Y ∧ IsUniformlySeparated Y :=
  Iff.rfl

/-- Characterization of `Metric.IsDiscreteNet Y`. -/
@[simp, grind =]
theorem isDiscreteNet_iff : IsDiscreteNet Y ↔ IsNet Y ∧ IsUniformlySeparated Y := Iff.rfl

/-- Every discrete net is a metric net. -/
theorem IsDiscreteNet.isNet (hY : IsDiscreteNet Y) : IsNet Y := hY.1

/-- Every discrete net is uniformly separated. -/
theorem IsDiscreteNet.isUniformlySeparated (hY : IsDiscreteNet Y) : IsUniformlySeparated Y := hY.2

/-- The empty set is a discrete net if and only if `X` is empty. -/
theorem isDiscreteNet_empty_iff : IsDiscreteNet (∅ : Set X) ↔ IsEmpty X := by
  rw [isDiscreteNet_iff, isNet_empty_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, .empty⟩⟩

/-- `Metric.IsSeparatedBy δ Y` is equivalent to `SetRel.IsSeparated` for the strict `< δ`
metric entourage. -/
theorem isSeparatedBy_iff_setRel_isSeparated {δ : ℝ} :
    IsSeparatedBy δ Y ↔ SetRel.IsSeparated {p : X × X | dist p.1 p.2 < δ} Y := by
  simp only [isSeparatedBy_iff, SetRel.IsSeparated, Set.Pairwise, Set.mem_ofPred_eq, not_lt]

/-- `Metric.thicken r Y` coincides with the relational image of `Y` under the closed `≤ r`
metric entourage. -/
theorem thicken_eq_setRel_image (r : ℝ) (Y : Set X) :
    thicken r Y = SetRel.image {p : X × X | dist p.1 p.2 ≤ r} Y := by
  ext x
  simp only [mem_thicken, SetRel.mem_image, Set.mem_ofPred_eq, dist_comm]

/-- A subset `Y ⊆ X` is a coarse `(E_{< δ}, E_{≤ r})`-Delone net if and only if `Y` is
`δ`-separated and `Metric.thicken r Y = Set.univ`. -/
theorem isDeloneNet_metric_iff {δ r : ℝ} :
    CoarseSpace.IsDeloneNet {p : X × X | dist p.1 p.2 < δ} {p : X × X | dist p.1 p.2 ≤ r} Y ↔
      IsSeparatedBy δ Y ∧ thicken r Y = Set.univ := by
  rw [CoarseSpace.isDeloneNet_iff, ← isSeparatedBy_iff_setRel_isSeparated,
    ← thicken_eq_setRel_image]

/-- A subset `Y ⊆ X` is a discrete net if and only if it is a `(E_{< δ}, E_{≤ r})`-Delone net for
some `δ > 0` and `r > 0`. -/
theorem isDiscreteNet_iff_exists_isDeloneNet :
    IsDiscreteNet Y ↔
      ∃ δ > 0, ∃ r > 0,
        CoarseSpace.IsDeloneNet {p : X × X | dist p.1 p.2 < δ}
          {p : X × X | dist p.1 p.2 ≤ r} Y := by
  simp_rw [isDeloneNet_metric_iff, isDiscreteNet_iff, isNet_iff, isUniformlySeparated_iff]
  constructor
  · rintro ⟨⟨r, hr, hcov⟩, ⟨δ, hδ, hsep⟩⟩
    exact ⟨δ, hδ, r, hr, hsep, hcov⟩
  · rintro ⟨δ, hδ, r, hr, hsep, hcov⟩
    exact ⟨⟨r, hr, hcov⟩, ⟨δ, hδ, hsep⟩⟩

/-- Coarse-space characterization of `Metric.IsDiscreteNet`: `Y` is a discrete net if and only if
there exist `δ > 0` and a controlled entourage `V` in `CoarseSpace.ofPseudoMetricSpace X` such
that `Y` is a `({p | dist p.1 p.2 < δ}, V)`-Delone net. -/
theorem isDiscreteNet_iff_exists_isDeloneNet_isControlled :
    IsDiscreteNet Y ↔
      ∃ δ > 0, ∃ V : SetRel X X,
        @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoMetricSpace X) V ∧
          CoarseSpace.IsDeloneNet {p : X × X | dist p.1 p.2 < δ} V Y := by
  constructor
  · intro h
    rcases isDiscreteNet_iff_exists_isDeloneNet.mp h with ⟨δ, hδ, r, hr, hdel⟩
    exact ⟨δ, hδ, {p | dist p.1 p.2 ≤ r}, ⟨r, hr.le, fun _ hp ↦ hp⟩, hdel⟩
  · rintro ⟨δ, hδ, V, hV, hdel⟩
    refine ⟨isNet_iff_isCoarselyDense.mpr (@CoarseSpace.IsDeloneNet.isCoarselyDense X _ _ _
      (CoarseSpace.ofPseudoMetricSpace X) hdel hV),
      ⟨δ, hδ, isSeparatedBy_iff_setRel_isSeparated.mpr hdel.isSeparated⟩⟩

end DiscreteNets

end Metric

namespace CoarseSpace

section MetricUniformLocalFiniteness

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric ball-counting characterization of uniform local finiteness: a subset `Y ⊆ X` is
uniformly locally finite in `CoarseSpace.ofPseudoMetricSpace X` if and only if for every radius
`R : ℝ`, there exists `M : ℕ` such that for every `x : X`, `{y ∈ Y | dist x y ≤ R}` is finite
with `Set.ncard` at most `M`. -/
theorem isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff {Y : Set X} :
    @IsUniformlyLocallyFiniteSet X (ofPseudoMetricSpace X) Y ↔
      ∀ R : ℝ, ∃ M : ℕ, ∀ x : X,
        {y ∈ Y | dist x y ≤ R}.Finite ∧ {y ∈ Y | dist x y ≤ R}.ncard ≤ M := by
  constructor
  · intro hY R
    let E : SetRel X X := {p : X × X | dist p.1 p.2 ≤ max R 0}
    have hE : @IsControlled X (ofPseudoMetricSpace X) E :=
      ⟨max R 0, le_max_right R 0, fun _ hp ↦ hp⟩
    obtain ⟨M, hM⟩ := hY hE
    rw [hasCapacityLE_iff_finite_ncard_le] at hM
    refine ⟨M, fun x ↦ ?_⟩
    have hsub : {y ∈ Y | dist x y ≤ R} ⊆ Y ∩ E.image {x} := by
      rintro y ⟨hyY, hxy⟩
      exact ⟨hyY, x, mem_singleton x, hxy.trans (le_max_left R 0)⟩
    obtain ⟨hfin, hcard⟩ := hM x
    exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hcard⟩
  · intro h E hE
    rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
    obtain ⟨M, hM⟩ := h R
    refine ⟨M, hasCapacityLE_iff_finite_ncard_le.mpr fun x ↦ ?_⟩
    have hsub : Y ∩ E.image {x} ⊆ {y ∈ Y | dist x y ≤ R} := by
      rintro y ⟨hyY, z, hz, hzy⟩
      have hzEq : z = x := mem_singleton_iff.mp hz
      exact ⟨hyY, hzEq ▸ hR (z, y) hzy⟩
    obtain ⟨hfin, hcard⟩ := hM x
    exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hcard⟩

/-- Ball-counting bound for uniformly locally finite subsets of a pseudometric space: for every
radius `R : ℝ`, there is a uniform `M : ℕ` bounding the cardinality of `{y ∈ Y | dist x y ≤ R}`
independently of `x : X`. -/
theorem IsUniformlyLocallyFiniteSet.exists_finite_ncard_le_ofPseudoMetricSpace {Y : Set X}
    (hY : @IsUniformlyLocallyFiniteSet X (ofPseudoMetricSpace X) Y) (R : ℝ) :
    ∃ M : ℕ, ∀ x : X, {y ∈ Y | dist x y ≤ R}.Finite ∧ {y ∈ Y | dist x y ≤ R}.ncard ≤ M :=
  isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff.mp hY R

/-- For any uniformly locally finite subset `Y` in `ofPseudoMetricSpace X` and any radius `a : ℝ`,
the family of closed balls `fun y : Y ↦ Metric.closedBall (y : X) a` is locally finite. -/
theorem IsUniformlyLocallyFiniteSet.locallyFinite_closedBall_ofPseudoMetricSpace {Y : Set X}
    (hY : @IsUniformlyLocallyFiniteSet X (ofPseudoMetricSpace X) Y) (a : ℝ) :
    LocallyFinite fun y : Y ↦ Metric.closedBall (y : X) a := by
  intro x
  obtain ⟨_, hfin⟩ := hY.exists_finite_ncard_le_ofPseudoMetricSpace (a + 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  have hsub : {y : Y | (Metric.closedBall (y : X) a ∩ Metric.ball x 1).Nonempty} ⊆
      Subtype.val ⁻¹' {y ∈ Y | dist x y ≤ a + 1} := by
    rintro ⟨y, hyY⟩ ⟨z, hzy, hzx⟩
    refine ⟨hyY, ?_⟩
    rw [Metric.mem_closedBall] at hzy
    rw [Metric.mem_ball, dist_comm] at hzx
    linarith [dist_triangle x z y]
  exact ((hfin x).1.preimage Subtype.val_injective.injOn).subset hsub

/-- Every closed `a`-thickening `Metric.thicken a Y` of a uniformly locally finite subset `Y` in
`ofPseudoMetricSpace X` is closed. -/
theorem IsUniformlyLocallyFiniteSet.isClosed_thicken_ofPseudoMetricSpace {Y : Set X}
    (hY : @IsUniformlyLocallyFiniteSet X (ofPseudoMetricSpace X) Y) (a : ℝ) :
    IsClosed (Metric.thicken a Y) :=
  Metric.isClosed_thicken_of_locallyFinite (hY.locallyFinite_closedBall_ofPseudoMetricSpace a)

/-- Every closed `a`-thickening `Metric.thicken a Y` of a uniformly locally finite subset `Y` in
`ofPseudoMetricSpace X` is Borel measurable. -/
theorem IsUniformlyLocallyFiniteSet.measurableSet_thicken_ofPseudoMetricSpace
    [MeasurableSpace X] [BorelSpace X] {Y : Set X}
    (hY : @IsUniformlyLocallyFiniteSet X (ofPseudoMetricSpace X) Y) (a : ℝ) :
    MeasurableSet (Metric.thicken a Y) :=
  (hY.isClosed_thicken_ofPseudoMetricSpace a).measurableSet

end MetricUniformLocalFiniteness

end CoarseSpace

namespace Metric

section BoundedGeometryAndDoubling

variable {X : Type*} [PseudoMetricSpace X]

/-- **Large-scale separation transfer**: if `C ⊆ X` is uniformly locally finite in
`CoarseSpace.ofPseudoMetricSpace X` and covers `X` at closed radius `R₀ ≥ 0`, then every
`δ`-separated subset `Y ⊆ X` with `2 * R₀ < δ` is uniformly locally finite in
`CoarseSpace.ofPseudoMetricSpace X`. -/
theorem IsSeparatedBy.isUniformlyLocallyFiniteSet_of_thicken_eq_univ {C Y : Set X} {R₀ δ : ℝ}
    (hR₀ : 0 ≤ R₀) (hcov : thicken R₀ C = Set.univ)
    (hC : @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) C)
    (hY : IsSeparatedBy δ Y) (hδ : 2 * R₀ < δ) :
    @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) Y := by
  let V : SetRel X X := {p : X × X | dist p.1 p.2 ≤ R₀}
  have hV_ctrl : @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoMetricSpace X) V :=
    ⟨R₀, hR₀, fun _ hp ↦ hp⟩
  have hV_cov : V.image C = Set.univ := by
    rwa [← thicken_eq_setRel_image]
  have hY_sep : (V.inv ○ V).IsSeparated Y := by
    intro y₁ hy₁ y₂ hy₂ hne ⟨z, hz₁, hz₂⟩
    have h1 : dist z y₁ ≤ R₀ := hz₁
    have h2 : dist z y₂ ≤ R₀ := hz₂
    have htri : dist y₁ y₂ ≤ 2 * R₀ := by
      calc dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
        _ = dist z y₁ + dist z y₂ := by rw [dist_comm y₁ z]
        _ ≤ R₀ + R₀ := add_le_add h1 h2
        _ = 2 * R₀ := (two_mul R₀).symm
    linarith [hY hy₁ hy₂ hne]
  exact @CoarseSpace.IsUniformlyLocallyFiniteSet.of_isSeparated_inv_comp X
    (CoarseSpace.ofPseudoMetricSpace X) C Y V hV_ctrl hV_cov hC hY_sep

/-- Under coarse bounded geometry `@CoarseSpace.HasBoundedGeometry X (ofPseudoMetricSpace X)`,
there exists a positive threshold `δ₀ > 0` such that every `δ₀`-separated subset `Y ⊆ X` is
uniformly locally finite in `ofPseudoMetricSpace X`. -/
theorem _root_.CoarseSpace.HasBoundedGeometry.exists_threshold_isUniformlyLocallyFiniteSet
    [@CoarseSpace.HasBoundedGeometry X (CoarseSpace.ofPseudoMetricSpace X)] :
    ∃ δ₀ > 0, ∀ Y : Set X, IsSeparatedBy δ₀ Y →
      @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) Y := by
  obtain ⟨C, ⟨V, ⟨R₀, hR₀, hVR⟩, hcov⟩, hC⟩ :=
    @CoarseSpace.HasBoundedGeometry.exists_gauge X (CoarseSpace.ofPseudoMetricSpace X) _
  have hth : thicken R₀ C = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases SetRel.mem_image.mp (hcov.symm.subset (mem_univ x)) with ⟨c, hc, hcx⟩
    exact mem_thicken.mpr ⟨c, hc, by rw [dist_comm]; exact hVR (c, x) hcx⟩
  refine ⟨2 * R₀ + 1, by linarith, fun Y hY ↦
    hY.isUniformlyLocallyFiniteSet_of_thicken_eq_univ hR₀ hth hC (by linarith)⟩

/-- **All-scale uniform local finiteness under uniform ball covering**: if for every `R ≥ 0` and
`r > 0`, every closed ball `closedBall x R` can be covered by at most `M(R, r)` open balls of
radius `r`, then every uniformly separated subset `Y ⊆ X` is uniformly locally finite in
`CoarseSpace.ofPseudoMetricSpace X`. -/
theorem IsUniformlySeparated.isUniformlyLocallyFiniteSet_of_forall_ball_cover {Y : Set X}
    (hcov : ∀ R ≥ 0, ∀ r > 0, ∃ M : ℕ, ∀ x : X,
      ∃ F : Finset X, F.card ≤ M ∧ closedBall x R ⊆ ⋃ z ∈ F, ball z r)
    (hY : IsUniformlySeparated Y) :
    @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) Y := by
  classical
  rcases hY with ⟨δ, hδ, hsep⟩
  rw [CoarseSpace.isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff]
  intro R
  by_cases hR : R < 0
  · refine ⟨0, fun x ↦ ?_⟩
    have hempty : {y ∈ Y | dist x y ≤ R} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      exact hR.trans_le dist_nonneg
    simp [hempty]
  · push Not at hR
    obtain ⟨M, hM⟩ := hcov R hR (δ / 2) (half_pos hδ)
    refine ⟨M, fun x ↦ ?_⟩
    obtain ⟨F, hF_card, hF_cov⟩ := hM x
    have hmem_F : ∀ y ∈ {y ∈ Y | dist x y ≤ R}, ∃ z ∈ F, y ∈ ball z (δ / 2) := fun y hy ↦ by
      have hy_cb : y ∈ closedBall x R := by
        rw [mem_closedBall, dist_comm]
        exact hy.2
      rcases mem_iUnion₂.mp (hF_cov hy_cb) with ⟨z, hzF, hyz⟩
      exact ⟨z, hzF, hyz⟩
    let S : Set X := {y ∈ Y | dist x y ≤ R}
    let φ : X → X := fun y ↦
      if hy : y ∈ S then Classical.choose (hmem_F y hy) else x
    have hmaps : MapsTo φ S (F : Set X) := fun y hy ↦ by
      simp only [φ, hy, ↓reduceDIte]
      exact (Classical.choose_spec (hmem_F y hy)).1
    have hinj : InjOn φ S := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
      simp only [φ, hy₁, hy₂, ↓reduceDIte] at hEq
      have h1 : dist y₁ (Classical.choose (hmem_F y₁ hy₁)) < δ / 2 :=
        mem_ball.mp (Classical.choose_spec (hmem_F y₁ hy₁)).2
      have h2 : dist y₂ (Classical.choose (hmem_F y₁ hy₁)) < δ / 2 := by
        rw [hEq]
        exact mem_ball.mp (Classical.choose_spec (hmem_F y₂ hy₂)).2
      by_contra hne
      have htri : dist y₁ y₂ ≤
          dist y₁ (Classical.choose (hmem_F y₁ hy₁)) +
            dist (Classical.choose (hmem_F y₁ hy₁)) y₂ := dist_triangle _ _ _
      rw [dist_comm (Classical.choose (hmem_F y₁ hy₁)) y₂] at htri
      linarith [hsep hy₁.1 hy₂.1 hne]
    have hcard_enc : S.encard ≤ M := by
      calc S.encard
        _ ≤ (F : Set X).encard := encard_le_encard_of_injOn hmaps hinj
        _ = F.card := encard_coe_eq_coe_finsetCard F
        _ ≤ M := Nat.cast_le.mpr hF_card
    exact encard_le_coe_iff_finite_ncard_le.mp hcard_enc

/-- In any metric doubling pseudometric space (`Metric.IsDoubling X`), every uniformly separated
subset `Y ⊆ X` is uniformly locally finite in `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem IsUniformlySeparated.isUniformlyLocallyFiniteSet_of_isDoubling [IsDoubling X] {Y : Set X}
    (hY : IsUniformlySeparated Y) :
    @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) Y := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  refine hY.isUniformlyLocallyFiniteSet_of_forall_ball_cover fun R hR r hr ↦ ?_
  let R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (R' / r)
  have h2k : (R' / r) < (2 : ℝ) ^ k := hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have hrad : R' / (2 : ℝ) ^ k < r := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_lt_iff₀ hpow_pos]
    have hmul : R' < (2 : ℝ) ^ k * r := (div_lt_iff₀ hr).mp h2k
    linarith
  refine ⟨N ^ k, fun x ↦ ?_⟩
  obtain ⟨F, hF_card, hF_cov⟩ := hN.exists_finset_cover_pow k x hR'
  refine ⟨F, hF_card, fun z hz ↦ ?_⟩
  have hz' : z ∈ closedBall x R' := closedBall_subset_closedBall (le_max_left R 1) hz
  rcases mem_iUnion₂.mp (hF_cov hz') with ⟨w, hwF, hzw⟩
  exact mem_iUnion₂.mpr ⟨w, hwF, closedBall_subset_ball hrad hzw⟩

/-- Every metric doubling pseudometric space has coarse bounded geometry under
`CoarseSpace.ofPseudoMetricSpace X`. -/
theorem IsDoubling.hasBoundedGeometry [IsDoubling X] :
    @CoarseSpace.HasBoundedGeometry X (CoarseSpace.ofPseudoMetricSpace X) := by
  obtain ⟨Y, -, hsep, hcov, -⟩ := exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) zero_lt_one
  have hnet : IsNet Y := by
    refine ⟨1, zero_lt_one, eq_univ_of_forall fun x ↦ ?_⟩
    rcases mem_iUnion₂.mp (hcov (mem_univ x)) with ⟨y, hy, hxy⟩
    exact mem_thicken.mpr ⟨y, hy, (mem_ball.mp hxy).le⟩
  exact @CoarseSpace.HasBoundedGeometry.mk X (CoarseSpace.ofPseudoMetricSpace X)
    ⟨Y, isNet_iff_isCoarselyDense.mp hnet,
      (hsep.isUniformlySeparated zero_lt_one).isUniformlyLocallyFiniteSet_of_isDoubling⟩

end BoundedGeometryAndDoubling

section NetExtractionAndApplications

variable {X : Type*} [PseudoMetricSpace X]

/-- **Zorn discrete-net extraction at prescribed separation scale**: every metric net `S ⊆ X`
contains a `δ`-separated discrete net `Y ⊆ S` for every `δ > 0`. -/
theorem IsNet.exists_isSeparatedBy_isDiscreteNet_subset {S : Set X} (hS : IsNet S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y ⊆ S, IsSeparatedBy δ Y ∧ IsDiscreteNet Y := by
  rcases hS with ⟨r, hr, hcovS⟩
  obtain ⟨Y, hYS, hsep, hcovY, -⟩ := exists_maximal_isSeparatedBy (C := S) hδ
  have hnetY : IsNet Y := by
    refine ⟨r + δ, by linarith, eq_univ_of_forall fun x ↦ ?_⟩
    rcases mem_thicken.mp (hcovS.symm.subset (mem_univ x)) with ⟨s, hsS, hxs⟩
    rcases mem_iUnion₂.mp (hcovY hsS) with ⟨y, hyY, hsy⟩
    refine mem_thicken.mpr ⟨y, hyY, ?_⟩
    exact (dist_triangle x s y).trans (add_le_add hxs (mem_ball.mp hsy).le)
  exact ⟨Y, hYS, hsep, hnetY, hsep.isUniformlySeparated hδ⟩

/-- Every metric net `S ⊆ X` contains a discrete net `Y ⊆ S`. -/
theorem IsNet.exists_isDiscreteNet_subset {S : Set X} (hS : IsNet S) :
    ∃ Y ⊆ S, IsDiscreteNet Y := by
  obtain ⟨Y, hYS, -, hdisc⟩ := hS.exists_isSeparatedBy_isDiscreteNet_subset zero_lt_one
  exact ⟨Y, hYS, hdisc⟩

variable (X) in
/-- Every pseudometric space `X` admits a `δ`-separated discrete net for every `δ > 0`. -/
theorem exists_isDiscreteNet {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : Set X, IsSeparatedBy δ Y ∧ IsDiscreteNet Y := by
  obtain ⟨Y, -, hsep, hdisc⟩ :=
    (isNet_univ (X := X)).exists_isSeparatedBy_isDiscreteNet_subset hδ
  exact ⟨Y, hsep, hdisc⟩

/-- In a bounded-geometry pseudometric space, every metric net `S ⊆ X` contains a discrete net
`Y ⊆ S` that is uniformly locally finite in `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem IsNet.exists_isDiscreteNet_isUniformlyLocallyFinite_subset
    [@CoarseSpace.HasBoundedGeometry X (CoarseSpace.ofPseudoMetricSpace X)]
    {S : Set X} (hS : IsNet S) :
    ∃ Y ⊆ S, IsDiscreteNet Y ∧
      @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) Y := by
  obtain ⟨δ₀, hδ₀, hulf⟩ :=
    CoarseSpace.HasBoundedGeometry.exists_threshold_isUniformlyLocallyFiniteSet (X := X)
  obtain ⟨Y, hYS, hsep, hdisc⟩ := hS.exists_isSeparatedBy_isDiscreteNet_subset hδ₀
  exact ⟨Y, hYS, hdisc, hulf Y hsep⟩

/-- **Lipschitz superlevel-set thickening upgrade (prescribed separation)**: if `f : X → ℝ` is
`L`-Lipschitz, `δ > 0`, `η > 0`, and `{x | c + δ ≤ f x}` is a metric net, then there exist an
`η`-separated discrete net `Y ⊆ {x | c + δ ≤ f x}` and `a > 0` such that `c + δ / 2 ≤ f x`
throughout `Metric.thicken a Y`. -/
theorem IsNet.exists_isSeparatedBy_thicken_ge_of_lipschitzWith {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) {c δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hnet : IsNet {x : X | c + δ ≤ f x}) :
    ∃ Y ⊆ {x : X | c + δ ≤ f x}, IsSeparatedBy η Y ∧ IsDiscreteNet Y ∧
      ∃ a > 0, ∀ x ∈ thicken a Y, c + δ / 2 ≤ f x := by
  obtain ⟨Y, hYS, hsep, hdisc⟩ := hnet.exists_isSeparatedBy_isDiscreteNet_subset hη
  have hden : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by positivity
  let a : ℝ := δ / (2 * ((L : ℝ) + 1))
  have ha : 0 < a := div_pos hδ hden
  refine ⟨Y, hYS, hsep, hdisc, a, ha, fun x ⟨y, hyY, hxy⟩ ↦ ?_⟩
  have hfy : c + δ ≤ f y := hYS hyY
  have hlip : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hf.dist_le_mul x y
  have hLa : (L : ℝ) * a ≤ δ / 2 := by
    have hL_le : (L : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc (L : ℝ) * a
      _ ≤ ((L : ℝ) + 1) * a := mul_le_mul_of_nonneg_right hL_le ha.le
      _ = δ / 2 := by
        dsimp only [a]
        have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hL1]
  have hdiff : f y - f x ≤ δ / 2 := by
    have habs : |f x - f y| ≤ (L : ℝ) * a := by
      rw [← Real.dist_eq]
      exact hlip.trans (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
    have hneg : -(f x - f y) ≤ |f x - f y| := neg_le_abs _
    linarith
  linarith

/-- **Lipschitz superlevel-set thickening upgrade**: if `f : X → ℝ` is `L`-Lipschitz, `δ > 0`, and
`{x | c + δ ≤ f x}` is a metric net, then there exist a discrete net `Y ⊆ {x | c + δ ≤ f x}` and
`a > 0` such that `c + δ / 2 ≤ f x` for all `x ∈ Metric.thicken a Y`. -/
theorem IsNet.exists_isDiscreteNet_thicken_ge_of_lipschitzWith {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) {c δ : ℝ} (hδ : 0 < δ)
    (hnet : IsNet {x : X | c + δ ≤ f x}) :
    ∃ Y ⊆ {x : X | c + δ ≤ f x}, IsDiscreteNet Y ∧
      ∃ a > 0, ∀ x ∈ thicken a Y, c + δ / 2 ≤ f x := by
  obtain ⟨Y, hYS, -, hdisc, a, ha, hf_ge⟩ :=
    hnet.exists_isSeparatedBy_thicken_ge_of_lipschitzWith hf hδ zero_lt_one
  exact ⟨Y, hYS, hdisc, a, ha, hf_ge⟩

/-- **Bounded-geometry Lipschitz superlevel-set thickening upgrade**: under coarse bounded geometry
`@CoarseSpace.HasBoundedGeometry X (ofPseudoMetricSpace X)`, the discrete net `Y` in the Lipschitz
superlevel-set upgrade can simultaneously be chosen uniformly locally finite. -/
theorem _root_.CoarseSpace.HasBoundedGeometry.exists_isDiscreteNet_thicken_ge_of_lipschitzWith
    [@CoarseSpace.HasBoundedGeometry X (CoarseSpace.ofPseudoMetricSpace X)]
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) {c δ : ℝ} (hδ : 0 < δ)
    (hnet : IsNet {x : X | c + δ ≤ f x}) :
    ∃ Y ⊆ {x : X | c + δ ≤ f x}, IsDiscreteNet Y ∧
      @CoarseSpace.IsUniformlyLocallyFiniteSet X (CoarseSpace.ofPseudoMetricSpace X) Y ∧
      ∃ a > 0, ∀ x ∈ thicken a Y, c + δ / 2 ≤ f x := by
  obtain ⟨δ₀, hδ₀, hulf⟩ :=
    CoarseSpace.HasBoundedGeometry.exists_threshold_isUniformlyLocallyFiniteSet (X := X)
  obtain ⟨Y, hYS, hsep, hdisc, a, ha, hf_ge⟩ :=
    hnet.exists_isSeparatedBy_thicken_ge_of_lipschitzWith hf hδ hδ₀
  exact ⟨Y, hYS, hdisc, hulf Y hsep, a, ha, hf_ge⟩

section CocompactAction

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [IsIsometricSMul Γ X]

/-- A group `Γ` acting by isometries on `X` with a nonempty compact fundamental domain `K`
(`∀ x, ∃ γ : Γ, γ • x ∈ K`) acts coboundedly: there exist `x₀ : X` and `D > 0` such that the
`Γ`-orbit of `x₀` is `D`-coarsely dense in `X`. -/
theorem exists_cobounded_orbit_of_isCompact_fundamentalDomain {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hcov : ∀ x : X, ∃ γ : Γ, γ • x ∈ K) :
    ∃ x₀ : X, ∃ D > 0, ∀ x : X, ∃ γ : Γ, dist x (γ • x₀) ≤ D := by
  rcases hKne with ⟨x₀, _⟩
  obtain ⟨R, hKR⟩ := Metric.isBounded_iff_subset_closedBall x₀ |>.mp hK.isBounded
  refine ⟨x₀, max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun x ↦ ?_⟩
  obtain ⟨γ, hγx⟩ := hcov x
  refine ⟨γ⁻¹, ?_⟩
  have hdist : dist (γ • x) x₀ ≤ R := mem_closedBall.mp (hKR hγx)
  have hiso : dist x (γ⁻¹ • x₀) = dist (γ • x) x₀ := by
    simpa [smul_smul] using ((isometry_smul (X := X) γ).dist_eq x (γ⁻¹ • x₀)).symm
  exact hiso.le.trans (hdist.trans (le_max_left R 1))

/-- If `Γ` acts by isometries with a cobounded orbit, then every `Γ`-orbit `MulAction.orbit Γ u₀`
is a metric net in `X`. -/
theorem isNet_orbit_of_cobounded_action
    (hcob : ∃ x₀ : X, ∃ D > 0, ∀ x : X, ∃ γ : Γ, dist x (γ • x₀) ≤ D) (u₀ : X) :
    IsNet (MulAction.orbit Γ u₀) := by
  rcases hcob with ⟨x₀, D, hD, hcov⟩
  refine ⟨D + dist x₀ u₀, by linarith [dist_nonneg (x := x₀) (y := u₀)],
    eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hcov x
  refine mem_thicken.mpr ⟨γ • u₀, ⟨γ, rfl⟩, ?_⟩
  calc dist x (γ • u₀)
    _ ≤ dist x (γ • x₀) + dist (γ • x₀) (γ • u₀) := dist_triangle _ _ _
    _ = dist x (γ • x₀) + dist x₀ u₀ := by rw [(isometry_smul (X := X) γ).dist_eq]
    _ ≤ D + dist x₀ u₀ := add_le_add hγ le_rfl

/-- Every nonempty `Γ`-invariant subset of `X` under a cobounded isometric `Γ`-action is a metric
net in `X`. -/
theorem isNet_of_isInvariant_of_cobounded_action
    (hcob : ∃ x₀ : X, ∃ D > 0, ∀ x : X, ∃ γ : Γ, dist x (γ • x₀) ≤ D)
    {S : Set X} (hSne : S.Nonempty) (hSinv : ∀ γ : Γ, ∀ x ∈ S, γ • x ∈ S) :
    IsNet S := by
  rcases hSne with ⟨u₀, hu₀⟩
  refine (isNet_orbit_of_cobounded_action hcob u₀).mono ?_
  rintro _ ⟨γ, rfl⟩
  exact hSinv γ u₀ hu₀

/-- **Cocompact isometric-orbit open-set net theorem**: if `Γ` acts by isometries with a cobounded
orbit and `U ⊆ X` is a nonempty `Γ`-invariant open set, then `U` is a metric net and for every
`η > 0` there exist an `η`-separated discrete net `Y ⊆ U` and a positive radius `a > 0` such that
`Metric.thicken a Y ⊆ U`. -/
theorem exists_isDiscreteNet_thicken_subset_of_isOpen_isInvariant
    (hcob : ∃ x₀ : X, ∃ D > 0, ∀ x : X, ∃ γ : Γ, dist x (γ • x₀) ≤ D)
    {U : Set X} (hUne : U.Nonempty) (hUopen : IsOpen U)
    (hUinv : ∀ γ : Γ, ∀ x ∈ U, γ • x ∈ U) {η : ℝ} (hη : 0 < η) :
    IsNet U ∧ ∃ Y ⊆ U, IsSeparatedBy η Y ∧ IsDiscreteNet Y ∧ ∃ a > 0, thicken a Y ⊆ U := by
  refine ⟨isNet_of_isInvariant_of_cobounded_action hcob hUne hUinv, ?_⟩
  rcases hUne with ⟨u₀, hu₀⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hUopen u₀ hu₀
  have horb_sub : MulAction.orbit Γ u₀ ⊆ U := by
    rintro _ ⟨γ, rfl⟩
    exact hUinv γ u₀ hu₀
  have horb_net : IsNet (MulAction.orbit Γ u₀) := isNet_orbit_of_cobounded_action hcob u₀
  obtain ⟨Y, hYorb, hsep, hdisc⟩ := horb_net.exists_isSeparatedBy_isDiscreteNet_subset hη
  refine ⟨Y, hYorb.trans horb_sub, hsep, hdisc, r₀ / 2, half_pos hr₀, fun x ⟨y, hyY, hxy⟩ ↦ ?_⟩
  rcases hYorb hyY with ⟨γ, rfl⟩
  have hpre : γ⁻¹ • x ∈ ball u₀ r₀ := by
    rw [mem_ball]
    have hiso : dist (γ⁻¹ • x) u₀ = dist x (γ • u₀) := by
      simpa [smul_smul] using (isometry_smul (X := X) γ).dist_eq (γ⁻¹ • x) u₀ |>.symm
    linarith
  have hmem : γ • (γ⁻¹ • x) ∈ U := hUinv γ (γ⁻¹ • x) (hball hpre)
  simpa [smul_smul] using hmem

/-- **Compact-fundamental-domain open-set net corollary**: if `Γ` acts by isometries with a nonempty
compact fundamental domain `K` and `U ⊆ X` is a nonempty `Γ`-invariant open set, then `U` is a
metric net and for every `η > 0` there exist an `η`-separated discrete net `Y ⊆ U` and `a > 0`
with `Metric.thicken a Y ⊆ U`. -/
theorem exists_isDiscreteNet_thicken_subset_of_isCompact_fundamentalDomain
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (hcov : ∀ x : X, ∃ γ : Γ, γ • x ∈ K)
    {U : Set X} (hUne : U.Nonempty) (hUopen : IsOpen U)
    (hUinv : ∀ γ : Γ, ∀ x ∈ U, γ • x ∈ U) {η : ℝ} (hη : 0 < η) :
    IsNet U ∧ ∃ Y ⊆ U, IsSeparatedBy η Y ∧ IsDiscreteNet Y ∧ ∃ a > 0, thicken a Y ⊆ U :=
  exists_isDiscreteNet_thicken_subset_of_isOpen_isInvariant
    (exists_cobounded_orbit_of_isCompact_fundamentalDomain hK hKne hcov) hUne hUopen hUinv hη

end CocompactAction

end NetExtractionAndApplications

section Witnesses

/-- Positive witness on `ℝ`: the integer lattice `ℤ ⊆ ℝ` is a metric net. -/
theorem isNet_range_intCast_real : IsNet (Set.range ((↑) : ℤ → ℝ)) :=
  isNet_iff_isCoarselyDense.mpr CoarseSpace.isCoarselyDense_range_int_real

/-- Positive witness on `ℝ`: the integer lattice `ℤ ⊆ ℝ` is a discrete net. -/
theorem isDiscreteNet_range_intCast_real : IsDiscreteNet (Set.range ((↑) : ℤ → ℝ)) :=
  ⟨isNet_range_intCast_real, isUniformlySeparated_range_intCast⟩

/-- Negative witness on `ℝ`: `Set.univ : Set ℝ` is not uniformly separated (despite being a metric
net). -/
theorem not_isUniformlySeparated_univ_real : ¬ IsUniformlySeparated (Set.univ : Set ℝ) :=
  fun h ↦ not_isUniformlySeparated_Ioo_zero_one (h.subset (subset_univ _))

/-- Negative witness on `ℝ`: `Set.univ : Set ℝ` is not a discrete net. -/
theorem not_isDiscreteNet_univ_real : ¬ IsDiscreteNet (Set.univ : Set ℝ) :=
  fun h ↦ not_isUniformlySeparated_univ_real h.isUniformlySeparated

/-- Negative witness on `ℝ`: no singleton `{x} ⊆ ℝ` is a metric net (despite being uniformly
separated). -/
theorem not_isNet_singleton_real (x : ℝ) : ¬ IsNet ({x} : Set ℝ) := by
  rintro ⟨r, hr, hcov⟩
  have hmem : x + r + 1 ∈ thicken r ({x} : Set ℝ) := hcov.symm.subset (mem_univ _)
  rcases mem_thicken.mp hmem with ⟨y, hy, hdist⟩
  rw [mem_singleton_iff.mp hy, Real.dist_eq] at hdist
  have hdiff : x + r + 1 - x = r + 1 := by ring
  rw [hdiff, abs_of_pos (by linarith)] at hdist
  linarith

/-- Negative witness on `ℝ`: no singleton `{x} ⊆ ℝ` is a discrete net. -/
theorem not_isDiscreteNet_singleton_real (x : ℝ) : ¬ IsDiscreteNet ({x} : Set ℝ) :=
  fun h ↦ not_isNet_singleton_real x h.isNet

/-- The bounded discrete `0`-`1` metric on `ℕ`, witnessing that coarse bounded geometry alone does
not force arbitrary uniformly separated discrete nets to be uniformly locally finite. -/
@[instance_reducible]
private def discreteZeroOneNatMetric : MetricSpace ℕ where
  dist m n := if m = n then 0 else 1
  dist_self m := by simp
  dist_comm m n := by
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle m k n := by
    split_ifs <;> norm_num
    omega
  eq_of_dist_eq_zero {m n} h := by
    by_contra hne
    simp [hne] at h

/-- **Sharpness counterexample for bounded geometry**: on `ℕ` equipped with the bounded `0`-`1`
metric, coarse bounded geometry holds and `Set.univ` is a `1`-separated discrete net, yet
`Set.univ` fails `CoarseSpace.IsUniformlyLocallyFiniteSet`. -/
theorem exists_hasBoundedGeometry_isDiscreteNet_not_isUniformlyLocallyFiniteSet :
    ∃ (m : MetricSpace ℕ),
      @CoarseSpace.HasBoundedGeometry ℕ (@CoarseSpace.ofPseudoMetricSpace ℕ m.toPseudoMetricSpace) ∧
      @IsDiscreteNet ℕ m.toPseudoMetricSpace Set.univ ∧
      ¬ @CoarseSpace.IsUniformlyLocallyFiniteSet ℕ
        (@CoarseSpace.ofPseudoMetricSpace ℕ m.toPseudoMetricSpace) Set.univ := by
  let m : MetricSpace ℕ := discreteZeroOneNatMetric
  have hdist : ∀ a b : ℕ, @dist ℕ m.toPseudoMetricSpace.toDist a b = if a = b then 0 else 1 :=
    fun _ _ ↦ rfl
  have hbdd : @BoundedSpace ℕ m.toPseudoMetricSpace.toBornology := by
    refine (@Bornology.isBounded_univ ℕ m.toPseudoMetricSpace.toBornology).mp ?_
    refine (@Metric.isBounded_iff_subset_closedBall ℕ Set.univ m.toPseudoMetricSpace 0).mpr ⟨1, ?_⟩
    intro n _
    change @dist ℕ m.toPseudoMetricSpace.toDist n 0 ≤ 1
    rw [hdist]
    split_ifs <;> norm_num
  have hbg : @CoarseSpace.HasBoundedGeometry ℕ
      (@CoarseSpace.ofPseudoMetricSpace ℕ m.toPseudoMetricSpace) :=
    @CoarseSpace.instHasBoundedGeometryOfBoundedSpace ℕ m.toPseudoMetricSpace hbdd
  have hsep : @IsSeparatedBy ℕ m.toPseudoMetricSpace 1 Set.univ := fun a _ b _ hne ↦ by
    change (1 : ℝ) ≤ @dist ℕ m.toPseudoMetricSpace.toDist a b
    simp [hdist, hne]
  have hdisc : @IsDiscreteNet ℕ m.toPseudoMetricSpace Set.univ :=
    ⟨@isNet_univ ℕ m.toPseudoMetricSpace, ⟨1, zero_lt_one, hsep⟩⟩
  have hnot_ulf : ¬ @CoarseSpace.IsUniformlyLocallyFiniteSet ℕ
      (@CoarseSpace.ofPseudoMetricSpace ℕ m.toPseudoMetricSpace) Set.univ := by
    intro hulf
    obtain ⟨_, hfin⟩ :=
      (@CoarseSpace.isUniformlyLocallyFiniteSet_ofPseudoMetricSpace_iff ℕ
        m.toPseudoMetricSpace Set.univ).mp hulf 1
    have hall : {y ∈ (Set.univ : Set ℕ) | @dist ℕ m.toPseudoMetricSpace.toDist 0 y ≤ 1} =
        Set.univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, true_and, iff_true]
      rw [hdist]
      split_ifs <;> norm_num
    exact Set.infinite_univ (hall ▸ (hfin 0).1)
  exact ⟨m, hbg, hdisc, hnot_ulf⟩

end Witnesses

end Metric
