module

public import PaperLib.Geometry.Metric.ThinSpace.Projection
public import Mathlib.Topology.MetricSpace.Closeds

import TauCeti.Topology.MetricSpace.Thickening

/-!
# Hyperspace Properness, Set Distance, Thickening Frontier Geometry, and Metric Projections

Reusable metric, convex, and hyperspace infrastructure under `PaperLib`:

- **Hyperspace Blaschke properness**: compactness of `{A : NonemptyCompacts X | (A : Set X) ⊆ B}`
  for closed bounded envelopes `B` in a proper metric space
  (`PaperLib.TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isClosed_of_isBounded`) and
  the induced `ProperSpace (TopologicalSpace.NonemptyCompacts X)` instance
  (`PaperLib.TopologicalSpace.NonemptyCompacts.instProperSpace`).
- **Set-to-set distance and Hausdorff closed-thickening characterization**: extended and real
  set-to-set infimum distances `PaperLib.Metric.setEDist` and `PaperLib.Metric.setDist`, their
  complete empty/singleton/symmetry/monotonicity/attainment/positivity API
  (`PaperLib.IsCompact.exists_setDist_eq_dist`, `PaperLib.IsCompact.setDist_pos_of_disjoint`),
  and equivalence of `Metric.hausdorffDist s t ≤ r` with mutual `Metric.cthickening` inclusions
  (`PaperLib.Metric.hausdorffDist_le_iff_subset_cthickening`,
  `PaperLib.Metric.hausdorffDist_eq_sInf_cthickening`).
- **Metric projections and ray stability**: compact and closed-proper existence dot-notation
  lemmas `PaperLib.IsCompact.nonempty_metricProj` and `PaperLib.IsClosed.nonempty_metricProj` for
  `Metric.metricProj` (from `PaperLib.Geometry.Metric.ThinSpace.Projection`), together with
  outward ray stability `PaperLib.Convex.mem_metricProj_lineMap` in arbitrary real seminormed
  spaces.
- **Thickening and frontier geometry**: distance values on closed-thickening frontiers
  (`PaperLib.Metric.frontier_cthickening_infDist_eq`), Minkowski closed-ball representations for
  compact sets (`PaperLib.IsCompact.cthickening_eq_add_closedBall`) and for closed sets in proper
  spaces (`PaperLib.IsClosed.cthickening_eq_add_closedBall`; the general semigroup law
  `cthickening r (cthickening r' A) = cthickening (r + r') A` is imported from
  `TauCeti.Topology.MetricSpace.Thickening` and also available via
  `Metric.IsAlmostConvex.cthickening_cthickening`), frontier ray intersections and nonemptiness
  (`PaperLib.IsCompact.frontier_ray_nonempty`, `PaperLib.IsCompact.nonempty_frontier`), interior
  characterization of convex closed thickenings
  (`PaperLib.Convex.interior_cthickening_eq_thickening`,
  `PaperLib.Convex.cthickening_sdiff_frontier_eq_thickening`) and its non-convex sharpness
  counterexample (`PaperLib.Convex.not_interior_cthickening_eq_thickening_nonconvex`), inward
  shrinking from frontier distance bounds (`PaperLib.IsCompact.subset_cthickening_sub_of_setDist`),
  set-distance reduction under open thickening (`PaperLib.IsCompact.setDist_thickening_sub`), and
  open-set frontier-to-interior intersections for convex sets
  (`PaperLib.Convex.frontier_inter_isOpen_nonempty`).
- **Strictly convex ball intersections and sharpness witness**: nonempty interior of nontrivial
  finite intersections of closed balls in strictly convex spaces
  (`PaperLib.StrictConvexSpace.nonempty_interior_iInter_closedBall`), together with the `ℓ^∞`
  sharpness counterexample
  (`PaperLib.StrictConvexSpace.not_nonempty_interior_iInter_closedBall_linfty`).

## Main definitions

* `PaperLib.Metric.setEDist`: extended infimum distance `⨅ x ∈ s, Metric.infEDist x t` between
  two subsets of a pseudo-emetric space.
* `PaperLib.Metric.setDist`: real infimum distance `(PaperLib.Metric.setEDist s t).toReal`
  between two subsets of a pseudometric space.

## Main results

* `PaperLib.TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isClosed_of_isBounded`,
  `PaperLib.TopologicalSpace.NonemptyCompacts.instProperSpace`: Blaschke compactness and properness
  of `TopologicalSpace.NonemptyCompacts X`.
* `PaperLib.Metric.setEDist_def`, `PaperLib.Metric.setDist_def`,
  `PaperLib.Metric.hausdorffDist_le_iff_subset_cthickening`,
  `PaperLib.Metric.hausdorffDist_eq_sInf_cthickening`,
  `PaperLib.IsCompact.exists_setDist_eq_dist`, `PaperLib.IsCompact.setDist_pos_of_disjoint`:
  set-to-set distance and Hausdorff closed-thickening API.
* `PaperLib.IsCompact.nonempty_metricProj`, `PaperLib.IsClosed.nonempty_metricProj`,
  `PaperLib.Convex.mem_metricProj_lineMap`: existence and outward ray stability of metric
  projections.
* `PaperLib.Metric.frontier_cthickening_infDist_eq`,
  `PaperLib.IsCompact.cthickening_eq_add_closedBall`,
  `PaperLib.IsClosed.cthickening_eq_add_closedBall`, `PaperLib.IsCompact.frontier_ray_nonempty`,
  `PaperLib.IsCompact.nonempty_frontier`, `PaperLib.Convex.interior_cthickening_eq_thickening`,
  `PaperLib.Convex.cthickening_sdiff_frontier_eq_thickening`,
  `PaperLib.Convex.not_interior_cthickening_eq_thickening_nonconvex`,
  `PaperLib.IsCompact.subset_cthickening_sub_of_setDist`,
  `PaperLib.IsCompact.setDist_thickening_sub`, `PaperLib.Convex.frontier_inter_isOpen_nonempty`:
  thickening and frontier geometry.
* `PaperLib.StrictConvexSpace.nonempty_interior_iInter_closedBall`,
  `PaperLib.StrictConvexSpace.not_nonempty_interior_iInter_closedBall_linfty`: nonempty interior
  criterion for finite intersections of closed balls in strictly convex spaces and its `ℓ^∞`
  sharpness counterexample.

## References

* Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 2014,
  DOI: 10.1017/cbo9781139003858.
* Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer,
  1999, DOI: 10.1007/978-3-662-12494-9.
* Juha Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  DOI: 10.1007/978-1-4613-0131-8.
* Simon Fitzpatrick, *Metric projections and the differentiability of distance functions*,
  Bulletin of the Australian Mathematical Society, 1980, DOI: 10.1017/s0004972700006596.
* A. Kh. Galstyan, *Boundary stability in the Fermat--Steiner problem in hyperspaces over
  finite-dimensional normed spaces*, arXiv:2212.01881 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### Blaschke Properness of `NonemptyCompacts X` -/

namespace PaperLib.TopologicalSpace.NonemptyCompacts

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space `X`, the collection of nonempty compact subsets of a closed bounded
set `B ⊆ X` is compact in the Hausdorff metric hyperspace `NonemptyCompacts X`. -/
theorem isCompact_subsets_of_isClosed_of_isBounded {B : Set X}
    (hB_cl : IsClosed B) (hB_bdd : Bornology.IsBounded B) :
    IsCompact {A : NonemptyCompacts X | (A : Set X) ⊆ B} :=
  _root_.TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_of_isClosed_isBounded hB_cl hB_bdd)

/-- If `X` is a proper metric space, then `TopologicalSpace.NonemptyCompacts X` equipped with the
Hausdorff metric is also a proper metric space. -/
scoped instance instProperSpace : ProperSpace (NonemptyCompacts X) where
  isCompact_closedBall K₀ r := by
    refine (_root_.TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact
      (K₀.isCompact.cthickening (r := r))).of_isClosed_subset
      isClosed_closedBall fun A hA x hx ↦ ?_
    rw [mem_closedBall, _root_.TopologicalSpace.NonemptyCompacts.dist_eq] at hA
    rw [mem_cthickening_iff]
    calc
      infEDist x (K₀ : Set X) ≤ hausdorffEDist (A : Set X) K₀ :=
        infEDist_le_hausdorffEDist_of_mem hx
      _ = ENNReal.ofReal (hausdorffDist (A : Set X) K₀) :=
        (ENNReal.ofReal_toReal (edist_ne_top A K₀)).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hA

end PaperLib.TopologicalSpace.NonemptyCompacts

/-! ### Set-to-Set Distance and Hausdorff Closed-Thickening Characterization -/

namespace PaperLib.Metric

section SetEDist

variable {X : Type*} [PseudoEMetricSpace X] {s s₁ s₂ t t₁ t₂ : Set X} {x y : X} {r : ℝ≥0∞}

/-- The extended infimum distance `⨅ x ∈ s, Metric.infEDist x t` between two subsets `s, t` of
a pseudo-emetric space. Evaluates to `⊤` when `s` or `t` is empty. -/
noncomputable def setEDist (s t : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ s, infEDist x t

/-- Definitional unfolding of `PaperLib.Metric.setEDist`. -/
theorem setEDist_def (s t : Set X) :
    setEDist s t = ⨅ x ∈ s, infEDist x t := by
  rfl

/-- Symmetry of the extended set-to-set distance: `setEDist s t = setEDist t s`. -/
theorem setEDist_comm (s t : Set X) : setEDist s t = setEDist t s := by
  have hle : ∀ a b : Set X, setEDist a b ≤ setEDist b a := fun a b ↦ by
    simp only [setEDist_def, le_iInf_iff, le_infEDist]
    intro y hy x hx
    rw [edist_comm]
    exact (iInf₂_le x hx).trans (infEDist_le_edist_of_mem hy)
  exact le_antisymm (hle s t) (hle t s)

@[simp]
theorem setEDist_empty_left (t : Set X) : setEDist ∅ t = ⊤ := by
  simp [setEDist_def]

@[simp]
theorem setEDist_empty_right (s : Set X) : setEDist s ∅ = ⊤ := by
  rw [setEDist_comm, setEDist_empty_left]

@[simp]
theorem setEDist_singleton_left (x : X) (t : Set X) : setEDist {x} t = infEDist x t := by
  simp [setEDist_def]

@[simp]
theorem setEDist_singleton_right (s : Set X) (y : X) : setEDist s {y} = infEDist y s := by
  rw [setEDist_comm, setEDist_singleton_left]

/-- The extended set-to-set distance is bounded above by the extended point-to-set distance from
any point of `s`. -/
theorem setEDist_le_infEDist_of_mem (hx : x ∈ s) : setEDist s t ≤ infEDist x t := by
  rw [setEDist_def]
  exact iInf₂_le x hx

/-- The extended set-to-set distance is bounded above by `edist x y` for any `x ∈ s` and
`y ∈ t`. -/
theorem setEDist_le_edist_of_mem (hx : x ∈ s) (hy : y ∈ t) : setEDist s t ≤ edist x y :=
  (setEDist_le_infEDist_of_mem hx).trans (infEDist_le_edist_of_mem hy)

/-- Lower-bound characterization for `PaperLib.Metric.setEDist`. -/
theorem le_setEDist_iff : r ≤ setEDist s t ↔ ∀ x ∈ s, ∀ y ∈ t, r ≤ edist x y := by
  simp only [setEDist_def, le_iInf_iff, le_infEDist]

/-- Strict upper-bound characterization for `PaperLib.Metric.setEDist`. -/
theorem setEDist_lt_iff : setEDist s t < r ↔ ∃ x ∈ s, ∃ y ∈ t, edist x y < r := by
  simp only [setEDist_def, iInf_lt_iff, infEDist_lt_iff, exists_prop]

/-- Antitonicity of `PaperLib.Metric.setEDist` with respect to subset inclusion in both
arguments. -/
theorem setEDist_mono (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) : setEDist s₂ t₂ ≤ setEDist s₁ t₁ :=
  le_setEDist_iff.mpr fun _ hx _ hy ↦ setEDist_le_edist_of_mem (hs hx) (ht hy)

@[simp]
theorem setEDist_closure_right (s t : Set X) : setEDist s (closure t) = setEDist s t := by
  simp only [setEDist_def, infEDist_closure]

@[simp]
theorem setEDist_closure_left (s t : Set X) : setEDist (closure s) t = setEDist s t := by
  rw [setEDist_comm, setEDist_closure_right, setEDist_comm]

/-- For a nonempty set `s`, `PaperLib.Metric.setEDist s s = 0`. -/
theorem setEDist_self_eq_zero (hs : s.Nonempty) : setEDist s s = 0 := by
  obtain ⟨x, hx⟩ := hs
  exact nonpos_iff_eq_zero.mp ((setEDist_le_edist_of_mem hx hx).trans_eq (edist_self x))

end SetEDist

section SetDist

variable {X : Type*} [PseudoMetricSpace X] {s s₁ s₂ t t₁ t₂ : Set X} {x y : X} {r : ℝ}

/-- The real infimum distance `(PaperLib.Metric.setEDist s t).toReal` between two subsets `s, t` of
a pseudometric space. Totalized to `0` when either set is empty. -/
noncomputable def setDist (s t : Set X) : ℝ :=
  (setEDist s t).toReal

/-- Definitional unfolding of `PaperLib.Metric.setDist`. -/
theorem setDist_def (s t : Set X) : setDist s t = (setEDist s t).toReal := by
  rfl

/-- The extended set-to-set distance between nonempty sets in a pseudometric space is finite. -/
theorem setEDist_ne_top (hs : s.Nonempty) (ht : t.Nonempty) : setEDist s t ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  exact ne_top_of_le_ne_top (edist_ne_top x y) (setEDist_le_edist_of_mem hx hy)

@[simp]
theorem setEDist_eq_top_iff : setEDist s t = ⊤ ↔ s = ∅ ∨ t = ∅ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  simp [setEDist_ne_top hs ht, hs.ne_empty, ht.ne_empty]

/-- `PaperLib.Metric.setDist s t` is always nonnegative. -/
theorem setDist_nonneg (s t : Set X) : 0 ≤ setDist s t := by
  rw [setDist_def]
  exact ENNReal.toReal_nonneg

/-- Symmetry of `PaperLib.Metric.setDist`. -/
theorem setDist_comm (s t : Set X) : setDist s t = setDist t s := by
  simp [setDist_def, setEDist_comm]

@[simp]
theorem setDist_empty_left (t : Set X) : setDist ∅ t = 0 := by
  simp [setDist_def]

@[simp]
theorem setDist_empty_right (s : Set X) : setDist s ∅ = 0 := by
  simp [setDist_def]

@[simp]
theorem setDist_singleton_left (x : X) (t : Set X) : setDist {x} t = infDist x t := by
  simp [setDist_def, infDist]

@[simp]
theorem setDist_singleton_right (s : Set X) (y : X) : setDist s {y} = infDist y s := by
  simp [setDist_def, infDist]

@[simp]
theorem setDist_self (s : Set X) : setDist s s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact setDist_empty_left ∅
  · simp [setDist_def, setEDist_self_eq_zero hs]

@[simp]
theorem setDist_closure_right (s t : Set X) : setDist s (closure t) = setDist s t := by
  simp [setDist_def]

@[simp]
theorem setDist_closure_left (s t : Set X) : setDist (closure s) t = setDist s t := by
  simp [setDist_def]

/-- For `x ∈ s`, `PaperLib.Metric.setDist s t ≤ Metric.infDist x t`. -/
theorem setDist_le_infDist_of_mem (hx : x ∈ s) : setDist s t ≤ infDist x t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  · exact ENNReal.toReal_mono (infEDist_ne_top ht) (setEDist_le_infEDist_of_mem hx)

/-- For `x ∈ s` and `y ∈ t`, `PaperLib.Metric.setDist s t ≤ dist x y`. -/
theorem setDist_le_dist_of_mem (hx : x ∈ s) (hy : y ∈ t) : setDist s t ≤ dist x y := by
  rw [setDist_def, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top x y) (setEDist_le_edist_of_mem hx hy)

/-- Lower-bound characterization for `PaperLib.Metric.setDist` between nonempty sets. -/
theorem le_setDist_iff (hs : s.Nonempty) (ht : t.Nonempty) :
    r ≤ setDist s t ↔ ∀ x ∈ s, ∀ y ∈ t, r ≤ dist x y := by
  simp_rw [setDist_def, ← ENNReal.ofReal_le_iff_le_toReal (setEDist_ne_top hs ht),
    le_setEDist_iff, ENNReal.ofReal_le_iff_le_toReal (edist_ne_top _ _), ← dist_edist]

/-- Strict upper-bound characterization for `PaperLib.Metric.setDist` between nonempty sets. -/
theorem setDist_lt_iff (hs : s.Nonempty) (ht : t.Nonempty) :
    setDist s t < r ↔ ∃ x ∈ s, ∃ y ∈ t, dist x y < r := by
  simp [← not_le, le_setDist_iff hs ht]

/-- Antitonicity of `PaperLib.Metric.setDist` when the smaller sets are nonempty. -/
theorem setDist_mono (hs₁ : s₁.Nonempty) (ht₁ : t₁.Nonempty) (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) :
    setDist s₂ t₂ ≤ setDist s₁ t₁ := by
  rw [setDist_def, setDist_def]
  exact ENNReal.toReal_mono (setEDist_ne_top hs₁ ht₁) (setEDist_mono hs ht)

/-- Converting a real lower bound on `PaperLib.Metric.setDist s t` to
`ENNReal.ofReal r ≤ PaperLib.Metric.setEDist s t`, valid even when `s` or `t` is empty. -/
theorem ofReal_le_setEDist_of_le_setDist (h : r ≤ setDist s t) :
    ENNReal.ofReal r ≤ setEDist s t := by
  by_cases htop : setEDist s t = ⊤
  · simp [htop]
  · exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr h

/-- For nonempty sets `s, t` in a pseudometric space,
`ENNReal.ofReal (setDist s t) = setEDist s t`. -/
theorem ofReal_setDist (hs : s.Nonempty) (ht : t.Nonempty) :
    ENNReal.ofReal (setDist s t) = setEDist s t := by
  rw [setDist_def]
  exact ENNReal.ofReal_toReal (setEDist_ne_top hs ht)

end SetDist

section HausdorffCthickening

variable {X : Type*} [PseudoMetricSpace X] {s t : Set X} {r : ℝ}

/-- For nonempty bounded sets `s, t` and `0 ≤ r`, `hausdorffDist s t ≤ r` holds if and only if
each set lies in the closed `r`-thickening of the other. -/
theorem hausdorffDist_le_iff_subset_cthickening (hs : s.Nonempty) (ht : t.Nonempty)
    (hbs : Bornology.IsBounded s) (hbt : Bornology.IsBounded t) (hr : 0 ≤ r) :
    hausdorffDist s t ≤ r ↔ s ⊆ cthickening r t ∧ t ⊆ cthickening r s := by
  have hfin : hausdorffEDist s t ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hbs hbt
  constructor
  · intro h
    have hed : hausdorffEDist s t ≤ ENNReal.ofReal r :=
      (ENNReal.le_ofReal_iff_toReal_le hfin hr).mpr h
    refine ⟨fun x hx ↦ (infEDist_le_hausdorffEDist_of_mem hx).trans hed, fun y hy ↦ ?_⟩
    rw [hausdorffEDist_comm] at hed
    exact (infEDist_le_hausdorffEDist_of_mem hy).trans hed
  · rintro ⟨hst, hts⟩
    refine hausdorffDist_le_of_infDist hr ?_ ?_
    · exact fun x hx ↦ (TauCeti.mem_cthickening_iff_infDist_le ht hr).mp (hst hx)
    · exact fun y hy ↦ (TauCeti.mem_cthickening_iff_infDist_le hs hr).mp (hts hy)

/-- Characterization of `Metric.hausdorffDist s t` as the infimum of nonnegative radii `r` such
that `s ⊆ cthickening r t` and `t ⊆ cthickening r s`. -/
theorem hausdorffDist_eq_sInf_cthickening (hs : s.Nonempty) (ht : t.Nonempty)
    (hbs : Bornology.IsBounded s) (hbt : Bornology.IsBounded t) :
    hausdorffDist s t = sInf {r : ℝ | 0 ≤ r ∧ s ⊆ cthickening r t ∧ t ⊆ cthickening r s} := by
  have hleast :
      IsLeast {r : ℝ | 0 ≤ r ∧ s ⊆ cthickening r t ∧ t ⊆ cthickening r s} (hausdorffDist s t) := by
    refine ⟨⟨hausdorffDist_nonneg, ?_⟩, fun r hr ↦ ?_⟩
    · exact (hausdorffDist_le_iff_subset_cthickening hs ht hbs hbt hausdorffDist_nonneg).mp le_rfl
    · exact (hausdorffDist_le_iff_subset_cthickening hs ht hbs hbt hr.1).mpr hr.2
  exact hleast.csInf_eq.symm

/-- Every point on the frontier of a closed `ε`-thickening of a set (for `ε ≥ 0`) lies at distance
`ε` from the set. -/
theorem frontier_cthickening_infDist_eq {A : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    {p : X} (hp : p ∈ frontier (cthickening ε A)) : infDist p A = ε := by
  have hmem := frontier_cthickening_subset A hp
  simp only [mem_ofPred_eq] at hmem
  rw [infDist, hmem, ENNReal.toReal_ofReal hε]

end HausdorffCthickening

end PaperLib.Metric

/-! ### Compact Distance Attainment and Metric Projections -/

namespace PaperLib.IsCompact

variable {X : Type*} [PseudoMetricSpace X]

/-- Two nonempty compact sets in a pseudometric space attain their set-to-set distance at some
pair of points. -/
theorem exists_setDist_eq_dist {s t : Set X} (hs : IsCompact s) (ht : IsCompact t)
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ t, PaperLib.Metric.setDist s t = dist x y := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ :=
    (hs.prod ht).exists_isMinOn (hs_ne.prod ht_ne) continuous_dist.continuousOn
  refine ⟨x, hx, y, hy, le_antisymm (PaperLib.Metric.setDist_le_dist_of_mem hx hy) ?_⟩
  exact (PaperLib.Metric.le_setDist_iff hs_ne ht_ne).mpr fun a ha b hb ↦ hmin (mk_mem_prod ha hb)

/-- A nonempty compact set and a disjoint nonempty closed set have strictly positive set-to-set
distance. -/
theorem setDist_pos_of_disjoint {s t : Set X} (hs : IsCompact s) (ht : IsClosed t)
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty) (hd : Disjoint s t) :
    0 < PaperLib.Metric.setDist s t := by
  obtain ⟨x, hx, hmin⟩ :=
    hs.exists_isMinOn hs_ne (continuous_infDist_pt t).continuousOn
  have hpos : 0 < infDist x t :=
    (ht.notMem_iff_infDist_pos ht_ne).mp (Disjoint.notMem_of_mem_left hd hx)
  refine hpos.trans_le ((PaperLib.Metric.le_setDist_iff hs_ne ht_ne).mpr fun a ha b hb ↦ ?_)
  exact (hmin ha).trans (infDist_le_dist_of_mem hb)

/-- The metric projection onto a nonempty compact set is everywhere nonempty. -/
theorem nonempty_metricProj {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) (x : X) :
    (metricProj M x).Nonempty :=
  nonempty_metricProj_of_isCompact hM hne x

end PaperLib.IsCompact

namespace PaperLib.IsClosed

variable {X : Type*} [PseudoMetricSpace X]

/-- In a proper pseudometric space, the metric projection onto a nonempty closed set is everywhere
nonempty. -/
theorem nonempty_metricProj [ProperSpace X] {M : Set X} (hM : IsClosed M) (hne : M.Nonempty)
    (x : X) : (metricProj M x).Nonempty :=
  nonempty_metricProj_of_isClosed hM hne x

/-- Minkowski closed-ball representation of the closed thickening of a closed set `A` in a proper
seminormed space for `0 ≤ r`: `Metric.cthickening r A = A + Metric.closedBall 0 r`. -/
theorem cthickening_eq_add_closedBall {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {A : Set E} (hA : IsClosed A) {r : ℝ} (hr : 0 ≤ r) :
    cthickening r A = A + closedBall 0 r := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  · refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨a, ha⟩ := PaperLib.IsClosed.nonempty_metricProj hA hA_ne x
      have ha_mem : a ∈ A := metricProj_subset A x ha
      have hdist : dist x a ≤ r :=
        (dist_eq_infDist_of_mem_metricProj ha).trans_le
          ((TauCeti.mem_cthickening_iff_infDist_le hA_ne hr).mp hx)
      have hxa_ball : x - a ∈ closedBall (0 : E) r := by
        rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (add_sub_cancel a x) ▸ Set.add_mem_add ha_mem hxa_ball
    · rcases Set.mem_add.mp hx with ⟨a, ha, w, hw, rfl⟩
      refine (TauCeti.mem_cthickening_iff_infDist_le hA_ne hr).mpr ?_
      refine (infDist_le_dist_of_mem ha).trans ?_
      have hsub : dist (a + w) a = dist w 0 := by
        rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right]
      exact hsub ▸ mem_closedBall.mp hw

end PaperLib.IsClosed

/-! ### Ray Stability of Metric Projection onto Convex Sets -/

namespace PaperLib.Convex

/-- **Ray stability of metric projection**: in any real seminormed space, if `M` is convex and
`y ∈ Metric.metricProj M x`, then `y ∈ Metric.metricProj M ((1 - t) • y + t • x)` for every
`t ≥ 0`. -/
theorem mem_metricProj_lineMap {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} (hM : Convex ℝ M) {x y : X} (hy : y ∈ metricProj M x)
    {t : ℝ} (ht : 0 ≤ t) :
    y ∈ metricProj M ((1 - t) • y + t • x) := by
  set z : X := (1 - t) • y + t • x
  have hyM : y ∈ M := metricProj_subset M x hy
  refine mem_metricProj_of_forall_dist_le hyM fun w hw ↦ ?_
  have hz_sub : z - y = t • (x - y) := by
    dsimp [z]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdist_zy : dist z y = t * dist x y := by
    rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht, dist_eq_norm]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hx_sub : x - z = (1 - t) • (x - y) := by
      dsimp [z]
      module
    have hdist_xz : dist x z = (1 - t) * dist x y := by
      rw [dist_eq_norm, hx_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), dist_eq_norm]
    have hmin : dist x y ≤ dist x w := dist_le_of_mem_metricProj hy hw
    have hle : dist x y ≤ dist x z + dist z w := hmin.trans (dist_triangle x z w)
    linarith
  · have ht_pos : 0 < t := zero_lt_one.trans ht1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have hinv_le : t⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ ht1.le)
    let w' : X := (1 - t⁻¹) • y + t⁻¹ • w
    have hw'M : w' ∈ M :=
      hM hyM hw (sub_nonneg.mpr hinv_le) hinv_pos.le (sub_add_cancel 1 t⁻¹)
    have hx_eq : x = (1 - t⁻¹) • y + t⁻¹ • z := by
      dsimp [z]
      rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ ht_ne, one_smul,
        ← add_assoc, ← add_smul]
      have hcoef : (1 - t⁻¹) + (t⁻¹ - 1) = 0 := by ring
      rw [hcoef, zero_smul, zero_add]
    have hxw'_eq : x - w' = t⁻¹ • (z - w) := by
      conv_lhs => rw [hx_eq]
      dsimp [w']
      module
    have hdist_xw' : dist x w' = t⁻¹ * dist z w := by
      rw [dist_eq_norm, hxw'_eq, norm_smul, Real.norm_of_nonneg hinv_pos.le, dist_eq_norm]
    have hmin : dist x y ≤ dist x w' := dist_le_of_mem_metricProj hy hw'M
    rw [hdist_xw'] at hmin
    rw [hdist_zy]
    have hmul : t * dist x y ≤ t * (t⁻¹ * dist z w) :=
      mul_le_mul_of_nonneg_left hmin ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hmul

end PaperLib.Convex

/-! ### Thickening and Frontier Geometry -/

namespace PaperLib.IsCompact

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Minkowski closed-ball representation of the closed thickening of a compact set `A` for
`0 ≤ r`: `Metric.cthickening r A = A + Metric.closedBall 0 r`. -/
theorem cthickening_eq_add_closedBall {A : Set X} (hA : IsCompact A) {r : ℝ} (hr : 0 ≤ r) :
    cthickening r A = A + closedBall 0 r :=
  (hA.add_closedBall_zero hr).symm

end Seminormed

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every ray emitted from a point `x` of a compact set `M` in a real normed space along a nonzero
direction `v ≠ 0` intersects `frontier M` at some nonnegative parameter `t ≥ 0`. -/
theorem frontier_ray_nonempty {M : Set X} (hM : IsCompact M) {x v : X}
    (hx : x ∈ M) (hv : v ≠ 0) : ∃ t ≥ (0 : ℝ), x + t • v ∈ frontier M := by
  let ray : ℝ → X := fun t ↦ x + t • v
  have hray_cont : Continuous ray := by fun_prop
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ray t ∈ M}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa [ray] using hx⟩
  have hS_cl : IsClosed S := isClosed_Ici.inter (hM.isClosed.preimage hray_cont)
  obtain ⟨R, hR⟩ := hM.isBounded.subset_closedBall x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hS_bdd : BddAbove S := by
    refine ⟨R / ‖v‖, fun t ht ↦ ?_⟩
    have hdist : dist (ray t) x ≤ R := mem_closedBall.mp (hR ht.2)
    rw [dist_eq_norm] at hdist
    have hmul : t * ‖v‖ ≤ R := by
      simpa [ray, norm_smul, Real.norm_of_nonneg ht.1] using hdist
    exact (le_div_iff₀ hv_pos).mpr hmul
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  refine ⟨t₀, ht₀_mem.1, subset_closure ht₀_mem.2, fun hint ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := isOpen_iff.mp (isOpen_interior.preimage hray_cont) t₀ hint
  have ht1_mem : t₀ + δ / 2 ∈ S := by
    refine ⟨by linarith [ht₀_mem.1], interior_subset (hδ ?_)⟩
    rw [mem_ball, Real.dist_eq]
    have hdiff : t₀ + δ / 2 - t₀ = δ / 2 := by ring
    rw [hdiff, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hle : t₀ + δ / 2 ≤ t₀ := le_csSup hS_bdd ht1_mem
  linarith

/-- Every nonempty compact subset of a nontrivial real normed space has a nonempty frontier. -/
theorem nonempty_frontier [Nontrivial X] {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) :
    (frontier M).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨t, _, ht⟩ := PaperLib.IsCompact.frontier_ray_nonempty hM hx hv
  exact ⟨x + t • v, ht⟩

end Normed

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real seminormed space, if `M, N` are nonempty compact sets at distance `γ` and
`0 < ε < γ`, then the open `ε`-thickening of `M` is at distance `γ - ε` from `N`. -/
theorem setDist_thickening_sub {M N : Set X} (hM : IsCompact M) (hN : IsCompact N)
    (hM_ne : M.Nonempty) (hN_ne : N.Nonempty) {γ ε : ℝ} (hγ : PaperLib.Metric.setDist M N = γ)
    (hε : 0 < ε) (hεγ : ε < γ) :
    PaperLib.Metric.setDist (thickening ε M) N = γ - ε := by
  have hthick_ne : (thickening ε M).Nonempty :=
    hM_ne.mono (self_subset_thickening hε M)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := PaperLib.IsCompact.exists_setDist_eq_dist hM hN hM_ne hN_ne
    rw [hγ] at hxy
    have hγ_pos : 0 < γ := hε.trans hεγ
    let ε' : ℝ := max (ε / 2) (ε - δ)
    have hε'_pos : 0 < ε' := lt_max_of_lt_left (half_pos hε)
    have hε'_lt : ε' < ε := max_lt (half_lt_self hε) (sub_lt_self ε hδ)
    have hε'_lt_γ : ε' < γ := hε'_lt.trans hεγ
    let t : ℝ := ε' / γ
    have ht_pos : 0 < t := div_pos hε'_pos hγ_pos
    have ht_lt : t < 1 := (div_lt_one hγ_pos).mpr hε'_lt_γ
    let z : X := (1 - t) • x + t • y
    have hzx : dist z x = ε' := by
      have hsub : z - x = t • (y - x) := by
        dsimp [z]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm,
        dist_comm, ← hxy]
      exact div_mul_cancel₀ ε' hγ_pos.ne'
    have hz_thick : z ∈ thickening ε M :=
      mem_thickening_iff.mpr ⟨x, hx, hzx.trans_lt hε'_lt⟩
    have hzy : dist z y = γ - ε' := by
      have hsub : z - y = (1 - t) • (x - y) := by
        dsimp [z]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le),
        ← dist_eq_norm, ← hxy]
      calc
        (1 - ε' / γ) * γ = γ - ε' / γ * γ := by ring
        _ = γ - ε' := by rw [div_mul_cancel₀ ε' hγ_pos.ne']
    have hle : PaperLib.Metric.setDist (thickening ε M) N ≤ γ - ε' :=
      (PaperLib.Metric.setDist_le_dist_of_mem hz_thick hy).trans_eq hzy
    have hsub_le : γ - ε' ≤ γ - ε + δ := by
      have : ε - δ ≤ ε' := le_max_right _ _
      linarith
    exact hle.trans hsub_le
  · refine (PaperLib.Metric.le_setDist_iff hthick_ne hN_ne).mpr fun a ha b hb ↦ ?_
    obtain ⟨c, hc, hac⟩ := mem_thickening_iff.mp ha
    have hcb : γ ≤ dist c b := hγ ▸ PaperLib.Metric.setDist_le_dist_of_mem hc hb
    have htri : dist c b ≤ dist c a + dist a b := dist_triangle c a b
    rw [dist_comm c a] at htri
    linarith

end Seminormed

end PaperLib.IsCompact

namespace PaperLib.Convex

variable {X : Type*}

/-- In a real normed space, the interior of the closed `r`-thickening (`r > 0`) of a nonempty
compact convex set `A` coincides with the open `r`-thickening `Metric.thickening r A`. -/
theorem interior_cthickening_eq_thickening [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA_conv : Convex ℝ A) (hA_cpct : IsCompact A) (hA_ne : A.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    interior (cthickening r A) = thickening r A := by
  refine Subset.antisymm (fun x hx ↦ ?_) (thickening_subset_interior_cthickening r A)
  by_contra hnot
  have hle : infDist x A ≤ r :=
    (TauCeti.mem_cthickening_iff_infDist_le hA_ne hr.le).mp (interior_subset hx)
  have hnot_lt : ¬ infDist x A < r := by
    rwa [← mem_thickening_iff_infDist_lt hA_ne]
  have heq : infDist x A = r := le_antisymm hle (not_lt.mp hnot_lt)
  obtain ⟨y, hy⟩ := PaperLib.IsCompact.nonempty_metricProj hA_cpct hA_ne x
  have hxy : dist x y = r := (dist_eq_infDist_of_mem_metricProj hy).trans heq
  let ray : ℝ → X := fun t ↦ (1 - t) • y + t • x
  have hray_cont : Continuous ray := by fun_prop
  have hray_one : ray 1 = x := by simp [ray]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    isOpen_iff.mp (isOpen_interior.preimage hray_cont) 1 (by simpa [hray_one] using hx)
  let t : ℝ := 1 + δ / 2
  have ht_gt : 1 < t := by dsimp [t]; linarith
  have ht_nonneg : 0 ≤ t := zero_le_one.trans ht_gt.le
  have hz_mem : ray t ∈ cthickening r A := interior_subset (hδ (by
    rw [mem_ball, Real.dist_eq]
    have hdiff : t - 1 = δ / 2 := by ring
    rw [hdiff, abs_of_pos (half_pos hδ_pos)]
    linarith))
  have hy_ray : y ∈ metricProj A (ray t) :=
    PaperLib.Convex.mem_metricProj_lineMap hA_conv hy ht_nonneg
  have hz_inf : infDist (ray t) A = t * r := by
    have hsub : ray t - y = t • (x - y) := by
      dsimp [ray]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [← dist_eq_infDist_of_mem_metricProj hy_ray, dist_eq_norm, hsub, norm_smul,
      Real.norm_of_nonneg ht_nonneg, ← dist_eq_norm, hxy]
  have hz_le : infDist (ray t) A ≤ r :=
    (TauCeti.mem_cthickening_iff_infDist_le hA_ne hr.le).mp hz_mem
  rw [hz_inf] at hz_le
  nlinarith

/-- In a real normed space, for a nonempty compact convex set `A` and `0 < r`, removing the frontier
of `Metric.cthickening r A` yields `Metric.thickening r A`. -/
theorem cthickening_sdiff_frontier_eq_thickening [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA_conv : Convex ℝ A) (hA_cpct : IsCompact A) (hA_ne : A.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    cthickening r A \ frontier (cthickening r A) = thickening r A := by
  rw [frontier, isClosed_cthickening.closure_eq, sdiff_sdiff_eq_self interior_subset]
  exact PaperLib.Convex.interior_cthickening_eq_thickening hA_conv hA_cpct hA_ne hr

/-- In a real topological vector space, if `B` is convex with nonempty interior and an open set `U`
meets `frontier B`, then `U` also meets `interior B`. -/
theorem frontier_inter_isOpen_nonempty [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {B U : Set X}
    (hB : Convex ℝ B) (hB_int : (interior B).Nonempty) (hU : IsOpen U)
    (hBU : (frontier B ∩ U).Nonempty) : (interior B ∩ U).Nonempty := by
  obtain ⟨x, hx_fr, hx_U⟩ := hBU
  have hx_cl : x ∈ closure (interior B) :=
    (hB.closure_interior_eq_closure_of_nonempty_interior hB_int).symm ▸ hx_fr.1
  obtain ⟨y, hy_U, hy_int⟩ := mem_closure_iff.mp hx_cl U hU hx_U
  exact ⟨y, hy_int, hy_U⟩

/-- Sharpness counterexample for `PaperLib.Convex.interior_cthickening_eq_thickening`: convexity of
`A` cannot be omitted. On `ℝ`, the compact non-convex set `A = {-1, 1}` satisfies
`Metric.cthickening 1 A = Set.Icc (-2) 2`, `interior (Metric.cthickening 1 A) = Set.Ioo (-2) 2`,
`Metric.thickening 1 A = Set.Ioo (-2) 0 ∪ Set.Ioo 0 2`, `0 ∉ Metric.thickening 1 A`, and hence
`interior (Metric.cthickening 1 A) ≠ Metric.thickening 1 A`. -/
theorem not_interior_cthickening_eq_thickening_nonconvex :
    let A : Set ℝ := {-1, 1}
    IsCompact A ∧ A.Nonempty ∧ ¬ Convex ℝ A ∧
      cthickening 1 A = Icc (-2 : ℝ) 2 ∧
      interior (cthickening 1 A) = Ioo (-2 : ℝ) 2 ∧
      thickening 1 A = Ioo (-2 : ℝ) 0 ∪ Ioo (0 : ℝ) 2 ∧
      (0 : ℝ) ∉ thickening 1 A ∧
      interior (cthickening 1 A) ≠ thickening 1 A := by
  intro A
  have hcpct : IsCompact A := ((Set.finite_singleton (1 : ℝ)).insert (-1)).isCompact
  have hne : A.Nonempty := Set.insert_nonempty (-1) {1}
  have hnconv : ¬ Convex ℝ A := by
    intro hconv
    have hmem : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ A :=
      hconv (by simp [A]) (by simp [A]) (by norm_num) (by norm_num) (by norm_num)
    simp only [A, smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    norm_num at hmem
  have hcthick : cthickening 1 A = Icc (-2 : ℝ) 2 := by
    ext x
    rw [PaperLib.IsCompact.cthickening_eq_add_closedBall hcpct zero_le_one, Set.mem_add]
    constructor
    · rintro ⟨a, ha, w, hw, rfl⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hw
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx_ge, hx_le⟩
      rcases le_or_gt x 0 with hx0 | hx0
      · refine ⟨-1, by simp [A], x + 1, ?_, by ring⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨1, by simp [A], x - 1, ?_, by ring⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
  have hint : interior (cthickening 1 A) = Ioo (-2 : ℝ) 2 := by
    rw [hcthick, interior_Icc]
  have hthick : thickening 1 A = Ioo (-2 : ℝ) 0 ∪ Ioo (0 : ℝ) 2 := by
    ext x
    rw [mem_thickening_iff]
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨a, rfl | rfl, hxa⟩ <;>
        rw [Real.dist_eq, abs_lt] at hxa <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨-1, Or.inl rfl, ?_⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨1, Or.inr rfl, ?_⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
  have h0_not : (0 : ℝ) ∉ thickening 1 A := by
    rw [hthick]
    simp
  have hneq : interior (cthickening 1 A) ≠ thickening 1 A := by
    intro h
    have h0_int : (0 : ℝ) ∈ interior (cthickening 1 A) := by
      rw [hint]
      norm_num
    exact h0_not (h ▸ h0_int)
  exact ⟨hcpct, hne, hnconv, hcthick, hint, hthick, h0_not, hneq⟩

end PaperLib.Convex

namespace PaperLib.IsCompact

/-- In a proper real normed space, if `A` is nonempty, compact, and convex,
`C ⊆ Metric.cthickening r A`, and `C` stays at extended distance at least `ENNReal.ofReal γ` from
`frontier (Metric.cthickening r A)`, then `C ⊆ Metric.cthickening (r - δ) A` for every
`0 ≤ δ ≤ min r γ`. -/
theorem subset_cthickening_sub_of_setDist {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {A C : Set X} (hA_cpct : IsCompact A) (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    {r γ δ : ℝ} (hC_sub : C ⊆ cthickening r A)
    (hdist : ENNReal.ofReal γ ≤ PaperLib.Metric.setEDist C (frontier (cthickening r A)))
    (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ min r γ) :
    C ⊆ cthickening (r - δ) A := by
  intro x hxC
  by_contra hxB
  have hδr : 0 ≤ r - δ := sub_nonneg.mpr (hδ_le.trans (min_le_left r γ))
  have hδγ : δ ≤ γ := hδ_le.trans (min_le_right r γ)
  let B : Set X := cthickening (r - δ) A
  have hB_cpct : IsCompact B := hA_cpct.cthickening
  have hB_ne : B.Nonempty := hA_ne.mono (self_subset_cthickening A)
  have hB_conv : Convex ℝ B := hA_conv.cthickening (r - δ)
  obtain ⟨y, hyB⟩ := PaperLib.IsCompact.nonempty_metricProj hB_cpct hB_ne x
  have hxy_ne : x ≠ y := fun h ↦ hxB (h ▸ metricProj_subset B x hyB)
  have hv_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
  obtain ⟨s, hs_nonneg, hz_fr⟩ :=
    PaperLib.IsCompact.frontier_ray_nonempty hA_cpct.cthickening (hC_sub hxC) hv_ne
  let z : X := x + s • (x - y)
  have hz_cthick : cthickening δ B = cthickening r A := by
    rw [cthickening_cthickening hδ_nonneg hδr A, add_sub_cancel]
  have hz_frB : z ∈ frontier (cthickening δ B) := hz_cthick ▸ hz_fr
  have hz_infB : infDist z B = δ :=
    PaperLib.Metric.frontier_cthickening_infDist_eq hδ_nonneg hz_frB
  let t : ℝ := 1 + s
  have ht_ge : 1 ≤ t := by dsimp [t]; linarith
  have ht_nonneg : 0 ≤ t := zero_le_one.trans ht_ge
  have hz_eq : z = (1 - t) • y + t • x := by
    dsimp [z, t]
    module
  have hy_proj_z : y ∈ metricProj B z := by
    rw [hz_eq]
    exact PaperLib.Convex.mem_metricProj_lineMap hB_conv hyB ht_nonneg
  have hdist_zy : dist z y = δ :=
    (dist_eq_infDist_of_mem_metricProj hy_proj_z).trans hz_infB
  have hzx_sub : z - x = s • (x - y) := by
    dsimp [z]
    module
  have hzy_sub : z - y = (1 + s) • (x - y) := by
    dsimp [z]
    module
  have hdist_add : dist z y = dist z x + dist x y := by
    rw [dist_eq_norm, hzy_sub, norm_smul, Real.norm_of_nonneg ht_nonneg, add_mul, one_mul,
      ← Real.norm_of_nonneg hs_nonneg, ← norm_smul, ← hzx_sub, ← dist_eq_norm, ← dist_eq_norm,
      add_comm]
  have hxz_ge : γ ≤ dist x z := by
    have hed : ENNReal.ofReal γ ≤ edist x z :=
      hdist.trans (PaperLib.Metric.setEDist_le_edist_of_mem hxC hz_fr)
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (dist_nonneg)).mp hed
  have hxy_pos : 0 < dist x y := dist_pos.mpr hxy_ne
  rw [dist_comm x z] at hxz_ge
  linarith

end PaperLib.IsCompact

/-! ### Strictly Convex Ball Intersections and Sharpness Witnesses -/

namespace PaperLib.StrictConvexSpace

/-- In a strictly convex real normed space, any nontrivial finite intersection of closed balls has
nonempty interior. -/
theorem nonempty_interior_iInter_closedBall {ι X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X] [Finite ι]
    (a : ι → X) (r : ι → ℝ) (hnt : (⋂ i, closedBall (a i) (r i)).Nontrivial) :
    (interior (⋂ i, closedBall (a i) (r i))).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  let m : X := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_ball : m ∈ ⋂ i, ball (a i) (r i) :=
    mem_iInter.mpr fun i ↦
      combo_mem_ball_of_ne (mem_iInter.mp hx i) (mem_iInter.mp hy i) hxy
        (by norm_num) (by norm_num) (by norm_num)
  have hopen : IsOpen (⋂ i, ball (a i) (r i)) :=
    isOpen_iInter_of_finite fun _ ↦ isOpen_ball
  have hsub : (⋂ i, ball (a i) (r i)) ⊆ ⋂ i, closedBall (a i) (r i) :=
    iInter_mono fun _ ↦ ball_subset_closedBall
  exact ⟨m, mem_interior.mpr ⟨⋂ i, ball (a i) (r i), hsub, hopen, hm_ball⟩⟩

/-- Sharpness witness for `PaperLib.StrictConvexSpace.nonempty_interior_iInter_closedBall`: in
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` (which is not strictly convex), the intersection
`closedBall 0 1 ∩ closedBall (WithLp.toLp ⊤ ![2, 0]) 1` contains both `![1, 0]` and `![1, 1]`
and is therefore nontrivial, yet has empty interior. -/
theorem not_nonempty_interior_iInter_closedBall_linfty :
    let c : Fin 2 → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := ![0, WithLp.toLp ⊤ ![2, 0]]
    (⋂ i, closedBall (c i) 1).Nontrivial ∧
      ¬ (interior (⋂ i, closedBall (c i) 1)).Nonempty := by
  intro c
  let p₁ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 0]
  let p₂ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 1]
  have hp₁ : p₁ ∈ ⋂ i, closedBall (c i) 1 := by
    refine mem_iInter.mpr fun i ↦ ?_
    rw [mem_closedBall, PiLp.dist_eq_iSup]
    fin_cases i <;> refine ciSup_le fun j ↦ ?_ <;> fin_cases j <;> simp [p₁, c];
      norm_num [Real.dist_eq]
  have hp₂ : p₂ ∈ ⋂ i, closedBall (c i) 1 := by
    refine mem_iInter.mpr fun i ↦ ?_
    rw [mem_closedBall, PiLp.dist_eq_iSup]
    fin_cases i <;> refine ciSup_le fun j ↦ ?_ <;> fin_cases j <;> simp [p₂, c];
      norm_num [Real.dist_eq]
  have hne : p₁ ≠ p₂ := by
    intro h
    have h1 := congrArg (fun q : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ q 1) h
    simp [p₁, p₂] at h1
  refine ⟨⟨p₁, hp₁, p₂, hp₂, hne⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hx_mem : x ∈ ⋂ i, closedBall (c i) 1 := interior_subset hx
  have hx0_le : x 0 ≤ 1 := by
    have h0 : dist x (c 0) ≤ 1 := mem_closedBall.mp (mem_iInter.mp hx_mem 0)
    have hcoord := (le_ciSup (f := fun j ↦ dist (x j) ((c 0) j))
      (Finite.bddAbove_range _) 0).trans h0
    simp only [c, Matrix.cons_val_zero, PiLp.zero_apply, Real.dist_eq, sub_zero] at hcoord
    exact (abs_le.mp hcoord).2
  have hx0_ge : 1 ≤ x 0 := by
    have h1 : dist x (c 1) ≤ 1 := mem_closedBall.mp (mem_iInter.mp hx_mem 1)
    have hcoord := (le_ciSup (f := fun j ↦ dist (x j) ((c 1) j))
      (Finite.bddAbove_range _) 0).trans h1
    simp only [c, Matrix.cons_val_one, PiLp.toLp_apply, Matrix.cons_val_zero,
      Real.dist_eq] at hcoord
    linarith [(abs_le.mp hcoord).1]
  have hx0 : x 0 = 1 := le_antisymm hx0_le hx0_ge
  obtain ⟨ε, hε_pos, hε_ball⟩ := isOpen_iff.mp isOpen_interior x hx
  let y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := x + WithLp.toLp ⊤ ![ε / 2, 0]
  have hy_ball : y ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm]
    have hsub : y - x = WithLp.toLp ⊤ ![ε / 2, 0] := by simp [y]
    rw [hsub, PiLp.norm_eq_ciSup]
    refine (ciSup_le fun j ↦ ?_).trans_lt (half_lt_self hε_pos)
    fin_cases j
    · simp [abs_of_pos hε_pos]
    · suffices (0 : ℝ) ≤ ε / 2 by simpa using this
      exact div_nonneg hε_pos.le zero_le_two
  have hy_mem : y ∈ ⋂ i, closedBall (c i) 1 := interior_subset (hε_ball hy_ball)
  have hy0_le : y 0 ≤ 1 := by
    have h0 : dist y (c 0) ≤ 1 := mem_closedBall.mp (mem_iInter.mp hy_mem 0)
    have hcoord := (le_ciSup (f := fun j ↦ dist (y j) ((c 0) j))
      (Finite.bddAbove_range _) 0).trans h0
    simp only [c, Matrix.cons_val_zero, PiLp.zero_apply, Real.dist_eq, sub_zero] at hcoord
    exact (abs_le.mp hcoord).2
  have hy0_eq : y 0 = 1 + ε / 2 := by
    simp [y, hx0]
  linarith

end PaperLib.StrictConvexSpace

namespace PaperLib.Metric

/-- Non-vacuity witness for `PaperLib.IsCompact.setDist_thickening_sub`: on `ℝ`, the open
`(1 / 2)`-thickening of `{0}` has distance `3 / 2` from `{2}`. -/
private theorem setDist_thickening_real_witness :
    setDist (thickening (1 / 2 : ℝ) ({0} : Set ℝ)) ({2} : Set ℝ) = 3 / 2 := by
  have hbase : setDist ({0} : Set ℝ) ({2} : Set ℝ) = 2 := by
    simp
  have h := PaperLib.IsCompact.setDist_thickening_sub isCompact_singleton isCompact_singleton
    (singleton_nonempty (0 : ℝ)) (singleton_nonempty (2 : ℝ)) (ε := 1 / 2)
    hbase (by norm_num) (by norm_num)
  linarith

end PaperLib.Metric

end
