module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Semi-Continuous Variables: Polyhedral Geometry, Convex Hulls, and Jeroslow–Vielma Impossibility

Reusable optimization infrastructure for semi-continuous real variables
`y ∈ {0} ∪ [s, u]` with strictly positive activation threshold `s > 0` and extended upper bound
`u : WithTop ℝ` (`u = (U : ℝ)` for bounded `[s, U]` and `u = ⊤` for unbounded `[s, ∞)`).

## Main definitions

- `PaperLib.Optimization.semiContDomain`: the semi-continuous domain `{0} ∪ [s, u]` for
  threshold `s : ℝ` and extended upper bound `u : WithTop ℝ`.
- `PaperLib.Optimization.IsBoundedSemiCont`, `PaperLib.Optimization.IsUnboundedSemiCont`:
  finiteness and infiniteness predicates on the extended upper bound `u : WithTop ℝ`.
- `PaperLib.Optimization.semiContCost`: discontinuous affine cost with fixed setup charge `e`.
- `PaperLib.Optimization.semiContLiftedSet`: lifted binary-activation graph in `ℝ × ℝ` coupling
  `y` with its binary indicator `z`.
- `PaperLib.Optimization.IsMixedBinaryLinearRepresentable`: mixed-binary linear representability
  of a subset `S ⊆ ℝ` via finitely many inequalities, continuous auxiliaries, and binary variables.

## Main results

- **Domain and cost properties**: `PaperLib.Optimization.mem_semiContDomain_iff`,
  `PaperLib.Optimization.zero_mem_semiContDomain`,
  `PaperLib.Optimization.mem_semiContDomain_of_le`, `PaperLib.Optimization.semiContDomain_coe`,
  `PaperLib.Optimization.semiContDomain_top`,
  `PaperLib.Optimization.nonneg_of_mem_semiContDomain`,
  `PaperLib.Optimization.not_mem_semiContDomain_of_Ioo`,
  `PaperLib.Optimization.semiContDomain_one_one`,
  `PaperLib.Optimization.mem_semiContDomain_one_one_iff_isBinary`,
  `PaperLib.Optimization.isBoundedSemiCont_iff`, `PaperLib.Optimization.isBoundedSemiCont_coe`,
  `PaperLib.Optimization.isUnboundedSemiCont_iff`,
  `PaperLib.Optimization.isUnboundedSemiCont_top`, `PaperLib.Optimization.semiContCost_zero`,
  `PaperLib.Optimization.semiContCost_of_ne_zero`, `PaperLib.Optimization.semiContCost_of_pos`,
  `PaperLib.Optimization.semiContCost_of_le`, `PaperLib.Optimization.semiContCost_setup_zero`.
- **Polyhedral pieces, recession cones, and 1D convex hulls**:
  `PaperLib.Optimization.isConvexPolyhedron_Ici`, `PaperLib.Optimization.isConvexPolyhedron_Icc`,
  `PaperLib.Optimization.isConvexPolyhedron_singleton_zero`,
  `PaperLib.Optimization.recessionCone_singleton_zero`,
  `PaperLib.Optimization.recessionCone_Icc_eq_bot`,
  `PaperLib.Optimization.mem_recessionCone_Ici_iff`,
  `PaperLib.Optimization.recessionCone_Ici_ne_singleton_zero`,
  `PaperLib.Optimization.convexHull_semiContDomain_coe`,
  `PaperLib.Optimization.isConvexPolyhedron_convexHull_semiContDomain_coe`,
  `PaperLib.Optimization.convexHull_semiContDomain_top`.
- **Lifted `(y, z)` geometry and closedness vs. non-closedness of lifted convex hulls**:
  `PaperLib.Optimization.mem_semiContLiftedSet_iff`,
  `PaperLib.Optimization.fst_image_semiContLiftedSet`,
  `PaperLib.Optimization.convexHull_semiContLiftedSet_coe`,
  `PaperLib.Optimization.isConvexPolyhedron_convexHull_semiContLiftedSet_coe`,
  `PaperLib.Optimization.convexHull_semiContLiftedSet_top`,
  `PaperLib.Optimization.not_isClosed_convexHull_semiContLiftedSet_top`,
  `PaperLib.Optimization.not_isConvexPolyhedron_convexHull_semiContLiftedSet_top`.
- **Mixed-binary linear representability and Jeroslow–Vielma impossibility**:
  `PaperLib.Optimization.isMixedBinaryLinearRepresentable_iff`,
  `PaperLib.Optimization.isMixedBinaryLinearRepresentable_semiContDomain_coe`,
  `PaperLib.Optimization.no_mixedBinaryLinearFormulation_unbounded_semiCont`,
  `PaperLib.Optimization.not_isMixedBinaryLinearRepresentable_semiContDomain_top`.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  DOI: 10.1007/978-3-319-11008-0.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*,
  John Wiley & Sons, 1988, DOI: 10.1002/9781118627372.
- J. P. Vielma, *Mixed Integer Linear Programming Formulation Techniques*,
  SIAM Review 57 (2015), 3–57, DOI: 10.1137/130915303.
- R. G. Jeroslow and J. K. Lowe, *Modelling with integer variables*,
  Mathematical Programming Studies 22 (1984), 167–184, DOI: 10.1007/bfb0121015.
* Katrin Halbig, Alexander Hoen, Ambros Gleixner, Jakob Witzig, Dieter Weninger, *A diving
  heuristic for mixed-integer problems with unbounded semi-continuous variables*,
  arXiv:2403.19411 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one IsBinaryVec isBinaryVec_zero
  isBinaryVec_one)

namespace PaperLib.Optimization

/-! ### Semi-continuous domain, boundedness predicates, and discontinuous setup cost -/

section DomainAndCost

/-- The semi-continuous domain `{0} ∪ {y : ℝ | s ≤ y ∧ (y : WithTop ℝ) ≤ u}` parameterized by
lower activation threshold `s : ℝ` and extended upper bound `u : WithTop ℝ`. -/
def semiContDomain (s : ℝ) (u : WithTop ℝ) : Set ℝ :=
  {y : ℝ | y = 0 ∨ (s ≤ y ∧ (y : WithTop ℝ) ≤ u)}

@[grind =]
lemma mem_semiContDomain_iff {s : ℝ} {u : WithTop ℝ} {y : ℝ} :
    y ∈ semiContDomain s u ↔ y = 0 ∨ (s ≤ y ∧ (y : WithTop ℝ) ≤ u) := Iff.rfl

/-- Zero always belongs to `semiContDomain s u`. -/
theorem zero_mem_semiContDomain (s : ℝ) (u : WithTop ℝ) :
    (0 : ℝ) ∈ semiContDomain s u :=
  Or.inl rfl

/-- Any `y` in the active range `[s, u]` belongs to `semiContDomain s u`. -/
theorem mem_semiContDomain_of_le {s y : ℝ} {u : WithTop ℝ}
    (hs : s ≤ y) (hu : (y : WithTop ℝ) ≤ u) :
    y ∈ semiContDomain s u :=
  Or.inr ⟨hs, hu⟩

/-- For a finite upper bound `U : ℝ`, `semiContDomain s (U : ℝ) = {0} ∪ Set.Icc s U`. -/
theorem semiContDomain_coe (s U : ℝ) :
    semiContDomain s (U : WithTop ℝ) = ({0} : Set ℝ) ∪ Set.Icc s U := by
  ext y
  simp [mem_semiContDomain_iff, Set.mem_Icc]

/-- For an infinite upper bound `u = ⊤`, `semiContDomain s ⊤ = {0} ∪ Set.Ici s`. -/
theorem semiContDomain_top (s : ℝ) :
    semiContDomain s ⊤ = ({0} : Set ℝ) ∪ Set.Ici s := by
  ext y
  simp [mem_semiContDomain_iff, Set.mem_Ici]

/-- When `0 < s`, every element of `semiContDomain s u` is nonnegative. -/
theorem nonneg_of_mem_semiContDomain {s y : ℝ} {u : WithTop ℝ}
    (hs : 0 < s) (hy : y ∈ semiContDomain s u) : 0 ≤ y := by
  rcases hy with rfl | ⟨hsy, _⟩
  · exact le_rfl
  · exact le_trans hs.le hsy

/-- No point in the open forbidden gap `(0, s)` belongs to `semiContDomain s u`. -/
theorem not_mem_semiContDomain_of_Ioo {s y : ℝ} {u : WithTop ℝ}
    (hy0 : 0 < y) (hys : y < s) :
    y ∉ semiContDomain s u := by
  rintro (rfl | ⟨hsy, _⟩)
  · exact lt_irrefl 0 hy0
  · exact not_le_of_gt hys hsy

/-- Specializing `s = 1` and `U = 1` recovers the binary domain `{0, 1}`. -/
theorem semiContDomain_one_one :
    semiContDomain 1 ((1 : ℝ) : WithTop ℝ) = ({0, 1} : Set ℝ) := by
  rw [semiContDomain_coe, Set.Icc_self]
  ext y
  simp [or_comm]

/-- Membership in `semiContDomain 1 (1 : ℝ)` is equivalent to `IsBinary`. -/
theorem mem_semiContDomain_one_one_iff_isBinary {y : ℝ} :
    y ∈ semiContDomain 1 ((1 : ℝ) : WithTop ℝ) ↔ IsBinary y := by
  rw [semiContDomain_one_one, isBinary_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Predicate recording that the extended upper bound `u : WithTop ℝ` is finite (`u ≠ ⊤`). -/
def IsBoundedSemiCont (u : WithTop ℝ) : Prop := u ≠ ⊤

@[simp, grind =]
lemma isBoundedSemiCont_iff {u : WithTop ℝ} :
    IsBoundedSemiCont u ↔ u ≠ ⊤ := Iff.rfl

/-- Every coerced real upper bound `(U : ℝ)` defines a bounded semi-continuous domain. -/
theorem isBoundedSemiCont_coe (U : ℝ) :
    IsBoundedSemiCont (U : WithTop ℝ) :=
  WithTop.coe_ne_top

/-- Predicate recording that the extended upper bound `u : WithTop ℝ` is infinite (`u = ⊤`). -/
def IsUnboundedSemiCont (u : WithTop ℝ) : Prop := u = ⊤

@[simp, grind =]
lemma isUnboundedSemiCont_iff {u : WithTop ℝ} :
    IsUnboundedSemiCont u ↔ u = ⊤ := Iff.rfl

/-- `⊤` defines an unbounded semi-continuous domain. -/
theorem isUnboundedSemiCont_top :
    IsUnboundedSemiCont (⊤ : WithTop ℝ) := isUnboundedSemiCont_iff.mpr rfl

/-- Discontinuous affine cost with fixed setup charge `e`: `0` when `y = 0` and `d * y + e` when
`y ≠ 0`. -/
noncomputable def semiContCost (d e y : ℝ) : ℝ :=
  if y = 0 then 0 else d * y + e

@[simp, grind =]
lemma semiContCost_zero (d e : ℝ) :
    semiContCost d e 0 = 0 := by
  simp [semiContCost]

/-- When `y ≠ 0`, `semiContCost d e y` evaluates to `d * y + e`. -/
theorem semiContCost_of_ne_zero {d e y : ℝ} (hy : y ≠ 0) :
    semiContCost d e y = d * y + e := by
  simp [semiContCost, hy]

/-- When `0 < y`, `semiContCost d e y` evaluates to `d * y + e`. -/
theorem semiContCost_of_pos {d e y : ℝ} (hy : 0 < y) :
    semiContCost d e y = d * y + e :=
  semiContCost_of_ne_zero hy.ne'

/-- On the active branch `s ≤ y` with `0 < s`, `semiContCost d e y = d * y + e`. -/
theorem semiContCost_of_le {s d e y : ℝ} (hs : 0 < s) (hy : s ≤ y) :
    semiContCost d e y = d * y + e :=
  semiContCost_of_pos (lt_of_lt_of_le hs hy)

/-- When the setup charge `e = 0`, `semiContCost d 0 y` simplifies to the linear cost `d * y`. -/
@[simp]
theorem semiContCost_setup_zero (d y : ℝ) :
    semiContCost d 0 y = d * y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [semiContCost_of_ne_zero hy, add_zero]

end DomainAndCost

/-! ### Polyhedral pieces, recession cones, and 1D convex hulls -/

section PolyhedralAndRecession

private def idContAffine : ℝ →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap

/-- For any `s : ℝ`, the upper ray `Set.Ici s = {y | s ≤ y}` is a convex polyhedron. -/
theorem isConvexPolyhedron_Ici (s : ℝ) :
    TauCeti.IsConvexPolyhedron (Set.Ici s) := by
  convert TauCeti.isConvexPolyhedron_setOf_le
    (ContinuousAffineMap.const ℝ ℝ s - idContAffine) using 1
  ext y
  simp [idContAffine, Set.mem_Ici]

private lemma isConvexPolyhedron_Iic (U : ℝ) :
    TauCeti.IsConvexPolyhedron (Set.Iic U) := by
  convert TauCeti.isConvexPolyhedron_setOf_le
    (idContAffine - ContinuousAffineMap.const ℝ ℝ U) using 1
  ext y
  simp [idContAffine, Set.mem_Iic]

/-- For any `s U : ℝ`, the closed interval `Set.Icc s U` is a convex polyhedron. -/
theorem isConvexPolyhedron_Icc (s U : ℝ) :
    TauCeti.IsConvexPolyhedron (Set.Icc s U) := by
  rw [← Set.Ici_inter_Iic]
  exact (isConvexPolyhedron_Ici s).inter (isConvexPolyhedron_Iic U)

/-- The singleton `{0}` in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_singleton_zero :
    TauCeti.IsConvexPolyhedron ({0} : Set ℝ) := by
  rw [← Set.Icc_self (0 : ℝ)]
  exact isConvexPolyhedron_Icc 0 0

/-- The recession cone of `{0}` in `ℝ` is the zero cone `⊥`. -/
@[simp]
theorem recessionCone_singleton_zero :
    Set.recessionCone ℝ ({0} : Set ℝ) = ⊥ := by
  ext v
  simp only [Set.mem_recessionCone, Set.mem_singleton_iff, forall_eq, zero_add, smul_eq_mul,
    Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun hv t _ ↦ by rw [hv, mul_zero]⟩
  simpa using h 1 zero_le_one

/-- For `s ≤ U`, the recession cone of the bounded interval `Set.Icc s U` is `⊥`. -/
theorem recessionCone_Icc_eq_bot {s U : ℝ} (h : s ≤ U) :
    Set.recessionCone ℝ (Set.Icc s U) = ⊥ := by
  ext v
  simp only [Set.mem_recessionCone, Set.mem_Icc, smul_eq_mul, Submodule.mem_bot]
  refine ⟨fun hv ↦ ?_, fun hv x hx t _ ↦ by rw [hv, mul_zero, add_zero]; exact hx⟩
  by_contra hv0
  rcases lt_or_gt_of_ne hv0 with hneg | hpos
  · have ht : 0 ≤ (U - s + 1) / (-v) :=
      div_nonneg (by linarith) (neg_pos.mpr hneg).le
    have hmem := (hv s ⟨le_rfl, h⟩ ((U - s + 1) / (-v)) ht).1
    have hmul : (U - s + 1) / (-v) * v = -(U - s + 1) := by
      have hne : -v ≠ 0 := (neg_pos.mpr hneg).ne'
      field_simp [hne]
    linarith
  · have ht : 0 ≤ (U - s + 1) / v :=
      div_nonneg (by linarith) hpos.le
    have hmem := (hv U ⟨h, le_rfl⟩ ((U - s + 1) / v) ht).2
    have hmul : (U - s + 1) / v * v = U - s + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith

/-- Membership in the recession cone of `Set.Ici s` holds if and only if `0 ≤ v`. -/
theorem mem_recessionCone_Ici_iff {s v : ℝ} :
    v ∈ Set.recessionCone ℝ (Set.Ici s) ↔ 0 ≤ v := by
  simp only [Set.mem_recessionCone, Set.mem_Ici, smul_eq_mul]
  refine ⟨fun hv ↦ ?_, fun hv x hx t ht ↦ by linarith [mul_nonneg ht hv]⟩
  have h1 := hv s le_rfl 1 zero_le_one
  linarith

/-- The recession cone of the unbounded ray `Set.Ici s` is strictly larger than that of `{0}`
(witnessed by the positive recession direction `1`). -/
theorem recessionCone_Ici_ne_singleton_zero (s : ℝ) :
    Set.recessionCone ℝ (Set.Ici s) ≠ Set.recessionCone ℝ ({0} : Set ℝ) := by
  intro heq
  have hmem : (1 : ℝ) ∈ Set.recessionCone ℝ (Set.Ici s) :=
    mem_recessionCone_Ici_iff.mpr zero_le_one
  rw [heq, recessionCone_singleton_zero, Submodule.mem_bot] at hmem
  exact one_ne_zero hmem

/-- For `0 < s` and `s ≤ U`, the 1D convex hull of `semiContDomain s (U : ℝ)` is `[0, U]`. -/
theorem convexHull_semiContDomain_coe {s U : ℝ} (hs : 0 < s) (hU : s ≤ U) :
    convexHull ℝ (semiContDomain s (U : WithTop ℝ)) = Set.Icc 0 U := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc 0 U)
    rw [semiContDomain_coe]
    rintro y (rfl | ⟨hsy, hyU⟩)
    · exact ⟨le_rfl, le_trans hs.le hU⟩
    · exact ⟨le_trans hs.le hsy, hyU⟩
  · have hseg : segment ℝ (0 : ℝ) U = Set.Icc 0 U := segment_eq_Icc (le_trans hs.le hU)
    rw [← hseg]
    exact segment_subset_convexHull (zero_mem_semiContDomain s (U : WithTop ℝ))
      (mem_semiContDomain_of_le hU le_rfl)

/-- For `0 < s` and `s ≤ U`, `convexHull ℝ (semiContDomain s (U : ℝ))` is a convex polyhedron. -/
theorem isConvexPolyhedron_convexHull_semiContDomain_coe {s U : ℝ} (hs : 0 < s) (hU : s ≤ U) :
    TauCeti.IsConvexPolyhedron (convexHull ℝ (semiContDomain s (U : WithTop ℝ))) := by
  rw [convexHull_semiContDomain_coe hs hU]
  exact isConvexPolyhedron_Icc 0 U

/-- For `0 < s`, the 1D convex hull of the unbounded domain `semiContDomain s ⊤` is `[0, ∞)`. -/
theorem convexHull_semiContDomain_top {s : ℝ} (hs : 0 < s) :
    convexHull ℝ (semiContDomain s ⊤) = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Ici 0)
    intro y hy
    exact nonneg_of_mem_semiContDomain hs hy
  · intro y hy
    rw [Set.mem_Ici] at hy
    let M : ℝ := max s y
    have hsM : s ≤ M := le_max_left s y
    have hyM : y ≤ M := le_max_right s y
    have hmem : y ∈ segment ℝ (0 : ℝ) M := by
      rw [segment_eq_Icc (le_trans hs.le hsM)]
      exact ⟨hy, hyM⟩
    exact segment_subset_convexHull (zero_mem_semiContDomain s ⊤)
      (mem_semiContDomain_of_le hsM le_top) hmem

end PolyhedralAndRecession

/-! ### Lifted `(y, z)` geometry and closedness vs. non-closedness of lifted convex hulls -/

section LiftedGeometry

/-- The lifted binary-activation graph in `ℝ × ℝ` coupling `y` with its binary indicator `z`:
`{(0, 0)} ∪ {(y, 1) | s ≤ y ∧ (y : WithTop ℝ) ≤ u}`. -/
def semiContLiftedSet (s : ℝ) (u : WithTop ℝ) : Set (ℝ × ℝ) :=
  {(0, 0)} ∪ {p : ℝ × ℝ | p.2 = 1 ∧ s ≤ p.1 ∧ (p.1 : WithTop ℝ) ≤ u}

@[grind =]
lemma mem_semiContLiftedSet_iff {s : ℝ} {u : WithTop ℝ} {p : ℝ × ℝ} :
    p ∈ semiContLiftedSet s u ↔
      p = (0, 0) ∨ (p.2 = 1 ∧ s ≤ p.1 ∧ (p.1 : WithTop ℝ) ≤ u) := Iff.rfl

/-- Projection of `semiContLiftedSet s u` onto the first coordinate recovers
`semiContDomain s u`. -/
theorem fst_image_semiContLiftedSet {s : ℝ} {u : WithTop ℝ} :
    Prod.fst '' semiContLiftedSet s u = semiContDomain s u := by
  ext y
  simp only [Set.mem_image, mem_semiContLiftedSet_iff, mem_semiContDomain_iff, Prod.exists]
  constructor
  · rintro ⟨y', z, h, rfl⟩
    rcases h with h0 | ⟨_, hsy, hyu⟩
    · exact Or.inl (congrArg Prod.fst h0)
    · exact Or.inr ⟨hsy, hyu⟩
  · rintro (rfl | ⟨hsy, hyu⟩)
    · exact ⟨0, 0, Or.inl rfl, rfl⟩
    · exact ⟨y, 1, Or.inr ⟨rfl, hsy, hyu⟩, rfl⟩

/-- For bounded `u = (U : ℝ)` with `s ≤ U`, the convex hull of `semiContLiftedSet` is the closed
perspective wedge `{(y, z) | 0 ≤ z ≤ 1 ∧ s * z ≤ y ≤ U * z}`. -/
theorem convexHull_semiContLiftedSet_coe {s U : ℝ} (hU : s ≤ U) :
    convexHull ℝ (semiContLiftedSet s (U : WithTop ℝ)) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ s * p.2 ≤ p.1 ∧ p.1 ≤ U * p.2} := by
  let S₁ : Set (ℝ × ℝ) := {p | p.2 = 1 ∧ s ≤ p.1 ∧ p.1 ≤ U}
  have hS₁_eq : {p : ℝ × ℝ | p.2 = 1 ∧ s ≤ p.1 ∧ (p.1 : WithTop ℝ) ≤ (U : WithTop ℝ)} = S₁ := by
    ext p
    simp [S₁]
  have hS₁_conv : Convex ℝ S₁ := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hp.1, hq.1, mul_one, hab]
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      calc
        s = (a + b) * s := by rw [hab, one_mul]
        _ = a * s + b * s := add_mul a b s
        _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 hb)
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      calc
        a * p.1 + b * q.1 ≤ a * U + b * U :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 hb)
        _ = (a + b) * U := (add_mul a b U).symm
        _ = U := by rw [hab, one_mul]
  have hS₁_ne : S₁.Nonempty := ⟨(s, 1), rfl, le_rfl, hU⟩
  rw [semiContLiftedSet, hS₁_eq, (convex_singleton (0, 0)).convexHull_union hS₁_conv
    (Set.singleton_nonempty _) hS₁_ne]
  ext ⟨y, z⟩
  rw [mem_convexJoin]
  simp only [Set.mem_singleton_iff, exists_eq_left, S₁, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y₁, z₁⟩, ⟨hz₁, hsy₁, hy₁U⟩, a, b, ha, hb, hab, heq⟩
    have hy : b * y₁ = y := by
      simpa using (Prod.ext_iff.mp heq).1
    have hz : b = z := by
      have h2 := (Prod.ext_iff.mp heq).2
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add] at h2
      dsimp only at hz₁
      rw [hz₁, mul_one] at h2
      exact h2
    subst hz
    dsimp only at hsy₁ hy₁U
    exact ⟨hb, by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hz0, hz1, hsy, hyU⟩
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · have hy0 : y = 0 := by linarith
      subst hy0
      refine ⟨(s, 1), ⟨rfl, le_rfl, hU⟩, 1, 0, zero_le_one, le_rfl, by ring, ?_⟩
      ext <;> simp
    · refine ⟨(y / z, 1), ⟨rfl, ?_, ?_⟩, 1 - z, z, by linarith, hz0, by ring, ?_⟩
      · exact (le_div_iff₀ hzpos).mpr hsy
      · exact (div_le_iff₀ hzpos).mpr hyU
      · ext <;> simp [mul_div_cancel₀ _ hzpos.ne']

/-- For bounded `u = (U : ℝ)` with `s ≤ U`, the convex hull of `semiContLiftedSet` is a convex
polyhedron (and hence closed). -/
theorem isConvexPolyhedron_convexHull_semiContLiftedSet_coe {s U : ℝ} (hU : s ≤ U) :
    TauCeti.IsConvexPolyhedron (convexHull ℝ (semiContLiftedSet s (U : WithTop ℝ))) := by
  rw [convexHull_semiContLiftedSet_coe hU]
  let yMap : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let zMap : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let oneMap : (ℝ × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (ℝ × ℝ) 1
  let g : Fin 4 → ((ℝ × ℝ) →ᴬ[ℝ] ℝ) :=
    ![-zMap, zMap - oneMap, s • zMap - yMap, yMap - U • zMap]
  have hyMap (p : ℝ × ℝ) : yMap p = p.1 := rfl
  have hzMap (p : ℝ × ℝ) : zMap p = p.2 := rfl
  have honeMap (p : ℝ × ℝ) : oneMap p = 1 := rfl
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext ⟨y, z⟩
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ]
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_succ, ContinuousAffineMap.neg_apply,
    ContinuousAffineMap.sub_apply, ContinuousAffineMap.smul_apply, hyMap, hzMap, honeMap,
    smul_eq_mul]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦
      ⟨by linarith [h0], by linarith [h1], by linarith [h2], by linarith [h3], fun i ↦ i.elim0⟩,
    fun ⟨h0, h1, h2, h3, _⟩ ↦
      ⟨by linarith [h0], by linarith [h1], by linarith [h2], by linarith [h3]⟩⟩

/-- For unbounded `u = ⊤`, the convex hull of `semiContLiftedSet s ⊤` is the non-closed wedge
`{(0, 0)} ∪ {(y, z) | 0 < z ≤ 1 ∧ s * z ≤ y}` missing the positive `y`-axis `{(y, 0) | y > 0}`. -/
theorem convexHull_semiContLiftedSet_top (s : ℝ) :
    convexHull ℝ (semiContLiftedSet s ⊤) =
      {(0, 0)} ∪ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ 1 ∧ s * p.2 ≤ p.1} := by
  let S₁ : Set (ℝ × ℝ) := {p | p.2 = 1 ∧ s ≤ p.1 ∧ (p.1 : WithTop ℝ) ≤ ⊤}
  have hS₁_conv : Convex ℝ S₁ := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_, le_top⟩
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hp.1, hq.1, mul_one, hab]
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      calc
        s = (a + b) * s := by rw [hab, one_mul]
        _ = a * s + b * s := add_mul a b s
        _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 hb)
  have hS₁_ne : S₁.Nonempty := ⟨(s, 1), rfl, le_rfl, le_top⟩
  rw [semiContLiftedSet, (convex_singleton (0, 0)).convexHull_union hS₁_conv
    (Set.singleton_nonempty _) hS₁_ne]
  ext ⟨y, z⟩
  rw [mem_convexJoin]
  simp only [Set.mem_singleton_iff, exists_eq_left, S₁, le_top, and_true, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y₁, z₁⟩, ⟨hz₁, hsy₁⟩, a, b, ha, hb, hab, heq⟩
    have hy : b * y₁ = y := by
      simpa using (Prod.ext_iff.mp heq).1
    have hz : b = z := by
      have h2 := (Prod.ext_iff.mp heq).2
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add] at h2
      dsimp only at hz₁
      rw [hz₁, mul_one] at h2
      exact h2
    subst hz
    dsimp only at hsy₁
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · left
      ext
      · simpa using hy.symm
      · rfl
    · right
      exact ⟨hbpos, by linarith, by nlinarith⟩
  · rintro (h0 | ⟨hzpos, hz1, hsy⟩)
    · cases h0
      refine ⟨(s, 1), ⟨rfl, le_rfl⟩, 1, 0, zero_le_one, le_rfl, by ring, ?_⟩
      ext <;> simp
    · refine ⟨(y / z, 1), ⟨rfl, (le_div_iff₀ hzpos).mpr hsy⟩,
        1 - z, z, by linarith, hzpos.le, by ring, ?_⟩
      ext <;> simp [mul_div_cancel₀ _ hzpos.ne']

/-- For `0 < s`, `convexHull ℝ (semiContLiftedSet s ⊤)` is NOT closed in `ℝ × ℝ`: the sequence
`(s, 1 / (n + 1))` lies in the convex hull and converges to `(s, 0)`, which does not lie in the
convex hull because `s > 0`. -/
theorem not_isClosed_convexHull_semiContLiftedSet_top {s : ℝ} (hs : 0 < s) :
    ¬ IsClosed (convexHull ℝ (semiContLiftedSet s ⊤)) := by
  intro hclosed
  let seq : ℕ → ℝ × ℝ := fun n ↦ (s, 1 / ((n : ℝ) + 1))
  have hmem : ∀ n : ℕ, seq n ∈ convexHull ℝ (semiContLiftedSet s ⊤) := fun n ↦ by
    rw [convexHull_semiContLiftedSet_top s]
    right
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn_pos
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨hdiv_pos, hdiv_le, ?_⟩
    nlinarith
  have htend : Filter.Tendsto seq Filter.atTop (nhds (s, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : (s, (0 : ℝ)) ∈ convexHull ℝ (semiContLiftedSet s ⊤) :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  rw [convexHull_semiContLiftedSet_top s] at hlim
  rcases hlim with h0 | ⟨hzpos, _, _⟩
  · exact hs.ne' (congrArg Prod.fst h0)
  · exact lt_irrefl (0 : ℝ) hzpos

/-- For `0 < s`, `convexHull ℝ (semiContLiftedSet s ⊤)` is NOT a convex polyhedron. -/
theorem not_isConvexPolyhedron_convexHull_semiContLiftedSet_top {s : ℝ} (hs : 0 < s) :
    ¬ TauCeti.IsConvexPolyhedron (convexHull ℝ (semiContLiftedSet s ⊤)) :=
  fun hP ↦ not_isClosed_convexHull_semiContLiftedSet_top hs hP.isClosed

end LiftedGeometry

/-! ### Mixed-binary linear representability and Jeroslow–Vielma impossibility -/

section JeroslowVielma

/-- A subset `S ⊆ ℝ` is *mixed-binary linear representable* if it is the projection of a finite
system of non-strict linear inequalities in `y : ℝ`, finitely many auxiliary continuous variables
`w : Fin k → ℝ`, and finitely many binary variables `z : Fin r → ℝ`. -/
def IsMixedBinaryLinearRepresentable (S : Set ℝ) : Prop :=
  ∃ (m k r : ℕ) (ay : Fin m → ℝ) (Aw : Matrix (Fin m) (Fin k) ℝ)
    (Az : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ),
    ∀ y : ℝ, y ∈ S ↔
      ∃ (w : Fin k → ℝ) (z : Fin r → ℝ),
        IsBinaryVec z ∧ ∀ i : Fin m, ay i * y + (Aw *ᵥ w) i + (Az *ᵥ z) i ≤ b i

@[grind =]
lemma isMixedBinaryLinearRepresentable_iff {S : Set ℝ} :
    IsMixedBinaryLinearRepresentable S ↔
      ∃ (m k r : ℕ) (ay : Fin m → ℝ) (Aw : Matrix (Fin m) (Fin k) ℝ)
        (Az : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ),
        ∀ y : ℝ, y ∈ S ↔
          ∃ (w : Fin k → ℝ) (z : Fin r → ℝ),
            IsBinaryVec z ∧ ∀ i : Fin m, ay i * y + (Aw *ᵥ w) i + (Az *ᵥ z) i ≤ b i := Iff.rfl

/-- Every bounded semi-continuous domain `semiContDomain s (U : ℝ)` is mixed-binary linear
representable (using `k = 0` continuous auxiliaries and `r = 1` binary variable encoding
`s * z ≤ y ≤ U * z`). -/
theorem isMixedBinaryLinearRepresentable_semiContDomain_coe (s U : ℝ) :
    IsMixedBinaryLinearRepresentable (semiContDomain s (U : WithTop ℝ)) := by
  let ay : Fin 2 → ℝ := ![1, -1]
  let Aw : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
  let Az : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![-U, s] i
  let b : Fin 2 → ℝ := ![0, 0]
  have hrow0 (y : ℝ) (w : Fin 0 → ℝ) (z : Fin 1 → ℝ) :
      ay 0 * y + (Aw *ᵥ w) 0 + (Az *ᵥ z) 0 = y - U * z 0 := by
    simp [ay, Aw, Az, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  have hrow1 (y : ℝ) (w : Fin 0 → ℝ) (z : Fin 1 → ℝ) :
      ay 1 * y + (Aw *ᵥ w) 1 + (Az *ᵥ z) 1 = -y + s * z 0 := by
    simp [ay, Aw, Az, Matrix.mulVec, dotProduct]
  refine ⟨2, 0, 1, ay, Aw, Az, b, fun y ↦ ?_⟩
  rw [semiContDomain_coe]
  constructor
  · rintro (rfl | ⟨hsy, hyU⟩)
    · refine ⟨Fin.elim0, fun _ ↦ 0, isBinaryVec_zero, ?_⟩
      rw [Fin.forall_fin_two, hrow0, hrow1]
      simp [b]
    · refine ⟨Fin.elim0, fun _ ↦ 1, isBinaryVec_one, ?_⟩
      rw [Fin.forall_fin_two, hrow0, hrow1]
      exact ⟨by simpa [b] using hyU, by simp [b]; linarith⟩
  · rintro ⟨w, z, hz, hineq⟩
    have h0 : y - U * z 0 ≤ 0 := by
      have := hineq 0
      rwa [hrow0] at this
    have h1 : -y + s * z 0 ≤ 0 := by
      have := hineq 1
      rwa [hrow1] at this
    rcases hz 0 with hz0 | hz1
    · left
      rw [hz0, mul_zero, sub_zero] at h0
      rw [hz0, mul_zero, add_zero] at h1
      exact Set.mem_singleton_iff.mpr (by linarith)
    · right
      rw [hz1] at h0 h1
      exact ⟨by linarith, by linarith⟩

/-- **Jeroslow–Vielma impossibility theorem for unbounded semi-continuous variables.**
For `0 < s`, there does NOT exist any mixed-binary linear formulation (with finitely many
inequalities, finitely many auxiliary continuous variables, and finitely many binary variables)
whose projection onto `y` equals the unbounded semi-continuous domain
`semiContDomain s ⊤ = {0} ∪ [s, ∞)`. -/
theorem no_mixedBinaryLinearFormulation_unbounded_semiCont {s : ℝ} (hs : 0 < s)
    (m k r : ℕ) (ay : Fin m → ℝ) (Aw : Matrix (Fin m) (Fin k) ℝ)
    (Az : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ) :
    ¬ (∀ y : ℝ, y ∈ semiContDomain s ⊤ ↔
        ∃ (w : Fin k → ℝ) (z : Fin r → ℝ),
          IsBinaryVec z ∧ ∀ i : Fin m, ay i * y + (Aw *ᵥ w) i + (Az *ᵥ z) i ≤ b i) := by
  intro hrep
  let M : Matrix (Fin m) (Unit ⊕ Fin k) ℝ :=
    Matrix.of fun i ↦ Sum.elim (fun _ ↦ ay i) (Aw i)
  let c : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ ↦ 1) 0
  by_cases hrec : ∃ d : Unit ⊕ Fin k → ℝ, M *ᵥ d ≤ 0 ∧ 0 < c ⬝ᵥ d
  · obtain ⟨d, hMd, hcd⟩ := hrec
    let dy : ℝ := d (Sum.inl ())
    let dw : Fin k → ℝ := fun j ↦ d (Sum.inr j)
    have hdy_pos : 0 < dy := by
      simpa [c, dy, dotProduct, Fintype.sum_sum_type] using hcd
    have hhom (i : Fin m) : ay i * dy + (Aw *ᵥ dw) i ≤ 0 := by
      have hi := hMd i
      simpa [M, dy, dw, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm] using hi
    obtain ⟨w₀, z₀, hz₀, h0⟩ := (hrep 0).mp (zero_mem_semiContDomain s ⊤)
    let t : ℝ := (s / 2) / dy
    have ht_pos : 0 < t := div_pos (half_pos hs) hdy_pos
    have hfeas : (s / 2) ∈ semiContDomain s ⊤ := by
      refine (hrep (s / 2)).mpr ⟨w₀ + t • dw, z₀, hz₀, fun i ↦ ?_⟩
      have h0i := h0 i
      have hhomi := hhom i
      have htdy : t * dy = s / 2 := div_mul_cancel₀ (s / 2) hdy_pos.ne'
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : ay i * (s / 2) + ((Aw *ᵥ w₀) i + t * (Aw *ᵥ dw) i) + (Az *ᵥ z₀) i =
          (ay i * 0 + (Aw *ᵥ w₀) i + (Az *ᵥ z₀) i) + t * (ay i * dy + (Aw *ᵥ dw) i) := by
        rw [← htdy]
        ring
      rw [hlin]
      exact add_le_of_le_of_nonpos h0i (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hhomi)
    exact not_mem_semiContDomain_of_Ioo (half_pos hs) (half_lt_self hs) hfeas
  · have hforall : ∀ d : Unit ⊕ Fin k → ℝ, M *ᵥ d ≤ 0 → c ⬝ᵥ d ≤ 0 := by
      intro d hMd
      by_contra hgt
      exact hrec ⟨d, hMd, not_le.mp hgt⟩
    obtain ⟨lam, hlam_nonneg, hMlam⟩ := (M.farkas_homogeneous c).mpr hforall
    have hlam_ay : ∑ i : Fin m, lam i * ay i = 1 := by
      have hinl := congrFun hMlam (Sum.inl ())
      simpa [M, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hinl
    have hlam_Aw (j : Fin k) : ∑ i : Fin m, lam i * Aw i j = 0 := by
      have hinr := congrFun hMlam (Sum.inr j)
      simpa [M, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hinr
    let B : ℝ := ∑ i : Fin m, lam i * (|b i| + ∑ l : Fin r, |Az i l|)
    have hbound : ∀ y ∈ semiContDomain s ⊤, y ≤ B := by
      intro y hy
      obtain ⟨w, z, hz, hineq⟩ := (hrep y).mp hy
      have hsum_le :
          ∑ i : Fin m, lam i * (ay i * y + (Aw *ᵥ w) i + (Az *ᵥ z) i) ≤
            ∑ i : Fin m, lam i * b i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hineq i) (hlam_nonneg i)
      have hlhs :
          ∑ i : Fin m, lam i * (ay i * y + (Aw *ᵥ w) i + (Az *ᵥ z) i) =
            y + ∑ i : Fin m, lam i * (Az *ᵥ z) i := by
        have hAw_zero : ∑ i : Fin m, lam i * (Aw *ᵥ w) i = 0 := by
          have hswap : ∑ i : Fin m, lam i * (Aw *ᵥ w) i =
              ∑ j : Fin k, (∑ i : Fin m, lam i * Aw i j) * w j := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hswap]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hlam_Aw j, zero_mul]
        have hay_y : ∑ i : Fin m, lam i * (ay i * y) = y := by
          have hfac : ∑ i : Fin m, lam i * (ay i * y) = (∑ i : Fin m, lam i * ay i) * y := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
          rw [hfac, hlam_ay, one_mul]
        have hsplit :
            ∑ i : Fin m, lam i * (ay i * y + (Aw *ᵥ w) i + (Az *ᵥ z) i) =
              (∑ i : Fin m, lam i * (ay i * y)) +
                (∑ i : Fin m, lam i * (Aw *ᵥ w) i) +
                ∑ i : Fin m, lam i * (Az *ᵥ z) i := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit, hay_y, hAw_zero, add_zero]
      have hy_le : y ≤ ∑ i : Fin m, lam i * (b i - (Az *ᵥ z) i) := by
        have hsub : ∑ i : Fin m, lam i * (b i - (Az *ᵥ z) i) =
            (∑ i : Fin m, lam i * b i) - ∑ i : Fin m, lam i * (Az *ᵥ z) i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ mul_sub (lam i) (b i) ((Az *ᵥ z) i)
        linarith [hsum_le, hlhs, hsub]
      refine le_trans hy_le
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nonneg i))
      have hz_abs : ∀ l : Fin r, |z l| ≤ 1 := fun l ↦ by
        rcases hz l with hz0 | hz1
        · rw [hz0]; norm_num
        · rw [hz1]; norm_num
      have hAz_bound : -(Az *ᵥ z) i ≤ ∑ l : Fin r, |Az i l| := by
        calc
          -(Az *ᵥ z) i ≤ |(Az *ᵥ z) i| := neg_le_abs _
          _ = |∑ l : Fin r, Az i l * z l| := rfl
          _ ≤ ∑ l : Fin r, |Az i l * z l| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l : Fin r, |Az i l| * |z l| :=
            Finset.sum_congr rfl fun l _ ↦ abs_mul (Az i l) (z l)
          _ ≤ ∑ l : Fin r, |Az i l| * 1 :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hz_abs l) (abs_nonneg _)
          _ = ∑ l : Fin r, |Az i l| := by simp
      linarith [le_abs_self (b i), hAz_bound]
    let yStar : ℝ := max s (B + 1)
    have hyStar_mem : yStar ∈ semiContDomain s ⊤ :=
      mem_semiContDomain_of_le (le_max_left s (B + 1)) le_top
    have hyStar_le : yStar ≤ B := hbound yStar hyStar_mem
    have hyStar_gt : B < yStar := lt_of_lt_of_le (lt_add_one B) (le_max_right s (B + 1))
    exact not_lt_of_ge hyStar_le hyStar_gt

/-- For `0 < s`, `semiContDomain s ⊤` is NOT mixed-binary linear representable. -/
theorem not_isMixedBinaryLinearRepresentable_semiContDomain_top {s : ℝ} (hs : 0 < s) :
    ¬ IsMixedBinaryLinearRepresentable (semiContDomain s ⊤) := by
  rintro ⟨m, k, r, ay, Aw, Az, b, hrep⟩
  exact no_mixedBinaryLinearFormulation_unbounded_semiCont hs m k r ay Aw Az b hrep

end JeroslowVielma

/-! ### Concrete non-vacuity and separation benchmarks -/

section Benchmarks

-- Concrete bounded membership witness (`s = 2`, `U = 10`): `5 ∈ semiContDomain 2 10`.
example : (5 : ℝ) ∈ semiContDomain 2 ((10 : ℝ) : WithTop ℝ) :=
  mem_semiContDomain_of_le (by norm_num) (WithTop.coe_le_coe.mpr (by norm_num))

-- Concrete forbidden-gap witness (`s = 2`, `U = 10`): `1 ∉ semiContDomain 2 10`.
example : (1 : ℝ) ∉ semiContDomain 2 ((10 : ℝ) : WithTop ℝ) :=
  not_mem_semiContDomain_of_Ioo (by norm_num) (by norm_num)

-- Concrete positive representability witness (`s = 2`, `U = 10`).
example : IsMixedBinaryLinearRepresentable (semiContDomain 2 ((10 : ℝ) : WithTop ℝ)) :=
  isMixedBinaryLinearRepresentable_semiContDomain_coe 2 10

-- Concrete negative representability witness (`s = 2`, `u = ⊤`).
example : ¬ IsMixedBinaryLinearRepresentable (semiContDomain 2 ⊤) :=
  not_isMixedBinaryLinearRepresentable_semiContDomain_top (by norm_num)

end Benchmarks

end PaperLib.Optimization
