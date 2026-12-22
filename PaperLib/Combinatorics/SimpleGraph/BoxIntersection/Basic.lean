module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Cardinality

/-!
# Axis-Parallel Boxes, Box Intersection Graphs, and Interval Graphs

Foundations for compact, strict, and unit axis-parallel boxes in $\mathbb{R}^d$ (compactness,
convexity, coordinate extrema, and finite-family Helly theorem), box, strict-box, and unit-box
intersection graphs in $\mathbb{R}^d$, interval, strict interval, and unit interval graphs on
$\mathbb{R}$ and their $1$-dimensional box equivalences, hereditary, isomorphism, disjoint-sum,
and dimension-monotonicity closure, finite $\varepsilon$-expansion equivalence to strict boxes, and
boundary sharpness for $d = 0$ and infinite vertex sets under standard Lean axioms.

## Main declarations

- **Axis-parallel boxes (`PaperLib.EuclideanSpace.AxisBox`)**:
  `PaperLib.EuclideanSpace.AxisBox`, `PaperLib.EuclideanSpace.AxisBox.toSet`,
  `PaperLib.EuclideanSpace.AxisBox.toSet_nonempty`,
  `PaperLib.EuclideanSpace.AxisBox.isCompact_toSet`,
  `PaperLib.EuclideanSpace.AxisBox.convex_toSet`,
  `PaperLib.EuclideanSpace.AxisBox.csInf_coord_toSet`,
  `PaperLib.EuclideanSpace.AxisBox.csSup_coord_toSet`,
  `PaperLib.EuclideanSpace.AxisBox.IsUnit`,
  `PaperLib.EuclideanSpace.AxisBox.unitOfLower`,
  `PaperLib.EuclideanSpace.AxisBox.IsStrict`,
  `PaperLib.EuclideanSpace.AxisBox.Intersects`,
  `PaperLib.EuclideanSpace.AxisBox.intersects_iff`,
  `PaperLib.EuclideanSpace.AxisBox.IsUnit.intersects_iff`,
  `PaperLib.EuclideanSpace.AxisBox.biInter_toSet_eq`,
  `PaperLib.EuclideanSpace.AxisBox.nonempty_biInter_toSet_iff_sup'_le_inf'`,
  `PaperLib.EuclideanSpace.AxisBox.nonempty_biInter_toSet_iff_pairwise_intersects`.
- **Box & interval graphs (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.boxIntersectionGraph`,
  `PaperLib.SimpleGraph.IsBoxIntersectionGraph`,
  `PaperLib.SimpleGraph.IsStrictBoxIntersectionGraph`,
  `PaperLib.SimpleGraph.IsUnitBoxIntersectionGraph`,
  `PaperLib.SimpleGraph.IsClosedIntervalGraph`,
  `PaperLib.SimpleGraph.isClosedIntervalGraph_iff_le`,
  `PaperLib.SimpleGraph.IsStrictClosedIntervalGraph`,
  `PaperLib.SimpleGraph.IsUnitClosedIntervalGraph`,
  `PaperLib.SimpleGraph.isClosedIntervalGraph_iff_isBoxIntersectionGraph_one`,
  `PaperLib.SimpleGraph.isStrictClosedIntervalGraph_iff_isStrictBoxIntersectionGraph_one`,
  `PaperLib.SimpleGraph.isUnitClosedIntervalGraph_iff_isUnitBoxIntersectionGraph_one`,
  `PaperLib.SimpleGraph.boxIntersectionClass`,
  `PaperLib.SimpleGraph.unitBoxIntersectionClass`,
  `PaperLib.SimpleGraph.closedIntervalGraphClass`,
  `PaperLib.SimpleGraph.closedIntervalGraphClass_eq_boxIntersectionClass_one`.
- **Closure, strict equivalence & sharpness**:
  `PaperLib.SimpleGraph.IsBoxIntersectionGraph.of_embedding`,
  `PaperLib.SimpleGraph.IsBoxIntersectionGraph.induce`,
  `PaperLib.SimpleGraph.Iso.isBoxIntersectionGraph_iff`,
  `PaperLib.SimpleGraph.isHereditaryGraphClass_boxIntersectionClass`,
  `PaperLib.SimpleGraph.IsStrictBoxIntersectionGraph.of_embedding`,
  `PaperLib.SimpleGraph.IsStrictBoxIntersectionGraph.induce`,
  `PaperLib.SimpleGraph.Iso.isStrictBoxIntersectionGraph_iff`,
  `PaperLib.SimpleGraph.IsUnitBoxIntersectionGraph.of_embedding`,
  `PaperLib.SimpleGraph.IsUnitBoxIntersectionGraph.induce`,
  `PaperLib.SimpleGraph.Iso.isUnitBoxIntersectionGraph_iff`,
  `PaperLib.SimpleGraph.isHereditaryGraphClass_unitBoxIntersectionClass`,
  `PaperLib.SimpleGraph.IsClosedIntervalGraph.of_embedding`,
  `PaperLib.SimpleGraph.IsClosedIntervalGraph.induce`,
  `PaperLib.SimpleGraph.Iso.isClosedIntervalGraph_iff`,
  `PaperLib.SimpleGraph.isHereditaryGraphClass_closedIntervalGraphClass`,
  `PaperLib.SimpleGraph.IsBoxIntersectionGraph.mono_dim`,
  `PaperLib.SimpleGraph.IsStrictBoxIntersectionGraph.mono_dim`,
  `PaperLib.SimpleGraph.IsUnitBoxIntersectionGraph.mono_dim`,
  `PaperLib.SimpleGraph.IsBoxIntersectionGraph.sum`,
  `PaperLib.SimpleGraph.IsStrictBoxIntersectionGraph.sum`,
  `PaperLib.SimpleGraph.IsUnitBoxIntersectionGraph.sum`,
  `PaperLib.SimpleGraph.IsClosedIntervalGraph.sum`,
  `PaperLib.SimpleGraph.isClosedIntervalGraph_bot`,
  `PaperLib.SimpleGraph.isClosedIntervalGraph_top`,
  `PaperLib.SimpleGraph.isBoxIntersectionGraph_iff_isStrictBoxIntersectionGraph`,
  `PaperLib.SimpleGraph.isBoxIntersectionGraph_iff_exists_strict`,
  `PaperLib.SimpleGraph.isClosedIntervalGraph_iff_isStrictClosedIntervalGraph`,
  `PaperLib.SimpleGraph.not_isBoxIntersectionGraph_zero_bot_fin_two`,
  `PaperLib.SimpleGraph.isBoxIntersectionGraph_one_bot_real`,
  `PaperLib.SimpleGraph.not_isStrictClosedIntervalGraph_bot_real`.

## References

* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
* D. Fulkerson and O. Gross, *Incidence matrices and interval graphs*, Pacific Journal of
  Mathematics (1965), doi:10.2140/pjm.1965.15.835.
* W. T. Trotter, *A characterization of Robert's inequality for boxicity*, Discrete Mathematics
  (1979), doi:10.1016/0012-365x(79)90137-7.
* P. C. Gilmore and A. J. Hoffman, *A Characterization of Comparability Graphs and of Interval
  Graphs*, Canadian Journal of Mathematics (1964), doi:10.4153/cjm-1964-055-5.
* M. B. Cozzens and F. S. Roberts, *Computing the boxicity of a graph by covering its complement
  by cointerval graphs*, Discrete Applied Mathematics (1983), doi:10.1016/0166-218x(83)90077-x.
* Clément Dallard, Vadim Lozin, Martin Milanič, Kenny Štorgel, Viktor Zamaraev, *Functionality
  of box intersection graphs*, arXiv:2301.09493 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.EuclideanSpace

/-! ### 1. Axis-Parallel Boxes, Helly Property, and Unit Boxes in `EuclideanSpace ℝ (Fin d)` -/

/-- A closed axis-parallel box $\prod_{i=0}^{d-1} [\mathrm{lower}_i, \mathrm{upper}_i]$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[ext] structure AxisBox (d : ℕ) where
  /-- Coordinatewise lower corner of the box. -/
  lower : _root_.EuclideanSpace ℝ (Fin d)
  /-- Coordinatewise upper corner of the box. -/
  upper : _root_.EuclideanSpace ℝ (Fin d)
  /-- Every coordinate interval $[\mathrm{lower}_i, \mathrm{upper}_i]$ is non-inverted. -/
  lower_le_upper : ∀ i : Fin d, lower i ≤ upper i

/-- Degenerate zero box at the origin in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instInhabitedAxisBox (d : ℕ) : Inhabited (AxisBox d) :=
  ⟨⟨0, 0, fun _ ↦ le_rfl⟩⟩

namespace AxisBox

variable {d : ℕ}

/-- The closed subset $\prod_{i=0}^{d-1} [\mathrm{lower}_i, \mathrm{upper}_i]$ of
`EuclideanSpace ℝ (Fin d)` represented by an axis-parallel box `B`. -/
@[expose] def toSet (B : AxisBox d) : Set (_root_.EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, B.lower i ≤ x i ∧ x i ≤ B.upper i}

lemma toSet_def (B : AxisBox d) :
    B.toSet = {x | ∀ i : Fin d, B.lower i ≤ x i ∧ x i ≤ B.upper i} := rfl

@[simp, grind =] lemma mem_toSet {B : AxisBox d} {x : _root_.EuclideanSpace ℝ (Fin d)} :
    x ∈ B.toSet ↔ ∀ i : Fin d, B.lower i ≤ x i ∧ x i ≤ B.upper i := Iff.rfl

/-- The lower corner of an axis-parallel box belongs to its underlying point set. -/
lemma lower_mem_toSet (B : AxisBox d) : B.lower ∈ B.toSet := fun i ↦ ⟨le_rfl, B.lower_le_upper i⟩

/-- The upper corner of an axis-parallel box belongs to its underlying point set. -/
lemma upper_mem_toSet (B : AxisBox d) : B.upper ∈ B.toSet := fun i ↦ ⟨B.lower_le_upper i, le_rfl⟩

/-- Every axis-parallel box represents a nonempty subset of `EuclideanSpace ℝ (Fin d)`. -/
lemma toSet_nonempty (B : AxisBox d) : B.toSet.Nonempty := ⟨B.lower, B.lower_mem_toSet⟩

/-- Every axis-parallel box represents a compact subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_toSet (B : AxisBox d) : IsCompact B.toSet := by
  have h_eq : B.toSet =
      WithLp.toLp 2 '' (Set.univ.pi fun i : Fin d ↦ Set.Icc (B.lower i) (B.upper i)) := by
    ext x
    simp only [mem_toSet, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    refine ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ ?_⟩
    simpa [← hyx] using hy i
  rw [h_eq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- Every axis-parallel box represents a convex subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_toSet (B : AxisBox d) : Convex ℝ B.toSet := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlo : B.lower i = a * B.lower i + b * B.lower i := by rw [← add_mul, hab, one_mul]
  have hhi : B.upper i = a * B.upper i + b * B.upper i := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hx i).1 ha, mul_le_mul_of_nonneg_left (hy i).1 hb],
    by linarith [mul_le_mul_of_nonneg_left (hx i).2 ha, mul_le_mul_of_nonneg_left (hy i).2 hb]⟩

/-- The infimum of the `i`-th coordinate over `B.toSet` equals `B.lower i`. -/
theorem csInf_coord_toSet (B : AxisBox d) (i : Fin d) :
    sInf ((fun x : _root_.EuclideanSpace ℝ (Fin d) ↦ x i) '' B.toSet) = B.lower i := by
  have hmem : B.lower i ∈ (fun x : _root_.EuclideanSpace ℝ (Fin d) ↦ x i) '' B.toSet :=
    ⟨B.lower, B.lower_mem_toSet, rfl⟩
  have hlb : ∀ y ∈ (fun x : _root_.EuclideanSpace ℝ (Fin d) ↦ x i) '' B.toSet, B.lower i ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hx i).1
  exact le_antisymm (csInf_le ⟨B.lower i, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- The supremum of the `i`-th coordinate over `B.toSet` equals `B.upper i`. -/
theorem csSup_coord_toSet (B : AxisBox d) (i : Fin d) :
    sSup ((fun x : _root_.EuclideanSpace ℝ (Fin d) ↦ x i) '' B.toSet) = B.upper i := by
  have hmem : B.upper i ∈ (fun x : _root_.EuclideanSpace ℝ (Fin d) ↦ x i) '' B.toSet :=
    ⟨B.upper, B.upper_mem_toSet, rfl⟩
  have hub : ∀ y ∈ (fun x : _root_.EuclideanSpace ℝ (Fin d) ↦ x i) '' B.toSet, y ≤ B.upper i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hx i).2
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨B.upper i, hub⟩ hmem)

/-- An axis-parallel box `B` is a **unit box** if every side has length `1`. -/
@[expose] def IsUnit (B : AxisBox d) : Prop := ∀ i : Fin d, B.upper i - B.lower i = 1

lemma isUnit_def (B : AxisBox d) : B.IsUnit ↔ ∀ i : Fin d, B.upper i - B.lower i = 1 := Iff.rfl

@[grind =] lemma isUnit_iff {B : AxisBox d} :
    B.IsUnit ↔ ∀ i : Fin d, B.upper i - B.lower i = 1 := Iff.rfl

/-- The unit axis-parallel box with lower corner `a` and side lengths all equal to `1`. -/
@[expose] noncomputable def unitOfLower (a : _root_.EuclideanSpace ℝ (Fin d)) : AxisBox d where
  lower := a
  upper := WithLp.toLp 2 (fun i ↦ a i + 1)
  lower_le_upper i := by simp

@[simp] lemma unitOfLower_lower (a : _root_.EuclideanSpace ℝ (Fin d)) :
    (unitOfLower a).lower = a := rfl

@[simp] lemma unitOfLower_upper_apply (a : _root_.EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (unitOfLower a).upper i = a i + 1 := rfl

/-- For any lower corner `a`, `AxisBox.unitOfLower a` is a unit box. -/
lemma isUnit_unitOfLower (a : _root_.EuclideanSpace ℝ (Fin d)) : (unitOfLower a).IsUnit :=
  fun i ↦ by simp

/-- An axis-parallel box `B` is **strict** if `B.lower i < B.upper i` in every coordinate `i`. -/
@[expose] def IsStrict (B : AxisBox d) : Prop := ∀ i : Fin d, B.lower i < B.upper i

lemma isStrict_def (B : AxisBox d) : B.IsStrict ↔ ∀ i : Fin d, B.lower i < B.upper i := Iff.rfl

@[grind =] lemma isStrict_iff {B : AxisBox d} :
    B.IsStrict ↔ ∀ i : Fin d, B.lower i < B.upper i := Iff.rfl

/-- Every unit box has strictly positive side length in each coordinate. -/
lemma IsUnit.isStrict {B : AxisBox d} (h : B.IsUnit) : B.IsStrict := fun i ↦ by linarith [h i]

/-- Two axis-parallel boxes intersect if their underlying closed sets share a common point. -/
@[expose] def Intersects (B₁ B₂ : AxisBox d) : Prop := (B₁.toSet ∩ B₂.toSet).Nonempty

lemma intersects_def (B₁ B₂ : AxisBox d) :
    B₁.Intersects B₂ ↔ (B₁.toSet ∩ B₂.toSet).Nonempty := Iff.rfl

/-- Box intersection is symmetric. -/
lemma Intersects.symm {B₁ B₂ : AxisBox d} (h : B₁.Intersects B₂) : B₂.Intersects B₁ := by
  rwa [intersects_def, Set.inter_comm]

/-- Symmetry equivalence for box intersection. -/
lemma intersects_comm {B₁ B₂ : AxisBox d} : B₁.Intersects B₂ ↔ B₂.Intersects B₁ :=
  ⟨Intersects.symm, Intersects.symm⟩

@[simp high] lemma intersects_self (B : AxisBox d) : B.Intersects B := by
  rw [intersects_def, Set.inter_self]
  exact B.toSet_nonempty

/-- Two axis-parallel boxes intersect if and only if their projections onto every coordinate axis
overlap. -/
@[grind =] theorem intersects_iff {B₁ B₂ : AxisBox d} :
    B₁.Intersects B₂ ↔ ∀ i : Fin d, B₁.lower i ≤ B₂.upper i ∧ B₂.lower i ≤ B₁.upper i := by
  rw [intersects_def]
  refine ⟨fun ⟨x, hx₁, hx₂⟩ i ↦ ⟨(hx₁ i).1.trans (hx₂ i).2, (hx₂ i).1.trans (hx₁ i).2⟩,
    fun h ↦ ⟨WithLp.toLp 2 (fun i ↦ max (B₁.lower i) (B₂.lower i)),
      fun i ↦ ⟨le_max_left _ _, max_le (B₁.lower_le_upper i) (h i).2⟩,
      fun i ↦ ⟨le_max_right _ _, max_le (h i).1 (B₂.lower_le_upper i)⟩⟩⟩

/-- Two unit axis-parallel boxes intersect if and only if their lower corners are at $\ell_\infty$
distance at most `1`. -/
theorem IsUnit.intersects_iff {B₁ B₂ : AxisBox d} (h₁ : B₁.IsUnit) (h₂ : B₂.IsUnit) :
    B₁.Intersects B₂ ↔ ∀ i : Fin d, |B₁.lower i - B₂.lower i| ≤ 1 := by
  rw [AxisBox.intersects_iff]
  refine forall_congr' fun i ↦ ?_
  rw [abs_le]
  have hu₁ := h₁ i
  have hu₂ := h₂ i
  exact ⟨fun ⟨_h12, _h21⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_hl, _hr⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The common intersection of a nonempty finite family of boxes equals the product of the
coordinatewise max-lower and min-upper intervals. -/
theorem biInter_toSet_eq {ι : Type*} {F : Finset ι} (hF : F.Nonempty) (B : ι → AxisBox d) :
    (⋂ s ∈ F, (B s).toSet) =
      {x : _root_.EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
        F.sup' hF (fun s ↦ (B s).lower i) ≤ x i ∧ x i ≤ F.inf' hF (fun t ↦ (B t).upper i)} := by
  ext x
  simp only [Set.mem_iInter, mem_toSet]
  rw [Set.mem_ofPred_eq]
  refine ⟨fun h i ↦ ⟨Finset.sup'_le hF _ fun s hs ↦ (h s hs i).1,
      Finset.le_inf' hF _ fun t ht ↦ (h t ht i).2⟩,
    fun h s hs i ↦ ⟨(Finset.le_sup' (fun u ↦ (B u).lower i) hs).trans (h i).1,
      (h i).2.trans (Finset.inf'_le (fun u ↦ (B u).upper i) hs)⟩⟩

/-- A nonempty finite family of axis-parallel boxes has nonempty common intersection if and only if
in every coordinate `i`, the maximum lower bound does not exceed the minimum upper bound. -/
theorem nonempty_biInter_toSet_iff_sup'_le_inf' {ι : Type*} {F : Finset ι} (hF : F.Nonempty)
    (B : ι → AxisBox d) :
    (⋂ s ∈ F, (B s).toSet).Nonempty ↔
      ∀ i : Fin d, F.sup' hF (fun s ↦ (B s).lower i) ≤ F.inf' hF (fun t ↦ (B t).upper i) := by
  rw [biInter_toSet_eq hF B]
  refine ⟨fun ⟨x, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ?_⟩
  exact ⟨WithLp.toLp 2 (fun i ↦ F.sup' hF (fun s ↦ (B s).lower i)), fun i ↦ ⟨le_rfl, h i⟩⟩

/-- Coordinatewise Helly theorem: a nonempty finite family of axis-parallel boxes has nonempty
common intersection if and only if its members intersect pairwise. -/
theorem nonempty_biInter_toSet_iff_pairwise_intersects {ι : Type*} {F : Finset ι}
    (hF : F.Nonempty) (B : ι → AxisBox d) :
    (⋂ s ∈ F, (B s).toSet).Nonempty ↔ ∀ s ∈ F, ∀ t ∈ F, (B s).Intersects (B t) := by
  rw [nonempty_biInter_toSet_iff_sup'_le_inf' hF B]
  refine ⟨fun h s hs t ht ↦ intersects_iff.mpr fun i ↦
      ⟨(Finset.le_sup' (fun u ↦ (B u).lower i) hs).trans
          ((h i).trans (Finset.inf'_le (fun u ↦ (B u).upper i) ht)),
        (Finset.le_sup' (fun u ↦ (B u).lower i) ht).trans
          ((h i).trans (Finset.inf'_le (fun u ↦ (B u).upper i) hs))⟩,
    fun h i ↦ Finset.sup'_le hF _ fun s hs ↦
      Finset.le_inf' hF _ fun t ht ↦ (intersects_iff.mp (h s hs t ht) i).1⟩

end AxisBox

end PaperLib.EuclideanSpace

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanSpace

/-! ### 2. Box Intersection Graphs, Strict/Unit Box Intersection Graphs, and Interval Graphs -/

section Defs

variable {V : Type*} {d : ℕ}

/-- The **box intersection graph** of an assignment `B : V → PaperLib.EuclideanSpace.AxisBox d`,
in which distinct vertices are adjacent if and only if their assigned boxes intersect. -/
@[expose] def boxIntersectionGraph (B : V → AxisBox d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (B u).Intersects (B v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma boxIntersectionGraph_def (B : V → AxisBox d) :
    boxIntersectionGraph B =
      { Adj := fun u v ↦ u ≠ v ∧ (B u).Intersects (B v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] lemma boxIntersectionGraph_adj (B : V → AxisBox d) (u v : V) :
    (boxIntersectionGraph B).Adj u v ↔ u ≠ v ∧ (B u).Intersects (B v) := Iff.rfl

/-- A simple graph `G` is a **box intersection graph** in $\mathbb{R}^d$ if its vertices admit an
assignment of axis-parallel boxes in `EuclideanSpace ℝ (Fin d)` whose pairwise intersections match
adjacency on distinct vertices. -/
@[expose] def IsBoxIntersectionGraph (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ B : V → AxisBox d, ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v))

lemma isBoxIntersectionGraph_def (G : SimpleGraph V) (d : ℕ) :
    IsBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d,
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) := Iff.rfl

@[grind =] lemma isBoxIntersectionGraph_iff {G : SimpleGraph V} :
    IsBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d,
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) := Iff.rfl

/-- `G` is a box intersection graph in $\mathbb{R}^d$ if and only if `G = boxIntersectionGraph B`
for some box assignment `B : V → PaperLib.EuclideanSpace.AxisBox d`. -/
theorem isBoxIntersectionGraph_iff_eq_boxIntersectionGraph {G : SimpleGraph V} :
    IsBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d, G = boxIntersectionGraph B := by
  rw [isBoxIntersectionGraph_def]
  refine exists_congr fun B ↦ ⟨fun h ↦ ?_, fun h u v huv ↦ by simp [h, huv]⟩
  ext u v
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv, h u v huv]

/-- Every `boxIntersectionGraph B` is a box intersection graph in $\mathbb{R}^d$. -/
theorem isBoxIntersectionGraph_boxIntersectionGraph (B : V → AxisBox d) :
    IsBoxIntersectionGraph (boxIntersectionGraph B) d :=
  ⟨B, fun _ _ huv ↦ by simp [huv]⟩

/-- A simple graph `G` is a **strict box intersection graph** in $\mathbb{R}^d$ if its vertices
admit a box-intersection representation consisting entirely of strict boxes. -/
@[expose] def IsStrictBoxIntersectionGraph (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ B : V → AxisBox d,
    (∀ v : V, (B v).IsStrict) ∧ ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v))

lemma isStrictBoxIntersectionGraph_def (G : SimpleGraph V) (d : ℕ) :
    IsStrictBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d, (∀ v : V, (B v).IsStrict) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) := Iff.rfl

@[grind =] lemma isStrictBoxIntersectionGraph_iff {G : SimpleGraph V} :
    IsStrictBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d, (∀ v : V, (B v).IsStrict) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) := Iff.rfl

/-- Every strict box intersection graph in $\mathbb{R}^d$ is a box intersection graph in
$\mathbb{R}^d$. -/
theorem IsStrictBoxIntersectionGraph.isBoxIntersectionGraph {G : SimpleGraph V}
    (h : IsStrictBoxIntersectionGraph G d) : IsBoxIntersectionGraph G d :=
  ⟨h.choose, h.choose_spec.2⟩

/-- A simple graph `G` is a **unit box intersection graph** in $\mathbb{R}^d$ if its vertices admit
a box-intersection representation consisting entirely of unit boxes. -/
@[expose] def IsUnitBoxIntersectionGraph (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ B : V → AxisBox d,
    (∀ v : V, (B v).IsUnit) ∧ ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v))

lemma isUnitBoxIntersectionGraph_def (G : SimpleGraph V) (d : ℕ) :
    IsUnitBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d, (∀ v : V, (B v).IsUnit) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) := Iff.rfl

@[grind =] lemma isUnitBoxIntersectionGraph_iff {G : SimpleGraph V} :
    IsUnitBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d, (∀ v : V, (B v).IsUnit) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) := Iff.rfl

/-- Every unit box intersection graph in $\mathbb{R}^d$ is a box intersection graph in
$\mathbb{R}^d$. -/
theorem IsUnitBoxIntersectionGraph.isBoxIntersectionGraph {G : SimpleGraph V}
    (h : IsUnitBoxIntersectionGraph G d) : IsBoxIntersectionGraph G d :=
  ⟨h.choose, h.choose_spec.2⟩

/-- Every unit box intersection graph in $\mathbb{R}^d$ is a strict box intersection graph in
$\mathbb{R}^d$. -/
theorem IsUnitBoxIntersectionGraph.isStrictBoxIntersectionGraph {G : SimpleGraph V}
    (h : IsUnitBoxIntersectionGraph G d) : IsStrictBoxIntersectionGraph G d :=
  ⟨h.choose, fun v ↦ (h.choose_spec.1 v).isStrict, h.choose_spec.2⟩

private lemma nonempty_Icc_inter_Icc_iff_le {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty ↔ a₁ ≤ b₂ ∧ a₂ ≤ b₁ := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc]
  exact ⟨fun h ↦ ⟨(le_sup_left.trans h).trans inf_le_right,
      (le_sup_right.trans h).trans inf_le_left⟩,
    fun ⟨h12, h21⟩ ↦ sup_le (le_inf h₁ h12) (le_inf h21 h₂)⟩

/-- A simple graph `G` is a **closed-interval graph** if its vertices can be represented by closed
real intervals $[l(v), r(v)]$ (`l v ≤ r v`) so that distinct vertices are adjacent if and only if
their intervals intersect. -/
@[expose] def IsClosedIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, (∀ v : V, l v ≤ r v) ∧
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

lemma isClosedIntervalGraph_def (G : SimpleGraph V) :
    IsClosedIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v : V, l v ≤ r v) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) :=
  Iff.rfl

@[grind =] lemma isClosedIntervalGraph_iff {G : SimpleGraph V} :
    IsClosedIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v : V, l v ≤ r v) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) :=
  Iff.rfl

/-- Endpoint-inequality characterization of closed-interval graphs: two closed intervals
$[l(u), r(u)]$ and $[l(v), r(v)]$ intersect if and only if $l(u) \le r(v)$ and $l(v) \le r(u)$. -/
theorem isClosedIntervalGraph_iff_le {G : SimpleGraph V} :
    IsClosedIntervalGraph G ↔
      ∃ l r : V → ℝ, (∀ v : V, l v ≤ r v) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u) := by
  rw [isClosedIntervalGraph_def]
  refine exists_congr fun l ↦ exists_congr fun r ↦ and_congr_right fun hlr ↦
    forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ iff_congr Iff.rfl ?_
  exact nonempty_Icc_inter_Icc_iff_le (hlr u) (hlr v)

/-- Closed-interval graphs are precisely the one-dimensional box intersection graphs. -/
theorem isClosedIntervalGraph_iff_isBoxIntersectionGraph_one {G : SimpleGraph V} :
    IsClosedIntervalGraph G ↔ IsBoxIntersectionGraph G 1 := by
  rw [isClosedIntervalGraph_iff_le, isBoxIntersectionGraph_def]
  refine ⟨fun ⟨l, r, hlr, hadj⟩ ↦
    ⟨fun v ↦ ⟨WithLp.toLp 2 (fun _ ↦ l v), WithLp.toLp 2 (fun _ ↦ r v), fun _ ↦ hlr v⟩,
      fun u v huv ↦ by simpa [AxisBox.intersects_iff, Fin.forall_fin_one] using hadj u v huv⟩,
    fun ⟨B, hB⟩ ↦ ⟨fun v ↦ (B v).lower 0, fun v ↦ (B v).upper 0,
      fun v ↦ (B v).lower_le_upper 0, fun u v huv ↦ by
        simpa [AxisBox.intersects_iff, Fin.forall_fin_one] using hB u v huv⟩⟩

/-- A simple graph `G` is a **strict closed-interval graph** if its vertices can be represented by
strict closed real intervals $[l(v), r(v)]$ (`l v < r v`) so that distinct vertices are adjacent if
and only if their intervals intersect. -/
@[expose] def IsStrictClosedIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, (∀ v : V, l v < r v) ∧
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

lemma isStrictClosedIntervalGraph_def (G : SimpleGraph V) :
    IsStrictClosedIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v : V, l v < r v) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) :=
  Iff.rfl

@[grind =] lemma isStrictClosedIntervalGraph_iff {G : SimpleGraph V} :
    IsStrictClosedIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v : V, l v < r v) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) :=
  Iff.rfl

/-- Strict closed-interval graphs are precisely the one-dimensional strict box intersection graphs.
-/
theorem isStrictClosedIntervalGraph_iff_isStrictBoxIntersectionGraph_one {G : SimpleGraph V} :
    IsStrictClosedIntervalGraph G ↔ IsStrictBoxIntersectionGraph G 1 := by
  rw [isStrictClosedIntervalGraph_def, isStrictBoxIntersectionGraph_def]
  refine ⟨fun ⟨l, r, hlt, hadj⟩ ↦
    ⟨fun v ↦ ⟨WithLp.toLp 2 (fun _ ↦ l v), WithLp.toLp 2 (fun _ ↦ r v), fun _ ↦ (hlt v).le⟩,
      fun v _ ↦ hlt v, fun u v huv ↦ ?_⟩,
    fun ⟨B, hstrict, hB⟩ ↦ ⟨fun v ↦ (B v).lower 0, fun v ↦ (B v).upper 0,
      fun v ↦ hstrict v 0, fun u v huv ↦ ?_⟩⟩
  · rw [hadj u v huv, nonempty_Icc_inter_Icc_iff_le (hlt u).le (hlt v).le]
    simp [AxisBox.intersects_iff]
  · rw [hB u v huv,
      nonempty_Icc_inter_Icc_iff_le ((B u).lower_le_upper 0) ((B v).lower_le_upper 0)]
    simp [AxisBox.intersects_iff, Fin.forall_fin_one]

/-- A simple graph `G` is a **unit closed-interval graph** if its vertices can be represented by
closed real unit intervals $[l(v), r(v)]$ (`r v - l v = 1`) so that distinct vertices are adjacent
if and only if their intervals intersect. -/
@[expose] def IsUnitClosedIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, (∀ v : V, r v - l v = 1) ∧
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

lemma isUnitClosedIntervalGraph_def (G : SimpleGraph V) :
    IsUnitClosedIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v : V, r v - l v = 1) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) :=
  Iff.rfl

@[grind =] lemma isUnitClosedIntervalGraph_iff {G : SimpleGraph V} :
    IsUnitClosedIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v : V, r v - l v = 1) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) :=
  Iff.rfl

/-- Unit closed-interval graphs are precisely the one-dimensional unit box intersection graphs. -/
theorem isUnitClosedIntervalGraph_iff_isUnitBoxIntersectionGraph_one {G : SimpleGraph V} :
    IsUnitClosedIntervalGraph G ↔ IsUnitBoxIntersectionGraph G 1 := by
  rw [isUnitClosedIntervalGraph_def, isUnitBoxIntersectionGraph_def]
  refine ⟨fun ⟨l, r, hunit, hadj⟩ ↦
    ⟨fun v ↦ ⟨WithLp.toLp 2 (fun _ ↦ l v), WithLp.toLp 2 (fun _ ↦ r v),
        fun _ ↦ by linarith [hunit v]⟩,
      fun v _ ↦ hunit v, fun u v huv ↦ ?_⟩,
    fun ⟨B, hunit, hB⟩ ↦ ⟨fun v ↦ (B v).lower 0, fun v ↦ (B v).upper 0,
      fun v ↦ hunit v 0, fun u v huv ↦ ?_⟩⟩
  · rw [hadj u v huv, nonempty_Icc_inter_Icc_iff_le (by linarith [hunit u]) (by linarith [hunit v])]
    simp [AxisBox.intersects_iff]
  · rw [hB u v huv,
      nonempty_Icc_inter_Icc_iff_le ((B u).lower_le_upper 0) ((B v).lower_le_upper 0)]
    simp [AxisBox.intersects_iff, Fin.forall_fin_one]

end Defs

section GraphClasses

/-- The graph class of box intersection graphs in $\mathbb{R}^d$. -/
@[expose] def boxIntersectionClass (d : ℕ) : GraphClass :=
  fun ⦃_⦄ G ↦ IsBoxIntersectionGraph G d

lemma boxIntersectionClass_def (d : ℕ) :
    boxIntersectionClass d = fun ⦃_⦄ G ↦ IsBoxIntersectionGraph G d := rfl

@[simp, grind =] lemma boxIntersectionClass_apply (d : ℕ) {V : Type} (G : SimpleGraph V) :
    boxIntersectionClass d G ↔ IsBoxIntersectionGraph G d := Iff.rfl

/-- The graph class of unit box intersection graphs in $\mathbb{R}^d$. -/
@[expose] def unitBoxIntersectionClass (d : ℕ) : GraphClass :=
  fun ⦃_⦄ G ↦ IsUnitBoxIntersectionGraph G d

lemma unitBoxIntersectionClass_def (d : ℕ) :
    unitBoxIntersectionClass d = fun ⦃_⦄ G ↦ IsUnitBoxIntersectionGraph G d := rfl

@[simp, grind =] lemma unitBoxIntersectionClass_apply (d : ℕ) {V : Type} (G : SimpleGraph V) :
    unitBoxIntersectionClass d G ↔ IsUnitBoxIntersectionGraph G d := Iff.rfl

/-- The graph class of closed-interval graphs. -/
@[expose] def closedIntervalGraphClass : GraphClass := fun ⦃_⦄ G ↦ IsClosedIntervalGraph G

lemma closedIntervalGraphClass_def :
    closedIntervalGraphClass = fun ⦃_⦄ G ↦ IsClosedIntervalGraph G := rfl

@[simp, grind =] lemma closedIntervalGraphClass_apply {V : Type} (G : SimpleGraph V) :
    closedIntervalGraphClass G ↔ IsClosedIntervalGraph G := Iff.rfl

/-- As graph classes, `closedIntervalGraphClass` coincides with `boxIntersectionClass 1`. -/
theorem closedIntervalGraphClass_eq_boxIntersectionClass_one :
    closedIntervalGraphClass = boxIntersectionClass 1 := by
  funext V G
  exact propext isClosedIntervalGraph_iff_isBoxIntersectionGraph_one

end GraphClasses

/-! ### 3. Closure Properties, Strict-Box Equivalence, and Boundary Sharpness -/

section Closure

private lemma exists_pos_le_sub_of_lt (S : Finset ℝ) :
    ∃ g > 0, ∀ a ∈ S, ∀ b ∈ S, b < a → g ≤ a - b := by
  classical
  let gaps : Finset ℝ := ((S ×ˢ S).image fun ab ↦ ab.1 - ab.2).filter (0 < ·)
  by_cases hne : gaps.Nonempty
  · refine ⟨gaps.min' hne, (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2,
      fun a ha b hb hlt ↦ Finset.min'_le gaps _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hlt⟩)⟩
  · refine ⟨1, zero_lt_one, fun a ha b hb hlt ↦ absurd ⟨a - b, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hlt⟩⟩ hne⟩

/-- Pulling back a box representation along an induced graph embedding preserves
`IsBoxIntersectionGraph`. -/
theorem IsBoxIntersectionGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (hG : IsBoxIntersectionGraph G d) (f : H ↪g G) : IsBoxIntersectionGraph H d := by
  obtain ⟨B, hB⟩ := hG
  exact ⟨fun w ↦ B (f w), fun u v huv ↦ by
    rw [← f.map_adj_iff, hB (f u) (f v) (f.injective.ne huv)]⟩

/-- Induced subgraphs of box intersection graphs in $\mathbb{R}^d$ are box intersection graphs in
$\mathbb{R}^d$. -/
theorem IsBoxIntersectionGraph.induce {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsBoxIntersectionGraph G d) (s : Set V) : IsBoxIntersectionGraph (G.induce s) d :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphism invariance of `IsBoxIntersectionGraph`. -/
theorem Iso.isBoxIntersectionGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (e : G ≃g H) : IsBoxIntersectionGraph G d ↔ IsBoxIntersectionGraph H d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- For every dimension `d`, `boxIntersectionClass d` is a hereditary graph class. -/
theorem isHereditaryGraphClass_boxIntersectionClass (d : ℕ) :
    IsHereditaryGraphClass (boxIntersectionClass d) :=
  ⟨fun _ _ _ _ e hG ↦ (Iso.isBoxIntersectionGraph_iff e).mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- Pulling back a strict-box representation along an induced graph embedding preserves
`IsStrictBoxIntersectionGraph`. -/
theorem IsStrictBoxIntersectionGraph.of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} (hG : IsStrictBoxIntersectionGraph G d) (f : H ↪g G) :
    IsStrictBoxIntersectionGraph H d := by
  obtain ⟨B, hstrict, hB⟩ := hG
  exact ⟨fun w ↦ B (f w), fun w ↦ hstrict (f w), fun u v huv ↦ by
    rw [← f.map_adj_iff, hB (f u) (f v) (f.injective.ne huv)]⟩

/-- Induced subgraphs of strict box intersection graphs in $\mathbb{R}^d$ are strict box
intersection graphs in $\mathbb{R}^d$. -/
theorem IsStrictBoxIntersectionGraph.induce {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsStrictBoxIntersectionGraph G d) (s : Set V) :
    IsStrictBoxIntersectionGraph (G.induce s) d :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphism invariance of `IsStrictBoxIntersectionGraph`. -/
theorem Iso.isStrictBoxIntersectionGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (e : G ≃g H) :
    IsStrictBoxIntersectionGraph G d ↔ IsStrictBoxIntersectionGraph H d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Pulling back a unit-box representation along an induced graph embedding preserves
`IsUnitBoxIntersectionGraph`. -/
theorem IsUnitBoxIntersectionGraph.of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} (hG : IsUnitBoxIntersectionGraph G d) (f : H ↪g G) :
    IsUnitBoxIntersectionGraph H d := by
  obtain ⟨B, hunit, hB⟩ := hG
  exact ⟨fun w ↦ B (f w), fun w ↦ hunit (f w), fun u v huv ↦ by
    rw [← f.map_adj_iff, hB (f u) (f v) (f.injective.ne huv)]⟩

/-- Induced subgraphs of unit box intersection graphs in $\mathbb{R}^d$ are unit box intersection
graphs in $\mathbb{R}^d$. -/
theorem IsUnitBoxIntersectionGraph.induce {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsUnitBoxIntersectionGraph G d) (s : Set V) :
    IsUnitBoxIntersectionGraph (G.induce s) d :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphism invariance of `IsUnitBoxIntersectionGraph`. -/
theorem Iso.isUnitBoxIntersectionGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (e : G ≃g H) : IsUnitBoxIntersectionGraph G d ↔ IsUnitBoxIntersectionGraph H d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- For every dimension `d`, `unitBoxIntersectionClass d` is a hereditary graph class. -/
theorem isHereditaryGraphClass_unitBoxIntersectionClass (d : ℕ) :
    IsHereditaryGraphClass (unitBoxIntersectionClass d) :=
  ⟨fun _ _ _ _ e hG ↦ (Iso.isUnitBoxIntersectionGraph_iff e).mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- Pulling back a closed-interval representation along an induced graph embedding preserves
`IsClosedIntervalGraph`. -/
theorem IsClosedIntervalGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsClosedIntervalGraph G) (f : H ↪g G) : IsClosedIntervalGraph H :=
  isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mpr
    ((isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mp hG).of_embedding f)

/-- Induced subgraphs of closed-interval graphs are closed-interval graphs. -/
theorem IsClosedIntervalGraph.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsClosedIntervalGraph G) (s : Set V) : IsClosedIntervalGraph (G.induce s) :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphism invariance of `IsClosedIntervalGraph`. -/
theorem Iso.isClosedIntervalGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsClosedIntervalGraph G ↔ IsClosedIntervalGraph H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The class of closed-interval graphs is a hereditary graph class. -/
theorem isHereditaryGraphClass_closedIntervalGraphClass :
    IsHereditaryGraphClass closedIntervalGraphClass :=
  ⟨fun _ _ _ _ e hG ↦ (Iso.isClosedIntervalGraph_iff e).mp hG, fun _ _ s hG ↦ hG.induce s⟩

private noncomputable def padBoxUnit {d₁ d₂ : ℕ} (B : AxisBox d₁) :
    AxisBox d₂ where
  lower := WithLp.toLp 2 (fun i : Fin d₂ ↦ if hi : i.val < d₁ then B.lower ⟨i.val, hi⟩ else 0)
  upper := WithLp.toLp 2 (fun i : Fin d₂ ↦ if hi : i.val < d₁ then B.upper ⟨i.val, hi⟩ else 1)
  lower_le_upper i := by
    dsimp only
    split_ifs with hi
    · exact B.lower_le_upper ⟨i.val, hi⟩
    · exact zero_le_one

private lemma padBoxUnit_intersects_iff {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (B₁ B₂ : AxisBox d₁) :
    (padBoxUnit (d₂ := d₂) B₁).Intersects (padBoxUnit B₂) ↔ B₁.Intersects B₂ := by
  simp only [AxisBox.intersects_iff]
  refine ⟨fun h i ↦ by simpa [padBoxUnit, i.isLt] using h (Fin.castLE hd i), fun h j ↦ ?_⟩
  dsimp only [padBoxUnit]
  split_ifs with hj
  · exact h ⟨j.val, hj⟩
  · exact ⟨zero_le_one, zero_le_one⟩

private lemma padBoxUnit_isStrict {d₁ d₂ : ℕ} {B : AxisBox d₁} (hB : B.IsStrict) :
    (padBoxUnit (d₂ := d₂) B).IsStrict := by
  intro j
  dsimp only [padBoxUnit]
  split_ifs with hj
  · exact hB ⟨j.val, hj⟩
  · exact zero_lt_one

private lemma padBoxUnit_isUnit {d₁ d₂ : ℕ} {B : AxisBox d₁} (hB : B.IsUnit) :
    (padBoxUnit (d₂ := d₂) B).IsUnit := by
  intro j
  dsimp only [padBoxUnit]
  split_ifs with hj
  · exact hB ⟨j.val, hj⟩
  · exact sub_zero 1

/-- Monotonicity of `IsBoxIntersectionGraph` in the ambient dimension: if `d₁ ≤ d₂`, every box
intersection graph in $\mathbb{R}^{d_1}$ is a box intersection graph in $\mathbb{R}^{d_2}$. -/
theorem IsBoxIntersectionGraph.mono_dim {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hG : IsBoxIntersectionGraph G d₁) : IsBoxIntersectionGraph G d₂ := by
  obtain ⟨B, hB⟩ := hG
  exact ⟨fun v ↦ padBoxUnit (B v), fun u v huv ↦ by rw [padBoxUnit_intersects_iff hd, hB u v huv]⟩

/-- Monotonicity of `IsStrictBoxIntersectionGraph` in the ambient dimension: if `d₁ ≤ d₂`, every
strict box intersection graph in $\mathbb{R}^{d_1}$ is a strict box intersection graph in
$\mathbb{R}^{d_2}$. -/
theorem IsStrictBoxIntersectionGraph.mono_dim {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hG : IsStrictBoxIntersectionGraph G d₁) :
    IsStrictBoxIntersectionGraph G d₂ := by
  obtain ⟨B, hstrict, hB⟩ := hG
  exact ⟨fun v ↦ padBoxUnit (B v), fun v ↦ padBoxUnit_isStrict (hstrict v), fun u v huv ↦ by
    rw [padBoxUnit_intersects_iff hd, hB u v huv]⟩

/-- Monotonicity of `IsUnitBoxIntersectionGraph` in the ambient dimension: if `d₁ ≤ d₂`, every unit
box intersection graph in $\mathbb{R}^{d_1}$ is a unit box intersection graph in
$\mathbb{R}^{d_2}$. -/
theorem IsUnitBoxIntersectionGraph.mono_dim {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hG : IsUnitBoxIntersectionGraph G d₁) : IsUnitBoxIntersectionGraph G d₂ := by
  obtain ⟨B, hunit, hB⟩ := hG
  exact ⟨fun v ↦ padBoxUnit (B v), fun v ↦ padBoxUnit_isUnit (hunit v), fun u v huv ↦ by
    rw [padBoxUnit_intersects_iff hd, hB u v huv]⟩

private noncomputable def squash (t : ℝ) : ℝ := t / (1 + |t|)

private lemma squash_strictMono : StrictMono squash := by
  intro s t hst
  dsimp only [squash]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hst.le)]
    linarith [mul_comm s t]
  · have hs_neg : s < 0 := lt_of_not_ge hs
    by_cases ht : 0 ≤ t
    · rw [abs_of_neg hs_neg, abs_of_nonneg ht]
      have hmul : s * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_neg.le ht
      linarith
    · rw [abs_of_neg hs_neg, abs_of_neg (lt_of_not_ge ht)]
      linarith [mul_comm s t]

private lemma abs_squash_lt_one (t : ℝ) : |squash t| < 1 := by
  dsimp only [squash]
  have hden : 0 < 1 + |t| := by positivity
  rw [abs_div, abs_of_pos hden, div_lt_one hden]
  exact lt_one_add |t|

private noncomputable def mapCoordZero {d : ℕ} (hd : 1 ≤ d) (f : ℝ → ℝ) (hf : Monotone f)
    (B : AxisBox d) : AxisBox d where
  lower := WithLp.toLp 2 (fun i : Fin d ↦ if i = ⟨0, hd⟩ then f (B.lower i) else B.lower i)
  upper := WithLp.toLp 2 (fun i : Fin d ↦ if i = ⟨0, hd⟩ then f (B.upper i) else B.upper i)
  lower_le_upper i := by
    dsimp only
    split_ifs
    · exact hf (B.lower_le_upper i)
    · exact B.lower_le_upper i

private lemma mapCoordZero_isStrict {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : StrictMono f)
    {B : AxisBox d} (hB : B.IsStrict) :
    (mapCoordZero hd f hf.monotone B).IsStrict := by
  intro i
  dsimp only [mapCoordZero]
  split_ifs
  · exact hf (hB i)
  · exact hB i

private lemma mapCoordZero_intersects_iff {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : StrictMono f)
    (B₁ B₂ : AxisBox d) :
    (mapCoordZero hd f hf.monotone B₁).Intersects (mapCoordZero hd f hf.monotone B₂) ↔
      B₁.Intersects B₂ := by
  simp only [AxisBox.intersects_iff]
  refine forall_congr' fun i ↦ ?_
  dsimp only [mapCoordZero]
  split_ifs
  · simp [hf.le_iff_le]
  · rfl

private noncomputable def sumMapZeroBox {V W : Type*} {d : ℕ} (hd : 1 ≤ d) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (B₁ : V → AxisBox d)
    (B₂ : W → AxisBox d) : V ⊕ W → AxisBox d :=
  Sum.elim (fun v ↦ mapCoordZero hd f₁ hf₁ (B₁ v)) (fun w ↦ mapCoordZero hd f₂ hf₂ (B₂ w))

private lemma sumMapZeroBox_adj_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (hd : 1 ≤ d) {f₁ f₂ : ℝ → ℝ} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    {B₁ : V → AxisBox d} {B₂ : W → AxisBox d}
    (hsep : ∀ v w, f₁ ((B₁ v).upper ⟨0, hd⟩) < f₂ ((B₂ w).lower ⟨0, hd⟩))
    (hB₁ : ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B₁ u).Intersects (B₁ v)))
    (hB₂ : ∀ u v : W, u ≠ v → (H.Adj u v ↔ (B₂ u).Intersects (B₂ v))) :
    ∀ x y : V ⊕ W, x ≠ y →
      ((G ⊕g H).Adj x y ↔
        (sumMapZeroBox hd f₁ f₂ hf₁.monotone hf₂.monotone B₁ B₂ x).Intersects
          (sumMapZeroBox hd f₁ f₂ hf₁.monotone hf₂.monotone B₁ B₂ y)) := by
  have hdisj : ∀ v w,
      ¬ (mapCoordZero hd f₁ hf₁.monotone (B₁ v)).Intersects
          (mapCoordZero hd f₂ hf₂.monotone (B₂ w)) := by
    intro v w hint
    have h0 := ((AxisBox.intersects_iff.mp hint) ⟨0, hd⟩).2
    change f₂ ((B₂ w).lower ⟨0, hd⟩) ≤ f₁ ((B₁ v).upper ⟨0, hd⟩) at h0
    linarith [hsep v w]
  rintro (v₁ | w₁) (v₂ | w₂) hne
  · rw [sum_adj_inl, hB₁ v₁ v₂ (fun h ↦ hne (congrArg Sum.inl h))]
    exact (mapCoordZero_intersects_iff hd hf₁ (B₁ v₁) (B₁ v₂)).symm
  · exact iff_of_false (not_adj_sum_inl_inr v₁ w₂) (hdisj v₁ w₂)
  · rw [adj_comm, AxisBox.intersects_comm]
    exact iff_of_false (not_adj_sum_inl_inr v₂ w₁) (hdisj v₂ w₁)
  · rw [sum_adj_inr, hB₂ w₁ w₂ (fun h ↦ hne (congrArg Sum.inr h))]
    exact (mapCoordZero_intersects_iff hd hf₂ (B₂ w₁) (B₂ w₂)).symm

private lemma squash_lt_squash_add_three (a b : ℝ) : squash a < squash b + 3 := by
  linarith [abs_lt.mp (abs_squash_lt_one a), abs_lt.mp (abs_squash_lt_one b)]

/-- For every ambient dimension `d ≥ 1`, the disjoint sum `G ⊕g H` of two box intersection graphs
in $\mathbb{R}^d$ is a box intersection graph in $\mathbb{R}^d$. -/
theorem IsBoxIntersectionGraph.sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (hd : 1 ≤ d) (hG : IsBoxIntersectionGraph G d) (hH : IsBoxIntersectionGraph H d) :
    IsBoxIntersectionGraph (G ⊕g H) d := by
  obtain ⟨B₁, hB₁⟩ := hG
  obtain ⟨B₂, hB₂⟩ := hH
  exact ⟨sumMapZeroBox hd squash (fun t ↦ squash t + 3) squash_strictMono.monotone
      (squash_strictMono.add_const 3).monotone B₁ B₂,
    sumMapZeroBox_adj_iff hd squash_strictMono (squash_strictMono.add_const 3)
      (fun _ _ ↦ squash_lt_squash_add_three _ _) hB₁ hB₂⟩

/-- For every ambient dimension `d ≥ 1`, the disjoint sum `G ⊕g H` of two strict box intersection
graphs in $\mathbb{R}^d$ is a strict box intersection graph in $\mathbb{R}^d$. -/
theorem IsStrictBoxIntersectionGraph.sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (hd : 1 ≤ d) (hG : IsStrictBoxIntersectionGraph G d)
    (hH : IsStrictBoxIntersectionGraph H d) :
    IsStrictBoxIntersectionGraph (G ⊕g H) d := by
  obtain ⟨B₁, hstrict₁, hB₁⟩ := hG
  obtain ⟨B₂, hstrict₂, hB₂⟩ := hH
  refine ⟨sumMapZeroBox hd squash (fun t ↦ squash t + 3) squash_strictMono.monotone
      (squash_strictMono.add_const 3).monotone B₁ B₂, ?_,
    sumMapZeroBox_adj_iff hd squash_strictMono (squash_strictMono.add_const 3)
      (fun _ _ ↦ squash_lt_squash_add_three _ _) hB₁ hB₂⟩
  rintro (v | w)
  · exact mapCoordZero_isStrict hd squash_strictMono (hstrict₁ v)
  · exact mapCoordZero_isStrict hd (squash_strictMono.add_const 3) (hstrict₂ w)

/-- For every ambient dimension `d ≥ 1`, the disjoint sum `G ⊕g H` of two finite unit box
intersection graphs in $\mathbb{R}^d$ is a unit box intersection graph in $\mathbb{R}^d$. -/
theorem IsUnitBoxIntersectionGraph.sum {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d)
    (hG : IsUnitBoxIntersectionGraph G d) (hH : IsUnitBoxIntersectionGraph H d) :
    IsUnitBoxIntersectionGraph (G ⊕g H) d := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  obtain ⟨B₁, hunit₁, hB₁⟩ := hG
  obtain ⟨B₂, hunit₂, hB₂⟩ := hH
  let i₀ : Fin d := ⟨0, hd⟩
  let c : ℝ := (∑ v : V, |(B₁ v).lower i₀|) + (∑ w : W, |(B₂ w).lower i₀|) + 2
  have hsep : ∀ (v : V) (w : W), id ((B₁ v).upper i₀) < (B₂ w).lower i₀ + c := fun v w ↦ by
    have hv := (le_abs_self ((B₁ v).lower i₀)).trans
      (Finset.single_le_sum (fun u _ ↦ abs_nonneg ((B₁ u).lower i₀)) (Finset.mem_univ v))
    have hw := (neg_le_neg
      (Finset.single_le_sum (fun u _ ↦ abs_nonneg ((B₂ u).lower i₀)) (Finset.mem_univ w))).trans
      (neg_abs_le ((B₂ w).lower i₀))
    have hupp : (B₁ v).upper i₀ = (B₁ v).lower i₀ + 1 := by linarith [hunit₁ v i₀]
    dsimp only [id, c]
    linarith
  refine ⟨sumMapZeroBox hd id (fun t ↦ t + c) monotone_id
      (strictMono_id.add_const c).monotone B₁ B₂, ?_,
    sumMapZeroBox_adj_iff hd strictMono_id (strictMono_id.add_const c) hsep hB₁ hB₂⟩
  rintro (v | w) i
  · dsimp only [sumMapZeroBox, Sum.elim_inl, mapCoordZero]
    split_ifs <;> exact hunit₁ v i
  · dsimp only [sumMapZeroBox, Sum.elim_inr, mapCoordZero]
    split_ifs <;> linarith [hunit₂ w i]

/-- Every finite edgeless graph is a closed-interval graph. -/
theorem isClosedIntervalGraph_bot {V : Type*} [Finite V] :
    IsClosedIntervalGraph (⊥ : SimpleGraph V) := by
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  rw [isClosedIntervalGraph_iff_le]
  refine ⟨fun v ↦ (e v : ℝ), fun v ↦ (e v : ℝ), fun _ ↦ le_rfl, fun u v huv ↦ ?_⟩
  simp only [bot_adj, false_iff, not_and]
  intro h1 h2
  exact huv (e.injective (Fin.ext (Nat.cast_injective (R := ℝ) (le_antisymm h1 h2))))

/-- Every complete graph is a closed-interval graph. -/
theorem isClosedIntervalGraph_top {V : Type*} :
    IsClosedIntervalGraph (⊤ : SimpleGraph V) := by
  rw [isClosedIntervalGraph_iff_le]
  exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ huv ↦ by simp [huv]⟩

/-- The disjoint sum `G ⊕g H` of two closed-interval graphs is a closed-interval graph. -/
theorem IsClosedIntervalGraph.sum {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsClosedIntervalGraph G) (hH : IsClosedIntervalGraph H) :
    IsClosedIntervalGraph (G ⊕g H) :=
  isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mpr
    ((isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mp hG).sum (by omega)
      (isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mp hH))

/-- On a finite vertex type, a simple graph is a box intersection graph in $\mathbb{R}^d$ if and
only if it is a strict box intersection graph in $\mathbb{R}^d$. -/
theorem isBoxIntersectionGraph_iff_isStrictBoxIntersectionGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} :
    IsBoxIntersectionGraph G d ↔ IsStrictBoxIntersectionGraph G d := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, IsStrictBoxIntersectionGraph.isBoxIntersectionGraph⟩
  classical
  cases nonempty_fintype V
  let S : Finset ℝ :=
    (Finset.univ.image fun p : V × Fin d ↦ (B p.1).lower p.2) ∪
      (Finset.univ.image fun p : V × Fin d ↦ (B p.1).upper p.2)
  obtain ⟨g, hg_pos, hg_le⟩ := exists_pos_le_sub_of_lt S
  have hlow : ∀ (v : V) (i : Fin d), (B v).lower i ∈ S := fun v i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (v, i)))
  have hupp : ∀ (v : V) (i : Fin d), (B v).upper i ∈ S := fun v i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (v, i)))
  let ε : ℝ := g / 3
  have hε_pos : 0 < ε := div_pos hg_pos (by norm_num)
  let B' : V → AxisBox d := fun v ↦
    { lower := WithLp.toLp 2 (fun i ↦ (B v).lower i - ε)
      upper := WithLp.toLp 2 (fun i ↦ (B v).upper i + ε)
      lower_le_upper := fun i ↦ by
        change (B v).lower i - ε ≤ (B v).upper i + ε
        linarith [(B v).lower_le_upper i, hε_pos] }
  refine ⟨B', fun v i ↦ ?_, fun u v huv ↦ ?_⟩
  · change (B v).lower i - ε < (B v).upper i + ε
    linarith [(B v).lower_le_upper i, hε_pos]
  · rw [hB u v huv, AxisBox.intersects_iff, AxisBox.intersects_iff]
    refine forall_congr' fun i ↦ ?_
    change ((B u).lower i ≤ (B v).upper i ∧ (B v).lower i ≤ (B u).upper i) ↔
      ((B u).lower i - ε ≤ (B v).upper i + ε ∧ (B v).lower i - ε ≤ (B u).upper i + ε)
    refine ⟨fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · by_contra hnot
      have hgap := hg_le _ (hlow u i) _ (hupp v i) (lt_of_not_ge hnot)
      dsimp only [ε] at h1
      linarith
    · by_contra hnot
      have hgap := hg_le _ (hlow v i) _ (hupp u i) (lt_of_not_ge hnot)
      dsimp only [ε] at h2
      linarith

/-- On a finite vertex type, a simple graph is a box intersection graph in $\mathbb{R}^d$ if and
only if it admits a **strict** box representation (every side length strictly positive). -/
theorem isBoxIntersectionGraph_iff_exists_strict {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} :
    IsBoxIntersectionGraph G d ↔
      ∃ B : V → AxisBox d,
        (∀ v, (B v).IsStrict) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) :=
  isBoxIntersectionGraph_iff_isStrictBoxIntersectionGraph

/-- On a finite vertex type, a simple graph is a closed-interval graph if and only if it is a
strict closed-interval graph. -/
theorem isClosedIntervalGraph_iff_isStrictClosedIntervalGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} : IsClosedIntervalGraph G ↔ IsStrictClosedIntervalGraph G := by
  rw [isClosedIntervalGraph_iff_isBoxIntersectionGraph_one,
    isBoxIntersectionGraph_iff_isStrictBoxIntersectionGraph,
    ← isStrictClosedIntervalGraph_iff_isStrictBoxIntersectionGraph_one]

/-- At ambient dimension `d = 0`, the two-vertex edgeless graph is not a box intersection graph in
$\mathbb{R}^0$, showing the necessity of `1 ≤ d` in disjoint-sum closure. -/
theorem not_isBoxIntersectionGraph_zero_bot_fin_two :
    ¬ IsBoxIntersectionGraph (⊥ : SimpleGraph (Fin 2)) 0 := by
  rintro ⟨B, hB⟩
  have h := (hB 0 1 (by decide)).mpr (by simp [AxisBox.intersects_iff])
  simp at h

/-- On the uncountable vertex type `ℝ`, the edgeless graph `(⊥ : SimpleGraph ℝ)` is a
one-dimensional box intersection graph via singleton boxes $[x, x]$. -/
theorem isBoxIntersectionGraph_one_bot_real :
    IsBoxIntersectionGraph (⊥ : SimpleGraph ℝ) 1 := by
  refine ⟨fun x ↦ ⟨WithLp.toLp 2 (fun _ ↦ x), WithLp.toLp 2 (fun _ ↦ x), fun _ ↦ le_rfl⟩,
    fun x y hxy ↦ ?_⟩
  simp only [bot_adj, AxisBox.intersects_iff, Fin.forall_fin_one, false_iff,
    not_and]
  intro hle1 hle2
  exact hxy (le_antisymm hle1 hle2)

/-- On the uncountable vertex type `ℝ`, the edgeless graph `(⊥ : SimpleGraph ℝ)` admits no strict
closed-interval representation, showing the necessity of `[Finite V]` in strict-box equivalence. -/
theorem not_isStrictClosedIntervalGraph_bot_real :
    ¬ IsStrictClosedIntervalGraph (⊥ : SimpleGraph ℝ) := by
  rintro ⟨l, r, hlt, hadj⟩
  have hq : ∀ x : ℝ, ∃ q : ℚ, l x < (q : ℝ) ∧ (q : ℝ) < r x := fun x ↦ exists_rat_btwn (hlt x)
  choose q hql hqr using hq
  have hq_inj : Function.Injective q := by
    intro x y hxy
    by_contra hne
    have hdisj : ¬ (Set.Icc (l x) (r x) ∩ Set.Icc (l y) (r y)).Nonempty := by
      rw [← hadj x y hne]
      simp
    apply hdisj
    refine ⟨(q x : ℝ), ⟨(hql x).le, (hqr x).le⟩, ?_⟩
    rw [hxy]
    exact ⟨(hql y).le, (hqr y).le⟩
  exact not_countable hq_inj.countable

end Closure

end PaperLib.SimpleGraph
