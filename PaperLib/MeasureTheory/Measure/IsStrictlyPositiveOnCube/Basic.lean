/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unit Hypercubes, Corner Boxes, and Strictly Positive Bounded Borel Measures

Foundational geometric and measure-theoretic API for the closed unit hypercube
$[0, 1]^d \subseteq \mathbb{R}^d$, uniform grid points, orthant partitions, inward corner boxes,
open grid boxes, strictly positive bounded Borel measures on $[0, 1]^d$ and $[0, 1]$, a uniform
positive lower bound on corner-box measures, and the restricted Lebesgue probability measures on
$[0, 1]^d$ and $[0, 1]$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.unitHypercube`, `PaperLib.MeasureTheory.gridPoint`: closed unit hypercube
  $[0, 1]^d \subseteq \mathbb{R}^d$ and uniform grid points $\beta / n$.
* `PaperLib.MeasureTheory.cubePart`, `PaperLib.MeasureTheory.cornerBox`,
  `PaperLib.MeasureTheory.openGridBox`: orthant cells $I_A$, inward closed corner boxes
  $V_{A,\eta}(\beta / n)$, and open $\eta$-grid boxes $U_\eta(\beta / n)$.
* `PaperLib.MeasureTheory.IsStrictlyPositiveOnCube`,
  `PaperLib.MeasureTheory.IsStrictlyPositiveOnUnitInterval`: finite Borel measures supported on
  $[0, 1]^d$ and $[0, 1]$ assigning positive mass to every open set meeting the unit cube or
  interval.
* `PaperLib.MeasureTheory.cubeOneEquiv`, `PaperLib.MeasureTheory.cubeOneMeasurableEquiv`: canonical
  continuous linear and Borel measurable equivalences identifying $\mathbb{R}^1$ with $\mathbb{R}$.
* `PaperLib.MeasureTheory.lebesgueCubeMeasure`, `PaperLib.MeasureTheory.lebesgueIntervalMeasure`:
  restricted Lebesgue probability measures on $[0, 1]^d$ and $[0, 1]$.

## Main results

* `PaperLib.MeasureTheory.isCompact_unitHypercube`, `PaperLib.MeasureTheory.isClosed_unitHypercube`,
  `PaperLib.MeasureTheory.measurableSet_unitHypercube`,
  `PaperLib.MeasureTheory.convex_unitHypercube`, `PaperLib.MeasureTheory.nonempty_unitHypercube`,
  `PaperLib.MeasureTheory.gridPoint_mem_unitHypercube`: compactness, closedness, measurability,
  convexity, nonemptiness, and grid-point containment in $[0, 1]^d$.
* `PaperLib.MeasureTheory.cubePart_subset_unitHypercube`,
  `PaperLib.MeasureTheory.pairwiseDisjoint_cubePart`,
  `PaperLib.MeasureTheory.iUnion_cubePart_eq_unitHypercube`,
  `PaperLib.MeasureTheory.exists_unique_mem_cubePart`: disjoint orthant partition of $[0, 1]^d$.
* `PaperLib.MeasureTheory.isClosed_cornerBox`, `PaperLib.MeasureTheory.measurableSet_cornerBox`,
  `PaperLib.MeasureTheory.cornerBox_subset_unitHypercube`, `PaperLib.MeasureTheory.cornerBox_mono`,
  `PaperLib.MeasureTheory.gridPoint_mem_cornerBox`, `PaperLib.MeasureTheory.isOpen_openGridBox`,
  `PaperLib.MeasureTheory.cornerBox_subset_openGridBox`,
  `PaperLib.MeasureTheory.cornerBox_sq_subset_openGridBox`,
  `PaperLib.MeasureTheory.gridPoint_mem_openGridBox`,
  `PaperLib.MeasureTheory.openGridBox_inter_unitHypercube_nonempty`: topological, containment, and
  nesting properties of corner boxes and open grid boxes.
* `PaperLib.MeasureTheory.instIsFiniteMeasure_of_isStrictlyPositiveOnCube`,
  `PaperLib.MeasureTheory.measure_unitHypercube_pos`,
  `PaperLib.MeasureTheory.measure_unitHypercube_ne_top`,
  `PaperLib.MeasureTheory.measure_inter_unitHypercube_eq`,
  `PaperLib.MeasureTheory.instIsFiniteMeasure_of_isStrictlyPositiveOnUnitInterval`,
  `PaperLib.MeasureTheory.measure_unitInterval_pos`,
  `PaperLib.MeasureTheory.measure_unitInterval_ne_top`,
  `PaperLib.MeasureTheory.measure_inter_unitInterval_eq`,
  `PaperLib.MeasureTheory.isStrictlyPositiveOnCube_one_iff_isStrictlyPositiveOnUnitInterval_map`,
  `PaperLib.MeasureTheory.isStrictlyPositiveOnUnitInterval_iff_isStrictlyPositiveOnCube_map`:
  basic consequences and one-dimensional pushforward equivalence for strictly positive measures.
* `PaperLib.MeasureTheory.exists_pos_le_measure_cornerBox`,
  `PaperLib.MeasureTheory.pos_sInf_measure_cornerBox`: uniform positive lower bound on corner-box
  measures over all grid points in a given orthant cell.
* `PaperLib.MeasureTheory.exists_open_box_subset_inter_unitHypercube`,
  `PaperLib.MeasureTheory.volume_open_box_pos`, `PaperLib.MeasureTheory.volume_unitHypercube`,
  `PaperLib.MeasureTheory.lebesgueCubeMeasure_unitHypercube`,
  `PaperLib.MeasureTheory.instIsProbabilityMeasure_lebesgueCubeMeasure`,
  `PaperLib.MeasureTheory.instIsStrictlyPositiveOnCube_lebesgueCubeMeasure`,
  `PaperLib.MeasureTheory.instIsProbabilityMeasure_lebesgueIntervalMeasure`,
  `PaperLib.MeasureTheory.instIsStrictlyPositiveOnUnitInterval_lebesgueIntervalMeasure`:
  strict positivity and probability instances for restricted Lebesgue measures on $[0, 1]^d$ and
  $[0, 1]$.

## References

* [P. Billingsley, *Convergence of probability measures*][billingsley1999] (1999), Wiley Series in
  Probability and Statistics, Ch. 1, Sections 1--2, doi:10.1002/9780470316962, ISBN 0-471-19745-9.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 1--3; Vol. II, Ch. 7, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Birkhäuser Advanced Texts Basler
  Lehrbücher, Ch. 1, Ch. 5 & Ch. 7, doi:10.1007/978-1-4614-6956-8, ISBN 978-1-4614-6955-1.
* Amir Ali Farzin, Yuen-Man Pun, Philipp Braun, Tyler Summers, Iman Shames, *Solving the Offline
  and Online Min-Max Problem of Non-smooth Submodular-Concave Functions: A Zeroth-Order
  Approach*, arXiv:2601.21243 (2026) (source licensed under CC BY 4.0).

## Tags

unit hypercube, corner box, strictly positive measure, Borel measure, Lebesgue measure, orthant
partition
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Unit Hypercube and Uniform Grid Points -/

section UnitHypercube

/-- The closed unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitHypercube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equation for `PaperLib.MeasureTheory.unitHypercube`. -/
lemma unitHypercube_def (d : ℕ) :
    unitHypercube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Coordinatewise membership characterization for `PaperLib.MeasureTheory.unitHypercube`. -/
@[grind =]
lemma mem_unitHypercube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHypercube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

private lemma unitHypercube_eq_preimage (d : ℕ) :
    unitHypercube d =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitHypercube_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

/-- The closed unit hypercube `[0, 1]^d` is compact. -/
theorem isCompact_unitHypercube (d : ℕ) : IsCompact (unitHypercube d) := by
  rw [unitHypercube_eq_preimage]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closed unit hypercube `[0, 1]^d` is closed. -/
theorem isClosed_unitHypercube (d : ℕ) : IsClosed (unitHypercube d) :=
  (isCompact_unitHypercube d).isClosed

/-- The closed unit hypercube `[0, 1]^d` is Borel measurable. -/
@[measurability]
theorem measurableSet_unitHypercube (d : ℕ) : MeasurableSet (unitHypercube d) :=
  (isClosed_unitHypercube d).measurableSet

/-- The closed unit hypercube `[0, 1]^d` is convex. -/
theorem convex_unitHypercube (d : ℕ) : Convex ℝ (unitHypercube d) := by
  rw [unitHypercube_eq_preimage]
  exact (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap

/-- The closed unit hypercube `[0, 1]^d` is nonempty for every dimension `d : ℕ`. -/
theorem nonempty_unitHypercube (d : ℕ) : (unitHypercube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Grid point `β / n` in `EuclideanSpace ℝ (Fin d)` associated to multi-index
`β : Fin d → Fin (n + 1)`. -/
noncomputable def gridPoint {d : ℕ} (n : ℕ) (β : Fin d → Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((β i : ℕ) : ℝ) / n

/-- Definitional equation for `PaperLib.MeasureTheory.gridPoint`. -/
lemma gridPoint_def {d : ℕ} (n : ℕ) (β : Fin d → Fin (n + 1)) :
    gridPoint n β = WithLp.toLp 2 fun i ↦ ((β i : ℕ) : ℝ) / n := by
  rfl

/-- Coordinate evaluation of `PaperLib.MeasureTheory.gridPoint`. -/
@[simp, grind =]
lemma gridPoint_apply {d : ℕ} (n : ℕ) (β : Fin d → Fin (n + 1)) (i : Fin d) :
    gridPoint n β i = ((β i : ℕ) : ℝ) / n := by
  rfl

/-- For `0 < n`, every grid point `gridPoint n β` lies in `unitHypercube d`. -/
theorem gridPoint_mem_unitHypercube {d n : ℕ} (hn : 0 < n) (β : Fin d → Fin (n + 1)) :
    gridPoint n β ∈ unitHypercube d := by
  intro i
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : ((β i : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_lt_succ (β i).isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le, (div_le_one hnpos).mpr hle⟩

end UnitHypercube

/-! ### 2. Hypercube Orthant Partition and Grid Neighborhoods -/

section OrthantPartition

/-- Orthant cell `I_A` of `unitHypercube d` indexed by `A : Finset (Fin d)`, consisting of points
with `1 / 2 ≤ x i` for `i ∈ A` and `x i < 1 / 2` for `i ∉ A`. -/
def cubePart {d : ℕ} (A : Finset (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ unitHypercube d | (∀ i ∈ A, (1 / 2 : ℝ) ≤ x i) ∧ (∀ i ∉ A, x i < 1 / 2)}

/-- Definitional equation for `PaperLib.MeasureTheory.cubePart`. -/
lemma cubePart_def {d : ℕ} (A : Finset (Fin d)) :
    cubePart A =
      {x ∈ unitHypercube d | (∀ i ∈ A, (1 / 2 : ℝ) ≤ x i) ∧ (∀ i ∉ A, x i < 1 / 2)} := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.cubePart`. -/
@[grind =]
lemma mem_cubePart_iff {d : ℕ} {A : Finset (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubePart A ↔
      x ∈ unitHypercube d ∧ (∀ i ∈ A, (1 / 2 : ℝ) ≤ x i) ∧ (∀ i ∉ A, x i < 1 / 2) := by
  rfl

/-- Every orthant cell `cubePart A` is contained in `unitHypercube d`. -/
lemma cubePart_subset_unitHypercube {d : ℕ} (A : Finset (Fin d)) :
    cubePart A ⊆ unitHypercube d := fun _ hx ↦ hx.1

/-- Distinct index subsets `A ≠ B` give disjoint orthant cells `cubePart A` and `cubePart B`. -/
theorem pairwiseDisjoint_cubePart (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Finset (Fin d))) cubePart := by
  intro A _ B _ hAB
  change Disjoint (cubePart A) (cubePart B)
  rw [Set.disjoint_left]
  intro x hxA hxB
  apply hAB
  ext i
  constructor
  · intro hiA
    by_contra hiB
    exact absurd (hxA.2.1 i hiA) (not_le_of_gt (hxB.2.2 i hiB))
  · intro hiB
    by_contra hiA
    exact absurd (hxB.2.1 i hiB) (not_le_of_gt (hxA.2.2 i hiA))

/-- The orthant cells `cubePart A` cover `unitHypercube d`. -/
theorem iUnion_cubePart_eq_unitHypercube (d : ℕ) :
    (⋃ A : Finset (Fin d), cubePart A) = unitHypercube d := by
  classical
  ext x
  simp only [Set.mem_iUnion, mem_cubePart_iff]
  constructor
  · rintro ⟨A, hx, _⟩
    exact hx
  · intro hx
    refine ⟨Finset.univ.filter (fun i : Fin d ↦ (1 / 2 : ℝ) ≤ x i), hx, ?_, ?_⟩
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi
      rw [Finset.mem_filter, not_and, not_le] at hi
      exact hi (Finset.mem_univ i)

/-- Every point of `unitHypercube d` lies in a unique orthant cell `cubePart A`. -/
theorem exists_unique_mem_cubePart {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitHypercube d) : ∃! A : Finset (Fin d), x ∈ cubePart A := by
  obtain ⟨A, hA⟩ := Set.mem_iUnion.mp ((iUnion_cubePart_eq_unitHypercube d).symm ▸ hx)
  refine ⟨A, hA, fun B hB ↦ ?_⟩
  by_contra hBA
  exact (Set.disjoint_left.mp (pairwiseDisjoint_cubePart d (Set.mem_univ B) (Set.mem_univ A) hBA))
    hB hA

/-- Inward corner box `V_{A,η}(β / n)` inside `unitHypercube d`, extending by `η` toward `0` on
coordinates `i ∈ A` and by `η` toward `1` on coordinates `i ∉ A`. -/
noncomputable def cornerBox {d : ℕ} (A : Finset (Fin d)) (η : ℝ) (n : ℕ)
    (β : Fin d → Fin (n + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Icc
    (((β i : ℕ) : ℝ) / n - if i ∈ A then η else 0)
    (((β i : ℕ) : ℝ) / n + if i ∈ A then 0 else η)}

/-- Definitional equation for `PaperLib.MeasureTheory.cornerBox`. -/
lemma cornerBox_def {d : ℕ} (A : Finset (Fin d)) (η : ℝ) (n : ℕ) (β : Fin d → Fin (n + 1)) :
    cornerBox A η n β = {t | ∀ i : Fin d, t i ∈ Set.Icc
      (((β i : ℕ) : ℝ) / n - if i ∈ A then η else 0)
      (((β i : ℕ) : ℝ) / n + if i ∈ A then 0 else η)} := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.cornerBox`. -/
@[grind =]
lemma mem_cornerBox_iff {d : ℕ} {A : Finset (Fin d)} {η : ℝ} {n : ℕ}
    {β : Fin d → Fin (n + 1)} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ cornerBox A η n β ↔ ∀ i : Fin d, t i ∈ Set.Icc
      (((β i : ℕ) : ℝ) / n - if i ∈ A then η else 0)
      (((β i : ℕ) : ℝ) / n + if i ∈ A then 0 else η) := by
  rfl

/-- Every corner box `cornerBox A η n β` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_cornerBox {d : ℕ} (A : Finset (Fin d)) (η : ℝ) (n : ℕ)
    (β : Fin d → Fin (n + 1)) : IsClosed (cornerBox A η n β) := by
  have heq : cornerBox A η n β =
      ⋂ i : Fin d, (fun t : EuclideanSpace ℝ (Fin d) ↦ t i) ⁻¹' Set.Icc
        (((β i : ℕ) : ℝ) / n - if i ∈ A then η else 0)
        (((β i : ℕ) : ℝ) / n + if i ∈ A then 0 else η) := by
    ext t
    simp [mem_cornerBox_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Every corner box `cornerBox A η n β` is Borel measurable. -/
@[measurability]
theorem measurableSet_cornerBox {d : ℕ} (A : Finset (Fin d)) (η : ℝ) (n : ℕ)
    (β : Fin d → Fin (n + 1)) : MeasurableSet (cornerBox A η n β) :=
  (isClosed_cornerBox A η n β).measurableSet

/-- When `gridPoint n β ∈ cubePart A` and `η ≤ 1 / 2`, the inward corner box
`cornerBox A η n β` is contained in `unitHypercube d`. -/
theorem cornerBox_subset_unitHypercube {d n : ℕ} {A : Finset (Fin d)} {η : ℝ}
    {β : Fin d → Fin (n + 1)} (hβ : gridPoint n β ∈ cubePart A) (hη : η ≤ 1 / 2) :
    cornerBox A η n β ⊆ unitHypercube d := by
  intro t ht i
  have hcube : ((β i : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := hβ.1 i
  have hti := ht i
  by_cases hi : i ∈ A
  · have hhalf : (1 / 2 : ℝ) ≤ ((β i : ℕ) : ℝ) / n := hβ.2.1 i hi
    simp only [hi, ↓reduceIte, add_zero, Set.mem_Icc] at hti
    exact ⟨by linarith, by linarith [hcube.2]⟩
  · have hhalf : ((β i : ℕ) : ℝ) / n < 1 / 2 := hβ.2.2 i hi
    simp only [hi, ↓reduceIte, sub_zero, Set.mem_Icc] at hti
    exact ⟨by linarith [hcube.1], by linarith⟩

/-- Corner boxes are monotone in the width parameter `η`. -/
@[gcongr]
theorem cornerBox_mono {d n : ℕ} (A : Finset (Fin d)) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (β : Fin d → Fin (n + 1)) : cornerBox A η₁ n β ⊆ cornerBox A η₂ n β := by
  intro t ht i
  have hti := ht i
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, add_zero, Set.mem_Icc] at hti ⊢
    exact ⟨by linarith, hti.2⟩
  · simp only [hi, ↓reduceIte, sub_zero, Set.mem_Icc] at hti ⊢
    exact ⟨hti.1, by linarith⟩

/-- For `0 ≤ η`, the grid point `gridPoint n β` belongs to `cornerBox A η n β`. -/
theorem gridPoint_mem_cornerBox {d n : ℕ} (A : Finset (Fin d)) {η : ℝ} (hη : 0 ≤ η)
    (β : Fin d → Fin (n + 1)) : gridPoint n β ∈ cornerBox A η n β := by
  intro i
  rw [gridPoint_apply]
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, add_zero, Set.mem_Icc]
    exact ⟨by linarith, le_rfl⟩
  · simp only [hi, ↓reduceIte, sub_zero, Set.mem_Icc]
    exact ⟨le_rfl, by linarith⟩

/-- Open `η`-box `U_η(β / n)` around `gridPoint n β` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def openGridBox {d : ℕ} (η : ℝ) (n : ℕ) (β : Fin d → Fin (n + 1)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Ioo (((β i : ℕ) : ℝ) / n - η) (((β i : ℕ) : ℝ) / n + η)}

/-- Definitional equation for `PaperLib.MeasureTheory.openGridBox`. -/
lemma openGridBox_def {d : ℕ} (η : ℝ) (n : ℕ) (β : Fin d → Fin (n + 1)) :
    openGridBox η n β = {t | ∀ i : Fin d,
      t i ∈ Set.Ioo (((β i : ℕ) : ℝ) / n - η) (((β i : ℕ) : ℝ) / n + η)} := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.openGridBox`. -/
@[grind =]
lemma mem_openGridBox_iff {d : ℕ} {η : ℝ} {n : ℕ} {β : Fin d → Fin (n + 1)}
    {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ openGridBox η n β ↔ ∀ i : Fin d,
      t i ∈ Set.Ioo (((β i : ℕ) : ℝ) / n - η) (((β i : ℕ) : ℝ) / n + η) := by
  rfl

/-- Every open grid box `openGridBox η n β` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openGridBox {d : ℕ} (η : ℝ) (n : ℕ) (β : Fin d → Fin (n + 1)) :
    IsOpen (openGridBox η n β) := by
  have heq : openGridBox η n β =
      ⋂ i : Fin d, (fun t : EuclideanSpace ℝ (Fin d) ↦ t i) ⁻¹' Set.Ioo
        (((β i : ℕ) : ℝ) / n - η) (((β i : ℕ) : ℝ) / n + η) := by
    ext t
    simp [mem_openGridBox_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- If `η₁ < η₂` and `0 < η₂`, the closed corner box `cornerBox A η₁ n β` lies inside the larger
open box `openGridBox η₂ n β`. -/
theorem cornerBox_subset_openGridBox {d n : ℕ} (A : Finset (Fin d)) {η₁ η₂ : ℝ}
    (h₁ : η₁ < η₂) (h₂ : 0 < η₂) (β : Fin d → Fin (n + 1)) :
    cornerBox A η₁ n β ⊆ openGridBox η₂ n β := by
  intro t ht i
  have hti := ht i
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, add_zero, Set.mem_Icc] at hti
    exact ⟨by linarith, by linarith⟩
  · simp only [hi, ↓reduceIte, sub_zero, Set.mem_Icc] at hti
    exact ⟨by linarith, by linarith⟩

/-- For `0 < η < 1`, the squared-radius corner box `cornerBox A (η ^ 2) n β` is contained in
`openGridBox η n β`. -/
theorem cornerBox_sq_subset_openGridBox {d n : ℕ} (A : Finset (Fin d)) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (β : Fin d → Fin (n + 1)) :
    cornerBox A (η ^ 2) n β ⊆ openGridBox η n β :=
  cornerBox_subset_openGridBox A (by nlinarith) hη₀ β

/-- For `0 < η`, `gridPoint n β` lies in `openGridBox η n β`. -/
theorem gridPoint_mem_openGridBox {d n : ℕ} {η : ℝ} (hη : 0 < η) (β : Fin d → Fin (n + 1)) :
    gridPoint n β ∈ openGridBox η n β := fun i ↦ by
  rw [gridPoint_apply]
  exact ⟨sub_lt_self _ hη, lt_add_of_pos_right _ hη⟩

/-- For `0 < η` and `0 < n`, every `openGridBox η n β` meets `unitHypercube d`. -/
theorem openGridBox_inter_unitHypercube_nonempty {d n : ℕ} {η : ℝ} (hη : 0 < η) (hn : 0 < n)
    (β : Fin d → Fin (n + 1)) : (openGridBox η n β ∩ unitHypercube d).Nonempty :=
  ⟨gridPoint n β, gridPoint_mem_openGridBox hη β, gridPoint_mem_unitHypercube hn β⟩

end OrthantPartition

/-! ### 3. Strictly Positive Bounded Borel Measures -/

section StrictlyPositiveMeasures

/-- A finite Borel measure on `EuclideanSpace ℝ (Fin d)` supported on `unitHypercube d` that
assigns positive mass to every nonempty intersection `U ∩ unitHypercube d` with `U` open. -/
class IsStrictlyPositiveOnCube (d : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- The measure `ρ` is finite. -/
  isFiniteMeasure : IsFiniteMeasure ρ
  /-- The complement of `unitHypercube d` has `ρ`-measure zero. -/
  measure_compl_unitHypercube : ρ (unitHypercube d)ᶜ = 0
  /-- Every open set meeting `unitHypercube d` has positive `ρ`-measure on the intersection. -/
  pos_of_isOpen_inter_nonempty : ∀ U : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen U → (U ∩ unitHypercube d).Nonempty → 0 < ρ (U ∩ unitHypercube d)

/-- Any strictly positive measure on `unitHypercube d` is a finite measure. -/
instance (priority := 100) instIsFiniteMeasure_of_isStrictlyPositiveOnCube {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [h : IsStrictlyPositiveOnCube d ρ] :
    IsFiniteMeasure ρ :=
  h.isFiniteMeasure

/-- A strictly positive measure on `unitHypercube d` gives `unitHypercube d` positive mass. -/
theorem measure_unitHypercube_pos {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsStrictlyPositiveOnCube d ρ] : 0 < ρ (unitHypercube d) := by
  simpa using IsStrictlyPositiveOnCube.pos_of_isOpen_inter_nonempty (d := d) (ρ := ρ) Set.univ
    isOpen_univ (by simpa using nonempty_unitHypercube d)

/-- A strictly positive measure on `unitHypercube d` gives `unitHypercube d` finite mass. -/
theorem measure_unitHypercube_ne_top {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsStrictlyPositiveOnCube d ρ] : ρ (unitHypercube d) ≠ ∞ :=
  measure_ne_top ρ (unitHypercube d)

/-- Intersecting any set with `unitHypercube d` preserves its measure under a strictly positive
measure on `unitHypercube d`. -/
theorem measure_inter_unitHypercube_eq {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsStrictlyPositiveOnCube d ρ] (s : Set (EuclideanSpace ℝ (Fin d))) :
    ρ (s ∩ unitHypercube d) = ρ s :=
  measure_inter_conull IsStrictlyPositiveOnCube.measure_compl_unitHypercube

/-- A finite Borel measure on `ℝ` supported on `[0, 1]` that assigns positive mass to every
nonempty intersection `U ∩ [0, 1]` with `U` open. -/
class IsStrictlyPositiveOnUnitInterval (ρ : Measure ℝ) : Prop where
  /-- The measure `ρ` is finite. -/
  isFiniteMeasure : IsFiniteMeasure ρ
  /-- The complement of `[0, 1]` has `ρ`-measure zero. -/
  measure_compl_Icc : ρ (Set.Icc (0 : ℝ) 1)ᶜ = 0
  /-- Every open set meeting `[0, 1]` has positive `ρ`-measure on the intersection. -/
  pos_of_isOpen_inter_nonempty : ∀ U : Set ℝ,
    IsOpen U → (U ∩ Set.Icc (0 : ℝ) 1).Nonempty → 0 < ρ (U ∩ Set.Icc (0 : ℝ) 1)

/-- Any strictly positive measure on `[0, 1]` is a finite measure. -/
instance (priority := 100) instIsFiniteMeasure_of_isStrictlyPositiveOnUnitInterval
    (ρ : Measure ℝ) [h : IsStrictlyPositiveOnUnitInterval ρ] : IsFiniteMeasure ρ :=
  h.isFiniteMeasure

/-- A strictly positive measure on `[0, 1]` gives `[0, 1]` positive mass. -/
theorem measure_unitInterval_pos (ρ : Measure ℝ) [IsStrictlyPositiveOnUnitInterval ρ] :
    0 < ρ (Set.Icc (0 : ℝ) 1) := by
  simpa using IsStrictlyPositiveOnUnitInterval.pos_of_isOpen_inter_nonempty (ρ := ρ) Set.univ
    isOpen_univ ⟨0, Set.mem_univ 0, le_rfl, zero_le_one⟩

/-- A strictly positive measure on `[0, 1]` gives `[0, 1]` finite mass. -/
theorem measure_unitInterval_ne_top (ρ : Measure ℝ) [IsStrictlyPositiveOnUnitInterval ρ] :
    ρ (Set.Icc (0 : ℝ) 1) ≠ ∞ :=
  measure_ne_top ρ (Set.Icc (0 : ℝ) 1)

/-- Intersecting any set with `[0, 1]` preserves its measure under a strictly positive measure on
`[0, 1]`. -/
theorem measure_inter_unitInterval_eq (ρ : Measure ℝ) [IsStrictlyPositiveOnUnitInterval ρ]
    (s : Set ℝ) : ρ (s ∩ Set.Icc (0 : ℝ) 1) = ρ s :=
  measure_inter_conull IsStrictlyPositiveOnUnitInterval.measure_compl_Icc

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
noncomputable def cubeOneEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- Evaluation of `PaperLib.MeasureTheory.cubeOneEquiv`. -/
@[simp, grind =]
lemma cubeOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : cubeOneEquiv x = x 0 := by
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.cubeOneEquiv.symm`. -/
@[simp, grind =]
lemma cubeOneEquiv_symm_apply (t : ℝ) :
    cubeOneEquiv.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
  rfl

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
noncomputable def cubeOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  cubeOneEquiv.toHomeomorph.toMeasurableEquiv

/-- Evaluation of `PaperLib.MeasureTheory.cubeOneMeasurableEquiv`. -/
@[simp, grind =]
lemma cubeOneMeasurableEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cubeOneMeasurableEquiv x = x 0 := by
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.cubeOneMeasurableEquiv.symm`. -/
@[simp, grind =]
lemma cubeOneMeasurableEquiv_symm_apply (t : ℝ) :
    cubeOneMeasurableEquiv.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
  rfl

/-- The preimage of `[0, 1]` under `cubeOneMeasurableEquiv` is `unitHypercube 1`. -/
lemma cubeOneMeasurableEquiv_preimage_Icc :
    cubeOneMeasurableEquiv ⁻¹' Set.Icc (0 : ℝ) 1 = unitHypercube 1 := by
  ext x
  simp only [Set.mem_preimage, cubeOneMeasurableEquiv_apply, mem_unitHypercube_iff,
    Fin.forall_fin_one]

/-- The preimage of `unitHypercube 1` under `cubeOneMeasurableEquiv.symm` is `[0, 1]`. -/
lemma cubeOneMeasurableEquiv_symm_preimage_unitHypercube :
    cubeOneMeasurableEquiv.symm ⁻¹' unitHypercube 1 = Set.Icc (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_preimage, mem_unitHypercube_iff, Fin.forall_fin_one]
  rfl

/-- A measure on `EuclideanSpace ℝ (Fin 1)` is strictly positive on `unitHypercube 1` if and only
if its pushforward along `cubeOneMeasurableEquiv` is strictly positive on `[0, 1]`. -/
theorem isStrictlyPositiveOnCube_one_iff_isStrictlyPositiveOnUnitInterval_map
    (ρ : Measure (EuclideanSpace ℝ (Fin 1))) :
    IsStrictlyPositiveOnCube 1 ρ ↔
      IsStrictlyPositiveOnUnitInterval (ρ.map cubeOneMeasurableEquiv) := by
  have he_cont : Continuous cubeOneMeasurableEquiv := cubeOneEquiv.continuous
  have hes_cont : Continuous cubeOneMeasurableEquiv.symm := cubeOneEquiv.symm.continuous
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hfin : IsFiniteMeasure ρ := h.isFiniteMeasure
      exact ⟨by
        rw [Measure.map_apply cubeOneMeasurableEquiv.measurable MeasurableSet.univ,
          Set.preimage_univ]
        exact measure_lt_top ρ Set.univ⟩
    · rw [Measure.map_apply cubeOneMeasurableEquiv.measurable measurableSet_Icc.compl,
        Set.preimage_compl, cubeOneMeasurableEquiv_preimage_Icc]
      exact h.measure_compl_unitHypercube
    · intro U hU hUne
      have hU_meas : MeasurableSet (U ∩ Set.Icc (0 : ℝ) 1) :=
        hU.measurableSet.inter measurableSet_Icc
      rw [Measure.map_apply cubeOneMeasurableEquiv.measurable hU_meas, Set.preimage_inter,
        cubeOneMeasurableEquiv_preimage_Icc]
      refine h.pos_of_isOpen_inter_nonempty (cubeOneMeasurableEquiv ⁻¹' U) (hU.preimage he_cont) ?_
      rcases hUne with ⟨t, htU, htI⟩
      refine ⟨cubeOneMeasurableEquiv.symm t, ?_, ?_⟩
      · simpa using htU
      · simpa [← cubeOneMeasurableEquiv_preimage_Icc] using htI
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hfin : IsFiniteMeasure (ρ.map cubeOneMeasurableEquiv) := h.isFiniteMeasure
      refine ⟨?_⟩
      have hU : Set.univ = cubeOneMeasurableEquiv ⁻¹' Set.univ := rfl
      rw [hU, ← Measure.map_apply cubeOneMeasurableEquiv.measurable MeasurableSet.univ]
      exact measure_lt_top (ρ.map cubeOneMeasurableEquiv) Set.univ
    · rw [← cubeOneMeasurableEquiv_preimage_Icc, ← Set.preimage_compl,
        ← Measure.map_apply cubeOneMeasurableEquiv.measurable measurableSet_Icc.compl]
      exact h.measure_compl_Icc
    · intro U hU hUne
      have hpre :
          cubeOneMeasurableEquiv ⁻¹' (cubeOneMeasurableEquiv.symm ⁻¹' U ∩ Set.Icc (0 : ℝ) 1) =
            U ∩ unitHypercube 1 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff]
        rw [cubeOneMeasurableEquiv.symm_apply_apply,
          ← Set.mem_preimage (f := cubeOneMeasurableEquiv), cubeOneMeasurableEquiv_preimage_Icc]
      rw [← hpre, ← Measure.map_apply cubeOneMeasurableEquiv.measurable
        ((hU.preimage hes_cont).measurableSet.inter measurableSet_Icc)]
      refine h.pos_of_isOpen_inter_nonempty (cubeOneMeasurableEquiv.symm ⁻¹' U)
        (hU.preimage hes_cont) ?_
      rcases hUne with ⟨x, hxU, hxI⟩
      refine ⟨cubeOneMeasurableEquiv x, ?_, ?_⟩
      · simpa only [Set.mem_preimage, cubeOneMeasurableEquiv.symm_apply_apply] using hxU
      · simpa [← cubeOneMeasurableEquiv_preimage_Icc] using hxI

/-- A measure on `ℝ` is strictly positive on `[0, 1]` if and only if its pushforward along
`cubeOneMeasurableEquiv.symm` is strictly positive on `unitHypercube 1`. -/
theorem isStrictlyPositiveOnUnitInterval_iff_isStrictlyPositiveOnCube_map (ρ : Measure ℝ) :
    IsStrictlyPositiveOnUnitInterval ρ ↔
      IsStrictlyPositiveOnCube 1 (ρ.map cubeOneMeasurableEquiv.symm) := by
  have hiff :=
    isStrictlyPositiveOnCube_one_iff_isStrictlyPositiveOnUnitInterval_map
      (ρ.map cubeOneMeasurableEquiv.symm)
  have hmap :
      (ρ.map cubeOneMeasurableEquiv.symm).map cubeOneMeasurableEquiv = ρ := by
    rw [Measure.map_map cubeOneMeasurableEquiv.measurable cubeOneMeasurableEquiv.symm.measurable]
    simp
  rw [hmap] at hiff
  exact hiff.symm

/-- Pushing forward a strictly positive measure on `unitHypercube 1` along
`cubeOneMeasurableEquiv` gives a strictly positive measure on `[0, 1]`. -/
instance instIsStrictlyPositiveOnUnitInterval_map_cubeOne
    (ρ : Measure (EuclideanSpace ℝ (Fin 1))) [h : IsStrictlyPositiveOnCube 1 ρ] :
    IsStrictlyPositiveOnUnitInterval (ρ.map cubeOneMeasurableEquiv) :=
  (isStrictlyPositiveOnCube_one_iff_isStrictlyPositiveOnUnitInterval_map ρ).mp h

/-- Pushing forward a strictly positive measure on `[0, 1]` along `cubeOneMeasurableEquiv.symm`
gives a strictly positive measure on `unitHypercube 1`. -/
instance instIsStrictlyPositiveOnCube_map_cubeOneSymm (ρ : Measure ℝ)
    [h : IsStrictlyPositiveOnUnitInterval ρ] :
    IsStrictlyPositiveOnCube 1 (ρ.map cubeOneMeasurableEquiv.symm) :=
  (isStrictlyPositiveOnUnitInterval_iff_isStrictlyPositiveOnCube_map ρ).mp h

end StrictlyPositiveMeasures

/-! ### 4. Uniform Positive Lower Bound on Corner Boxes -/

section CornerBoxLowerBound

private noncomputable def dyadicSubcube {d : ℕ} (N : ℕ) (α : Fin d → Fin N) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Icc (((α i : ℕ) : ℝ) / N) ((((α i : ℕ) + 1 : ℕ) : ℝ) / N)}

private noncomputable def openDyadicSubcube {d : ℕ} (N : ℕ) (α : Fin d → Fin N) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Ioo (((α i : ℕ) : ℝ) / N) ((((α i : ℕ) + 1 : ℕ) : ℝ) / N)}

private lemma isOpen_openDyadicSubcube {d : ℕ} (N : ℕ) (α : Fin d → Fin N) :
    IsOpen (openDyadicSubcube N α) := by
  have heq : openDyadicSubcube N α =
      ⋂ i : Fin d, (fun t : EuclideanSpace ℝ (Fin d) ↦ t i) ⁻¹'
        Set.Ioo (((α i : ℕ) : ℝ) / N) ((((α i : ℕ) + 1 : ℕ) : ℝ) / N) := by
    ext t
    simp [openDyadicSubcube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma openDyadicSubcube_subset_dyadicSubcube {d : ℕ} (N : ℕ) (α : Fin d → Fin N) :
    openDyadicSubcube N α ⊆ dyadicSubcube N α := fun _ ht i ↦
  Set.Ioo_subset_Icc_self (ht i)

private lemma openDyadicSubcube_inter_unitHypercube_nonempty {d N : ℕ} (hN : 0 < N)
    (α : Fin d → Fin N) : (openDyadicSubcube N α ∩ unitHypercube d).Nonempty := by
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (((α i : ℕ) : ℝ) + 1 / 2) / N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨m, ?_, ?_⟩
  · intro i
    simp only [m, Set.mem_Ioo, Nat.cast_add, Nat.cast_one]
    exact ⟨div_lt_div_of_pos_right (by linarith) hNpos,
      div_lt_div_of_pos_right (by linarith) hNpos⟩
  · intro i
    simp only [m, Set.mem_Icc]
    have hle : ((α i : ℕ) : ℝ) + 1 / 2 ≤ N := by
      have hlt : (α i : ℕ) + 1 ≤ N := (α i).isLt
      have hltR : ((α i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hlt
      linarith
    exact ⟨div_nonneg (by positivity) hNpos.le, (div_le_one hNpos).mpr hle⟩

private lemma exists_dyadic_subinterval {N : ℕ} (hN : 0 < N) {δ a b : ℝ}
    (hNδ : (1 : ℝ) / N < δ / 2) (ha : 0 ≤ a) (hb : b ≤ 1) (hlen : b - a = δ) :
    ∃ k : Fin N, Set.Icc ((k : ℝ) / N) ((((k : ℕ) + 1 : ℕ) : ℝ) / N) ⊆ Set.Icc a b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let k : ℕ := Nat.ceil ((N : ℝ) * a)
  have hka_le : (N : ℝ) * a ≤ k := Nat.le_ceil _
  have hka_lt : (k : ℝ) < (N : ℝ) * a + 1 := Nat.ceil_lt_add_one (mul_nonneg hNpos.le ha)
  have hk_left : a ≤ (k : ℝ) / N := (le_div_iff₀ hNpos).mpr (by linarith)
  have hk_right_lt : (((k + 1 : ℕ) : ℝ)) / N < b := by
    have hk_add : (((k + 1 : ℕ) : ℝ)) < (N : ℝ) * a + 2 := by
      push_cast
      linarith
    have h2 : (2 : ℝ) / N < δ := by
      rw [div_eq_mul_one_div]
      linarith
    calc (((k + 1 : ℕ) : ℝ)) / N < ((N : ℝ) * a + 2) / N := div_lt_div_of_pos_right hk_add hNpos
      _ = a + 2 / N := by field_simp [hNpos.ne']
      _ < a + δ := add_lt_add_right h2 a
      _ = b := by linarith
  have hk_lt_N : k < N := by
    have hk1_lt_N : (((k + 1 : ℕ) : ℝ)) < N := (div_lt_one hNpos).mp (hk_right_lt.trans_le hb)
    have hk1_nat : k + 1 < N := by exact_mod_cast hk1_lt_N
    omega
  refine ⟨⟨k, hk_lt_N⟩, fun t ht ↦ ?_⟩
  exact ⟨hk_left.trans ht.1, ht.2.trans hk_right_lt.le⟩

private lemma exists_pos_le_measure_cornerBox_le_half {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsStrictlyPositiveOnCube d ρ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (A : Finset (Fin d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (β : Fin d → Fin (n + 1)),
      gridPoint n β ∈ cubePart A → c ≤ (ρ (cornerBox A δ n β)).toReal := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ₀)
  have hNpos : 0 < N + 1 := Nat.succ_pos N
  have hN1 : (1 : ℝ) / (N + 1 : ℕ) < δ / 2 := by simpa using hN
  let M : ℕ := N + 1
  have hMpos : 0 < M := hNpos
  have hMδ : (1 : ℝ) / M < δ / 2 := hN1
  have hsub_pos : ∀ α : Fin d → Fin M, 0 < (ρ (dyadicSubcube M α)).toReal := by
    intro α
    have hpos_open : 0 < ρ (openDyadicSubcube M α ∩ unitHypercube d) :=
      IsStrictlyPositiveOnCube.pos_of_isOpen_inter_nonempty _ (isOpen_openDyadicSubcube M α)
        (openDyadicSubcube_inter_unitHypercube_nonempty hMpos α)
    have hpos : 0 < ρ (dyadicSubcube M α) :=
      hpos_open.trans_le (measure_mono (Set.inter_subset_left.trans
        (openDyadicSubcube_subset_dyadicSubcube M α)))
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top ρ _)
  let α₀ : Fin d → Fin M := fun _ ↦ ⟨0, hMpos⟩
  have huniv_ne : (Finset.univ : Finset (Fin d → Fin M)).Nonempty := ⟨α₀, Finset.mem_univ α₀⟩
  let c : ℝ := Finset.univ.inf' huniv_ne (fun α ↦ (ρ (dyadicSubcube M α)).toReal)
  refine ⟨c, (Finset.lt_inf'_iff huniv_ne).mpr fun α _ ↦ hsub_pos α, ?_⟩
  intro n β hβ
  have hcoord : ∀ i : Fin d, ∃ k : Fin M,
      Set.Icc ((k : ℝ) / M) ((((k : ℕ) + 1 : ℕ) : ℝ) / M) ⊆
        Set.Icc (((β i : ℕ) : ℝ) / n - if i ∈ A then δ else 0)
          (((β i : ℕ) : ℝ) / n + if i ∈ A then 0 else δ) := by
    intro i
    have hcube : ((β i : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := hβ.1 i
    by_cases hi : i ∈ A
    · have hhalf : (1 / 2 : ℝ) ≤ ((β i : ℕ) : ℝ) / n := hβ.2.1 i hi
      simp only [hi, ↓reduceIte, add_zero]
      exact exists_dyadic_subinterval hMpos hMδ (by linarith) hcube.2 (by ring)
    · have hhalf : ((β i : ℕ) : ℝ) / n < 1 / 2 := hβ.2.2 i hi
      simp only [hi, ↓reduceIte, sub_zero]
      exact exists_dyadic_subinterval hMpos hMδ hcube.1 (by linarith) (by ring)
  choose α hα using hcoord
  have hsub : dyadicSubcube M α ⊆ cornerBox A δ n β := fun t ht i ↦ hα i (ht i)
  have hle_c : c ≤ (ρ (dyadicSubcube M α)).toReal := Finset.inf'_le _ (Finset.mem_univ α)
  have hle_ρ : (ρ (dyadicSubcube M α)).toReal ≤ (ρ (cornerBox A δ n β)).toReal :=
    ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono hsub)
  exact hle_c.trans hle_ρ

/-- For any strictly positive bounded Borel measure `ρ` on `unitHypercube d`, any `δ > 0`, and any
orthant index `A : Finset (Fin d)`, there is a uniform positive constant `c > 0` bounding
`(ρ (cornerBox A δ n β)).toReal` from below over all `n > 0` and all grid points
`gridPoint n β ∈ cubePart A`. -/
theorem exists_pos_le_measure_cornerBox {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsStrictlyPositiveOnCube d ρ]
    {δ : ℝ} (hδ : 0 < δ) (A : Finset (Fin d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ (β : Fin d → Fin (n + 1)),
      gridPoint n β ∈ cubePart A → c ≤ (ρ (cornerBox A δ n β)).toReal := by
  let η : ℝ := min δ (1 / 2)
  have hη₀ : 0 < η := lt_min hδ (by norm_num)
  have hη₁ : η ≤ 1 / 2 := min_le_right δ (1 / 2)
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_measure_cornerBox_le_half (ρ := ρ) hη₀ hη₁ A
  refine ⟨c, hc, fun n _hn β hβ ↦ ?_⟩
  have hmono : (ρ (cornerBox A η n β)).toReal ≤ (ρ (cornerBox A δ n β)).toReal :=
    ENNReal.toReal_mono (measure_ne_top ρ _)
      (measure_mono (cornerBox_mono A (min_le_left δ (1 / 2)) β))
  exact (hbound n β hβ).trans hmono

/-- Infimum formulation of the uniform corner-box lower bound: the infimum of
`(ρ (cornerBox A δ n β)).toReal` over all `0 < n` and `gridPoint n β ∈ cubePart A` is strictly
positive. -/
theorem pos_sInf_measure_cornerBox {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsStrictlyPositiveOnCube d ρ]
    {δ : ℝ} (hδ : 0 < δ) (A : Finset (Fin d)) :
    0 < sInf ((fun p : Σ n : ℕ, Fin d → Fin (n + 1) ↦
      (ρ (cornerBox A δ p.1 p.2)).toReal) ''
        {p | 0 < p.1 ∧ gridPoint p.1 p.2 ∈ cubePart A}) := by
  classical
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_measure_cornerBox (ρ := ρ) hδ A
  let β₀ : Fin d → Fin 2 := fun i ↦ if i ∈ A then 1 else 0
  have hβ₀_mem : gridPoint 1 β₀ ∈ cubePart A := by
    refine ⟨gridPoint_mem_unitHypercube Nat.one_pos β₀, ?_, ?_⟩
    · intro i hi
      simp only [gridPoint_apply, β₀, hi, ↓reduceIte, Fin.val_one, Nat.cast_one, div_one]
      norm_num
    · intro i hi
      simp only [gridPoint_apply, β₀, hi, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_div]
      norm_num
  have hne : ((fun p : Σ n : ℕ, Fin d → Fin (n + 1) ↦
      (ρ (cornerBox A δ p.1 p.2)).toReal) ''
        {p | 0 < p.1 ∧ gridPoint p.1 p.2 ∈ cubePart A}).Nonempty :=
    ⟨_, ⟨⟨1, β₀⟩, ⟨Nat.one_pos, hβ₀_mem⟩, rfl⟩⟩
  refine lt_of_lt_of_le hc (le_csInf hne ?_)
  rintro _ ⟨⟨n, β⟩, ⟨hn, hβ⟩, rfl⟩
  exact hbound n hn β hβ

end CornerBoxLowerBound

/-! ### 5. Restricted Lebesgue Measures on `[0, 1]^d` and `[0, 1]` -/

section RestrictedLebesgue

/-- Every open set `U` meeting `unitHypercube d` contains an open axis-aligned box
`∏ i, (a i, b i) ⊆ U ∩ unitHypercube d` with `0 ≤ a i < b i ≤ 1`. -/
theorem exists_open_box_subset_inter_unitHypercube {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : (U ∩ unitHypercube d).Nonempty) :
    ∃ (a b : Fin d → ℝ), (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) ∧
      {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ∈ Set.Ioo (a i) (b i)} ⊆
        U ∩ unitHypercube d := by
  rcases hne with ⟨x, hxU, hxI⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let r : ℝ := min (ε / (2 * ((d : ℝ) + 1))) (1 / 2)
  have hr₀ : 0 < r := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hr₁ : r ≤ 1 / 2 := min_le_right _ _
  have hrε : r ≤ ε / (2 * ((d : ℝ) + 1)) := min_le_left _ _
  let a : Fin d → ℝ := fun i ↦ if x i ≤ 1 / 2 then x i else x i - r
  let b : Fin d → ℝ := fun i ↦ if x i ≤ 1 / 2 then x i + r else x i
  refine ⟨a, b, ?_, ?_⟩
  · intro i
    have hxi := hxI i
    by_cases h : x i ≤ 1 / 2
    · simp only [a, b, h, ↓reduceIte]
      exact ⟨hxi.1, by linarith, by linarith⟩
    · simp only [a, b, h, ↓reduceIte]
      exact ⟨by linarith, by linarith, hxi.2⟩
  · intro t ht
    refine ⟨hball ?_, fun i ↦ ?_⟩
    · rw [Metric.mem_ball]
      have hcoord : ∀ i : Fin d, dist (t i) (x i) ^ 2 ≤ r ^ 2 := by
        intro i
        have hti := ht i
        have hdist_lt : |t i - x i| < r := by
          by_cases h : x i ≤ 1 / 2
          · simp only [a, b, h, ↓reduceIte, Set.mem_Ioo] at hti
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · simp only [a, b, h, ↓reduceIte, Set.mem_Ioo] at hti
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [Real.dist_eq]
        exact sq_le_sq' (by linarith [abs_nonneg (t i - x i), hdist_lt]) hdist_lt.le
      have hsq : dist t x ^ 2 < ε ^ 2 := by
        rw [PiLp.dist_sq_eq_of_L2]
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hsum_le : ∑ i : Fin d, dist (t i) (x i) ^ 2 ≤ (d : ℝ) * r ^ 2 := by
          calc ∑ i : Fin d, dist (t i) (x i) ^ 2
              ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
            _ = (d : ℝ) * r ^ 2 := by simp
        have hr_sq : r ^ 2 ≤ (ε / (2 * ((d : ℝ) + 1))) ^ 2 :=
          sq_le_sq' (by linarith) hrε
        have hd_le : (d : ℝ) * (ε / (2 * ((d : ℝ) + 1))) ^ 2 ≤
            ε ^ 2 / (4 * ((d : ℝ) + 1)) := by
          have h1 : (d : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
          have h2 : (ε / (2 * ((d : ℝ) + 1))) ^ 2 = ε ^ 2 / (4 * ((d : ℝ) + 1) ^ 2) := by
            rw [div_pow, mul_pow]
            norm_num
          rw [h2]
          calc (d : ℝ) * (ε ^ 2 / (4 * ((d : ℝ) + 1) ^ 2))
              ≤ ((d : ℝ) + 1) * (ε ^ 2 / (4 * ((d : ℝ) + 1) ^ 2)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ε ^ 2 / (4 * ((d : ℝ) + 1)) := by
                field_simp [hd1.ne']
        have hden : (1 : ℝ) < 4 * ((d : ℝ) + 1) := by linarith
        have hlt_eps : ε ^ 2 / (4 * ((d : ℝ) + 1)) < ε ^ 2 :=
          div_lt_self (sq_pos_of_pos hε) hden
        exact hsum_le.trans_lt ((mul_le_mul_of_nonneg_left hr_sq (Nat.cast_nonneg d)).trans_lt
          (hd_le.trans_lt hlt_eps))
      nlinarith [dist_nonneg (x := t) (y := x)]
    · have hti := ht i
      have hxi := hxI i
      by_cases h : x i ≤ 1 / 2
      · simp only [a, b, h, ↓reduceIte, Set.mem_Ioo] at hti
        exact ⟨by linarith [hxi.1], by linarith⟩
      · simp only [a, b, h, ↓reduceIte, Set.mem_Ioo] at hti
        exact ⟨by linarith, by linarith [hxi.2]⟩

/-- Every nonempty open axis-aligned box in `EuclideanSpace ℝ (Fin d)` has positive Lebesgue
volume. -/
theorem volume_open_box_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ∈ Set.Ioo (a i) (b i)} := by
  have hpre : {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ∈ Set.Ioo (a i) (b i)} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Ioo]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne')

/-- The standard Lebesgue measure on `EuclideanSpace ℝ (Fin d)` has volume `1` on
`unitHypercube d`. -/
theorem volume_unitHypercube (d : ℕ) : volume (unitHypercube d) = 1 := by
  have hpre : unitHypercube d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext t
    simp only [mem_unitHypercube_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp

/-- Lebesgue measure restricted to the unit hypercube `unitHypercube d`. -/
noncomputable def lebesgueCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitHypercube d)

/-- Definitional equation for `PaperLib.MeasureTheory.lebesgueCubeMeasure`. -/
lemma lebesgueCubeMeasure_def (d : ℕ) :
    lebesgueCubeMeasure d = volume.restrict (unitHypercube d) := by
  rfl

/-- The restricted Lebesgue measure gives `unitHypercube d` total mass `1`. -/
theorem lebesgueCubeMeasure_unitHypercube (d : ℕ) :
    lebesgueCubeMeasure d (unitHypercube d) = 1 := by
  rw [lebesgueCubeMeasure_def, Measure.restrict_apply (measurableSet_unitHypercube d),
    Set.inter_self, volume_unitHypercube]

/-- The restricted Lebesgue measure on `unitHypercube d` is a probability measure. -/
instance instIsProbabilityMeasure_lebesgueCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (lebesgueCubeMeasure d) where
  measure_univ := by
    rw [lebesgueCubeMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      volume_unitHypercube]

/-- The restricted Lebesgue measure on `unitHypercube d` is strictly positive on
`unitHypercube d`. -/
instance instIsStrictlyPositiveOnCube_lebesgueCubeMeasure (d : ℕ) :
    IsStrictlyPositiveOnCube d (lebesgueCubeMeasure d) where
  isFiniteMeasure := inferInstance
  measure_compl_unitHypercube := by
    rw [lebesgueCubeMeasure_def, Measure.restrict_apply (measurableSet_unitHypercube d).compl,
      Set.compl_inter_self, measure_empty]
  pos_of_isOpen_inter_nonempty U hU hne := by
    obtain ⟨a, b, hab, hsub⟩ := exists_open_box_subset_inter_unitHypercube hU hne
    have hvol : 0 < volume {t : EuclideanSpace ℝ (Fin d) | ∀ i, t i ∈ Set.Ioo (a i) (b i)} :=
      volume_open_box_pos fun i ↦ (hab i).2.1
    rw [lebesgueCubeMeasure_def,
      Measure.restrict_apply (hU.measurableSet.inter (measurableSet_unitHypercube d)),
      Set.inter_assoc, Set.inter_self]
    exact hvol.trans_le (measure_mono hsub)

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ`. -/
noncomputable def lebesgueIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional equation for `PaperLib.MeasureTheory.lebesgueIntervalMeasure`. -/
lemma lebesgueIntervalMeasure_def :
    lebesgueIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- The restricted Lebesgue measure on `[0, 1]` is a probability measure. -/
instance instIsProbabilityMeasure_lebesgueIntervalMeasure :
    IsProbabilityMeasure lebesgueIntervalMeasure where
  measure_univ := by
    rw [lebesgueIntervalMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- The restricted Lebesgue measure on `[0, 1]` is strictly positive on `[0, 1]`. -/
instance instIsStrictlyPositiveOnUnitInterval_lebesgueIntervalMeasure :
    IsStrictlyPositiveOnUnitInterval lebesgueIntervalMeasure where
  isFiniteMeasure := inferInstance
  measure_compl_Icc := by
    rw [lebesgueIntervalMeasure_def, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty]
  pos_of_isOpen_inter_nonempty U hU hne := by
    rcases hne with ⟨x, hxU, hxI⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    let r : ℝ := min ε (1 / 2)
    have hr₀ : 0 < r := lt_min hε (by norm_num)
    have hr₁ : r ≤ 1 / 2 := min_le_right _ _
    have hrε : r ≤ ε := min_le_left _ _
    let a : ℝ := if x ≤ 1 / 2 then x else x - r
    let b : ℝ := if x ≤ 1 / 2 then x + r else x
    have hab : a < b := by
      by_cases h : x ≤ 1 / 2 <;> simp only [a, b, h, ↓reduceIte] <;> linarith
    have hsub : Set.Ioo a b ⊆ U ∩ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      by_cases h : x ≤ 1 / 2
      · simp only [a, b, h, ↓reduceIte, Set.mem_Ioo] at ht
        refine ⟨hball ?_, by linarith [hxI.1], by linarith⟩
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · simp only [a, b, h, ↓reduceIte, Set.mem_Ioo] at ht
        refine ⟨hball ?_, by linarith, by linarith [hxI.2]⟩
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [lebesgueIntervalMeasure_def,
      Measure.restrict_apply (hU.measurableSet.inter measurableSet_Icc),
      Set.inter_assoc, Set.inter_self]
    have hvol : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol.trans_le (measure_mono hsub)

end RestrictedLebesgue

section NonVacuityExamples

example : IsStrictlyPositiveOnCube 2 (lebesgueCubeMeasure 2) := inferInstance

example : IsStrictlyPositiveOnUnitInterval lebesgueIntervalMeasure := inferInstance

example : ¬ IsStrictlyPositiveOnCube 1 (0 : Measure (EuclideanSpace ℝ (Fin 1))) := fun h ↦
  (@measure_unitHypercube_pos 1 (0 : Measure (EuclideanSpace ℝ (Fin 1))) h).ne' rfl

example : ¬ IsStrictlyPositiveOnUnitInterval (0 : Measure ℝ) := fun h ↦
  (@measure_unitInterval_pos (0 : Measure ℝ) h).ne' rfl

end NonVacuityExamples

end PaperLib.MeasureTheory
