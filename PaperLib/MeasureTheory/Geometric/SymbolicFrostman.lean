module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.Topology.Instances.SequenceMetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weighted Symbolic Ultrametrics and Borel Frostman's Lemma on Sequence Spaces

This module develops the weighted first-difference ultrametric on symbolic sequence spaces `ℕ → A`
over a finite discrete alphabet `A` with contraction weights `r : A → ℝ` (`0 < r a < 1`),
establishes exact cylinder-ball geometry and homogeneous Hausdorff dimension scaling against
`PiNat.metricSpace`, and proves an unconditional (under standard Lean axioms) Borel Frostman's Lemma
on
`(ℕ → A, PiNat.weightedSymMetricSpace r hr0 hr1)` together with its converse Mass Distribution
Principle and weak-compactness cluster-point lemma:

1. **Word weights and weighted first-difference ultrametric** (`namespace PiNat`):
   `PiNat.wordWeight` and `PiNat.weightedSymDist`, their algebraic, `[0, 1]`-bound, ultrametric,
   and prefix-product identities, and the complete, bounded, separable ultrametric space
   `PiNat.weightedSymMetricSpace` whose topology is definitionally the product topology on `ℕ → A`.
2. **Exact cylinder-ball geometry and homogeneous dimension scaling** (`namespace PiNat`):
   exact diameters (`PiNat.diam_wordCylinder_weightedSym`, `PiNat.ediam_wordCylinder_weightedSym`),
   exact identification of word cylinders with closed balls
   (`PiNat.wordCylinder_eq_closedBall_weightedSym`) and of open/closed balls of radius `ρ > 0`
   with prefix cylinders (`PiNat.exists_wordCylinder_eq_ball_weightedSym`,
   `PiNat.exists_wordCylinder_eq_closedBall_weightedSym`), and exact Hausdorff dimension scaling
   between homogeneous weighted symbolic metrics and `PiNat.metricSpace`
   (`PiNat.weightedSymDist_const`, `PiNat.dimH_weightedSymMetricSpace_const`).
3. **Weak compactness and unconditional Borel Frostman's Lemma** (`namespace MeasureTheory`):
   Prokhorov cluster points on word cylinders
   (`MeasureTheory.exists_probabilityMeasure_clusterPt_wordCylinder`), the Mass Distribution
   Principle (`MeasureTheory.le_dimH_of_weightedSym_wordCylinder_bound`), the unconditional (under
   standard Lean axioms) Borel Frostman's Lemma
   (`MeasureTheory.exists_frostman_measure_weightedSym`), and
   concrete witnesses on `ℕ → Bool` (`PiNat.exists_ne_weightedSymDist_eq_one`,
   `MeasureTheory.dimH_univ_weightedSym_bool`).

## Main declarations

- `PiNat.wordWeight`, `PiNat.wordWeight_def`, `PiNat.wordWeight_nil`, `PiNat.wordWeight_cons`,
  `PiNat.wordWeight_singleton`, `PiNat.wordWeight_append`, `PiNat.wordWeight_const`,
  `PiNat.wordWeight_pos`, `PiNat.wordWeight_nonneg`, `PiNat.wordWeight_le_one`,
  `PiNat.wordWeight_lt_one_of_ne_nil`, `PiNat.wordWeight_le_pow_sup`,
  `PiNat.pow_inf_le_wordWeight`, `PiNat.wordWeight_prefix_eq`.
- `PiNat.weightedSymDist`, `PiNat.weightedSymDist_def`, `PiNat.weightedSymDist_self`,
  `PiNat.weightedSymDist_of_ne`, `PiNat.weightedSymDist_comm`, `PiNat.weightedSymDist_nonneg`,
  `PiNat.weightedSymDist_le_one`, `PiNat.weightedSymDist_eq_zero_iff`,
  `PiNat.weightedSymDist_ultrametric`, `PiNat.weightedSymDist_triangle`,
  `PiNat.exists_ne_weightedSymDist_eq_one`.
- `PiNat.isOpen_iff_weightedSymDist`, `PiNat.weightedSymMetricSpace`,
  `PiNat.weightedSymMetricSpace_def`, `PiNat.weightedSymMetricSpace_dist_eq`,
  `PiNat.topologicalSpace_weightedSymMetricSpace_eq`,
  `PiNat.isUltrametricDist_weightedSymMetricSpace`,
  `PiNat.completeSpace_weightedSymMetricSpace`, `PiNat.boundedSpace_weightedSymMetricSpace`,
  `PiNat.separableSpace_weightedSymMetricSpace`.
- `PiNat.diam_wordCylinder_weightedSym`, `PiNat.ediam_wordCylinder_weightedSym`,
  `PiNat.wordCylinder_eq_closedBall_weightedSym`, `PiNat.exists_wordCylinder_eq_ball_weightedSym`,
  `PiNat.exists_wordCylinder_eq_closedBall_weightedSym`, `PiNat.weightedSymDist_const`,
  `PiNat.dimH_weightedSymMetricSpace_const`.
- `MeasureTheory.exists_probabilityMeasure_clusterPt_wordCylinder`,
  `MeasureTheory.le_dimH_of_weightedSym_wordCylinder_bound`,
  `MeasureTheory.exists_frostman_measure_weightedSym`,
  `MeasureTheory.dimH_univ_weightedSym_bool`.
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal MeasureTheory

namespace PiNat

/-! ### Part 1: Word Weights and Weighted First-Difference Ultrametric -/

section WordWeight

variable {A : Type*}

/-- The multiplicative weight of a finite word `w : List A` under letter weights `r : A → ℝ`,
defined as the product of `r a` over the letters `a` of `w`. -/
def wordWeight (r : A → ℝ) (w : List A) : ℝ :=
  (w.map r).prod

/-- Definitional unfolding of `PiNat.wordWeight`. -/
theorem wordWeight_def (r : A → ℝ) (w : List A) : wordWeight r w = (w.map r).prod := rfl

@[simp, grind =]
theorem wordWeight_nil (r : A → ℝ) : wordWeight r [] = 1 := rfl

@[simp, grind =]
theorem wordWeight_cons (r : A → ℝ) (a : A) (w : List A) :
    wordWeight r (a :: w) = r a * wordWeight r w := rfl

/-- Word weight of a single-letter word `[a]` equals `r a`. -/
@[grind =]
theorem wordWeight_singleton (r : A → ℝ) (a : A) : wordWeight r [a] = r a := by
  simp [wordWeight_def]

@[simp, grind =]
theorem wordWeight_append (r : A → ℝ) (u v : List A) :
    wordWeight r (u ++ v) = wordWeight r u * wordWeight r v := by
  simp [wordWeight_def]

/-- Word weight for a constant letter weight `ρ` equals `ρ ^ w.length`. -/
@[simp]
theorem wordWeight_const (ρ : ℝ) (w : List A) :
    wordWeight (fun _ : A ↦ ρ) w = ρ ^ w.length := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [ih, pow_succ']

/-- Positivity of `PiNat.wordWeight` under strictly positive letter weights. -/
theorem wordWeight_pos {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (w : List A) : 0 < wordWeight r w := by
  induction w with
  | nil => simp
  | cons a _ ih => exact mul_pos (hr0 a) ih

/-- Nonnegativity of `PiNat.wordWeight` under nonnegative letter weights. -/
theorem wordWeight_nonneg {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (w : List A) : 0 ≤ wordWeight r w := by
  induction w with
  | nil => simp
  | cons a _ ih => exact mul_nonneg (hr0 a) ih

/-- Upper bound `wordWeight r w ≤ 1` when all letter weights lie in `[0, 1]`. -/
theorem wordWeight_le_one {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1) (w : List A) :
    wordWeight r w ≤ 1 := by
  induction w with
  | nil => simp
  | cons a w ih => simpa using mul_le_mul (hr1 a) ih (wordWeight_nonneg hr0 w) zero_le_one

/-- Strict bound `wordWeight r w < 1` for every nonempty word when all letter weights lie in
`(0, 1)`. -/
theorem wordWeight_lt_one_of_ne_nil {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {w : List A} (hw : w ≠ []) : wordWeight r w < 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    rw [wordWeight_cons]
    exact (mul_le_mul_of_nonneg_left
      (wordWeight_le_one (fun b ↦ (hr0 b).le) (fun b ↦ (hr1 b).le) w) (hr0 a).le).trans_lt
      (by simpa using hr1 a)

/-- Upper bound on `PiNat.wordWeight` by the `w.length`-th power of the maximum letter weight on a
finite nonempty alphabet. -/
theorem wordWeight_le_pow_sup [Fintype A] [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a)
    (w : List A) :
    wordWeight r w ≤ (Finset.univ.sup' Finset.univ_nonempty r) ^ w.length := by
  set R := Finset.univ.sup' Finset.univ_nonempty r
  have hR : ∀ a, r a ≤ R := fun a ↦ Finset.le_sup' r (Finset.mem_univ a)
  have hR0 : 0 ≤ R := (hr0 (Classical.arbitrary A)).trans (hR _)
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordWeight_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hR a) ih (wordWeight_nonneg hr0 w) hR0

/-- Lower bound on `PiNat.wordWeight` by the `w.length`-th power of the minimum letter weight on a
finite nonempty alphabet. -/
theorem pow_inf_le_wordWeight [Fintype A] [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a)
    (w : List A) :
    (Finset.univ.inf' Finset.univ_nonempty r) ^ w.length ≤ wordWeight r w := by
  set m := Finset.univ.inf' Finset.univ_nonempty r
  have hm : ∀ a, m ≤ r a := fun a ↦ Finset.inf'_le r (Finset.mem_univ a)
  have hm0 : 0 ≤ m := (Finset.le_inf'_iff _ _).mpr fun a _ ↦ hr0 a
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordWeight_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hm a) ih (pow_nonneg hm0 _) (hr0 a)

/-- The weight of the length-`n` prefix of `x` equals the product of `r (x i)` over `i < n`. -/
theorem wordWeight_prefix_eq (r : A → ℝ) (x : ℕ → A) (n : ℕ) :
    wordWeight r (List.ofFn (fun i : Fin n ↦ x i)) = ∏ i ∈ Finset.range n, r (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, wordWeight_append, wordWeight_singleton,
      Finset.prod_range_succ, ← ih]; rfl

private lemma prod_range_anti {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1)
    (x : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    ∏ i ∈ Finset.range n, r (x i) ≤ ∏ i ∈ Finset.range m, r (x i) := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Finset.prod_range_succ]
    exact (mul_le_mul_of_nonneg_left (hr1 _) (Finset.prod_nonneg fun _ _ ↦ hr0 _)).trans
      (by simpa using ih)

private lemma prod_range_strictAnti {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    (x : ℕ → A) {m n : ℕ} (hmn : m < n) :
    ∏ i ∈ Finset.range n, r (x i) < ∏ i ∈ Finset.range m, r (x i) :=
  (prod_range_anti (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le) x hmn).trans_lt <| by
    rw [Finset.prod_range_succ]
    simpa using mul_lt_mul_of_pos_left (hr1 (x m)) (Finset.prod_pos fun i _ ↦ hr0 (x i))

end WordWeight

section WeightedSymDist

variable {A : Type*}

/-- The weighted first-difference ultrametric distance on `ℕ → A`, equal to `0` on the diagonal
and `∏ i ∈ Finset.range (firstDiff x y), r (x i)` when `x ≠ y`. -/
noncomputable def weightedSymDist (r : A → ℝ) (x y : ℕ → A) : ℝ := by
  classical exact if x = y then 0 else ∏ i ∈ Finset.range (firstDiff x y), r (x i)

/-- Definitional unfolding of `PiNat.weightedSymDist`. -/
theorem weightedSymDist_def (r : A → ℝ) (x y : ℕ → A) :
    weightedSymDist r x y =
      by classical exact if x = y then 0 else ∏ i ∈ Finset.range (firstDiff x y), r (x i) := rfl

@[simp, grind =]
theorem weightedSymDist_self (r : A → ℝ) (x : ℕ → A) : weightedSymDist r x x = 0 := by
  classical simp [weightedSymDist_def]

/-- Evaluation of `PiNat.weightedSymDist` on distinct sequences. -/
theorem weightedSymDist_of_ne (r : A → ℝ) {x y : ℕ → A} (h : x ≠ y) :
    weightedSymDist r x y = ∏ i ∈ Finset.range (firstDiff x y), r (x i) := by
  classical simp [weightedSymDist_def, h]

/-- Symmetry of `PiNat.weightedSymDist`. -/
theorem weightedSymDist_comm (r : A → ℝ) (x y : ℕ → A) :
    weightedSymDist r x y = weightedSymDist r y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [weightedSymDist_of_ne r h, weightedSymDist_of_ne r h.symm]
    refine Finset.prod_congr (congrArg Finset.range (firstDiff_comm x y)) fun i hi ↦ ?_
    exact congrArg r (apply_eq_of_lt_firstDiff (firstDiff_comm x y ▸ Finset.mem_range.mp hi))

/-- Nonnegativity of `PiNat.weightedSymDist` under nonnegative letter weights. -/
theorem weightedSymDist_nonneg {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (x y : ℕ → A) :
    0 ≤ weightedSymDist r x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [weightedSymDist_of_ne r h]; exact Finset.prod_nonneg fun i _ ↦ hr0 (x i)

/-- Upper bound `weightedSymDist r x y ≤ 1` when letter weights lie in `[0, 1]`. -/
theorem weightedSymDist_le_one {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1)
    (x y : ℕ → A) : weightedSymDist r x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [weightedSymDist_of_ne r h, ← wordWeight_prefix_eq]; exact wordWeight_le_one hr0 hr1 _

/-- Separation property of `PiNat.weightedSymDist` under strictly positive letter weights. -/
@[simp, grind =]
theorem weightedSymDist_eq_zero_iff {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {x y : ℕ → A} :
    weightedSymDist r x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ weightedSymDist_self r x⟩
  rw [weightedSymDist_of_ne r hne] at h
  exact (Finset.prod_pos fun i _ ↦ hr0 (x i)).ne' h

/-- Strong triangle (ultrametric) inequality for `PiNat.weightedSymDist` when letter weights lie
in `[0, 1]`. -/
theorem weightedSymDist_ultrametric {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1)
    (x y z : ℕ → A) :
    weightedSymDist r x z ≤ max (weightedSymDist r x y) (weightedSymDist r y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · exact (weightedSymDist_self r x).trans_le (le_max_of_le_left (weightedSymDist_nonneg hr0 x y))
  rcases eq_or_ne x y with rfl | hxy
  · exact le_max_right _ _
  rcases eq_or_ne y z with rfl | hyz
  · exact le_max_left _ _
  rw [weightedSymDist_of_ne r hxz, weightedSymDist_of_ne r hxy, weightedSymDist_of_ne r hyz]
  rcases min_le_iff.mp (min_firstDiff_le x y z hxz) with h | h
  · exact le_max_of_le_left (prod_range_anti hr0 hr1 x h)
  · refine le_max_of_le_right ((prod_range_anti hr0 hr1 x h).trans_eq ?_)
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_yz : i < firstDiff y z := Finset.mem_range.mp hi
    rw [apply_eq_of_lt_firstDiff (hi_yz.trans_le h), apply_eq_of_lt_firstDiff hi_yz]

/-- Triangle inequality for `PiNat.weightedSymDist` when letter weights lie in `[0, 1]`. -/
theorem weightedSymDist_triangle {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1)
    (x y z : ℕ → A) :
    weightedSymDist r x z ≤ weightedSymDist r x y + weightedSymDist r y z :=
  (weightedSymDist_ultrametric hr0 hr1 x y z).trans
    (max_le_add_of_nonneg (weightedSymDist_nonneg hr0 x y) (weightedSymDist_nonneg hr0 y z))

/-- Non-vacuity witness on `ℕ → Bool` with constant weight `1 / 2`: there exist distinct sequences
at weighted symbolic distance `1`. -/
theorem exists_ne_weightedSymDist_eq_one :
    ∃ x y : ℕ → Bool, x ≠ y ∧ weightedSymDist (fun _ : Bool ↦ (1 / 2 : ℝ)) x y = 1 := by
  have hne : (fun _ : ℕ ↦ false) ≠ (fun _ : ℕ ↦ true) := fun h ↦ by simpa using congrFun h 0
  have hfd : firstDiff (fun _ : ℕ ↦ false) (fun _ : ℕ ↦ true) = 0 := by
    simpa using firstDiff_prependWord_const ([] : List Bool) Bool.false_ne_true
  exact ⟨fun _ ↦ false, fun _ ↦ true, hne, by rw [weightedSymDist_of_ne _ hne, hfd]; simp⟩

end WeightedSymDist

/-! ### Part 2: Weighted Symbolic Metric Space, Cylinder-Ball Geometry, and Scaling -/

section WeightedSymMetric

variable {A : Type*}

/-- Characterization of open sets in the product topology on `ℕ → A` (for finite discrete `A`)
via `PiNat.weightedSymDist`. -/
theorem isOpen_iff_weightedSymDist [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) (S : Set (ℕ → A)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, weightedSymDist r x y < ε → y ∈ S := by
  have _ : Fintype A := Fintype.ofFinite A
  constructor
  · intro hS x hx
    obtain ⟨v, ⟨z, m, rfl⟩, hxv, hvS⟩ :=
      (isTopologicalBasis_cylinders (fun _ ↦ A)).exists_subset_of_mem_open hx hS
    rw [← mem_cylinder_iff_eq.mp hxv] at hvS
    refine ⟨∏ i ∈ Finset.range m, r (x i), Finset.prod_pos fun i _ ↦ hr0 (x i), fun y hy ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · exact hvS (self_mem_cylinder x m)
    · rw [weightedSymDist_of_ne r hne] at hy
      have hm : m ≤ firstDiff x y := by_contra fun hlt ↦
        (prod_range_strictAnti hr0 hr1 x (Nat.lt_of_not_ge hlt)).not_gt hy
      exact hvS fun i hi ↦ (apply_eq_of_lt_firstDiff (hi.trans_le hm)).symm
  · intro h
    refine (isTopologicalBasis_cylinders (fun _ ↦ A)).isOpen_iff.mpr fun x hx ↦ ?_
    have _ : Nonempty A := ⟨x 0⟩
    obtain ⟨ε, hε, hball⟩ := h x hx
    set R := Finset.univ.sup' Finset.univ_nonempty r
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε ((Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a)
    refine ⟨cylinder x m, ⟨x, m, rfl⟩, self_mem_cylinder x m, fun y hy ↦ hball y ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · simpa using hε
    · rw [weightedSymDist_of_ne r hne]
      have hmf : m ≤ firstDiff x y := by
        rw [firstDiff_comm]; exact (mem_cylinder_iff_le_firstDiff hne.symm m).mp hy
      calc ∏ i ∈ Finset.range (firstDiff x y), r (x i)
          ≤ ∏ i ∈ Finset.range m, r (x i) :=
            prod_range_anti (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le) x hmf
        _ = wordWeight r (List.ofFn (fun i : Fin m ↦ x i)) := (wordWeight_prefix_eq r x m).symm
        _ ≤ R ^ m := by
            simpa [R] using wordWeight_le_pow_sup (fun a ↦ (hr0 a).le)
              (List.ofFn (fun i : Fin m ↦ x i))
        _ < ε := hm

/-- The weighted symbolic metric space structure on `ℕ → A` induced by `PiNat.weightedSymDist`,
with topology definitionally equal to the product topology of finite discrete `A`. Not registered
as a global instance. -/
@[instance_reducible]
noncomputable def weightedSymMetricSpace [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) : MetricSpace (ℕ → A) :=
  MetricSpace.ofDistTopology (weightedSymDist r) (weightedSymDist_self r) (weightedSymDist_comm r)
    (weightedSymDist_triangle (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le))
    (isOpen_iff_weightedSymDist hr0 hr1) (fun _ _ ↦ (weightedSymDist_eq_zero_iff hr0).mp)

/-- Definitional unfolding of `PiNat.weightedSymMetricSpace`. -/
theorem weightedSymMetricSpace_def [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) :
    weightedSymMetricSpace r hr0 hr1 =
      MetricSpace.ofDistTopology (weightedSymDist r) (weightedSymDist_self r)
        (weightedSymDist_comm r)
        (weightedSymDist_triangle (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le))
        (isOpen_iff_weightedSymDist hr0 hr1) (fun _ _ ↦ (weightedSymDist_eq_zero_iff hr0).mp) := rfl

@[simp]
theorem weightedSymMetricSpace_dist_eq [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) (x y : ℕ → A) :
    @dist (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toDist x y = weightedSymDist r x y := rfl

/-- The topology induced by `PiNat.weightedSymMetricSpace` is definitionally the product topology
on `ℕ → A`. -/
theorem topologicalSpace_weightedSymMetricSpace_eq [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) :
    (weightedSymMetricSpace r hr0 hr1).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → A)) := rfl

/-- `PiNat.weightedSymMetricSpace` is an ultrametric space. -/
theorem isUltrametricDist_weightedSymMetricSpace [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) :
    @IsUltrametricDist (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toDist :=
  @IsUltrametricDist.mk (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toDist
    (weightedSymDist_ultrametric (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le))

/-- `PiNat.weightedSymMetricSpace` is complete (since `ℕ → A` is compact for finite discrete
`A`). -/
theorem completeSpace_weightedSymMetricSpace [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) :
    @CompleteSpace (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toUniformSpace := by
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  exact completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- `PiNat.weightedSymMetricSpace` is a bounded metric space of diameter at most `1`. -/
theorem boundedSpace_weightedSymMetricSpace [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) :
    @BoundedSpace (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace.toBornology := by
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  exact Metric.boundedSpace_iff.mpr
    ⟨1, weightedSymDist_le_one (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le)⟩

/-- `PiNat.weightedSymMetricSpace` is separable. -/
theorem separableSpace_weightedSymMetricSpace [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] (r : A → ℝ) (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) :
    @TopologicalSpace.SeparableSpace (ℕ → A)
      (weightedSymMetricSpace r hr0 hr1).toUniformSpace.toTopologicalSpace :=
  inferInstance

private lemma wordWeight_eq_prod_of_mem_wordCylinder {r : A → ℝ} {w : List A} {x : ℕ → A}
    (hx : x ∈ wordCylinder w) : wordWeight r w = ∏ i ∈ Finset.range w.length, r (x i) := by
  rw [← wordWeight_prefix_eq]
  exact congrArg (wordWeight r) (List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [List.getElem_ofFn]; exact (mem_wordCylinder_iff.mp hx i hi).symm)

private lemma weightedSymDist_le_of_mem_wordCylinder {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a)
    (hr1 : ∀ a, r a ≤ 1) {w : List A} {x y : ℕ → A}
    (hx : x ∈ wordCylinder w) (hy : y ∈ wordCylinder w) :
    weightedSymDist r x y ≤ wordWeight r w := by
  rcases eq_or_ne x y with rfl | hne
  · simpa using wordWeight_nonneg hr0 w
  · rw [weightedSymDist_of_ne r hne, wordWeight_eq_prod_of_mem_wordCylinder hx]
    have hlen : w.length ≤ firstDiff x y := by
      rw [firstDiff_comm, ← mem_cylinder_iff_le_firstDiff hne.symm w.length,
        cylinder_eq_wordCylinder hx]; exact hy
    exact prod_range_anti hr0 hr1 x hlen

/-- Exact diameter of `wordCylinder w` under `PiNat.weightedSymMetricSpace` over a nontrivial
finite discrete alphabet. -/
theorem diam_wordCylinder_weightedSym [Fintype A] [Nontrivial A] [TopologicalSpace A]
    [DiscreteTopology A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) (w : List A) :
    @Metric.diam (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace (wordCylinder w) =
      wordWeight r w := by
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  have _ : BoundedSpace (ℕ → A) := boundedSpace_weightedSymMetricSpace r hr0 hr1
  refine le_antisymm (Metric.diam_le_of_forall_dist_le
    (wordWeight_nonneg (fun a ↦ (hr0 a).le) w) fun x hx y hy ↦
      weightedSymDist_le_of_mem_wordCylinder (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le) hx hy) ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  set x := prependWord w fun _ ↦ a
  set y := prependWord w fun _ ↦ b
  have hne : x ≠ y := fun h ↦ hab (by simpa [x, y] using congrFun h w.length)
  have hdist : dist x y = wordWeight r w := by
    rw [weightedSymMetricSpace_dist_eq, weightedSymDist_of_ne r hne,
      firstDiff_prependWord_const w hab,
      wordWeight_eq_prod_of_mem_wordCylinder (prependWord_mem_wordCylinder w _)]
  exact hdist ▸ Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
    (prependWord_mem_wordCylinder w _) (prependWord_mem_wordCylinder w _)

/-- Exact extended diameter of `wordCylinder w` under `PiNat.weightedSymMetricSpace` over a
nontrivial finite discrete alphabet. -/
theorem ediam_wordCylinder_weightedSym [Fintype A] [Nontrivial A] [TopologicalSpace A]
    [DiscreteTopology A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) (w : List A) :
    @Metric.ediam (ℕ → A)
        (weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace.toPseudoEMetricSpace.toEDist
        (wordCylinder w) =
      ENNReal.ofReal (wordWeight r w) := by
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  have _ : BoundedSpace (ℕ → A) := boundedSpace_weightedSymMetricSpace r hr0 hr1
  rw [← diam_wordCylinder_weightedSym hr0 hr1 w, Metric.diam,
    ENNReal.ofReal_toReal (Bornology.IsBounded.all _).ediam_ne_top]

/-- Every word cylinder `wordCylinder w` is equal to the closed ball around any of its points
`x ∈ wordCylinder w` of radius `wordWeight r w` under `PiNat.weightedSymMetricSpace`. -/
theorem wordCylinder_eq_closedBall_weightedSym [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {w : List A} {x : ℕ → A} (hx : x ∈ wordCylinder w) :
    wordCylinder w =
      @Metric.closedBall (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace x
        (wordWeight r w) := by
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  ext y
  rw [Metric.mem_closedBall, dist_comm, weightedSymMetricSpace_dist_eq]
  refine ⟨weightedSymDist_le_of_mem_wordCylinder (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le) hx,
    fun hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · exact hx
  · rw [weightedSymDist_of_ne r hne, wordWeight_eq_prod_of_mem_wordCylinder hx] at hy
    have hlen : w.length ≤ firstDiff x y := by_contra fun hlt ↦
      (prod_range_strictAnti hr0 hr1 x (Nat.lt_of_not_ge hlt)).not_ge hy
    rw [← cylinder_eq_wordCylinder hx, mem_cylinder_iff_le_firstDiff hne.symm w.length,
      firstDiff_comm]
    exact hlen

private lemma mem_prefix_wordCylinder_iff {x y : ℕ → A} {k : ℕ} (hne : x ≠ y) :
    y ∈ wordCylinder (List.ofFn (fun i : Fin k ↦ x i)) ↔ k ≤ firstDiff x y := by
  have hx : x ∈ wordCylinder (List.ofFn (fun i : Fin k ↦ x i)) :=
    mem_wordCylinder_iff.mpr fun _ _ ↦ by simp
  rw [← cylinder_eq_wordCylinder hx, List.length_ofFn, mem_cylinder_iff_le_firstDiff hne.symm k,
    firstDiff_comm]

/-- Every open ball of radius `ρ > 0` under `PiNat.weightedSymMetricSpace` is an exact prefix
word cylinder around its center whose weight is `< ρ`, while the parent prefix (when `0 < k`) has
weight `≥ ρ`. -/
theorem exists_wordCylinder_eq_ball_weightedSym [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    (x : ℕ → A) {ρ : ℝ} (hρ0 : 0 < ρ) :
    ∃ k : ℕ,
      @Metric.ball (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace x ρ =
        wordCylinder (List.ofFn (fun i : Fin k ↦ x i)) ∧
      wordWeight r (List.ofFn (fun i : Fin k ↦ x i)) < ρ ∧
      (0 < k → ρ ≤ wordWeight r (List.ofFn (fun i : Fin (k - 1) ↦ x i))) := by
  classical
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  have _ : Nonempty A := ⟨x 0⟩
  set R := Finset.univ.sup' Finset.univ_nonempty r
  have hex : ∃ n : ℕ, wordWeight r (List.ofFn (fun i : Fin n ↦ x i)) < ρ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ0 ((Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a)
    exact ⟨n, (wordWeight_le_pow_sup (fun a ↦ (hr0 a).le) _).trans_lt (by simpa [R] using hn)⟩
  let k := Nat.find hex
  have hk_lt : wordWeight r (List.ofFn (fun i : Fin k ↦ x i)) < ρ := Nat.find_spec hex
  have hk_min : ∀ j < k, ρ ≤ wordWeight r (List.ofFn (fun i : Fin j ↦ x i)) := fun j hj ↦
    not_lt.mp (Nat.find_min hex hj)
  refine ⟨k, ?_, hk_lt, fun hk0 ↦ hk_min (k - 1) (Nat.sub_lt hk0 zero_lt_one)⟩
  ext y
  rw [Metric.mem_ball, dist_comm, weightedSymMetricSpace_dist_eq]
  rcases eq_or_ne x y with rfl | hne
  · simp [hρ0, mem_wordCylinder_iff]
  · rw [mem_prefix_wordCylinder_iff hne, weightedSymDist_of_ne r hne, ← wordWeight_prefix_eq]
    refine ⟨fun hy ↦ by_contra fun hlt ↦ (hk_min _ (Nat.lt_of_not_ge hlt)).not_gt hy, fun hkf ↦ ?_⟩
    rw [wordWeight_prefix_eq]
    exact ((prod_range_anti (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le) x hkf).trans_eq
      (wordWeight_prefix_eq r x k).symm).trans_lt hk_lt

/-- Every closed ball of radius `ρ > 0` under `PiNat.weightedSymMetricSpace` is an exact prefix
word cylinder around its center whose weight is `≤ ρ`, while the parent prefix (when `0 < k`) has
weight `> ρ`. -/
theorem exists_wordCylinder_eq_closedBall_weightedSym [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    (x : ℕ → A) {ρ : ℝ} (hρ0 : 0 < ρ) :
    ∃ k : ℕ,
      @Metric.closedBall (ℕ → A) (weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace x ρ =
        wordCylinder (List.ofFn (fun i : Fin k ↦ x i)) ∧
      wordWeight r (List.ofFn (fun i : Fin k ↦ x i)) ≤ ρ ∧
      (0 < k → ρ < wordWeight r (List.ofFn (fun i : Fin (k - 1) ↦ x i))) := by
  classical
  let _ : MetricSpace (ℕ → A) := weightedSymMetricSpace r hr0 hr1
  have _ : Nonempty A := ⟨x 0⟩
  set R := Finset.univ.sup' Finset.univ_nonempty r
  have hex : ∃ n : ℕ, wordWeight r (List.ofFn (fun i : Fin n ↦ x i)) ≤ ρ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ0 ((Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a)
    exact ⟨n, (wordWeight_le_pow_sup (fun a ↦ (hr0 a).le) _).trans (by simpa [R] using hn.le)⟩
  let k := Nat.find hex
  have hk_le : wordWeight r (List.ofFn (fun i : Fin k ↦ x i)) ≤ ρ := Nat.find_spec hex
  have hk_min : ∀ j < k, ρ < wordWeight r (List.ofFn (fun i : Fin j ↦ x i)) := fun j hj ↦
    not_le.mp (Nat.find_min hex hj)
  refine ⟨k, ?_, hk_le, fun hk0 ↦ hk_min (k - 1) (Nat.sub_lt hk0 zero_lt_one)⟩
  ext y
  rw [Metric.mem_closedBall, dist_comm, weightedSymMetricSpace_dist_eq]
  rcases eq_or_ne x y with rfl | hne
  · simp [hρ0.le, mem_wordCylinder_iff]
  · rw [mem_prefix_wordCylinder_iff hne, weightedSymDist_of_ne r hne, ← wordWeight_prefix_eq]
    refine ⟨fun hy ↦ by_contra fun hlt ↦ (hk_min _ (Nat.lt_of_not_ge hlt)).not_ge hy, fun hkf ↦ ?_⟩
    rw [wordWeight_prefix_eq]
    exact ((prod_range_anti (fun a ↦ (hr0 a).le) (fun a ↦ (hr1 a).le) x hkf).trans_eq
      (wordWeight_prefix_eq r x k).symm).trans hk_le

/-- For a constant weight `ρ ∈ (0, 1)`, `PiNat.weightedSymDist (fun _ ↦ ρ)` is an exact power of
the standard dyadic distance `PiNat.metricSpace.dist` with exponent `-Real.log ρ / Real.log 2`. -/
theorem weightedSymDist_const [TopologicalSpace A] [DiscreteTopology A]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x y : ℕ → A) :
    weightedSymDist (fun _ : A ↦ ρ) x y =
      (@dist (ℕ → A) PiNat.metricSpace.toDist x y) ^ (-Real.log ρ / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < -Real.log ρ / Real.log 2 := div_pos (neg_pos.mpr (Real.log_neg hρ0 hρ1)) hlog2
  rcases eq_or_ne x y with rfl | hne
  · rw [weightedSymDist_self]
    change (0 : ℝ) = (@dist (ℕ → A) PiNat.metricSpace.toDist x x) ^ (-Real.log ρ / Real.log 2)
    rw [@dist_self (ℕ → A) PiNat.metricSpace.toPseudoMetricSpace x, Real.zero_rpow hc_pos.ne']
  · rw [weightedSymDist_of_ne _ hne, Finset.prod_const, Finset.card_range]
    have hdist : @dist (ℕ → A) PiNat.metricSpace.toDist x y = (1 / 2 : ℝ) ^ firstDiff x y :=
      dist_eq_of_ne hne
    rw [hdist, ← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_mul (by norm_num),
      mul_comm (firstDiff x y : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv,
      show -(Real.log 2) * (-Real.log ρ / Real.log 2) = Real.log ρ by field_simp [hlog2.ne'],
      Real.exp_log hρ0]

/-- Exact Hausdorff dimension scaling between the homogeneous weighted symbolic metric
`PiNat.weightedSymMetricSpace (fun _ ↦ ρ)` (`0 < ρ < 1`) and the standard dyadic metric
`PiNat.metricSpace`. -/
theorem dimH_weightedSymMetricSpace_const [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (S : Set (ℕ → A)) :
    @dimH (ℕ → A)
        (weightedSymMetricSpace (fun _ : A ↦ ρ) (fun _ ↦ hρ0) (fun _ ↦ hρ1)).toEMetricSpace S =
      ENNReal.ofReal (Real.log 2 / (-Real.log ρ)) *
        @dimH (ℕ → A) PiNat.metricSpace.toEMetricSpace S := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogρ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  let c : ℝ≥0 := ⟨-Real.log ρ / Real.log 2, (div_pos hlogρ hlog2).le⟩
  have hc_pos : (0 : ℝ≥0) < c := div_pos hlogρ hlog2
  let m₁ : MetricSpace (ℕ → A) :=
    weightedSymMetricSpace (fun _ : A ↦ ρ) (fun _ ↦ hρ0) (fun _ ↦ hρ1)
  let m₂ : MetricSpace (ℕ → A) := PiNat.metricSpace
  have hedist : ∀ x y : ℕ → A,
      @edist (ℕ → A) m₁.toEMetricSpace.toEDist x y =
        (@edist (ℕ → A) m₂.toEMetricSpace.toEDist x y) ^ (c : ℝ) := fun x y ↦ by
    have h1 : @edist (ℕ → A) m₁.toEMetricSpace.toEDist x y =
        ENNReal.ofReal (@dist (ℕ → A) m₁.toDist x y) :=
      @edist_dist (ℕ → A) m₁.toPseudoMetricSpace x y
    have h2 : @edist (ℕ → A) m₂.toEMetricSpace.toEDist x y =
        ENNReal.ofReal (@dist (ℕ → A) m₂.toDist x y) :=
      @edist_dist (ℕ → A) m₂.toPseudoMetricSpace x y
    rw [h1, h2, ENNReal.ofReal_rpow_of_nonneg
      (@dist_nonneg (ℕ → A) m₂.toPseudoMetricSpace x y) c.coe_nonneg]
    exact congrArg ENNReal.ofReal (weightedSymDist_const hρ0 hρ1 x y)
  have h12 : @HolderWith (ℕ → A) (ℕ → A) m₂.toPseudoEMetricSpace m₁.toPseudoEMetricSpace 1 c id :=
    fun x y ↦ by simp [hedist x y]
  have h21 :
      @HolderWith (ℕ → A) (ℕ → A) m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace 1 c⁻¹ id :=
    fun x y ↦ by
      simp only [id_eq, ENNReal.coe_one, one_mul, hedist x y, ← ENNReal.rpow_mul, NNReal.coe_inv]
      rw [mul_inv_cancel₀ (NNReal.coe_pos.mpr hc_pos).ne', ENNReal.rpow_one]
  have hle₁ : @dimH (ℕ → A) m₁.toEMetricSpace S ≤
      @dimH (ℕ → A) m₂.toEMetricSpace S / (c : ℝ≥0∞) := by
    simpa using @HolderWith.dimH_image_le (ℕ → A) (ℕ → A) m₂.toEMetricSpace m₁.toEMetricSpace
      1 c id h12 hc_pos S
  have hle₂ : @dimH (ℕ → A) m₂.toEMetricSpace S ≤
      @dimH (ℕ → A) m₁.toEMetricSpace S / ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simpa using @HolderWith.dimH_image_le (ℕ → A) (ℕ → A) m₁.toEMetricSpace m₂.toEMetricSpace
      1 c⁻¹ id h21 (inv_pos.mpr hc_pos) S
  have hge₁ : @dimH (ℕ → A) m₂.toEMetricSpace S / (c : ℝ≥0∞) ≤
      @dimH (ℕ → A) m₁.toEMetricSpace S := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.coe_ne_zero.mpr hc_pos.ne'))
      (Or.inl ENNReal.coe_ne_top)]
    refine hle₂.trans_eq ?_
    rw [ENNReal.coe_inv hc_pos.ne', div_eq_mul_inv, inv_inv]
  rw [le_antisymm hle₁ hge₁, div_eq_mul_inv, mul_comm, ← ENNReal.coe_inv hc_pos.ne',
    ← ENNReal.ofReal_coe_nnreal]
  congr 2
  change ((-Real.log ρ / Real.log 2)⁻¹ : ℝ) = Real.log 2 / -Real.log ρ
  rw [inv_div]

end WeightedSymMetric

end PiNat

/-! ### Part 3: Weak Compactness and Unconditional Borel Frostman's Lemma -/

namespace MeasureTheory

section WeakCompactness

private lemma exists_finiteMeasure_clusterPt_wordCylinder
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {K : Set (ℕ → A)} (hK : IsCompact K) (C : ℝ≥0) (μn : ℕ → Measure (ℕ → A))
    (hmass : ∀ n, μn n Set.univ ≤ (C : ℝ≥0∞)) (hsupp : ∀ n, μn n Kᶜ = 0) :
    ∃ μ : Measure (ℕ → A),
      IsFiniteMeasure μ ∧ μ Set.univ ≤ (C : ℝ≥0∞) ∧ μ Kᶜ = 0 ∧
      (∀ (w : List A) (c : ℝ≥0∞),
        (∀ᶠ n in Filter.atTop, μn n (PiNat.wordCylinder w) ≤ c) →
        μ (PiNat.wordCylinder w) ≤ c) ∧
      (∀ (w : List A) (c : ℝ≥0∞),
        (∀ᶠ n in Filter.atTop, c ≤ μn n (PiNat.wordCylinder w)) →
        c ≤ μ (PiNat.wordCylinder w)) := by
  let νs : ℕ → FiniteMeasure (ℕ → A) :=
    fun n ↦ ⟨μn n, ⟨(hmass n).trans_lt ENNReal.coe_lt_top⟩⟩
  have hνs_mem : ∀ n, νs n ∈ {μ : FiniteMeasure (ℕ → A) | μ.mass ≤ C ∧ μ Kᶜ = 0} := fun n ↦
    ⟨by change (μn n Set.univ).toNNReal ≤ C
        rw [← ENNReal.toNNReal_coe (r := C)]
        exact ENNReal.toNNReal_mono ENNReal.coe_ne_top (hmass n),
     by change (μn n Kᶜ).toNNReal = 0; simp [hsupp n]⟩
  obtain ⟨μ, hμ_mem, hcl⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact C hK).exists_clusterPt
      (f := Filter.map νs atTop) <| Filter.le_principal_iff.mpr
        (Filter.eventually_map.mpr (Filter.Eventually.of_forall hνs_mem))
  have _ : (𝓝 μ ⊓ Filter.map νs atTop).NeBot := hcl
  have hLim_cyl : ∀ w : List A, Tendsto (fun ν : FiniteMeasure (ℕ → A) ↦
      (ν : Measure (ℕ → A)).real (PiNat.wordCylinder w)) (𝓝 μ ⊓ Filter.map νs atTop)
      (𝓝 ((μ : Measure (ℕ → A)).real (PiNat.wordCylinder w))) := fun w ↦ by
    let g : BoundedContinuousFunction (ℕ → A) ℝ :=
      ⟨⟨Set.indicator (PiNat.wordCylinder w) 1,
          (PiNat.isClopen_wordCylinder w).continuous_indicator continuous_const⟩,
        1, fun x y ↦ by dsimp only [Set.indicator, Pi.one_apply]; split_ifs <;> norm_num⟩
    simpa [g, integral_indicator_one (PiNat.isClopen_wordCylinder w).isOpen.measurableSet] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
        (tendsto_id.mono_left (inf_le_left : 𝓝 μ ⊓ Filter.map νs atTop ≤ 𝓝 μ)) g
  have hμ_Kc : (μ : Measure (ℕ → A)) Kᶜ = 0 :=
    ((ENNReal.toNNReal_eq_zero_iff _).mp hμ_mem.2).resolve_right (measure_ne_top _ _)
  have hμ_mass : (μ : Measure (ℕ → A)) Set.univ ≤ (C : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top (μ : Measure (ℕ → A)) Set.univ)]
    exact_mod_cast hμ_mem.1
  refine ⟨(μ : Measure (ℕ → A)), inferInstance, hμ_mass, hμ_Kc, ?_, ?_⟩
  · intro w c hc
    by_cases hctop : c = ⊤
    · exact hctop ▸ le_top
    · have hev : ∀ᶠ ν : FiniteMeasure (ℕ → A) in Filter.map νs atTop,
          (ν : Measure (ℕ → A)).real (PiNat.wordCylinder w) ≤ c.toReal :=
        Filter.eventually_map.mpr <| hc.mono fun n hn ↦
          (ENNReal.toReal_le_toReal (measure_ne_top _ _) hctop).mpr hn
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal hctop]
      exact ENNReal.ofReal_le_ofReal (le_of_tendsto (hLim_cyl w) (hev.filter_mono inf_le_right))
  · intro w c hc
    obtain ⟨n₀, hn₀⟩ := hc.exists
    have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ((hmass n₀).trans_lt ENNReal.coe_lt_top).ne
      (hn₀.trans (measure_mono (Set.subset_univ _)))
    have hev : ∀ᶠ ν : FiniteMeasure (ℕ → A) in Filter.map νs atTop,
        c.toReal ≤ (ν : Measure (ℕ → A)).real (PiNat.wordCylinder w) :=
      Filter.eventually_map.mpr <| hc.mono fun n hn ↦
        (ENNReal.toReal_le_toReal hctop (measure_ne_top _ _)).mpr hn
    rw [← ENNReal.ofReal_toReal hctop, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (ge_of_tendsto (hLim_cyl w) (hev.filter_mono inf_le_right))

/-- **Weak cluster point on word cylinders**: any sequence of Borel probability measures supported
on a compact set `K ⊆ ℕ → A` (over a finite discrete alphabet `A`) admits a weak cluster point `μ`
which is a Borel probability measure supported on `K` preserving every eventual upper bound on
word cylinders. -/
theorem exists_probabilityMeasure_clusterPt_wordCylinder
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {K : Set (ℕ → A)} (hK : IsCompact K) (μn : ℕ → Measure (ℕ → A))
    (hprob : ∀ n, IsProbabilityMeasure (μn n)) (hsupp : ∀ n, μn n Kᶜ = 0) :
    ∃ μ : Measure (ℕ → A),
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ (w : List A) (c : ℝ≥0∞),
        (∀ᶠ n in Filter.atTop, μn n (PiNat.wordCylinder w) ≤ c) →
        μ (PiNat.wordCylinder w) ≤ c := by
  obtain ⟨μ, _, hle1, hμ_Kc, hupper, hlower⟩ :=
    exists_finiteMeasure_clusterPt_wordCylinder hK 1 μn
      (fun n ↦ by simp [(hprob n).measure_univ]) hsupp
  have hge1 : 1 ≤ μ Set.univ := by
    simpa [PiNat.wordCylinder_nil] using hlower [] 1 (Filter.Eventually.of_forall fun n ↦ by
      simp [PiNat.wordCylinder_nil, (hprob n).measure_univ])
  exact ⟨μ, ⟨le_antisymm (by simpa using hle1) hge1⟩, hμ_Kc, hupper⟩

end WeakCompactness

/-! ### Part 4: Weighted Cylinder Net Content, Capacitability, and Borel Frostman's Lemma -/

section WeightedFrostman

private noncomputable def weightedCylWeight {A : Type*} (r : A → ℝ) (α : ℝ) (w : List A) : ℝ≥0∞ :=
  ENNReal.ofReal (PiNat.wordWeight r w ^ α)

private noncomputable def weightedCylinderNetContent {A : Type*} (r : A → ℝ) (α : ℝ)
    (S : Set (ℕ → A)) : ℝ≥0∞ :=
  ⨅ (C : Set (List A)) (_ : S ⊆ ⋃ w ∈ C, PiNat.wordCylinder w),
    ∑' w : C, weightedCylWeight r α w.val

private lemma weightedCylinderNetContent_mono {A : Type*} {r : A → ℝ} {α : ℝ}
    {S T : Set (ℕ → A)} (h : S ⊆ T) :
    weightedCylinderNetContent r α S ≤ weightedCylinderNetContent r α T :=
  le_iInf₂ fun C hC ↦ iInf₂_le C (h.trans hC)

private lemma weightedCylinderNetContent_ne_top {A : Type*} (r : A → ℝ) (α : ℝ)
    (S : Set (ℕ → A)) : weightedCylinderNetContent r α S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((iInf₂_le ({[]} : Set (List A)) (by simp [PiNat.wordCylinder_nil])).trans
      (by simp [weightedCylWeight]))

private lemma tsum_coe_finset {ι : Type*} (F : Finset ι) (f : ι → ℝ≥0∞) :
    (∑' x : (F : Set ι), f x.val) = ∑ x ∈ F, f x := by
  rw [tsum_subtype, tsum_eq_sum (s := F) (fun _ hx ↦ Set.indicator_of_notMem hx _)]
  exact Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem hx _

private lemma wordCylinder_disjoint_or_subset {A : Type*} [Nonempty A] (u v : List A) :
    Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) ∨
      PiNat.wordCylinder u ⊆ PiNat.wordCylinder v ∨
      PiNat.wordCylinder v ⊆ PiNat.wordCylinder u := by
  by_cases h : u <+: v ∨ v <+: u
  · exact h.elim (fun h ↦ .inr (.inr h.wordCylinder_subset))
      (fun h ↦ .inr (.inl h.wordCylinder_subset))
  · exact .inl (PiNat.disjoint_wordCylinder_iff.mpr h)

private lemma hausdorffMeasure_eq_zero_of_weightedCylinderNetContent_eq_zero
    {A : Type*} [Fintype A] [Nontrivial A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {E : Set (ℕ → A)} {α : ℝ} (hα : 0 < α)
    (hc : weightedCylinderNetContent r α E = 0) :
    @Measure.hausdorffMeasure (ℕ → A)
        (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace _ _ α E = 0 := by
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace r hr0 hr1
  set R := Finset.univ.sup' Finset.univ_nonempty r
  have hR0 : 0 < R := (hr0 (Classical.arbitrary A)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  have hR1 : R < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
  have hcov : ∀ n : ℕ, ∃ C : Set (List A), E ⊆ ⋃ w ∈ C, PiNat.wordCylinder w ∧
      ∑' w : C, weightedCylWeight r α w.val < ENNReal.ofReal ((R ^ n) ^ α) := fun n ↦ by
    have hlt : weightedCylinderNetContent r α E < ENNReal.ofReal ((R ^ n) ^ α) :=
      hc ▸ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (pow_pos hR0 n) α)
    rcases iInf_lt_iff.mp hlt with ⟨C, hlt⟩
    rcases iInf_lt_iff.mp hlt with ⟨hsub, hsum⟩
    exact ⟨C, hsub, hsum⟩
  choose C hC_cov hC_sum using hcov
  have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (R ^ n)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1)
  have hdiam : ∀ n : ℕ, ∀ w : C n,
      Metric.ediam (PiNat.wordCylinder w.val) ≤ ENNReal.ofReal (R ^ n) := fun n w ↦ by
    have h2 : PiNat.wordWeight r w.val ^ α < (R ^ n) ^ α :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (pow_pos hR0 n) α)).mp
        ((le_tsum (fun u : C n ↦ weightedCylWeight r α u.val) w).trans_lt (hC_sum n))
    rw [PiNat.ediam_wordCylinder_weightedSym hr0 hr1 w.val]
    refine ENNReal.ofReal_le_ofReal (by_contra fun hlt ↦ ?_)
    exact h2.not_ge (Real.rpow_le_rpow (pow_pos hR0 n).le (lt_of_not_ge hlt).le hα.le)
  have hE_cov : ∀ n : ℕ, E ⊆ ⋃ w : C n, PiNat.wordCylinder w.val := fun n x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hC_cov n hx) with ⟨w, hw, hxw⟩
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hxw⟩
  have hle := Measure.hausdorffMeasure_le_liminf_tsum α E _ hr_tend
    (fun n (w : C n) ↦ PiNat.wordCylinder w.val) (Eventually.of_forall hdiam)
    (Eventually.of_forall hE_cov)
  have hsum_le : ∀ n : ℕ, (∑' w : C n, Metric.ediam (PiNat.wordCylinder w.val) ^ α) ≤
      ENNReal.ofReal ((R ^ n) ^ α) := fun n ↦ by
    have hpt : ∀ w : C n, Metric.ediam (PiNat.wordCylinder w.val) ^ α =
        weightedCylWeight r α w.val := fun w ↦ by
      rw [PiNat.ediam_wordCylinder_weightedSym hr0 hr1 w.val,
        ENNReal.ofReal_rpow_of_pos (PiNat.wordWeight_pos hr0 w.val)]; rfl
    simp_rw [hpt]; exact (hC_sum n).le
  have hlim0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((R ^ n) ^ α)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ ENNReal.ofReal ((R ^ n) ^ α)) =
        fun n ↦ (ENNReal.ofReal (R ^ n)) ^ α from
          funext fun n ↦ (ENNReal.ofReal_rpow_of_pos (pow_pos hR0 n)).symm,
      ← ENNReal.zero_rpow_of_pos hα]
    exact (ENNReal.continuous_rpow_const.tendsto 0).comp hr_tend
  exact nonpos_iff_eq_zero.mp
    (hle.trans ((liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq hlim0.liminf_eq))

private lemma weightedCylinderNetContent_iUnion_monotone {A : Type*} [Nontrivial A]
    (r : A → ℝ) (α : ℝ) {S : ℕ → Set (ℕ → A)} (hmono : Monotone S) :
    weightedCylinderNetContent r α (⋃ n, S n) = ⨆ n, weightedCylinderNetContent r α (S n) := by
  classical
  refine le_antisymm ?_ (iSup_le fun n ↦ weightedCylinderNetContent_mono (Set.subset_iUnion S n))
  let L : ℝ≥0∞ := ⨆ n, weightedCylinderNetContent r α (S n)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℕ → ℝ≥0∞ := fun n ↦ (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 2)
  have hδ_sum : ∑' n : ℕ, δ n = (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
    have h1 : ∀ n, δ n = ((ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := fun n ↦ by
      dsimp only [δ]; rw [pow_add, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n), mul_assoc]
    simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [sq, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hcov : ∀ n, ∃ C : Set (List A), S n ⊆ ⋃ w ∈ C, PiNat.wordCylinder w ∧
      ∑' w : C, weightedCylWeight r α w.val ≤ weightedCylinderNetContent r α (S n) + δ n :=
    fun n ↦ by
      have hδne : δ n ≠ 0 :=
        mul_ne_zero (ENNReal.coe_ne_zero.mpr hε.ne') (pow_ne_zero _ (by simp))
      have hlt := ENNReal.lt_add_right (weightedCylinderNetContent_ne_top r α (S n)) hδne
      rcases iInf_lt_iff.mp hlt with ⟨C, hlt⟩
      rcases iInf_lt_iff.mp hlt with ⟨hsub, hsum⟩
      exact ⟨C, hsub, hsum.le⟩
  choose C hC_cov hC_cost using hcov
  let U : Set (List A) := ⋃ n, C n
  let M : Set (List A) :=
    {w ∈ U | ∀ u ∈ U, PiNat.wordCylinder w ⊆ PiNat.wordCylinder u → u = w}
  have hM_max : ∀ u ∈ U, ∃ w ∈ M, PiNat.wordCylinder u ⊆ PiNat.wordCylinder w := fun u hu ↦ by
    have hex : ∃ k, ∃ w ∈ U, w.length = k ∧ PiNat.wordCylinder u ⊆ PiNat.wordCylinder w :=
      ⟨u.length, u, hu, rfl, subset_rfl⟩
    obtain ⟨w, hwU, hwlen, huw⟩ := Nat.find_spec hex
    refine ⟨w, ⟨hwU, fun v hvU hwv ↦ List.IsPrefix.eq_of_length
      (PiNat.wordCylinder_subset_wordCylinder_iff.mp hwv) (le_antisymm
        (PiNat.wordCylinder_subset_wordCylinder_iff.mp hwv).length_le
        (hwlen ▸ Nat.find_min' hex ⟨v, hvU, rfl, huw.trans hwv⟩))⟩, huw⟩
  have hM_cov : (⋃ n, S n) ⊆ ⋃ w ∈ M, PiNat.wordCylinder w := fun ω hω ↦ by
    rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
    rcases Set.mem_iUnion₂.mp (hC_cov n hn) with ⟨u, hu, hωu⟩
    obtain ⟨w, hwM, huw⟩ := hM_max u (Set.mem_iUnion.mpr ⟨n, hu⟩)
    exact Set.mem_biUnion hwM (huw hωu)
  have hM_disj : Set.PairwiseDisjoint M PiNat.wordCylinder := fun w₁ hw₁ w₂ hw₂ hne ↦ by
    rcases wordCylinder_disjoint_or_subset w₁ w₂ with h | h | h
    exacts [h, absurd (hw₁.2 w₂ hw₂.1 h).symm hne, absurd (hw₂.2 w₁ hw₁.1 h) hne]
  refine (iInf₂_le M hM_cov).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F_sub ↦ ?_
  let F : Finset (List A) := F_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hFM : (F : Set (List A)) ⊆ M := fun _ hw ↦ by
    rcases Finset.mem_map.mp hw with ⟨⟨_, hwM⟩, _, rfl⟩; exact hwM
  let idx : List A → ℕ := fun w ↦ if h : w ∈ U then (Set.mem_iUnion.mp h).choose else 0
  have hidx : ∀ w ∈ F, w ∈ C (idx w) := fun w hw ↦ by
    have hU : w ∈ U := (hFM hw).1; simpa [idx, hU] using (Set.mem_iUnion.mp hU).choose_spec
  let N : ℕ := F.sup idx
  let Fn : ℕ → Finset (List A) := fun n ↦ F.filter (fun w ↦ idx w = n)
  let Dn : ℕ → Set (List A) :=
    fun n ↦ {u ∈ C N | ∃ w ∈ Fn n, PiNat.wordCylinder u ⊆ PiNat.wordCylinder w}
  have hFn_cost : ∀ n ≤ N, (∑ w ∈ Fn n, weightedCylWeight r α w) ≤
      (∑' u : Dn n, weightedCylWeight r α u.val) + δ n := fun n hnN ↦ by
    let R : Set (List A) := C n \ (Fn n : Set (List A))
    let C' : Set (List A) := R ∪ Dn n
    have hC'_cov : S n ⊆ ⋃ v ∈ C', PiNat.wordCylinder v := fun ω hω ↦ by
      rcases Set.mem_iUnion₂.mp (hC_cov n hω) with ⟨v, hvCn, hωv⟩
      by_cases hvFn : v ∈ Fn n
      · rcases Set.mem_iUnion₂.mp (hC_cov N (hmono hnN hω)) with ⟨u, huCN, hωu⟩
        have huv : PiNat.wordCylinder u ⊆ PiNat.wordCylinder v := by
          rcases wordCylinder_disjoint_or_subset u v with h | h | h
          · exact absurd hωv (Set.disjoint_left.mp h hωu)
          · exact h
          · rw [(hFM (Finset.mem_filter.mp hvFn).1).2 u (Set.mem_iUnion.mpr ⟨N, huCN⟩) h]
        exact Set.mem_biUnion (Or.inr ⟨huCN, v, hvFn, huv⟩) hωu
      · exact Set.mem_biUnion (Or.inl ⟨hvCn, hvFn⟩) hωv
    have hsplit : (∑' w : C n, weightedCylWeight r α w.val) =
        (∑' w : R, weightedCylWeight r α w.val) + (∑ w ∈ Fn n, weightedCylWeight r α w) := by
      rw [← tsum_coe_finset (Fn n) (weightedCylWeight r α),
        ← CompleteLattice.summable.tsum_union_of_disjoint disjoint_sdiff_self_left
          CompleteLattice.summable, Set.sdiff_union_of_subset fun w hw ↦ by
            have hwf := Finset.mem_filter.mp hw; exact hwf.2 ▸ hidx w hwf.1]
    have hC'_le : (∑' v : C', weightedCylWeight r α v.val) ≤
        (∑' v : R, weightedCylWeight r α v.val) + (∑' u : Dn n, weightedCylWeight r α u.val) := by
      rw [show C' = R ∪ (Dn n \ R) from Set.union_sdiff_self.symm,
        CompleteLattice.summable.tsum_union_of_disjoint disjoint_sdiff_self_right
          CompleteLattice.summable]
      exact add_le_add le_rfl (tsum_mono_subtype (weightedCylWeight r α) Set.sdiff_subset)
    have hfin : (∑' w : R, weightedCylWeight r α w.val) ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
        ⟨weightedCylinderNetContent_ne_top r α (S n),
          ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (by simp))⟩)
        (hC_cost n)) (le_self_add.trans_eq hsplit.symm)
    refine (ENNReal.add_le_add_iff_left hfin).mp ?_
    rw [← add_assoc]
    exact hsplit.symm.le.trans <| (hC_cost n).trans <|
      (add_le_add_left (iInf₂_le C' hC'_cov) _).trans (add_le_add_left hC'_le _)
  have hDn_disj : Pairwise (Function.onFun Disjoint fun n : Finset.range (N + 1) ↦ Dn n.val) := by
    intro ⟨n₁, _⟩ ⟨n₂, _⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro u ⟨_, w₁, hw₁, hu₁⟩ ⟨_, w₂, hw₂, hu₂⟩
    obtain ⟨ω, hω⟩ := PiNat.wordCylinder_nonempty u
    have heq : w₁ = w₂ := by_contra fun hne_w ↦
      Set.disjoint_left.mp (hM_disj (hFM (Finset.mem_filter.mp hw₁).1)
        (hFM (Finset.mem_filter.mp hw₂).1) hne_w) (hu₁ hω) (hu₂ hω)
    subst heq
    exact hne (Subtype.ext ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2))
  have hDn_sum : (∑ n ∈ Finset.range (N + 1), ∑' u : Dn n, weightedCylWeight r α u.val) ≤
      ∑' u : C N, weightedCylWeight r α u.val := by
    rw [← Finset.sum_coe_sort (Finset.range (N + 1)), ← tsum_fintype (L := .unconditional _),
      ← tsum_iUnion_eq_tsum (weightedCylWeight r α) (fun n : Finset.range (N + 1) ↦ Dn n.val)
        hDn_disj]
    exact tsum_mono_subtype (weightedCylWeight r α) fun _ hu ↦
      let ⟨_, hu'⟩ := Set.mem_iUnion.mp hu; hu'.1
  have hF_part : (∑ w ∈ F_sub, weightedCylWeight r α w.val) =
      ∑ n ∈ Finset.range (N + 1), ∑ w ∈ Fn n, weightedCylWeight r α w := by
    rw [show (∑ w ∈ F_sub, weightedCylWeight r α w.val) = ∑ w ∈ F, weightedCylWeight r α w by
      simp [F]]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hw))) _).symm
  calc ∑ w ∈ F_sub, weightedCylWeight r α w.val
      ≤ (∑ n ∈ Finset.range (N + 1), ∑' u : Dn n, weightedCylWeight r α u.val) +
          ∑ n ∈ Finset.range (N + 1), δ n := by
        rw [hF_part, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun n hn ↦
          hFn_cost n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    _ ≤ (∑' u : C N, weightedCylWeight r α u.val) + ∑' n : ℕ, δ n :=
        add_le_add hDn_sum (sum_le_tsum _)
    _ ≤ (L + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
        rw [hδ_sum]
        exact add_le_add ((hC_cost N).trans (add_le_add
          (le_iSup (fun n ↦ weightedCylinderNetContent r α (S n)) N)
          ((le_tsum δ N).trans_eq hδ_sum))) le_rfl
    _ = L + (ε : ℝ≥0∞) := by
        rw [add_assoc, ← mul_two, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private lemma weightedCylinderNetContent_iInter_compact
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (r : A → ℝ) (α : ℝ) {K : ℕ → Set (ℕ → A)}
    (hanti : Antitone K) (hcomp : ∀ n, IsCompact (K n)) :
    weightedCylinderNetContent r α (⋂ n, K n) = ⨅ n, weightedCylinderNetContent r α (K n) := by
  refine le_antisymm (le_iInf fun n ↦ weightedCylinderNetContent_mono (Set.iInter_subset K n))
    (le_iInf₂ fun C hC ↦ ?_)
  let U : Set (ℕ → A) := ⋃ w ∈ C, PiNat.wordCylinder w
  have hex : ∃ N, K N ⊆ U := by
    by_contra hall; push Not at hall
    have hc' : ∀ n, IsCompact (K n ∩ Uᶜ) := fun n ↦
      (hcomp n).inter_right
        (isOpen_biUnion fun w _ ↦ (PiNat.isClopen_wordCylinder w).isOpen).isClosed_compl
    obtain ⟨ω, hω⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ K n ∩ Uᶜ) (fun n ↦ Set.inter_subset_inter_left _ (hanti (Nat.le_succ n)))
      (fun n ↦ Set.sdiff_eq _ _ ▸ Set.sdiff_nonempty.mpr (hall n)) (hc' 0)
      fun n ↦ (hc' n).isClosed
    exact (Set.mem_iInter.mp hω 0).2
      (hC (Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hω n).1))
  obtain ⟨N, hN⟩ := hex
  exact (iInf_le _ N).trans (iInf₂_le C hN)

private lemma exists_compact_subset_of_measurableSet_weightedSym
    {A : Type*} [Finite A] [Nontrivial A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {r : A → ℝ} {α : ℝ} {E : Set (ℕ → A)}
    (hE : MeasurableSet E) {t : ℝ≥0∞} (ht : t < weightedCylinderNetContent r α E) :
    ∃ K : Set (ℕ → A), IsCompact K ∧ K ⊆ E ∧ t ≤ weightedCylinderNetContent r α K := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  have _ : PolishSpace A := by
    let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    exact ((continuous_of_discreteTopology (f := fun a : A ↦ (e a : ℕ))).isClosedEmbedding
      (Fin.val_injective.comp e.injective)).polishSpace
  have hE_ne : E ≠ ∅ := fun h0 ↦ not_lt_zero
    ((nonpos_iff_eq_zero.mp ((iInf₂_le (∅ : Set (List A)) (by simp)).trans (by simp)) :
      weightedCylinderNetContent r α ∅ = 0) ▸ h0 ▸ ht)
  rcases analyticSet_iff_exists_polishSpace_range.mp hE.analyticSet with
    ⟨β, _, _, g, hg_cont, hg_range⟩
  have _ : Nonempty β := not_isEmpty_iff.mp fun _ ↦
    hE_ne (hg_range.symm.trans (Set.range_eq_empty g))
  obtain ⟨p, hp_cont, hp_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → (ℕ → A) := g ∘ p
  have hf_range : Set.range f = E := by
    rw [Set.range_comp, hp_surj.range_eq, Set.image_univ, hg_range]
  let B : List ℕ → Set (ℕ → ℕ) := fun l ↦ {x | ∀ i : Fin l.length, x i.val ≤ l[i.val]}
  have hstep : ∀ l : List ℕ, t < weightedCylinderNetContent r α (f '' B l) →
      ∃ m : ℕ, t < weightedCylinderNetContent r α (f '' B (l ++ [m])) := fun l hl ↦ by
    have hmono : Monotone (fun m : ℕ ↦ f '' B (l ++ [m])) := fun m₁ m₂ hm ↦
      Set.image_mono fun x hx i ↦ by
        by_cases hi : i.val < l.length
        · simpa [List.getElem_append_left hi] using hx ⟨i.val, lt_of_lt_of_le hi (by simp)⟩
        · have heq : i.val = l.length := by have := i.isLt; simp at this; omega
          have h1 := hx ⟨l.length, by simp⟩
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at h1
          simpa [heq] using h1.trans hm
    have hunion : f '' B l = ⋃ m : ℕ, f '' B (l ++ [m]) := by
      rw [← Set.image_iUnion]; congr 1; ext x; simp only [Set.mem_iUnion, B, mem_ofPred_eq]
      refine ⟨fun hx ↦ ⟨x l.length, fun i ↦ ?_⟩, fun ⟨_, hm⟩ i ↦ by
        simpa [List.getElem_append_left i.isLt] using hm ⟨i.val, lt_of_lt_of_le i.isLt (by simp)⟩⟩
      by_cases hi : i.val < l.length
      · rw [List.getElem_append_left hi]; exact hx ⟨i.val, hi⟩
      · simp [show i.val = l.length by have := i.isLt; simp at this; omega]
    rwa [hunion, weightedCylinderNetContent_iUnion_monotone r α hmono, lt_iSup_iff] at hl
  let build : (n : ℕ) →
      {l : List ℕ // l.length = n ∧ t < weightedCylinderNetContent r α (f '' B l)} :=
    Nat.rec ⟨[], rfl, by rwa [show B [] = Set.univ by ext; simp [B], Set.image_univ, hf_range]⟩
      fun _ prev ↦ ⟨prev.val ++ [(hstep prev.val prev.property.2).choose],
        by simp [prev.property.1],
        (hstep prev.val prev.property.2).choose_spec⟩
  have hbuild_pre : ∀ n m, n ≤ m → (build n).val <+: (build m).val := fun n m hnm ↦ by
    induction hnm with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (List.prefix_append _ _)
  let k : ℕ → ℕ := fun i ↦
    (build (i + 1)).val[i]'(by rw [(build (i + 1)).property.1]; exact Nat.lt_succ_self i)
  have hbuild_get : ∀ n (i : Fin (build n).val.length), (build n).val[i.val] = k i.val :=
    fun n i ↦ by
    obtain ⟨t', ht'⟩ := hbuild_pre (i.val + 1) n (by have := (build n).property.1; omega)
    have hi' : i.val < (build (i.val + 1)).val.length := by
      rw [(build (i.val + 1)).property.1]; omega
    simpa [k, ht'] using List.getElem_append_left (bs := t') (h := hi')
      (h' := lt_of_lt_of_le hi' (by simp))
  let K : ℕ → Set (ℕ → A) := fun n ↦ closure (f '' B (build n).val)
  have hK_anti : Antitone K := fun n m hnm ↦ by
    obtain ⟨t', ht'⟩ := hbuild_pre n m hnm
    refine closure_mono (Set.image_mono fun x hx i ↦ ?_)
    simpa [← ht', List.getElem_append_left i.isLt] using
      hx ⟨i.val, by rw [← ht']; exact lt_of_lt_of_le i.isLt (by simp)⟩
  refine ⟨⋂ n, K n, (isClosed_iInter fun _ ↦ isClosed_closure).isCompact, ?_, ?_⟩
  · intro y hy; rw [← hf_range]
    have happrox : ∀ n : ℕ, ∃ x ∈ B (build n).val, ∀ i < n, f x i = y i := fun n ↦ by
      let w : List A := List.ofFn (fun i : Fin n ↦ y i.val)
      have hyw : y ∈ PiNat.wordCylinder w := PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by simp [w]
      obtain ⟨_, hz_cyl, ⟨x, hxS, rfl⟩⟩ := mem_closure_iff.mp (Set.mem_iInter.mp hy n)
        (PiNat.wordCylinder w) (PiNat.isClopen_wordCylinder w).isOpen hyw
      exact ⟨x, hxS, fun i hi ↦ by
        have hEq := PiNat.mem_wordCylinder_iff.mp hz_cyl i (by simpa [w] using hi)
        simpa [w, List.getElem_ofFn] using hEq⟩
    choose x hxS hfx using happrox
    let x' : ℕ → (ℕ → ℕ) := fun n i ↦ if i < n then x n i else 0
    have hx'_mem : ∀ n, x' n ∈ Set.pi Set.univ fun i ↦ Set.Iic (k i) := fun n i _ ↦ by
      dsimp only [x', Set.mem_Iic]; split_ifs with hi
      · have hi' : i < (build n).val.length := by rw [(build n).property.1]; exact hi
        simpa [hbuild_get n ⟨i, hi'⟩] using hxS n ⟨i, hi'⟩
      · exact Nat.zero_le _
    obtain ⟨x0, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_univ_pi fun i ↦ (Set.finite_Iic (k i)).isCompact).tendsto_subseq hx'_mem
    have hgt : ∀ i m, i + 1 ≤ m → i < φ m := fun i m hm ↦
      lt_of_lt_of_le (Nat.lt_succ_self i) (hm.trans (hφ_mono.id_le m))
    have hx_tend : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 x0) := tendsto_pi_nhds.mpr fun i ↦
      ((tendsto_pi_nhds.mp hφ_tend) i).congr' <|
        (Filter.eventually_ge_atTop (i + 1)).mono fun m hm ↦ by simp [x', hgt i m hm]
    have hfx_tend : Tendsto (fun m ↦ f (x (φ m))) atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i ↦
      tendsto_const_nhds.congr' <|
        (Filter.eventually_ge_atTop (i + 1)).mono fun m hm ↦ (hfx (φ m) i (hgt i m hm)).symm
    exact ⟨x0, tendsto_nhds_unique (((hg_cont.comp hp_cont).tendsto x0).comp hx_tend) hfx_tend⟩
  · rw [weightedCylinderNetContent_iInter_compact r α hK_anti
      (fun _ ↦ isClosed_closure.isCompact)]
    exact le_iInf fun n ↦
      (build n).property.2.le.trans (weightedCylinderNetContent_mono subset_closure)

private lemma ennreal_min_one_div_mul {b c : ℝ≥0∞} (hb : b ≠ ⊤) :
    min 1 (c / b) * b = min b c := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · by_cases hcb : c ≤ b
    · have h1 : c / b ≤ 1 := (ENNReal.div_le_iff hb0 hb).mpr (by simpa using hcb)
      rw [min_eq_right h1, ENNReal.div_mul_cancel hb0 hb, min_eq_right hcb]
    · push Not at hcb
      have h1 : 1 ≤ c / b :=
        (ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hb)).mpr (by simpa using hcb.le)
      rw [min_eq_left h1, one_mul, min_eq_left hcb.le]

private noncomputable def weightedFrostmanApprox {A : Type*} [Fintype A] [MeasurableSpace A]
    (r : A → ℝ) (α : ℝ) (K : Set (ℕ → A)) : ℕ → List A → Measure (ℕ → A)
  | 0, w => by
      classical exact if h : (PiNat.wordCylinder w ∩ K).Nonempty then
        weightedCylWeight r α w • Measure.dirac h.choose else 0
  | d + 1, w =>
      let ν : Measure (ℕ → A) := Measure.sum fun a : A ↦ weightedFrostmanApprox r α K d (w ++ [a])
      min 1 (weightedCylWeight r α w / ν Set.univ) • ν

private lemma weightedFrostmanApprox_support {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (r : A → ℝ) (α : ℝ) (K : Set (ℕ → A)) (d : ℕ) (w : List A) :
    weightedFrostmanApprox r α K d w (PiNat.wordCylinder w ∩ K)ᶜ = 0 := by
  induction d generalizing w with
  | zero =>
    unfold weightedFrostmanApprox
    split_ifs with hne
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_of_notMem (not_not.mpr hne.choose_spec), mul_zero]
    · simp
  | succ d ih =>
    unfold weightedFrostmanApprox
    have hchild : ∀ a : A,
        weightedFrostmanApprox r α K d (w ++ [a]) (PiNat.wordCylinder w ∩ K)ᶜ = 0 := fun a ↦
      measure_mono_null (Set.compl_subset_compl.mpr (Set.inter_subset_inter_left K
        (List.prefix_append w [a]).wordCylinder_subset)) (ih (w ++ [a]))
    rw [smul_apply, smul_eq_mul,
      Measure.sum_apply_of_countable _ (PiNat.wordCylinder w ∩ K)ᶜ,
      tsum_congr hchild, tsum_zero, mul_zero]

private lemma weightedFrostmanApprox_univ_le {A : Type*} [Fintype A] [MeasurableSpace A]
    (r : A → ℝ) (α : ℝ) (K : Set (ℕ → A)) (d : ℕ) (w : List A) :
    weightedFrostmanApprox r α K d w Set.univ ≤ weightedCylWeight r α w := by
  induction d generalizing w with
  | zero =>
    unfold weightedFrostmanApprox
    split_ifs
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    · simp
  | succ d ih =>
    unfold weightedFrostmanApprox
    set ν : Measure (ℕ → A) := Measure.sum fun a : A ↦ weightedFrostmanApprox r α K d (w ++ [a])
    have hν_nt : ν Set.univ ≠ ⊤ := by
      rw [Measure.sum_apply_of_countable, tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun a _ ↦
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ih (w ++ [a]))
    change min 1 (weightedCylWeight r α w / ν Set.univ) * ν Set.univ ≤ weightedCylWeight r α w
    rw [ennreal_min_one_div_mul hν_nt]; exact min_le_right _ _

private lemma disjoint_wordCylinder_append_of_ne {A : Type*} (w : List A) {a b : A} (hab : a ≠ b) :
    Disjoint (PiNat.wordCylinder (w ++ [a])) (PiNat.wordCylinder (w ++ [b])) := by
  refine Set.disjoint_left.mpr fun x ha hb ↦ hab ?_
  have ea := PiNat.mem_wordCylinder_iff.mp ha w.length (by simp)
  have eb := PiNat.mem_wordCylinder_iff.mp hb w.length (by simp)
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at ea eb
  exact ea.symm.trans eb

private lemma weightedFrostmanApprox_le_cylWeight {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (r : A → ℝ) (α : ℝ) (K : Set (ℕ → A)) :
    ∀ (d : ℕ) (w u : List A), w <+: u → u.length ≤ w.length + d →
      weightedFrostmanApprox r α K d w (PiNat.wordCylinder u) ≤ weightedCylWeight r α u
  | 0, w, u, hpre, hlen => by
    have heq : u = w := (List.IsPrefix.eq_of_length hpre (le_antisymm hpre.length_le hlen)).symm
    subst heq
    exact (measure_mono (Set.subset_univ _)).trans (weightedFrostmanApprox_univ_le r α K 0 u)
  | d + 1, w, u, hpre, hlen => by
    by_cases hlen_eq : u.length = w.length
    · have heq : u = w := (List.IsPrefix.eq_of_length hpre hlen_eq.symm).symm
      subst heq
      exact (measure_mono (Set.subset_univ _)).trans
        (weightedFrostmanApprox_univ_le r α K (d + 1) u)
    · rcases hpre with ⟨t, ht⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht; exact absurd (congrArg List.length ht).symm hlen_eq
      | cons b t' =>
        have hpre' : (w ++ [b]) <+: u := ⟨t', by simpa using ht⟩
        have hother : ∀ a : A, a ≠ b →
            weightedFrostmanApprox r α K d (w ++ [a]) (PiNat.wordCylinder u) = 0 := fun a hab ↦ by
          have hdisj := disjoint_wordCylinder_append_of_ne w hab
          have hsub : PiNat.wordCylinder u ⊆ (PiNat.wordCylinder (w ++ [a]) ∩ K)ᶜ :=
            fun ω hω ⟨h1, _⟩ ↦ Set.disjoint_left.mp hdisj h1 (hpre'.wordCylinder_subset hω)
          exact measure_mono_null hsub (weightedFrostmanApprox_support r α K d (w ++ [a]))
        unfold weightedFrostmanApprox
        set ν : Measure (ℕ → A) :=
          Measure.sum fun a : A ↦ weightedFrostmanApprox r α K d (w ++ [a])
        calc (min 1 (weightedCylWeight r α w / ν Set.univ) • ν) (PiNat.wordCylinder u)
            ≤ 1 * ν (PiNat.wordCylinder u) := mul_le_mul_left (min_le_left _ _) _
          _ = weightedFrostmanApprox r α K d (w ++ [b]) (PiNat.wordCylinder u) := by
              rw [one_mul, Measure.sum_apply_of_countable, tsum_fintype]
              exact Finset.sum_eq_single b (fun a _ hab ↦ hother a hab)
                (fun hb ↦ absurd (Finset.mem_univ b) hb)
          _ ≤ weightedCylWeight r α u :=
              weightedFrostmanApprox_le_cylWeight r α K d (w ++ [b]) u hpre' (by simp; omega)

private lemma exists_finset_cover_weightedFrostmanApprox {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] (r : A → ℝ) (α : ℝ) (K : Set (ℕ → A)) (d : ℕ) (w : List A) :
    ∃ F : Finset (List A), (∀ v ∈ F, w <+: v) ∧
      PiNat.wordCylinder w ∩ K ⊆ ⋃ v ∈ F, PiNat.wordCylinder v ∧
      (∑ v ∈ F, weightedCylWeight r α v) = weightedFrostmanApprox r α K d w Set.univ := by
  classical
  induction d generalizing w with
  | zero =>
    unfold weightedFrostmanApprox
    split_ifs with hne
    · exact ⟨{w}, by simp, by simp, by simp⟩
    · exact ⟨∅, by simp, by simp [Set.not_nonempty_iff_eq_empty.mp hne], by simp⟩
  | succ d ih =>
    unfold weightedFrostmanApprox
    set ν : Measure (ℕ → A) := Measure.sum fun a : A ↦ weightedFrostmanApprox r α K d (w ++ [a])
    have hν_nt : ν Set.univ ≠ ⊤ := by
      rw [Measure.sum_apply_of_countable, tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun a _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (weightedFrostmanApprox_univ_le r α K d (w ++ [a]))
    rw [show (min 1 (weightedCylWeight r α w / ν Set.univ) • ν) Set.univ =
        min (ν Set.univ) (weightedCylWeight r α w) from ennreal_min_one_div_mul hν_nt]
    by_cases hle : weightedCylWeight r α w ≤ ν Set.univ
    · rw [min_eq_right hle]; exact ⟨{w}, by simp, by simp, by simp⟩
    · rw [min_eq_left (le_of_not_ge hle)]
      choose Fa hFa_pre hFa_cov hFa_sum using fun a : A ↦ ih (w ++ [a])
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset A) : Set A) Fa :=
        fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          let ⟨ω, hω⟩ := PiNat.wordCylinder_nonempty v
          Set.disjoint_left.mp (disjoint_wordCylinder_append_of_ne w hne)
            ((hFa_pre a₁ v hv₁).wordCylinder_subset hω)
            ((hFa_pre a₂ v hv₂).wordCylinder_subset hω)
      refine ⟨Finset.univ.biUnion Fa, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨a, _, hva⟩
        exact (List.prefix_append w [a]).trans (hFa_pre a v hva)
      · intro ω ⟨hωw, hωK⟩
        rw [← PiNat.iUnion_wordCylinder_append_singleton w] at hωw
        rcases Set.mem_iUnion.mp hωw with ⟨a, hωa⟩
        rcases Set.mem_iUnion₂.mp (hFa_cov a ⟨hωa, hωK⟩) with ⟨v, hva, hωv⟩
        exact Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hva⟩) hωv
      · rw [Finset.sum_biUnion hdisj]; simp_rw [hFa_sum]
        rw [Measure.sum_apply_of_countable, tsum_fintype]

private lemma exists_frostman_measure_compact_weightedSym
    {A : Type*} [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {r : A → ℝ} {α : ℝ} {K : Set (ℕ → A)}
    (hK : IsCompact K) (hK_pos : 0 < weightedCylinderNetContent r α K) :
    ∃ μ : Measure (ℕ → A),
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧
      ∀ w : List A, μ (PiNat.wordCylinder w) ≤ weightedCylWeight r α w := by
  have _ : Fintype A := Fintype.ofFinite A
  let μn : ℕ → Measure (ℕ → A) := fun n ↦ weightedFrostmanApprox r α K n []
  have hμn_le1 : ∀ n, μn n Set.univ ≤ 1 := fun n ↦
    (weightedFrostmanApprox_univ_le r α K n []).trans_eq (by simp [weightedCylWeight])
  have hμn_supp : ∀ n, μn n Kᶜ = 0 := fun n ↦ by
    simpa [μn, PiNat.wordCylinder_nil] using weightedFrostmanApprox_support r α K n []
  obtain ⟨μ, hfin, _, hμ_Kc, hupper, hlower⟩ :=
    exists_finiteMeasure_clusterPt_wordCylinder hK 1 μn hμn_le1 hμn_supp
  have hμ_cyl : ∀ w : List A, μ (PiNat.wordCylinder w) ≤ weightedCylWeight r α w := fun w ↦
    hupper w (weightedCylWeight r α w) <| (Filter.eventually_ge_atTop w.length).mono fun n hn ↦
      weightedFrostmanApprox_le_cylWeight r α K n [] w List.nil_prefix (by simpa using hn)
  have hμ_univ : weightedCylinderNetContent r α K ≤ μ Set.univ := by
    simpa [PiNat.wordCylinder_nil] using
      hlower [] (weightedCylinderNetContent r α K) <| Filter.Eventually.of_forall fun n ↦ by
        obtain ⟨F, _, hF_cov, hF_sum⟩ := exists_finset_cover_weightedFrostmanApprox r α K n []
        rw [PiNat.wordCylinder_nil, Set.univ_inter] at hF_cov
        rw [PiNat.wordCylinder_nil]
        exact (iInf₂_le (F : Set (List A)) (by simpa using hF_cov)).trans
          (by rw [tsum_coe_finset, hF_sum])
  have hμK_pos : 0 < μ K := hK_pos.trans_le (hμ_univ.trans_eq (by
    rw [← measure_add_measure_compl hK.isClosed.measurableSet, hμ_Kc, add_zero]))
  exact ⟨μ, hfin, hμ_Kc, hμK_pos, hμ_cyl⟩

/-- **Mass Distribution Principle on weighted symbolic spaces**: if `μ` is a Borel measure on
`ℕ → A` satisfying `μ (wordCylinder w) ≤ ENNReal.ofReal (wordWeight r w ^ α)` for every word `w`
with `α > 0` and `0 < μ E`, then `ENNReal.ofReal α ≤ dimH E` in the weighted symbolic ultrametric
`PiNat.weightedSymMetricSpace r hr0 hr1`. -/
theorem le_dimH_of_weightedSym_wordCylinder_bound
    {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {E : Set (ℕ → A)} {α : ℝ} (hα : 0 < α) {μ : Measure (ℕ → A)}
    (hcyl : ∀ w : List A, μ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (PiNat.wordWeight r w ^ α))
    (hpos : 0 < μ E) :
    ENNReal.ofReal α ≤
      @dimH (ℕ → A) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace E := by
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace r hr0 hr1
  have hle : μ ≤ μH[α] := by
    refine Measure.le_hausdorffMeasure α μ 1 zero_lt_one fun s hs ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · by_cases hd0 : Metric.ediam s = 0
      · have _ : Nonempty A := ⟨x 0⟩
        set R := Finset.univ.sup' Finset.univ_nonempty r
        have hR0 : 0 < R := (hr0 (x 0)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
        have hR1 : R < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
        have hsing : μ {x} = 0 := by
          rw [← nonpos_iff_eq_zero]
          have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((R ^ n) ^ α)) atTop (𝓝 0) := by
            rw [← ENNReal.ofReal_zero]
            refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
            rw [← Real.zero_rpow hα.ne']
            exact ((Real.continuous_rpow_const hα.le).tendsto 0).comp
              (tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1)
          refine ge_of_tendsto' hlim fun n ↦ ?_
          let w : List A := List.ofFn (fun i : Fin n ↦ x i)
          have hxw : x ∈ PiNat.wordCylinder w :=
            PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by simp [w]
          calc μ {x} ≤ μ (PiNat.wordCylinder w) := measure_mono (Set.singleton_subset_iff.mpr hxw)
            _ ≤ ENNReal.ofReal (PiNat.wordWeight r w ^ α) := hcyl w
            _ ≤ ENNReal.ofReal ((R ^ n) ^ α) := ENNReal.ofReal_le_ofReal <|
                Real.rpow_le_rpow (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) w)
                  (by simpa [w, R] using PiNat.wordWeight_le_pow_sup (fun a ↦ (hr0 a).le) w) hα.le
        exact (measure_mono_null (fun y hy ↦ edist_eq_zero.mp (le_antisymm
          ((Metric.edist_le_ediam_of_mem hy hx).trans_eq hd0) zero_le)) hsing).le.trans zero_le
      · have hd_nt : Metric.ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
        let ρ : ℝ := (Metric.ediam s).toReal
        have hρ0 : 0 < ρ := ENNReal.toReal_pos hd0 hd_nt
        obtain ⟨k, hball, hw_le, _⟩ :=
          PiNat.exists_wordCylinder_eq_closedBall_weightedSym hr0 hr1 x hρ0
        have hs_sub : s ⊆ Metric.closedBall x ρ := fun y hy ↦ by
          rw [Metric.mem_closedBall, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
          exact ENNReal.toReal_mono hd_nt (Metric.edist_le_ediam_of_mem hy hx)
        calc μ s ≤ μ (PiNat.wordCylinder (List.ofFn (fun i : Fin k ↦ x i))) := by
              rw [← hball]; exact measure_mono hs_sub
          _ ≤ ENNReal.ofReal (PiNat.wordWeight r (List.ofFn (fun i : Fin k ↦ x i)) ^ α) := hcyl _
          _ ≤ ENNReal.ofReal (ρ ^ α) := ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) hw_le hα.le)
          _ = Metric.ediam s ^ α := by
              rw [← ENNReal.ofReal_rpow_of_pos hρ0, ENNReal.ofReal_toReal hd_nt]
  let d : ℝ≥0 := ⟨α, hα.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hα.le]
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := d) (hpos.trans_le (hle E)).ne'

/-- **Unconditional Borel Frostman's Lemma on weighted symbolic spaces**: for any finite nontrivial
discrete alphabet `A`, contraction weights `r : A → ℝ` with `0 < r a < 1`, Borel set
`E : Set (ℕ → A)`, and `α > 0` with `ENNReal.ofReal α < dimH E` in the weighted symbolic
ultrametric `PiNat.weightedSymMetricSpace r hr0 hr1`, there exists a finite Borel measure `μ`
supported on `E` with `0 < μ E` satisfying the unit-constant `α`-dimensional Frostman bound on
every word cylinder, open ball, and closed ball. -/
theorem exists_frostman_measure_weightedSym
    {A : Type*} [Fintype A] [Nontrivial A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {E : Set (ℕ → A)} (hE : MeasurableSet E) {α : ℝ} (hα : 0 < α)
    (hα_lt : ENNReal.ofReal α <
      @dimH (ℕ → A) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace E) :
    ∃ μ : Measure (ℕ → A),
      IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      (∀ w : List A, μ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (PiNat.wordWeight r w ^ α)) ∧
      (∀ x : ℕ → A, ∀ ρ : ℝ, 0 < ρ →
        μ (@Metric.ball (ℕ → A) (PiNat.weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace
            x ρ) ≤ ENNReal.ofReal (ρ ^ α)) ∧
      (∀ x : ℕ → A, ∀ ρ : ℝ, 0 < ρ →
        μ (@Metric.closedBall (ℕ → A)
            (PiNat.weightedSymMetricSpace r hr0 hr1).toPseudoMetricSpace x ρ) ≤
          ENNReal.ofReal (ρ ^ α)) := by
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace r hr0 hr1
  have hc_pos : 0 < weightedCylinderNetContent r α E := by
    rw [pos_iff_ne_zero]
    intro hzero
    let d : ℝ≥0 := ⟨α, hα.le⟩
    have hHtop : μH[(d : ℝ)] E = ⊤ :=
      hausdorffMeasure_of_lt_dimH (by rwa [ENNReal.ofReal_eq_coe_nnreal hα.le] at hα_lt)
    have hH0 : μH[(d : ℝ)] E = 0 :=
      hausdorffMeasure_eq_zero_of_weightedCylinderNetContent_eq_zero hr0 hr1 hα hzero
    exact ENNReal.zero_ne_top (hH0.symm.trans hHtop)
  obtain ⟨K, hK_comp, hK_sub, ht_le⟩ := exists_compact_subset_of_measurableSet_weightedSym hE
    (ENNReal.half_lt_self hc_pos.ne' (weightedCylinderNetContent_ne_top r α E))
  obtain ⟨μ, hfin, hμ_Kc, hμK_pos, hμ_cyl⟩ := exists_frostman_measure_compact_weightedSym hK_comp
    ((ENNReal.div_pos hc_pos.ne' ENNReal.ofNat_ne_top).trans_le ht_le)
  have hclosed : ∀ x : ℕ → A, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.closedBall x ρ) ≤ ENNReal.ofReal (ρ ^ α) := fun x ρ hρ0 ↦ by
    obtain ⟨k, hball, hw_le, _⟩ :=
      PiNat.exists_wordCylinder_eq_closedBall_weightedSym hr0 hr1 x hρ0
    rw [hball]
    exact (hμ_cyl _).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) hw_le hα.le))
  exact ⟨μ, hfin, measure_mono_null (Set.compl_subset_compl.mpr hK_sub) hμ_Kc,
    hμK_pos.trans_le (measure_mono hK_sub), hμ_cyl,
    fun x ρ hρ0 ↦ (measure_mono Metric.ball_subset_closedBall).trans (hclosed x ρ hρ0), hclosed⟩

/-- Concrete (under standard Lean axioms) dimension witness on Cantor space `ℕ → Bool` equipped with
the uniform
weight `r = fun _ ↦ 1 / 2`: the full space has Hausdorff dimension exactly `1`. -/
theorem dimH_univ_weightedSym_bool :
    @dimH (ℕ → Bool)
        (PiNat.weightedSymMetricSpace (fun _ : Bool ↦ (1 / 2 : ℝ))
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).toEMetricSpace
        Set.univ = 1 := by
  have hr0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hr1 : ∀ _ : Bool, (1 / 2 : ℝ) < 1 := fun _ ↦ by norm_num
  let _ : MetricSpace (ℕ → Bool) := PiNat.weightedSymMetricSpace (fun _ : Bool ↦ 1 / 2) hr0 hr1
  refine le_antisymm ?_ ?_
  · have hH_le : μH[(1 : ℝ)] (Set.univ : Set (ℕ → Bool)) ≤ 1 := by
      have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hdiam : ∀ n : ℕ, ∀ w : Fin n → Bool,
          Metric.ediam (PiNat.wordCylinder (List.ofFn w)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
        fun n w ↦ by
          rw [PiNat.ediam_wordCylinder_weightedSym hr0 hr1, PiNat.wordWeight_const,
            List.length_ofFn]
      have hcov : ∀ n : ℕ, (Set.univ : Set (ℕ → Bool)) ⊆
          ⋃ w : Fin n → Bool, PiNat.wordCylinder (List.ofFn w) := fun n x _ ↦
        Set.mem_iUnion.mpr ⟨fun i : Fin n ↦ x i,
          PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp⟩
      have hle := Measure.hausdorffMeasure_le_liminf_sum (1 : ℝ) (Set.univ : Set (ℕ → Bool))
        (fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) hr_tend
        (fun n (w : Fin n → Bool) ↦ PiNat.wordCylinder (List.ofFn w))
        (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
      refine hle.trans (le_of_eq ?_)
      have hsum : ∀ n : ℕ,
          (∑ w : Fin n → Bool, Metric.ediam (PiNat.wordCylinder (List.ofFn w)) ^ (1 : ℝ)) = 1 :=
        fun n ↦ by
          simp_rw [ENNReal.rpow_one, PiNat.ediam_wordCylinder_weightedSym hr0 hr1,
            PiNat.wordWeight_const, List.length_ofFn, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
            Nat.cast_ofNat, ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow,
            ENNReal.ofReal_one]
      simp_rw [hsum]
      exact tendsto_const_nhds.liminf_eq
    exact dimH_le_of_hausdorffMeasure_ne_top (d := 1)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hH_le)
  · have hmass : ∀ d : ℕ, ∀ w : List Bool,
        weightedFrostmanApprox (fun _ : Bool ↦ 1 / 2) 1 Set.univ d w Set.univ =
          weightedCylWeight (fun _ : Bool ↦ 1 / 2) 1 w := by
      intro d
      induction d with
      | zero =>
        intro w
        unfold weightedFrostmanApprox
        have hne : (PiNat.wordCylinder w ∩ (Set.univ : Set (ℕ → Bool))).Nonempty := by
          simpa using PiNat.wordCylinder_nonempty w
        rw [dite_eq_left hne, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
          mul_one]
      | succ d ih =>
        intro w
        unfold weightedFrostmanApprox
        set ν : Measure (ℕ → Bool) :=
          Measure.sum fun b : Bool ↦
            weightedFrostmanApprox (fun _ : Bool ↦ 1 / 2) 1 Set.univ d (w ++ [b])
        have hν : ν Set.univ = weightedCylWeight (fun _ : Bool ↦ 1 / 2) 1 w := by
          rw [Measure.sum_apply_of_countable, tsum_fintype, Fintype.sum_bool, ih, ih]
          simp only [weightedCylWeight, Real.rpow_one, PiNat.wordWeight_const, List.length_append,
            List.length_singleton]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; rw [pow_succ]; ring
        change min 1 (weightedCylWeight (fun _ : Bool ↦ 1 / 2) 1 w / ν Set.univ) * ν Set.univ = _
        rw [ennreal_min_one_div_mul (hν ▸ ENNReal.ofReal_ne_top), hν, min_self]
    let μn : ℕ → Measure (ℕ → Bool) :=
      fun n ↦ weightedFrostmanApprox (fun _ : Bool ↦ 1 / 2) 1 Set.univ n []
    have hprob : ∀ n, IsProbabilityMeasure (μn n) := fun n ↦
      ⟨by simpa [μn, weightedCylWeight] using hmass n []⟩
    obtain ⟨μ, hμ_prob, _, hμ_upper⟩ :=
      exists_probabilityMeasure_clusterPt_wordCylinder isCompact_univ μn hprob (fun _ ↦ by simp)
    have hμ_cyl : ∀ w : List Bool,
        μ (PiNat.wordCylinder w) ≤
          ENNReal.ofReal (PiNat.wordWeight (fun _ : Bool ↦ 1 / 2) w ^ (1 : ℝ)) := fun w ↦
      hμ_upper w (weightedCylWeight (fun _ : Bool ↦ 1 / 2) 1 w) <|
        (Filter.eventually_ge_atTop w.length).mono fun n hn ↦
          weightedFrostmanApprox_le_cylWeight (fun _ : Bool ↦ 1 / 2) 1 Set.univ n [] w
            List.nil_prefix (by simpa using hn)
    simpa using le_dimH_of_weightedSym_wordCylinder_bound hr0 hr1 zero_lt_one hμ_cyl
      (by simp [hμ_prob.measure_univ])

end WeightedFrostman

end MeasureTheory
