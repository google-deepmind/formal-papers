module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Order.Lattice

/-!
# Box-Constrained Linear Minimization, Convex Piecewise-Linear Cost, and Linear Epigraphs

Reusable convex-optimization infrastructure for box-constrained linear minimization problems
(fractional knapsack / separable piecewise-linear capacity allocation):
given a finite index set `s : Finset ι`, unit costs `c : ι → ℝ`, capacities `cap : ι → ℝ`, and a
target load `o : ℝ`, we study the box-sum feasible set
`{φ : ι → ℝ | (∀ j ∈ s, 0 ≤ φ j ∧ φ j ≤ cap j) ∧ ∑ j ∈ s, φ j = o}`,
its supporting dual affine lines `boxMinLine`, its exact optimal value function `boxMinCost`,
its extended-real domain-guarded version `boxMinCostTop`, and its linear epigraph
characterizations.

## Main declarations

- **Box-sum feasibility**: `Optimization.IsBoxSumFeasible`, `Optimization.isBoxSumFeasible_def`,
  `Optimization.isBoxSumFeasible_iff`, `Optimization.IsBoxSumFeasible.nonneg`,
  `Optimization.IsBoxSumFeasible.le_cap`, `Optimization.IsBoxSumFeasible.sum_eq`,
  `Optimization.IsBoxSumFeasible.load_nonneg`, `Optimization.IsBoxSumFeasible.load_le_sum_cap`,
  `Optimization.IsBoxSumFeasible.congr`, `Optimization.isBoxSumFeasible_zero`,
  `Optimization.isBoxSumFeasible_cap`, `Optimization.exists_isBoxSumFeasible_iff`.
- **Supporting dual affine lines and weak duality**: `Optimization.boxMinLine`,
  `Optimization.boxMinLine_def`, `Optimization.boxMinLine_empty`,
  `Optimization.boxMinLine_congr`, `Optimization.sum_mul_sub_boxMinLine`,
  `Optimization.boxMinLine_le_sum_mul`, `Optimization.boxMinLine_eq_sum_mul_iff`,
  `Optimization.boxMinLine_convexOn`, `Optimization.boxMinLine_mono`,
  `Optimization.boxMinLine_continuous`, `Optimization.boxMinLine_antitone_cap`.
- **Box-constrained minimum cost, strong duality, and regularity**: `Optimization.boxMinCost`,
  `Optimization.boxMinCost_def`, `Optimization.boxMinCost_empty`,
  `Optimization.boxMinCost_of_nonempty`, `Optimization.boxMinCost_singleton`,
  `Optimization.boxMinLine_le_boxMinCost`, `Optimization.exists_boxMinCost_eq`,
  `Optimization.boxMinCost_le_iff`, `Optimization.boxMinCost_le_iff_nonneg`,
  `Optimization.boxMinCost_le_sum_mul`,
  `Optimization.exists_isBoxSumFeasible_cost_eq_boxMinCost`,
  `Optimization.boxMinLine_le_boxMinCost_of_mem_Icc`, `Optimization.boxMinCost_eq_sInf`,
  `Optimization.boxMinCost_zero`, `Optimization.boxMinCost_sum_cap`,
  `Optimization.boxMinCost_convexOn`, `Optimization.boxMinCost_mono`,
  `Optimization.boxMinCost_nonneg`, `Optimization.boxMinCost_continuous`,
  `Optimization.boxMinCost_congr`, `Optimization.boxMinCost_antitone_cap`,
  `Optimization.boxMinCost_mono_cost`.
- **Extended-real domain guard**: `Optimization.boxMinCostTop`,
  `Optimization.boxMinCostTop_def`, `Optimization.boxMinCostTop_of_mem_Icc`,
  `Optimization.boxMinCostTop_eq_top_of_gt`, `Optimization.boxMinCostTop_eq_top_of_neg`,
  `Optimization.boxMinCostTop_eq_top_iff`, `Optimization.boxMinCostTop_zero`,
  `Optimization.boxMinCostTop_le_sum_mul`, `Optimization.boxMinCostTop_mono_of_nonneg`,
  `Optimization.monotoneOn_boxMinCostTop_Ici`, `Optimization.boxMinCostTop_antitone_cap`.
- **Non-vacuity, multi-piece evaluation, and sharpness witnesses**:
  `Optimization.boxMinCost_twoItem_witness`, `Optimization.boxMinCost_twoItem_epigraph_witness`,
  `Optimization.boxMinCost_threeItem_witness`,
  `Optimization.not_monotone_boxMinCost_neg_cost_witness`.

## References

* Jiajie Zhang, Yun Hui Lin, Gerardo Berbeglia, *Approximate Resolution of Stochastic
  Choice-based Discrete Planning*, arXiv:2409.12436 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Box-sum feasibility -/

section BoxSumFeasible

variable {ι : Type*}

/-- Feasibility predicate for box-constrained allocation over a finite index set `s`:
each coordinate `j ∈ s` satisfies `0 ≤ φ j ≤ cap j` and the total allocation equals `o`. -/
def IsBoxSumFeasible (s : Finset ι) (cap : ι → ℝ) (o : ℝ) (φ : ι → ℝ) : Prop :=
  (∀ j ∈ s, 0 ≤ φ j ∧ φ j ≤ cap j) ∧ ∑ j ∈ s, φ j = o

/-- Definitional equality for `IsBoxSumFeasible`. -/
theorem isBoxSumFeasible_def (s : Finset ι) (cap : ι → ℝ) (o : ℝ) (φ : ι → ℝ) :
    IsBoxSumFeasible s cap o φ =
      ((∀ j ∈ s, 0 ≤ φ j ∧ φ j ≤ cap j) ∧ ∑ j ∈ s, φ j = o) := rfl

/-- Logical equivalence unfolding `IsBoxSumFeasible`. -/
@[simp, grind =]
theorem isBoxSumFeasible_iff (s : Finset ι) (cap : ι → ℝ) (o : ℝ) (φ : ι → ℝ) :
    IsBoxSumFeasible s cap o φ ↔
      (∀ j ∈ s, 0 ≤ φ j ∧ φ j ≤ cap j) ∧ ∑ j ∈ s, φ j = o := Iff.rfl

/-- Every coordinate `j ∈ s` of a box-sum feasible allocation is nonnegative. -/
theorem IsBoxSumFeasible.nonneg {s : Finset ι} {cap : ι → ℝ} {o : ℝ} {φ : ι → ℝ}
    (h : IsBoxSumFeasible s cap o φ) {j : ι} (hj : j ∈ s) : 0 ≤ φ j :=
  (h.1 j hj).1

/-- Every coordinate `j ∈ s` of a box-sum feasible allocation is bounded above by `cap j`. -/
theorem IsBoxSumFeasible.le_cap {s : Finset ι} {cap : ι → ℝ} {o : ℝ} {φ : ι → ℝ}
    (h : IsBoxSumFeasible s cap o φ) {j : ι} (hj : j ∈ s) : φ j ≤ cap j :=
  (h.1 j hj).2

/-- The coordinates of a box-sum feasible allocation sum to the target load `o`. -/
theorem IsBoxSumFeasible.sum_eq {s : Finset ι} {cap : ι → ℝ} {o : ℝ} {φ : ι → ℝ}
    (h : IsBoxSumFeasible s cap o φ) : ∑ j ∈ s, φ j = o :=
  h.2

/-- A box-sum feasible target load `o` is necessarily nonnegative. -/
theorem IsBoxSumFeasible.load_nonneg {s : Finset ι} {cap : ι → ℝ} {o : ℝ} {φ : ι → ℝ}
    (h : IsBoxSumFeasible s cap o φ) : 0 ≤ o :=
  h.sum_eq ▸ Finset.sum_nonneg fun _ hj ↦ h.nonneg hj

/-- A box-sum feasible target load `o` is bounded above by the total capacity `∑ j ∈ s, cap j`. -/
theorem IsBoxSumFeasible.load_le_sum_cap {s : Finset ι} {cap : ι → ℝ} {o : ℝ} {φ : ι → ℝ}
    (h : IsBoxSumFeasible s cap o φ) : o ≤ ∑ j ∈ s, cap j :=
  h.sum_eq ▸ Finset.sum_le_sum fun _ hj ↦ h.le_cap hj

/-- Congruence: `IsBoxSumFeasible` depends on `cap` and `φ` only through their values on `s`. -/
theorem IsBoxSumFeasible.congr {s : Finset ι} {cap₁ cap₂ φ₁ φ₂ : ι → ℝ} {o : ℝ}
    (hcap : ∀ j ∈ s, cap₁ j = cap₂ j) (hφ : ∀ j ∈ s, φ₁ j = φ₂ j) :
    IsBoxSumFeasible s cap₁ o φ₁ ↔ IsBoxSumFeasible s cap₂ o φ₂ := by
  simp only [isBoxSumFeasible_iff]
  refine and_congr ?_ ?_
  · exact forall₂_congr fun j hj ↦ by rw [hcap j hj, hφ j hj]
  · rw [Finset.sum_congr rfl hφ]

/-- The zero allocation is box-sum feasible for load `0` whenever all capacities on `s` are
nonnegative. -/
theorem isBoxSumFeasible_zero {s : Finset ι} {cap : ι → ℝ} (hcap : ∀ j ∈ s, 0 ≤ cap j) :
    IsBoxSumFeasible s cap 0 (fun _ ↦ 0) :=
  ⟨fun j hj ↦ ⟨le_rfl, hcap j hj⟩, by simp⟩

/-- The full-capacity allocation `cap` is box-sum feasible for the total capacity load whenever all
capacities on `s` are nonnegative. -/
theorem isBoxSumFeasible_cap {s : Finset ι} {cap : ι → ℝ} (hcap : ∀ j ∈ s, 0 ≤ cap j) :
    IsBoxSumFeasible s cap (∑ j ∈ s, cap j) cap :=
  ⟨fun j hj ↦ ⟨hcap j hj, le_rfl⟩, rfl⟩

/-- Exact feasibility characterization: under nonnegative capacities `∀ j ∈ s, 0 ≤ cap j`, a
box-sum feasible allocation for load `o` exists if and only if `0 ≤ o ≤ ∑ j ∈ s, cap j`. -/
theorem exists_isBoxSumFeasible_iff {s : Finset ι} {cap : ι → ℝ}
    (hcap : ∀ j ∈ s, 0 ≤ cap j) (o : ℝ) :
    (∃ φ, IsBoxSumFeasible s cap o φ) ↔ 0 ≤ o ∧ o ≤ ∑ j ∈ s, cap j := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨hφ.load_nonneg, hφ.load_le_sum_cap⟩
  · rintro ⟨ho₀, ho₁⟩
    set C := ∑ j ∈ s, cap j with hC_def
    have hC₀ : 0 ≤ C := Finset.sum_nonneg hcap
    by_cases hC : C = 0
    · have ho : o = 0 := le_antisymm (hC ▸ ho₁) ho₀
      subst ho
      exact ⟨fun _ ↦ 0, isBoxSumFeasible_zero hcap⟩
    · have hCpos : 0 < C := lt_of_le_of_ne hC₀ (Ne.symm hC)
      refine ⟨fun j ↦ (o / C) * cap j, fun j hj ↦ ?_, ?_⟩
      · have hdiv₀ : 0 ≤ o / C := div_nonneg ho₀ hCpos.le
        have hdiv₁ : o / C ≤ 1 := (div_le_one hCpos).mpr ho₁
        exact ⟨mul_nonneg hdiv₀ (hcap j hj), by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv₁ (hcap j hj)⟩
      · rw [← Finset.mul_sum, ← hC_def, div_mul_cancel₀ o hC]

end BoxSumFeasible

/-! ### Supporting dual affine lines and weak duality -/

section BoxMinLine

variable {ι : Type*}

/-- Supporting dual affine lower-bound line at dual multiplier (slope) `a` for box-constrained
linear minimization over `s` with unit costs `c` and capacities `cap`:
`boxMinLine s c cap a o = a * o - ∑ j ∈ s, max 0 (a - c j) * cap j`. -/
noncomputable def boxMinLine (s : Finset ι) (c cap : ι → ℝ) (a o : ℝ) : ℝ :=
  a * o - ∑ j ∈ s, max 0 (a - c j) * cap j

/-- Definitional unfolding lemma for `boxMinLine`. -/
theorem boxMinLine_def (s : Finset ι) (c cap : ι → ℝ) (a o : ℝ) :
    boxMinLine s c cap a o = a * o - ∑ j ∈ s, max 0 (a - c j) * cap j := rfl

/-- Over the empty index set, `boxMinLine` reduces to the linear function `a * o`. -/
@[simp, grind =]
theorem boxMinLine_empty (c cap : ι → ℝ) (a o : ℝ) :
    boxMinLine (∅ : Finset ι) c cap a o = a * o := by
  simp [boxMinLine]

/-- Congruence: `boxMinLine` depends on `c` and `cap` only through their values on `s`. -/
theorem boxMinLine_congr {s : Finset ι} {c₁ c₂ cap₁ cap₂ : ι → ℝ}
    (hc : ∀ j ∈ s, c₁ j = c₂ j) (hcap : ∀ j ∈ s, cap₁ j = cap₂ j) (a o : ℝ) :
    boxMinLine s c₁ cap₁ a o = boxMinLine s c₂ cap₂ a o := by
  rw [boxMinLine, boxMinLine]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj, hcap j hj]

private lemma max_zero_sub_sub_max_zero_sub (x y : ℝ) :
    max 0 (x - y) - max 0 (y - x) = x - y := by
  rcases le_total x y with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring

/-- Exact Lagrangian duality gap identity: for any allocation `φ` with `∑ j ∈ s, φ j = o` and any
dual slope `a : ℝ`, the gap between primal cost `∑ j ∈ s, c j * φ j` and `boxMinLine s c cap a o`
equals the complementary-slackness sum
`∑ j ∈ s, (max 0 (c j - a) * φ j + max 0 (a - c j) * (cap j - φ j))`. -/
theorem sum_mul_sub_boxMinLine {s : Finset ι} (c cap φ : ι → ℝ) (a o : ℝ)
    (hsum : ∑ j ∈ s, φ j = o) :
    ∑ j ∈ s, c j * φ j - boxMinLine s c cap a o =
      ∑ j ∈ s, (max 0 (c j - a) * φ j + max 0 (a - c j) * (cap j - φ j)) := by
  have hterm : ∀ j ∈ s,
      max 0 (c j - a) * φ j + max 0 (a - c j) * (cap j - φ j) =
        c j * φ j - a * φ j + max 0 (a - c j) * cap j := by
    intro j _
    have hdiff := max_zero_sub_sub_max_zero_sub (c j) a
    calc max 0 (c j - a) * φ j + max 0 (a - c j) * (cap j - φ j)
        = (max 0 (c j - a) - max 0 (a - c j)) * φ j + max 0 (a - c j) * cap j := by ring
      _ = (c j - a) * φ j + max 0 (a - c j) * cap j := by rw [hdiff]
      _ = c j * φ j - a * φ j + max 0 (a - c j) * cap j := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, boxMinLine]
  ring

/-- Weak duality: every supporting line `boxMinLine s c cap a o` lower-bounds the linear cost of
every box-sum feasible allocation `φ`. -/
theorem boxMinLine_le_sum_mul {s : Finset ι} {c cap φ : ι → ℝ} {o : ℝ} (a : ℝ)
    (hφ : IsBoxSumFeasible s cap o φ) :
    boxMinLine s c cap a o ≤ ∑ j ∈ s, c j * φ j := by
  rw [← sub_nonneg, sum_mul_sub_boxMinLine c cap φ a o hφ.sum_eq]
  exact Finset.sum_nonneg fun j hj ↦ add_nonneg
    (mul_nonneg (le_max_left _ _) (hφ.nonneg hj))
    (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (hφ.le_cap hj)))

/-- Complementary slackness characterization: a box-sum feasible allocation `φ` achieves equality
with the supporting line `boxMinLine s c cap a o` if and only if every item with `a < c j` gets
zero allocation and every item with `c j < a` is saturated at `cap j`. -/
theorem boxMinLine_eq_sum_mul_iff {s : Finset ι} {c cap φ : ι → ℝ} {o : ℝ} (a : ℝ)
    (hφ : IsBoxSumFeasible s cap o φ) :
    boxMinLine s c cap a o = ∑ j ∈ s, c j * φ j ↔
      ∀ j ∈ s, (a < c j → φ j = 0) ∧ (c j < a → φ j = cap j) := by
  rw [eq_comm, ← sub_eq_zero, sum_mul_sub_boxMinLine c cap φ a o hφ.sum_eq,
    Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ add_nonneg
      (mul_nonneg (le_max_left _ _) (hφ.nonneg hj))
      (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (hφ.le_cap hj)))]
  refine forall₂_congr fun j hj ↦ ?_
  have h1 : 0 ≤ max 0 (c j - a) * φ j := mul_nonneg (le_max_left _ _) (hφ.nonneg hj)
  have h2 : 0 ≤ max 0 (a - c j) * (cap j - φ j) :=
    mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (hφ.le_cap hj))
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun hlt ↦ ha.resolve_left ?_, fun hlt ↦ sub_eq_zero.mp (hb.resolve_left ?_) |>.symm⟩
    · exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right _ _))
    · exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right _ _))
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge a (c j) with hlt | hge
      · exact Or.inr (ha hlt)
      · exact Or.inl (max_eq_left (sub_nonpos.mpr hge))
    · rcases lt_or_ge (c j) a with hlt | hge
      · exact Or.inr (sub_eq_zero.mpr (hb hlt).symm)
      · exact Or.inl (max_eq_left (sub_nonpos.mpr hge))

/-- Every supporting line `boxMinLine s c cap a` is affine and hence globally convex on `ℝ`. -/
theorem boxMinLine_convexOn (s : Finset ι) (c cap : ι → ℝ) (a : ℝ) :
    ConvexOn ℝ Set.univ (boxMinLine s c cap a) := by
  refine ⟨convex_univ, fun x _ y _ t u _ _ htu ↦ ?_⟩
  simp only [smul_eq_mul, boxMinLine]
  set K := ∑ j ∈ s, max 0 (a - c j) * cap j
  have heq : a * (t * x + u * y) - K = t * (a * x - K) + u * (a * y - K) := by
    calc a * (t * x + u * y) - K = a * (t * x + u * y) - (t + u) * K := by rw [htu, one_mul]
      _ = t * (a * x - K) + u * (a * y - K) := by ring
  exact heq.le

/-- When the dual slope `a` is nonnegative, `boxMinLine s c cap a` is monotone nondecreasing. -/
theorem boxMinLine_mono (s : Finset ι) (c cap : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Monotone (boxMinLine s c cap a) := by
  intro o₁ o₂ ho
  rw [boxMinLine, boxMinLine]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left ho ha) _

/-- Every supporting line `boxMinLine s c cap a` is continuous on `ℝ`. -/
theorem boxMinLine_continuous (s : Finset ι) (c cap : ι → ℝ) (a : ℝ) :
    Continuous (boxMinLine s c cap a) := by
  unfold boxMinLine
  exact (continuous_const.mul continuous_id).sub continuous_const

/-- Antitonicity in capacities: enlarging capacities on `s` lowers every supporting line. -/
theorem boxMinLine_antitone_cap {s : Finset ι} {c cap₁ cap₂ : ι → ℝ}
    (hcap : ∀ j ∈ s, cap₁ j ≤ cap₂ j) (a o : ℝ) :
    boxMinLine s c cap₂ a o ≤ boxMinLine s c cap₁ a o := by
  rw [boxMinLine, boxMinLine]
  exact sub_le_sub_left
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hcap j hj) (le_max_left _ _)) _

end BoxMinLine

/-! ### Box-constrained minimum cost, strong duality, and regularity -/

section BoxMinCost

variable {ι : Type*}

/-- Convex piecewise-linear box-constrained minimum cost function over a finite index set `s`,
defined as the pointwise maximum of the supporting dual affine lines `boxMinLine s c cap (c j)`
over `j ∈ s` (and `0` when `s = ∅`). -/
noncomputable def boxMinCost (s : Finset ι) (c cap : ι → ℝ) (o : ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs (fun j ↦ boxMinLine s c cap (c j) o) else 0

/-- Definitional unfolding lemma for `boxMinCost`. -/
theorem boxMinCost_def (s : Finset ι) (c cap : ι → ℝ) (o : ℝ) :
    boxMinCost s c cap o =
      if hs : s.Nonempty then s.sup' hs (fun j ↦ boxMinLine s c cap (c j) o) else 0 := rfl

/-- Over the empty index set, `boxMinCost` vanishes identically. -/
@[simp, grind =]
theorem boxMinCost_empty (c cap : ι → ℝ) (o : ℝ) :
    boxMinCost (∅ : Finset ι) c cap o = 0 := by
  simp [boxMinCost]

/-- On a nonempty finite index set `s`, `boxMinCost` equals the `Finset.sup'` of its breakpoint
supporting lines. -/
@[simp]
theorem boxMinCost_of_nonempty {s : Finset ι} (hs : s.Nonempty) (c cap : ι → ℝ) (o : ℝ) :
    boxMinCost s c cap o = s.sup' hs (fun j ↦ boxMinLine s c cap (c j) o) := by
  rw [boxMinCost, dite_eq_left]

/-- On a singleton index set `{j}`, `boxMinCost` reduces to the linear function `c j * o`. -/
theorem boxMinCost_singleton (j : ι) (c cap : ι → ℝ) (o : ℝ) :
    boxMinCost {j} c cap o = c j * o := by
  simp [boxMinLine]

/-- Every breakpoint supporting line `boxMinLine s c cap (c j) o` (`j ∈ s`) lower-bounds
`boxMinCost s c cap o`. -/
theorem boxMinLine_le_boxMinCost {s : Finset ι} {j : ι} (hj : j ∈ s) (c cap : ι → ℝ) (o : ℝ) :
    boxMinLine s c cap (c j) o ≤ boxMinCost s c cap o := by
  rw [boxMinCost_of_nonempty ⟨j, hj⟩]
  exact Finset.le_sup' (fun k ↦ boxMinLine s c cap (c k) o) hj

/-- Attainment among breakpoint supporting lines: when `s` is nonempty, `boxMinCost s c cap o`
is achieved by `boxMinLine s c cap (c j) o` for some `j ∈ s`. -/
theorem exists_boxMinCost_eq {s : Finset ι} (hs : s.Nonempty) (c cap : ι → ℝ) (o : ℝ) :
    ∃ j ∈ s, boxMinCost s c cap o = boxMinLine s c cap (c j) o := by
  rw [boxMinCost_of_nonempty hs]
  exact Finset.exists_mem_eq_sup' hs (fun j ↦ boxMinLine s c cap (c j) o)

/-- Linear epigraph characterization on a nonempty index set `s`: `boxMinCost s c cap o ≤ t` holds
if and only if every breakpoint supporting line lies at or below `t`. -/
theorem boxMinCost_le_iff {s : Finset ι} (hs : s.Nonempty) (c cap : ι → ℝ) (o t : ℝ) :
    boxMinCost s c cap o ≤ t ↔ ∀ j ∈ s, boxMinLine s c cap (c j) o ≤ t := by
  rw [boxMinCost_of_nonempty hs, Finset.sup'_le_iff]

/-- Nonnegativity of `boxMinCost` whenever all unit costs on `s` and the load `o` are nonnegative.
-/
theorem boxMinCost_nonneg {s : Finset ι} {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (cap : ι → ℝ) {o : ℝ} (ho : 0 ≤ o) : 0 ≤ boxMinCost s c cap o := by
  by_cases hs : s.Nonempty
  · obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image s c hs
    have hline : boxMinLine s c cap (c j₀) o = c j₀ * o := by
      rw [boxMinLine]
      have hzero : ∑ j ∈ s, max 0 (c j₀ - c j) * cap j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [max_eq_left (sub_nonpos.mpr (hmin j hj)), zero_mul]
      rw [hzero, sub_zero]
    calc (0 : ℝ) ≤ c j₀ * o := mul_nonneg (hc j₀ hj₀) ho
      _ = boxMinLine s c cap (c j₀) o := hline.symm
      _ ≤ boxMinCost s c cap o := boxMinLine_le_boxMinCost hj₀ c cap o
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, boxMinCost_empty]

/-- Linear epigraph characterization under nonnegative costs and load (valid even when `s = ∅`):
`boxMinCost s c cap o ≤ t` holds if and only if `0 ≤ t` and every supporting line at `j ∈ s` lies
at or below `t`. -/
theorem boxMinCost_le_iff_nonneg {s : Finset ι} {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (cap : ι → ℝ) {o : ℝ} (ho : 0 ≤ o) (t : ℝ) :
    boxMinCost s c cap o ≤ t ↔ 0 ≤ t ∧ ∀ j ∈ s, boxMinLine s c cap (c j) o ≤ t := by
  constructor
  · intro h
    exact ⟨le_trans (boxMinCost_nonneg hc cap ho) h,
      fun j hj ↦ le_trans (boxMinLine_le_boxMinCost hj c cap o) h⟩
  · rintro ⟨ht₀, hlines⟩
    by_cases hs : s.Nonempty
    · exact (boxMinCost_le_iff hs c cap o t).mpr hlines
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, boxMinCost_empty]
      exact ht₀

/-- Weak duality for `boxMinCost`: the cost of every box-sum feasible allocation `φ` is at least
`boxMinCost s c cap o`. -/
theorem boxMinCost_le_sum_mul {s : Finset ι} {c cap φ : ι → ℝ} {o : ℝ}
    (hφ : IsBoxSumFeasible s cap o φ) :
    boxMinCost s c cap o ≤ ∑ j ∈ s, c j * φ j := by
  by_cases hs : s.Nonempty
  · exact (boxMinCost_le_iff hs c cap o _).mpr fun j _ ↦ boxMinLine_le_sum_mul (c j) hφ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, boxMinCost_empty, Finset.sum_empty]

private lemma boxMinLine_erase_min [DecidableEq ι] {s : Finset ι} {c cap : ι → ℝ}
    {j₀ k : ι} (hj₀ : j₀ ∈ s) (hk : k ∈ s.erase j₀) (hmin : ∀ j ∈ s, c j₀ ≤ c j) (o : ℝ) :
    boxMinLine s c cap (c k) o =
      c j₀ * cap j₀ + boxMinLine (s.erase j₀) c cap (c k) (o - cap j₀) := by
  have hck : c j₀ ≤ c k := hmin k (Finset.mem_of_mem_erase hk)
  rw [boxMinLine, boxMinLine, ← Finset.add_sum_erase s (fun j ↦ max 0 (c k - c j) * cap j) hj₀,
    max_eq_right (sub_nonneg.mpr hck)]
  ring

/-- Strong duality and greedy attainment: whenever all capacities on `s` are nonnegative and the
target load `o` satisfies `0 ≤ o ≤ ∑ j ∈ s, cap j`, there exists a box-sum feasible allocation
`φ` whose total linear cost equals `boxMinCost s c cap o`. -/
theorem exists_isBoxSumFeasible_cost_eq_boxMinCost {s : Finset ι} {c cap : ι → ℝ} {o : ℝ}
    (hcap : ∀ j ∈ s, 0 ≤ cap j) (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ j ∈ s, cap j) :
    ∃ φ, IsBoxSumFeasible s cap o φ ∧ ∑ j ∈ s, c j * φ j = boxMinCost s c cap o := by
  classical
  suffices h : ∀ n : ℕ, ∀ (s : Finset ι), s.card = n → ∀ (o : ℝ),
      (∀ j ∈ s, 0 ≤ cap j) → 0 ≤ o → o ≤ ∑ j ∈ s, cap j →
      ∃ φ, IsBoxSumFeasible s cap o φ ∧ ∑ j ∈ s, c j * φ j = boxMinCost s c cap o by
    exact h s.card s rfl o hcap ho₀ ho₁
  intro n
  induction n with
  | zero =>
    intro s hcard o hcap' ho₀' ho₁'
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    have ho : o = 0 := le_antisymm (by simpa using ho₁') ho₀'
    subst ho
    exact ⟨fun _ ↦ 0, isBoxSumFeasible_zero hcap', by simp⟩
  | succ n ih =>
    intro s hcard o hcap' ho₀' ho₁'
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image s c hs
    by_cases hle : o ≤ cap j₀
    · let φ : ι → ℝ := fun j ↦ if j = j₀ then o else 0
      have hφ : IsBoxSumFeasible s cap o φ := by
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · by_cases hjj : j = j₀
          · subst hjj; exact ⟨by simp [φ, ho₀'], by simp [φ, hle]⟩
          · exact ⟨by simp [φ, hjj], by simp [φ, hjj, hcap' j hj]⟩
        · simp [φ, hj₀]
      have hcost : ∑ j ∈ s, c j * φ j = c j₀ * o := by
        have hmul : ∀ j ∈ s, c j * φ j = if j = j₀ then c j₀ * o else 0 := by
          intro j _
          by_cases hjj : j = j₀
          · subst hjj; simp [φ]
          · simp [φ, hjj]
        rw [Finset.sum_congr rfl hmul]
        simp [hj₀]
      have hline : boxMinLine s c cap (c j₀) o = c j₀ * o := by
        rw [boxMinLine]
        have hzero : ∑ j ∈ s, max 0 (c j₀ - c j) * cap j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [max_eq_left (sub_nonpos.mpr (hmin j hj)), zero_mul]
        rw [hzero, sub_zero]
      refine ⟨φ, hφ, le_antisymm ?_ (boxMinCost_le_sum_mul hφ)⟩
      rw [hcost, ← hline]
      exact boxMinLine_le_boxMinCost hj₀ c cap o
    · push Not at hle
      set s' := s.erase j₀
      set o' := o - cap j₀
      have hcard' : s'.card = n := by
        rw [show s' = s.erase j₀ from rfl, Finset.card_erase_of_mem hj₀, hcard]
        omega
      have hcap'' : ∀ j ∈ s', 0 ≤ cap j := fun j hj ↦ hcap' j (Finset.mem_of_mem_erase hj)
      have ho₀'' : 0 ≤ o' := sub_nonneg.mpr hle.le
      have ho₁'' : o' ≤ ∑ j ∈ s', cap j := by
        have hsum := Finset.add_sum_erase s cap hj₀
        linarith
      obtain ⟨φ', hφ', hcost'⟩ := ih s' hcard' o' hcap'' ho₀'' ho₁''
      have hs' : s'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum0 : ∑ j ∈ s', cap j = 0 := by rw [hempty, Finset.sum_empty]
        linarith
      let φ : ι → ℝ := fun j ↦ if j = j₀ then cap j₀ else φ' j
      have hφ : IsBoxSumFeasible s cap o φ := by
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · by_cases hjj : j = j₀
          · subst hjj; simp [φ, hcap' j hj]
          · have hj' : j ∈ s' := Finset.mem_erase.mpr ⟨hjj, hj⟩
            simp [φ, hjj, hφ'.nonneg hj', hφ'.le_cap hj']
        · rw [← Finset.add_sum_erase s φ hj₀]
          have hrest : ∑ j ∈ s', φ j = ∑ j ∈ s', φ' j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [φ, (Finset.mem_erase.mp hj).1]
          rw [hrest, hφ'.sum_eq]
          simp [φ, o']
      have hcost : ∑ j ∈ s, c j * φ j = c j₀ * cap j₀ + boxMinCost s' c cap o' := by
        rw [← Finset.add_sum_erase s (fun j ↦ c j * φ j) hj₀]
        have hrest : ∑ j ∈ s', c j * φ j = ∑ j ∈ s', c j * φ' j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [φ, (Finset.mem_erase.mp hj).1]
        rw [hrest, hcost']
        simp [φ]
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := exists_boxMinCost_eq hs' c cap o'
      refine ⟨φ, hφ, le_antisymm ?_ (boxMinCost_le_sum_mul hφ)⟩
      rw [hcost, hk₀_eq, ← boxMinLine_erase_min hj₀ hk₀ hmin o]
      exact boxMinLine_le_boxMinCost (Finset.mem_of_mem_erase hk₀) c cap o

/-- Global dual optimality on `[0, ∑ j ∈ s, cap j]`: every supporting line `boxMinLine s c cap a o`
(for arbitrary slope `a : ℝ`, not only `a = c j`) lies below `boxMinCost s c cap o`. -/
theorem boxMinLine_le_boxMinCost_of_mem_Icc {s : Finset ι} {c cap : ι → ℝ} {o : ℝ}
    (hcap : ∀ j ∈ s, 0 ≤ cap j) (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ j ∈ s, cap j) (a : ℝ) :
    boxMinLine s c cap a o ≤ boxMinCost s c cap o := by
  obtain ⟨φ, hφ, hcost⟩ := exists_isBoxSumFeasible_cost_eq_boxMinCost hcap ho₀ ho₁
  exact hcost ▸ boxMinLine_le_sum_mul a hφ

/-- Exact infimum identity: under nonnegative capacities and `0 ≤ o ≤ ∑ j ∈ s, cap j`,
`boxMinCost s c cap o` equals the infimum of the linear objective over all box-sum feasible
allocations. -/
theorem boxMinCost_eq_sInf {s : Finset ι} {c cap : ι → ℝ} {o : ℝ}
    (hcap : ∀ j ∈ s, 0 ≤ cap j) (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ j ∈ s, cap j) :
    boxMinCost s c cap o =
      sInf {v : ℝ | ∃ φ, IsBoxSumFeasible s cap o φ ∧ v = ∑ j ∈ s, c j * φ j} := by
  obtain ⟨φ₀, hφ₀, hcost₀⟩ := exists_isBoxSumFeasible_cost_eq_boxMinCost hcap ho₀ ho₁
  have hmem : boxMinCost s c cap o ∈
      {v : ℝ | ∃ φ, IsBoxSumFeasible s cap o φ ∧ v = ∑ j ∈ s, c j * φ j} :=
    ⟨φ₀, hφ₀, hcost₀.symm⟩
  have hlb : ∀ v ∈ {v : ℝ | ∃ φ, IsBoxSumFeasible s cap o φ ∧ v = ∑ j ∈ s, c j * φ j},
      boxMinCost s c cap o ≤ v := by
    rintro v ⟨φ, hφ, rfl⟩
    exact boxMinCost_le_sum_mul hφ
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Boundary evaluation at zero load: under nonnegative capacities on `s`,
`boxMinCost s c cap 0 = 0`. -/
theorem boxMinCost_zero {s : Finset ι} {c cap : ι → ℝ} (hcap : ∀ j ∈ s, 0 ≤ cap j) :
    boxMinCost s c cap 0 = 0 := by
  obtain ⟨φ, hφ, hcost⟩ :=
    exists_isBoxSumFeasible_cost_eq_boxMinCost (c := c) hcap le_rfl (Finset.sum_nonneg hcap)
  have hφ0 : ∀ j ∈ s, φ j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ hφ.nonneg hj).mp hφ.sum_eq
  rw [← hcost]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [hφ0 j hj, mul_zero]

/-- Boundary evaluation at full capacity: under nonnegative capacities on `s`,
`boxMinCost s c cap (∑ j ∈ s, cap j) = ∑ j ∈ s, c j * cap j`. -/
theorem boxMinCost_sum_cap {s : Finset ι} {c cap : ι → ℝ} (hcap : ∀ j ∈ s, 0 ≤ cap j) :
    boxMinCost s c cap (∑ j ∈ s, cap j) = ∑ j ∈ s, c j * cap j := by
  obtain ⟨φ, hφ, hcost⟩ :=
    exists_isBoxSumFeasible_cost_eq_boxMinCost (c := c) hcap (Finset.sum_nonneg hcap) le_rfl
  have hφcap : ∀ j ∈ s, φ j = cap j :=
    (Finset.sum_eq_sum_iff_of_le fun j hj ↦ hφ.le_cap hj).mp hφ.sum_eq
  rw [← hcost]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hφcap j hj]

/-- Global convexity: `boxMinCost s c cap` is convex on `Set.univ` for arbitrary unit costs `c`
and capacities `cap`. -/
theorem boxMinCost_convexOn (s : Finset ι) (c cap : ι → ℝ) :
    ConvexOn ℝ Set.univ (boxMinCost s c cap) := by
  by_cases hs : s.Nonempty
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    refine (boxMinCost_le_iff hs c cap _ _).mpr fun j hj ↦ ?_
    have hline := (boxMinLine_convexOn s c cap (c j)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hline
    exact le_trans hline (add_le_add
      (mul_le_mul_of_nonneg_left (boxMinLine_le_boxMinCost hj c cap x) ha)
      (mul_le_mul_of_nonneg_left (boxMinLine_le_boxMinCost hj c cap y) hb))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    have h0 : boxMinCost (∅ : Finset ι) c cap = fun _ ↦ 0 :=
      funext fun _ ↦ boxMinCost_empty c cap _
    rw [h0]
    exact convexOn_const 0 convex_univ

/-- Monotonicity: when all unit costs on `s` are nonnegative, `boxMinCost s c cap` is monotone
nondecreasing on `ℝ`. -/
theorem boxMinCost_mono {s : Finset ι} {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j) (cap : ι → ℝ) :
    Monotone (boxMinCost s c cap) := by
  intro o₁ o₂ ho
  by_cases hs : s.Nonempty
  · exact (boxMinCost_le_iff hs c cap o₁ _).mpr fun j hj ↦
      le_trans (boxMinLine_mono s c cap (hc j hj) ho) (boxMinLine_le_boxMinCost hj c cap o₂)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, boxMinCost_empty, boxMinCost_empty]

private lemma continuous_finset_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun o ↦ s.sup' hs (fun j ↦ f j o)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa only [Finset.sup'_singleton] using hf j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    have hfun : (fun o ↦ (Finset.cons j t hjt).sup' (Finset.cons_nonempty hjt) (fun k ↦ f k o)) =
        fun o ↦ max (f j o) (t.sup' ht (fun k ↦ f k o)) :=
      funext fun o ↦ Finset.sup'_cons (f := fun k ↦ f k o) ht
    rw [hfun]
    exact (hf j (Finset.mem_cons_self j t)).max
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Continuity: `boxMinCost s c cap` is continuous everywhere on `ℝ`. -/
theorem boxMinCost_continuous (s : Finset ι) (c cap : ι → ℝ) :
    Continuous (boxMinCost s c cap) := by
  by_cases hs : s.Nonempty
  · have hfun : boxMinCost s c cap = fun o ↦ s.sup' hs (fun j ↦ boxMinLine s c cap (c j) o) :=
      funext fun o ↦ boxMinCost_of_nonempty hs c cap o
    rw [hfun]
    exact continuous_finset_sup' s hs (fun j ↦ boxMinLine s c cap (c j))
      fun j _ ↦ boxMinLine_continuous s c cap (c j)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    have h0 : boxMinCost (∅ : Finset ι) c cap = fun _ ↦ 0 :=
      funext fun _ ↦ boxMinCost_empty c cap _
    rw [h0]
    exact continuous_const

/-- Congruence: `boxMinCost s c cap o` depends on `c` and `cap` only through their values on `s`.
-/
theorem boxMinCost_congr {s : Finset ι} {c₁ c₂ cap₁ cap₂ : ι → ℝ}
    (hc : ∀ j ∈ s, c₁ j = c₂ j) (hcap : ∀ j ∈ s, cap₁ j = cap₂ j) (o : ℝ) :
    boxMinCost s c₁ cap₁ o = boxMinCost s c₂ cap₂ o := by
  by_cases hs : s.Nonempty
  · rw [boxMinCost_of_nonempty hs, boxMinCost_of_nonempty hs]
    exact Finset.sup'_congr hs rfl fun j hj ↦ by rw [hc j hj, boxMinLine_congr hc hcap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, boxMinCost_empty, boxMinCost_empty]

/-- Antitonicity in capacities: increasing capacities on `s` can only decrease `boxMinCost`. -/
theorem boxMinCost_antitone_cap {s : Finset ι} {c cap₁ cap₂ : ι → ℝ}
    (hcap : ∀ j ∈ s, cap₁ j ≤ cap₂ j) (o : ℝ) :
    boxMinCost s c cap₂ o ≤ boxMinCost s c cap₁ o := by
  by_cases hs : s.Nonempty
  · exact (boxMinCost_le_iff hs c cap₂ o _).mpr fun j hj ↦
      le_trans (boxMinLine_antitone_cap hcap (c j) o) (boxMinLine_le_boxMinCost hj c cap₁ o)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, boxMinCost_empty, boxMinCost_empty]

/-- Monotonicity in unit costs on the feasible load interval `[0, ∑ j ∈ s, cap j]`:
increasing unit costs on `s` increases `boxMinCost`. -/
theorem boxMinCost_mono_cost {s : Finset ι} {c₁ c₂ cap : ι → ℝ} {o : ℝ}
    (hcap : ∀ j ∈ s, 0 ≤ cap j) (hc : ∀ j ∈ s, c₁ j ≤ c₂ j)
    (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ j ∈ s, cap j) :
    boxMinCost s c₁ cap o ≤ boxMinCost s c₂ cap o := by
  obtain ⟨φ, hφ, hcost⟩ := exists_isBoxSumFeasible_cost_eq_boxMinCost (c := c₂) hcap ho₀ ho₁
  calc boxMinCost s c₁ cap o ≤ ∑ j ∈ s, c₁ j * φ j := boxMinCost_le_sum_mul hφ
    _ ≤ ∑ j ∈ s, c₂ j * φ j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hc j hj) (hφ.nonneg hj)
    _ = boxMinCost s c₂ cap o := hcost

end BoxMinCost

/-! ### Extended-real domain guard (`boxMinCostTop`) -/

section BoxMinCostTop

variable {ι : Type*}

/-- Extended-real box-constrained minimum cost function, returning `(boxMinCost s c cap o :
WithTop ℝ)` on the feasible load interval `[0, ∑ j ∈ s, cap j]` and `⊤` outside it. -/
noncomputable def boxMinCostTop (s : Finset ι) (c cap : ι → ℝ) (o : ℝ) : WithTop ℝ :=
  if 0 ≤ o ∧ o ≤ ∑ j ∈ s, cap j then (boxMinCost s c cap o : WithTop ℝ) else ⊤

/-- Definitional unfolding lemma for `boxMinCostTop`. -/
theorem boxMinCostTop_def (s : Finset ι) (c cap : ι → ℝ) (o : ℝ) :
    boxMinCostTop s c cap o =
      if 0 ≤ o ∧ o ≤ ∑ j ∈ s, cap j then (boxMinCost s c cap o : WithTop ℝ) else ⊤ := rfl

/-- On the feasible load interval `[0, ∑ j ∈ s, cap j]`, `boxMinCostTop` coincides with the real
value `boxMinCost`. -/
@[simp]
theorem boxMinCostTop_of_mem_Icc {s : Finset ι} {c cap : ι → ℝ} {o : ℝ}
    (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ j ∈ s, cap j) :
    boxMinCostTop s c cap o = (boxMinCost s c cap o : WithTop ℝ) := by
  rw [boxMinCostTop, ite_eq_left]
  exact ⟨ho₀, ho₁⟩

/-- Above total capacity (`∑ j ∈ s, cap j < o`), `boxMinCostTop` evaluates to `⊤`. -/
@[simp]
theorem boxMinCostTop_eq_top_of_gt {s : Finset ι} {c cap : ι → ℝ} {o : ℝ}
    (h : ∑ j ∈ s, cap j < o) :
    boxMinCostTop s c cap o = ⊤ := by
  rw [boxMinCostTop, ite_eq_right]
  exact fun hmem ↦ (not_le_of_gt h hmem.2).elim

/-- Below zero load (`o < 0`), `boxMinCostTop` evaluates to `⊤`. -/
@[simp]
theorem boxMinCostTop_eq_top_of_neg {s : Finset ι} {c cap : ι → ℝ} {o : ℝ} (h : o < 0) :
    boxMinCostTop s c cap o = ⊤ := by
  rw [boxMinCostTop, ite_eq_right]
  exact fun hmem ↦ (not_le_of_gt h hmem.1).elim

/-- Exact characterization of the `⊤`-domain of `boxMinCostTop`. -/
theorem boxMinCostTop_eq_top_iff (s : Finset ι) (c cap : ι → ℝ) (o : ℝ) :
    boxMinCostTop s c cap o = ⊤ ↔ o < 0 ∨ ∑ j ∈ s, cap j < o := by
  by_cases h : 0 ≤ o ∧ o ≤ ∑ j ∈ s, cap j
  · simp [boxMinCostTop_of_mem_Icc h.1 h.2, not_lt.mpr h.1, not_lt.mpr h.2]
  · have htop : boxMinCostTop s c cap o = ⊤ := by
      rw [boxMinCostTop, ite_eq_right]
      exact fun hmem ↦ (h hmem).elim
    rw [htop]
    push Not at h
    constructor
    · intro _
      rcases lt_or_ge o 0 with ho | ho
      · exact Or.inl ho
      · exact Or.inr (h ho)
    · intro _; rfl

/-- At zero load with nonnegative capacities on `s`, `boxMinCostTop` equals `0`. -/
theorem boxMinCostTop_zero {s : Finset ι} {c cap : ι → ℝ} (hcap : ∀ j ∈ s, 0 ≤ cap j) :
    boxMinCostTop s c cap 0 = 0 := by
  rw [boxMinCostTop_of_mem_Icc le_rfl (Finset.sum_nonneg hcap), boxMinCost_zero hcap]
  rfl

/-- Extended-real weak duality: for every box-sum feasible allocation `φ`,
`boxMinCostTop s c cap o ≤ ((∑ j ∈ s, c j * φ j : ℝ) : WithTop ℝ)`. -/
theorem boxMinCostTop_le_sum_mul {s : Finset ι} {c cap φ : ι → ℝ} {o : ℝ}
    (hφ : IsBoxSumFeasible s cap o φ) :
    boxMinCostTop s c cap o ≤ ((∑ j ∈ s, c j * φ j : ℝ) : WithTop ℝ) := by
  rw [boxMinCostTop_of_mem_Icc hφ.load_nonneg hφ.load_le_sum_cap]
  exact WithTop.coe_le_coe.mpr (boxMinCost_le_sum_mul hφ)

/-- Monotonicity on `[0, ∞)`: when all unit costs on `s` are nonnegative, `0 ≤ o₁ ≤ o₂` implies
`boxMinCostTop s c cap o₁ ≤ boxMinCostTop s c cap o₂`. -/
theorem boxMinCostTop_mono_of_nonneg {s : Finset ι} {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (cap : ι → ℝ) {o₁ o₂ : ℝ} (ho₁ : 0 ≤ o₁) (hle : o₁ ≤ o₂) :
    boxMinCostTop s c cap o₁ ≤ boxMinCostTop s c cap o₂ := by
  by_cases ho₂ : o₂ ≤ ∑ j ∈ s, cap j
  · rw [boxMinCostTop_of_mem_Icc ho₁ (le_trans hle ho₂),
      boxMinCostTop_of_mem_Icc (le_trans ho₁ hle) ho₂]
    exact WithTop.coe_le_coe.mpr (boxMinCost_mono hc cap hle)
  · rw [boxMinCostTop_eq_top_of_gt (lt_of_not_ge ho₂)]
    exact le_top

/-- `MonotoneOn` packaging of `boxMinCostTop_mono_of_nonneg` on `Set.Ici 0`. -/
theorem monotoneOn_boxMinCostTop_Ici {s : Finset ι} {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (cap : ι → ℝ) : MonotoneOn (boxMinCostTop s c cap) (Set.Ici 0) :=
  fun _ ho₁ _ _ hle ↦ boxMinCostTop_mono_of_nonneg hc cap (Set.mem_Ici.mp ho₁) hle

/-- Antitonicity of `boxMinCostTop` in capacities on `s` for every target load `o : ℝ`. -/
theorem boxMinCostTop_antitone_cap {s : Finset ι} {c cap₁ cap₂ : ι → ℝ}
    (hcap : ∀ j ∈ s, cap₁ j ≤ cap₂ j) (o : ℝ) :
    boxMinCostTop s c cap₂ o ≤ boxMinCostTop s c cap₁ o := by
  by_cases h₁ : 0 ≤ o ∧ o ≤ ∑ j ∈ s, cap₁ j
  · have h₂ : o ≤ ∑ j ∈ s, cap₂ j := le_trans h₁.2 (Finset.sum_le_sum hcap)
    rw [boxMinCostTop_of_mem_Icc h₁.1 h₂, boxMinCostTop_of_mem_Icc h₁.1 h₁.2]
    exact WithTop.coe_le_coe.mpr (boxMinCost_antitone_cap hcap o)
  · have htop : boxMinCostTop s c cap₁ o = ⊤ := by
      rw [boxMinCostTop, ite_eq_right]
      exact fun hmem ↦ (h₁ hmem).elim
    rw [htop]
    exact le_top

end BoxMinCostTop

/-! ### Non-vacuity, multi-piece evaluation, and sharpness witnesses -/

section Witnesses

/-- Concrete two-item box-minimization witness on `Fin 2` with unit costs `(2, 5)` and capacities
`(3, 4)`: verifies exact piecewise-linear evaluations across the breakpoint `o = 3` (at `o = 0`,
`2`, `3`, `5`, `7`), optimal vs. suboptimal feasible allocations at `o = 5`, infeasibility above
total capacity `7`, and `boxMinCostTop = ⊤` at `o = 8`. -/
theorem boxMinCost_twoItem_witness :
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    let cap : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 4
    let φOpt : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 2
    let φSub : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 4
    boxMinCost Finset.univ c cap 0 = 0 ∧
      boxMinCost Finset.univ c cap 2 = 4 ∧
      boxMinCost Finset.univ c cap 3 = 6 ∧
      boxMinCost Finset.univ c cap 5 = 16 ∧
      boxMinCost Finset.univ c cap 7 = 26 ∧
      IsBoxSumFeasible Finset.univ cap 5 φOpt ∧
      ∑ j : Fin 2, c j * φOpt j = 16 ∧
      IsBoxSumFeasible Finset.univ cap 5 φSub ∧
      boxMinCost Finset.univ c cap 5 < ∑ j : Fin 2, c j * φSub j ∧
      (¬ ∃ φ, IsBoxSumFeasible Finset.univ cap 8 φ) ∧
      boxMinCostTop Finset.univ c cap 8 = ⊤ := by
  intro c cap φOpt φSub
  have hcap : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ cap j := by
    intro j _; fin_cases j <;> norm_num [cap]
  have hsumCap : ∑ j : Fin 2, cap j = 7 := by rw [Fin.sum_univ_two]; norm_num [cap]
  have h0 : boxMinCost Finset.univ c cap 0 = 0 := boxMinCost_zero hcap
  have h7 : boxMinCost Finset.univ c cap 7 = 26 := by
    rw [← hsumCap, boxMinCost_sum_cap hcap, Fin.sum_univ_two]; norm_num [c, cap]
  have h2 : boxMinCost Finset.univ c cap 2 = 4 := by
    refine le_antisymm ((boxMinCost_le_iff Finset.univ_nonempty c cap 2 4).mpr fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [boxMinLine, Fin.sum_univ_two, c, cap] <;> norm_num
    · refine le_trans ?_ (boxMinLine_le_boxMinCost (Finset.mem_univ (0 : Fin 2)) c cap 2)
      simp [boxMinLine, Fin.sum_univ_two, c, cap]
      norm_num
  have h3 : boxMinCost Finset.univ c cap 3 = 6 := by
    refine le_antisymm ((boxMinCost_le_iff Finset.univ_nonempty c cap 3 6).mpr fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [boxMinLine, Fin.sum_univ_two, c, cap] <;> norm_num
    · refine le_trans ?_ (boxMinLine_le_boxMinCost (Finset.mem_univ (0 : Fin 2)) c cap 3)
      simp [boxMinLine, Fin.sum_univ_two, c, cap]
      norm_num
  have h5 : boxMinCost Finset.univ c cap 5 = 16 := by
    refine le_antisymm ((boxMinCost_le_iff Finset.univ_nonempty c cap 5 16).mpr fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [boxMinLine, Fin.sum_univ_two, c, cap] <;> norm_num
    · refine le_trans ?_ (boxMinLine_le_boxMinCost (Finset.mem_univ (1 : Fin 2)) c cap 5)
      simp [boxMinLine, Fin.sum_univ_two, c, cap]
      norm_num
  have hOpt : IsBoxSumFeasible Finset.univ cap 5 φOpt := by
    refine ⟨fun j _ ↦ ?_, by rw [Fin.sum_univ_two]; norm_num [φOpt]⟩
    fin_cases j <;> norm_num [cap, φOpt]
  have hOptCost : ∑ j : Fin 2, c j * φOpt j = 16 := by
    rw [Fin.sum_univ_two]; norm_num [c, φOpt]
  have hSub : IsBoxSumFeasible Finset.univ cap 5 φSub := by
    refine ⟨fun j _ ↦ ?_, by rw [Fin.sum_univ_two]; norm_num [φSub]⟩
    fin_cases j <;> norm_num [cap, φSub]
  have hSubStrict : boxMinCost Finset.univ c cap 5 < ∑ j : Fin 2, c j * φSub j := by
    rw [h5, Fin.sum_univ_two]; norm_num [c, φSub]
  have hInfeas : ¬ ∃ φ, IsBoxSumFeasible Finset.univ cap 8 φ := by
    rw [exists_isBoxSumFeasible_iff hcap 8, hsumCap]; norm_num
  have hTop : boxMinCostTop Finset.univ c cap 8 = ⊤ :=
    boxMinCostTop_eq_top_of_gt (by rw [hsumCap]; norm_num)
  exact ⟨h0, h2, h3, h5, h7, hOpt, hOptCost, hSub, hSubStrict, hInfeas, hTop⟩

/-- Linear epigraph equivalence witness on the two-item `Fin 2` instance at load `o = 5`:
`t = 16` satisfies the supporting-line epigraph system (tight at item `1`), whereas `t = 15`
violates the epigraph inequality. -/
theorem boxMinCost_twoItem_epigraph_witness :
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    let cap : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 4
    (0 ≤ (16 : ℝ) ∧ ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        boxMinLine Finset.univ c cap (c j) 5 ≤ 16) ∧
      boxMinCost Finset.univ c cap 5 ≤ 16 ∧
      ¬ (0 ≤ (15 : ℝ) ∧ ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        boxMinLine Finset.univ c cap (c j) 5 ≤ 15) := by
  intro c cap
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ c j := by
    intro j _; fin_cases j <;> norm_num [c]
  have h5 : boxMinCost Finset.univ c cap 5 = 16 := boxMinCost_twoItem_witness.2.2.2.1
  have h16 : boxMinCost Finset.univ c cap 5 ≤ 16 := by rw [h5]
  have h15 : ¬ boxMinCost Finset.univ c cap 5 ≤ 15 := by rw [h5]; norm_num
  exact ⟨(boxMinCost_le_iff_nonneg hc cap (by norm_num : (0 : ℝ) ≤ 5) 16).mp h16,
    h16,
    fun h ↦ h15 ((boxMinCost_le_iff_nonneg hc cap (by norm_num : (0 : ℝ) ≤ 5) 15).mpr h)⟩

/-- Concrete three-item box-minimization witness on `Fin 3` with distinct costs `(1, 4, 10)` and
capacities `(2, 3, 5)` (breakpoints at `2` and `5`, total capacity `10`): verifies exact
evaluations in all three linear segments (`o = 1`, `4`, `8`) together with finite and `⊤`
evaluations of `boxMinCostTop`. -/
theorem boxMinCost_threeItem_witness :
    let c : Fin 3 → ℝ := ![1, 4, 10]
    let cap : Fin 3 → ℝ := ![2, 3, 5]
    boxMinCost Finset.univ c cap 1 = 1 ∧
      boxMinCost Finset.univ c cap 4 = 10 ∧
      boxMinCost Finset.univ c cap 8 = 44 ∧
      boxMinCostTop Finset.univ c cap 8 = (44 : WithTop ℝ) ∧
      boxMinCostTop Finset.univ c cap 11 = ⊤ ∧
      boxMinCostTop Finset.univ c cap (-1) = ⊤ := by
  intro c cap
  have hsumCap : ∑ j : Fin 3, cap j = 10 := by rw [Fin.sum_univ_three]; norm_num [cap]
  have h1 : boxMinCost Finset.univ c cap 1 = 1 := by
    refine le_antisymm ((boxMinCost_le_iff Finset.univ_nonempty c cap 1 1).mpr fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [boxMinLine, Fin.sum_univ_three, c, cap] <;> norm_num
    · refine le_trans ?_ (boxMinLine_le_boxMinCost (Finset.mem_univ (0 : Fin 3)) c cap 1)
      simp [boxMinLine, Fin.sum_univ_three, c, cap]
  have h4 : boxMinCost Finset.univ c cap 4 = 10 := by
    refine le_antisymm ((boxMinCost_le_iff Finset.univ_nonempty c cap 4 10).mpr fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [boxMinLine, Fin.sum_univ_three, c, cap] <;> norm_num
    · refine le_trans ?_ (boxMinLine_le_boxMinCost (Finset.mem_univ (1 : Fin 3)) c cap 4)
      simp [boxMinLine, Fin.sum_univ_three, c, cap]
      norm_num
  have h8 : boxMinCost Finset.univ c cap 8 = 44 := by
    refine le_antisymm ((boxMinCost_le_iff Finset.univ_nonempty c cap 8 44).mpr fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [boxMinLine, Fin.sum_univ_three, c, cap] <;> norm_num
    · refine le_trans ?_ (boxMinLine_le_boxMinCost (Finset.mem_univ (2 : Fin 3)) c cap 8)
      simp [boxMinLine, Fin.sum_univ_three, c, cap]
      norm_num
  have hTop8 : boxMinCostTop Finset.univ c cap 8 = (44 : WithTop ℝ) := by
    rw [boxMinCostTop_of_mem_Icc (by norm_num) (by rw [hsumCap]; norm_num), h8]
    rfl
  have hTop11 : boxMinCostTop Finset.univ c cap 11 = ⊤ :=
    boxMinCostTop_eq_top_of_gt (by rw [hsumCap]; norm_num)
  have hTopNeg : boxMinCostTop Finset.univ c cap (-1) = ⊤ :=
    boxMinCostTop_eq_top_of_neg (by norm_num)
  exact ⟨h1, h4, h8, hTop8, hTop11, hTopNeg⟩

/-- Sharpness witness for the nonnegative-cost hypothesis in `boxMinCost_mono`: with unit costs
`(-1, 1)` and unit capacities `(1, 1)` on `Fin 2`, `boxMinCost` drops from `0` at `o = 0` to `-1`
at `o = 1`, refuting monotonicity. -/
theorem not_monotone_boxMinCost_neg_cost_witness :
    let c : Fin 2 → ℝ := ![-1, 1]
    let cap : Fin 2 → ℝ := ![1, 1]
    ¬ Monotone (boxMinCost Finset.univ c cap) := by
  intro c cap hmono
  have hcap : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ cap j := by
    intro j _; fin_cases j <;> norm_num [cap]
  have h0 : boxMinCost Finset.univ c cap 0 = 0 := boxMinCost_zero hcap
  have h1 : boxMinCost Finset.univ c cap 1 ≤ -1 :=
    (boxMinCost_le_iff Finset.univ_nonempty c cap 1 (-1)).mpr fun j _ ↦ by
      fin_cases j <;> simp [boxMinLine, Fin.sum_univ_two, c, cap]
  have hle := hmono (by norm_num : (0 : ℝ) ≤ 1)
  linarith

end Witnesses

end Optimization
