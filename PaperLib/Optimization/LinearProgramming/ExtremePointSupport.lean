module

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Convex.Extreme

/-!
# Standard-Form Linear Programming Feasible Polyhedra and Extreme-Point Support Bounds

This module develops the polyhedral geometry and support cardinality bounds for extreme points
(basic feasible solutions) of standard-form linear programs `{x : n → ℝ | A *ᵥ x = b ∧ 0 ≤ x}`:

1. **Primal feasible polyhedron**: `LinearProgramming.primalFeasibleSet`, convexity
   (`LinearProgramming.convex_primalFeasibleSet`), and topological closedness
   (`LinearProgramming.isClosed_primalFeasibleSet`).
2. **Extreme-point column linear independence**: `x : n → ℝ` lies in
   `(primalFeasibleSet A b).extremePoints ℝ` if and only if `x` is primal feasible and the active
   columns `fun i : m ↦ A i j.1` indexed by `{j : n // x j ≠ 0}` are linearly independent over `ℝ`
   (`LinearProgramming.mem_extremePoints_primalFeasibleSet_iff`).
3. **Basic feasible support bound**: over finite constraint and variable index types `m` and `n`,
   any extreme point `x` of `primalFeasibleSet A b` has at most `Fintype.card m` nonzero
   coordinates (`LinearProgramming.card_support_le_of_mem_extremePoints_primalFeasibleSet`).

## Main declarations

- `LinearProgramming.primalFeasibleSet`, `LinearProgramming.primalFeasibleSet_def`,
  `LinearProgramming.mem_primalFeasibleSet_iff`.
- `LinearProgramming.convex_primalFeasibleSet`, `LinearProgramming.isClosed_primalFeasibleSet`.
- `LinearProgramming.mem_extremePoints_primalFeasibleSet_iff`.
- `LinearProgramming.card_support_le_of_mem_extremePoints_primalFeasibleSet`.

## References

* Melvin Drent, Poulad Moradi, Joachim Arts, *Efficient Emission Reduction Through Dynamic
  Supply Mode Selection*, arXiv:2207.11099 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

section StandardExtremePoints
variable {m n : Type*} [Fintype n]

/-- The primal feasible polyhedron `{x : n → ℝ | IsPrimalFeasible A b x}` of a standard-form LP. -/
def primalFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | IsPrimalFeasible A b x}

lemma primalFeasibleSet_def (A : Matrix m n ℝ) (b : m → ℝ) :
    primalFeasibleSet A b = {x | IsPrimalFeasible A b x} := rfl

@[simp, grind =] lemma mem_primalFeasibleSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ primalFeasibleSet A b ↔ IsPrimalFeasible A b x := .rfl

/-- The primal feasible set of any standard-form LP over `ℝ` is convex. -/
theorem convex_primalFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (primalFeasibleSet A b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_primalFeasibleSet_iff, isPrimalFeasible_iff]
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg hu (hx.nonneg j)) (mul_nonneg hv (hy.nonneg j))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.mulVec_eq, hy.mulVec_eq,
    ← add_smul, huv, one_smul]

/-- The primal feasible set of any standard-form LP over `ℝ` is closed in `n → ℝ`. -/
theorem isClosed_primalFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (primalFeasibleSet A b) := by
  have hEq : primalFeasibleSet A b =
      (⋂ i : m, {x : n → ℝ | (∑ j : n, A i j * x j) = b i}) ∩
        ⋂ j : n, {x : n → ℝ | 0 ≤ x j} := by
    ext x
    simp [mem_primalFeasibleSet_iff, isPrimalFeasible_iff, funext_iff, Matrix.mulVec, dotProduct]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun j ↦ ?_)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (continuous_apply j)

/-- **Extreme-point column linear independence**: a vector `x : n → ℝ` is an extreme point of
`primalFeasibleSet A b` if and only if `x` is primal feasible and the active columns
`fun i : m ↦ A i j.1` indexed by `{j : n // x j ≠ 0}` are linearly independent over `ℝ`. -/
theorem mem_extremePoints_primalFeasibleSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ (primalFeasibleSet A b).extremePoints ℝ ↔
      IsPrimalFeasible A b x ∧
        LinearIndependent ℝ (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val) := by
  classical
  rw [mem_extremePoints_iff_left]
  refine ⟨fun ⟨hx, hext⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hli⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j₀
    by_contra hj₀
    let d : n → ℝ := fun j ↦ if h : x j ≠ 0 then g ⟨j, h⟩ else 0
    have hAd : A *ᵥ d = 0 := funext fun i ↦ by
      have hi := congrFun hg i
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      calc (A *ᵥ d) i
          = ∑ j : n, A i j * d j := rfl
        _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ x j ≠ 0), A i j * d j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            simp [d, hj]
        _ = ∑ j : {j : n // x j ≠ 0}, A i j.val * d j.val :=
            Finset.sum_subtype (Finset.univ.filter fun j : n ↦ x j ≠ 0)
              (fun _ ↦ by simp) (fun j ↦ A i j * d j)
        _ = ∑ j : {j : n // x j ≠ 0}, g j * A i j.val := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [d, j.property, mul_comm]
        _ = 0 := hi
    let xMin : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ fun j : {j : n // x j ≠ 0} ↦ x j.val
    have hxMin_pos : 0 < xMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦
      lt_of_le_of_ne (hx.nonneg j.val) (Ne.symm j.property)
    let M : ℝ := 1 + ∑ j : n, |d j|
    have hM_pos : 0 < M := by
      have hsum : 0 ≤ ∑ j : n, |d j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let ε : ℝ := xMin / (2 * M)
    have hε_pos : 0 < ε := div_pos hxMin_pos (by linarith)
    have hbound : ∀ j : n, ε * |d j| ≤ x j := fun j ↦ by
      by_cases hj : x j ≠ 0
      · have hxmin_le : xMin ≤ x j :=
          Finset.inf'_le (fun u : {j : n // x j ≠ 0} ↦ x u.val) (Finset.mem_univ ⟨j, hj⟩)
        have hdj_le : |d j| ≤ 2 * M := by
          have hle : |d j| ≤ ∑ k : n, |d k| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg (d k)) (Finset.mem_univ j)
          linarith
        calc ε * |d j|
            = xMin / (2 * M) * |d j| := rfl
          _ ≤ xMin / (2 * M) * (2 * M) :=
              mul_le_mul_of_nonneg_left hdj_le (div_nonneg hxMin_pos.le (by linarith))
          _ = xMin := div_mul_cancel₀ xMin (by linarith)
          _ ≤ x j := hxmin_le
      · push Not at hj
        simp [d, hj]
    have hy : x + ε • d ∈ primalFeasibleSet A b := by
      rw [mem_primalFeasibleSet_iff, isPrimalFeasible_iff]
      refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.mulVec_eq, hAd, smul_zero, add_zero],
        fun j ↦ ?_⟩
      have hb := hbound j
      have hneg : -(ε * |d j|) ≤ ε * d j := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le (d j)) hε_pos.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hz : x - ε • d ∈ primalFeasibleSet A b := by
      rw [mem_primalFeasibleSet_iff, isPrimalFeasible_iff]
      refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.mulVec_eq, hAd, smul_zero, sub_zero],
        fun j ↦ ?_⟩
      have hb := hbound j
      have hpos : ε * d j ≤ ε * |d j| :=
        mul_le_mul_of_nonneg_left (le_abs_self (d j)) hε_pos.le
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hseg : x ∈ openSegment ℝ (x + ε • d) (x - ε • d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp; ring⟩
    have hyx : x + ε • d = x := hext _ hy _ hz hseg
    have hdj₀ : ε * g j₀ = 0 := by
      have h0 := congrFun hyx j₀.val
      have hd0 : d j₀.val = g j₀ := by
        dsimp only [d]
        split_ifs with h
        · rfl
        · exact False.elim (h j₀.property)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0] at h0
      linarith
    exact hj₀ ((mul_eq_zero.mp hdj₀).resolve_left hε_pos.ne')
  · intro y hy z hz ⟨a, bSeg, ha, hbSeg, hab, hcomb⟩
    have hyz_zero : ∀ j : n, x j = 0 → y j = 0 := fun j hxj ↦ by
      have hj := congrFun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxj] at hj
      have h1 : 0 ≤ a * y j := mul_nonneg ha.le (hy.nonneg j)
      have h2 : 0 ≤ bSeg * z j := mul_nonneg hbSeg.le (hz.nonneg j)
      have hay : a * y j = 0 := by linarith
      exact (mul_eq_zero.mp hay).resolve_left ha.ne'
    have hrel : ∑ j : {j : n // x j ≠ 0}, (y j.val - x j.val) • (fun i : m ↦ A i j.val) = 0 := by
      ext i
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : {j : n // x j ≠ 0}, (y j.val - x j.val) * A i j.val
          = ∑ j : {j : n // x j ≠ 0}, A i j.val * (y j.val - x j.val) :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ x j ≠ 0), A i j * (y j - x j) := by
            rw [← Finset.sum_subtype (Finset.univ.filter fun j : n ↦ x j ≠ 0)
              (fun _ ↦ by simp) (fun j ↦ A i j * (y j - x j))]
        _ = ∑ j : n, A i j * (y j - x j) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            rw [hyz_zero j hj, hj, sub_self, mul_zero]
        _ = (A *ᵥ y) i - (A *ᵥ x) i := by
            simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        _ = 0 := by rw [hy.mulVec_eq, hx.mulVec_eq, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli (fun j ↦ y j.val - x j.val) hrel
    ext j
    by_cases hj : x j ≠ 0
    · exact sub_eq_zero.mp (hzero ⟨j, hj⟩)
    · push Not at hj
      rw [hyz_zero j hj, hj]

/-- **Basic feasible support bound**: any extreme point `x` of `primalFeasibleSet A b` over finite
constraint and variable index types `m` and `n` has at most `Fintype.card m` nonzero coordinates. -/
theorem card_support_le_of_mem_extremePoints_primalFeasibleSet [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (primalFeasibleSet A b).extremePoints ℝ) :
    (Finset.univ.filter fun j : n ↦ x j ≠ 0).card ≤ Fintype.card m := by
  have hli := (mem_extremePoints_primalFeasibleSet_iff.mp hx).2
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_subtype] at hcard
  exact hcard

end StandardExtremePoints

end LinearProgramming
