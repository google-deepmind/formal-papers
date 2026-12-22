module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import PaperLib.NumericalAnalysis.Approximation.KnotVector

/-!
# Clamped Knot Grids and Piecewise-Polynomial Spline Spaces

Defines `BSpline.KnotVector.IsClampedGrid`, `BSpline.KnotVector.knotMultAt`,
`BSpline.clampedBasisFun`, `BSpline.splineSpace`, `BSpline.IsPiecewisePolySpline`,
and fundamental knot-span membership lemmas.

## Main declarations

* `BSpline.KnotVector.IsClampedGrid`, `BSpline.KnotVector.knotMultAt`,
  `BSpline.clampedBasisFun`, `BSpline.clampedBasisFun_nonneg`,
  `BSpline.clampedBasisFun_eq_zero_of_notMem`, `BSpline.sum_clampedBasisFun_eq_one`,
  `BSpline.splineSpace`, `BSpline.IsPiecewisePolySpline`, `BSpline.exists_mem_Ico_knotSpan`,
  `BSpline.unique_mem_Ico_knotSpan`

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace BSpline

/-! ### 1. Clamped Knot Grids and Piecewise-Polynomial Spline Spaces -/

namespace KnotVector

/-- Admissible knot vector with endpoint multiplicities `degree + 1`. -/
def IsClampedGrid (Ξ : KnotVector) : Prop :=
  Ξ.IsAdmissible ∧ Ξ.mult 0 = Ξ.degree + 1 ∧ Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1

theorem isClampedGrid_def (Ξ : KnotVector) :
    Ξ.IsClampedGrid = (Ξ.IsAdmissible ∧ Ξ.mult 0 = Ξ.degree + 1 ∧
      Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1) := rfl

@[grind =]
theorem isClampedGrid_iff (Ξ : KnotVector) :
    Ξ.IsClampedGrid ↔ Ξ.IsAdmissible ∧ Ξ.mult 0 = Ξ.degree + 1 ∧
      Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1 := Iff.rfl

theorem IsClampedGrid.isAdmissible {Ξ : KnotVector} (h : Ξ.IsClampedGrid) : Ξ.IsAdmissible := h.1

theorem IsClampedGrid.mult_zero {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.mult 0 = Ξ.degree + 1 := h.2.1

theorem IsClampedGrid.mult_last {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1 := h.2.2

/-- Every open knot vector is a clamped grid. -/
theorem IsOpen.isClampedGrid {Ξ : KnotVector} (h : Ξ.IsOpen) : Ξ.IsClampedGrid :=
  ⟨h.isAdmissible, h.mult_zero, h.mult_last⟩

theorem IsClampedGrid.two_mul_degree_add_one_le_totalKnots {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    2 * (Ξ.degree + 1) ≤ Ξ.totalKnots := by
  have hne : (0 : Fin (Ξ.numIntervals + 1)) ≠ Fin.last Ξ.numIntervals := fun heq ↦ by
    have := congrArg Fin.val heq; simp only [Fin.val_zero, Fin.val_last] at this
    have := h.isAdmissible.numIntervals_pos; omega
  have hle : ∑ i ∈ ({0, Fin.last Ξ.numIntervals} : Finset _), Ξ.mult i ≤ Ξ.totalKnots := by
    rw [totalKnots_def]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne, h.mult_zero, h.mult_last] at hle; omega

theorem IsClampedGrid.degree_add_one_le_numBasis {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.degree + 1 ≤ Ξ.numBasis := by
  have := h.two_mul_degree_add_one_le_totalKnots; rw [numBasis_def]; omega

theorem IsClampedGrid.numBasis_pos {Ξ : KnotVector} (h : Ξ.IsClampedGrid) : 0 < Ξ.numBasis :=
  lt_of_lt_of_le (Nat.succ_pos _) h.degree_add_one_le_numBasis

theorem IsClampedGrid.totalKnots_eq_numBasis_add {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.totalKnots = Ξ.numBasis + Ξ.degree + 1 := by
  have := h.two_mul_degree_add_one_le_totalKnots; rw [numBasis_def]; omega

theorem IsClampedGrid.prevCumMult_last {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.prevCumMult (Fin.last Ξ.numIntervals) = Ξ.numBasis := by
  rw [prevCumMult_def, cumMult_last, h.mult_last, h.totalKnots_eq_numBasis_add]; omega

theorem IsClampedGrid.firstKnot_lt_lastKnot {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.firstKnot < Ξ.lastKnot := by
  rw [firstKnot_def, lastKnot_def]
  exact h.isAdmissible.strictMono_knot (by
    change (0 : ℕ) < Ξ.numIntervals; exact h.isAdmissible.numIntervals_pos)

theorem IsClampedGrid.expandedKnot_eq_firstKnot_of_le {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    {idx : ℕ} (hidx : idx ≤ Ξ.degree) : Ξ.expandedKnot idx = Ξ.firstKnot := by
  rw [firstKnot_def]
  exact Ξ.expandedKnot_eq_of_mem_block (by simp) (by rw [cumMult_zero, h.mult_zero]; omega)

theorem IsClampedGrid.expandedKnot_eq_lastKnot_of_ge {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    {idx : ℕ} (hidx : Ξ.numBasis ≤ idx) : Ξ.expandedKnot idx = Ξ.lastKnot := by
  rw [lastKnot_def]
  rcases lt_or_ge idx Ξ.totalKnots with hlt | hge
  · exact Ξ.expandedKnot_eq_of_mem_block (h.prevCumMult_last ▸ hidx) (by rwa [cumMult_last])
  · exact Ξ.expandedKnot_eq_last_of_ge hge

theorem IsClampedGrid.expandedKnot_lt_add_succ {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    {r : ℕ} (hr : r < Ξ.numBasis) :
    Ξ.expandedKnot r < Ξ.expandedKnot (r + Ξ.degree + 1) := by
  have hadm := h.isAdmissible
  refine lt_of_le_of_ne (Ξ.expandedKnot_monotone hadm (by omega)) fun heq ↦ ?_
  have hr_lt_last : Ξ.expandedKnot r < Ξ.lastKnot := by
    let eLast : Fin Ξ.numIntervals := ⟨Ξ.numIntervals - 1, Nat.sub_lt hadm.numIntervals_pos one_pos⟩
    have heSucc : eLast.succ = Fin.last Ξ.numIntervals := by
      ext; simp only [eLast, Fin.val_succ, Fin.val_last]; have := hadm.numIntervals_pos; omega
    have hcum : r < Ξ.cumMult eLast.castSucc := by
      rw [← prevCumMult_succ, heSucc, h.prevCumMult_last]; exact hr
    rw [lastKnot_def]
    exact ((Ξ.expandedKnot_le_knot_iff hadm (Fin.castSucc_lt_last eLast) r).mpr hcum).trans_lt
      (hadm.strictMono_knot (Fin.castSucc_lt_last eLast))
  let S := Finset.univ.filter (fun i : Fin (Ξ.numIntervals + 1) ↦ r < Ξ.cumMult i)
  have hS : S.Nonempty := ⟨Fin.last Ξ.numIntervals, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [cumMult_last, h.totalKnots_eq_numBasis_add]; omega⟩⟩
  let i := S.min' hS
  have heq_i : Ξ.expandedKnot r = Ξ.knot i := by
    rw [expandedKnot_def]; simp only [S] at hS ⊢; exact dite_eq_left hS
  have hi_lt : i < Fin.last Ξ.numIntervals := lt_of_le_of_ne (Fin.le_last i) fun hi_last ↦ by
    rw [hi_last, ← lastKnot_def] at heq_i; exact hr_lt_last.ne heq_i
  have hblk1 := (Ξ.expandedKnot_eq_knot_iff hadm hi_lt r).mp heq_i
  have hblk2 := (Ξ.expandedKnot_eq_knot_iff hadm hi_lt (r + Ξ.degree + 1)).mp (heq.symm.trans heq_i)
  have hmult := hadm.mult_le i; have hadd := Ξ.prevCumMult_add_mult i; omega

/-- Multiplicity of `x : ℝ` in `Ξ` (`0` if `x` is not a breakpoint of `Ξ`). -/
noncomputable def knotMultAt (Ξ : KnotVector) (x : ℝ) : ℕ :=
  ∑ i : Fin (Ξ.numIntervals + 1), if Ξ.knot i = x then Ξ.mult i else 0

theorem knotMultAt_def (Ξ : KnotVector) (x : ℝ) :
    Ξ.knotMultAt x = ∑ i : Fin (Ξ.numIntervals + 1), if Ξ.knot i = x then Ξ.mult i else 0 := rfl

@[grind =]
theorem knotMultAt_apply (Ξ : KnotVector) (x : ℝ) :
    Ξ.knotMultAt x = ∑ i : Fin (Ξ.numIntervals + 1), if Ξ.knot i = x then Ξ.mult i else 0 := rfl

@[grind =]
theorem knotMultAt_knot {Ξ : KnotVector} (h : Ξ.IsAdmissible) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.knotMultAt (Ξ.knot i) = Ξ.mult i := by
  rw [knotMultAt_apply, Finset.sum_eq_single i (fun j _ hj ↦
    ite_eq_right fun heq ↦ hj (h.strictMono_knot.injective heq))
    (fun hn ↦ absurd (Finset.mem_univ i) hn), ite_eq_left rfl]

theorem knotMultAt_eq_zero_of_notMem {Ξ : KnotVector} {x : ℝ}
    (hx : ∀ i : Fin (Ξ.numIntervals + 1), Ξ.knot i ≠ x) : Ξ.knotMultAt x = 0 := by
  rw [knotMultAt_apply]; exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hx i)

theorem knotMultAt_pos_iff {Ξ : KnotVector} (h : Ξ.IsAdmissible) (x : ℝ) :
    0 < Ξ.knotMultAt x ↔ ∃ i : Fin (Ξ.numIntervals + 1), Ξ.knot i = x := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ ?_, fun ⟨i, hi⟩ ↦ by
    rw [← hi, knotMultAt_knot h i]; exact h.mult_pos i⟩
  push Not at hnot; rw [knotMultAt_eq_zero_of_notMem hnot] at hpos; exact Nat.lt_irrefl 0 hpos

theorem knotMultAt_le_degree_add_one {Ξ : KnotVector} (h : Ξ.IsAdmissible) (x : ℝ) :
    Ξ.knotMultAt x ≤ Ξ.degree + 1 := by
  by_cases hx : ∃ i, Ξ.knot i = x
  · obtain ⟨i, rfl⟩ := hx; rw [knotMultAt_knot h i]; exact h.mult_le i
  · push Not at hx; rw [knotMultAt_eq_zero_of_notMem hx]; exact Nat.zero_le _

end KnotVector

open KnotVector

/-- The `i`-th clamped B-spline basis function attached to a `KnotVector`. -/
noncomputable def clampedBasisFun (Ξ : KnotVector) (i : ℕ) (x : ℝ) : ℝ :=
  clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i x

theorem clampedBasisFun_def (Ξ : KnotVector) (i : ℕ) :
    clampedBasisFun Ξ i = fun x ↦ clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i x := rfl

@[simp, grind =]
theorem clampedBasisFun_apply (Ξ : KnotVector) (i : ℕ) (x : ℝ) :
    clampedBasisFun Ξ i x = clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i x := rfl

theorem clampedBasisFun_eq_basis_of_lt {Ξ : KnotVector} (h : Ξ.IsClampedGrid) (i : ℕ) {x : ℝ}
    (hx : x < Ξ.lastKnot) : clampedBasisFun Ξ i x = basis Ξ.expandedKnot Ξ.degree i x := by
  have hN := h.numBasis_pos
  have hlast := h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)
  rw [clampedBasisFun_apply]; exact clampedBasis_eq_basis_of_lt _ _ _ _ (hlast.symm ▸ hx)

theorem clampedBasisFun_lastKnot {Ξ : KnotVector} (h : Ξ.IsClampedGrid) (i : ℕ) :
    clampedBasisFun Ξ i Ξ.lastKnot = if i = Ξ.numBasis - 1 then 1 else 0 := by
  have hN := h.numBasis_pos; have hdeg := h.degree_add_one_le_numBasis
  have hlast := h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)
  have hlt : Ξ.expandedKnot Ξ.degree < Ξ.expandedKnot ((Ξ.numBasis - 1) + 1) := by
    rw [h.expandedKnot_eq_firstKnot_of_le le_rfl, hlast]; exact h.firstKnot_lt_lastKnot
  rw [clampedBasisFun_apply, ← hlast]; exact clampedBasis_right hlt i

private lemma expandedKnot_le_lastKnot {Ξ : KnotVector} (hadm : Ξ.IsAdmissible) (n : ℕ) :
    Ξ.expandedKnot n ≤ Ξ.lastKnot := by
  rw [lastKnot_def]; by_cases htot : Ξ.totalKnots ≤ n
  · exact (Ξ.expandedKnot_eq_last_of_ge htot).le
  · let S := Finset.univ.filter fun j : Fin (Ξ.numIntervals + 1) ↦ n < Ξ.cumMult j
    have hS : S.Nonempty := ⟨Fin.last Ξ.numIntervals, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [cumMult_last]; omega⟩⟩
    let j := S.min' hS
    have hj1 : Ξ.prevCumMult j ≤ n := by
      by_cases hj0 : j.val = 0
      · rw [show j = 0 from Fin.ext hj0, prevCumMult_zero]; exact Nat.zero_le _
      · let e : Fin Ξ.numIntervals := ⟨j.val - 1, by omega⟩
        have he_succ : e.succ = j := by ext; simp [e]; omega
        have he_not : e.castSucc ∉ S := fun hm ↦ by
          have h1 : e.castSucc < j := he_succ ▸ Fin.castSucc_lt_succ
          have h2 : j ≤ e.castSucc := Finset.min'_le S e.castSucc hm
          exact not_le_of_gt h1 h2
        rw [← he_succ, prevCumMult_succ]
        rw [Finset.mem_filter] at he_not; push Not at he_not; exact he_not (Finset.mem_univ _)
    rw [Ξ.expandedKnot_eq_of_mem_block hj1 (Finset.mem_filter.mp (Finset.min'_mem S hS)).2]
    exact hadm.strictMono_knot.monotone (Fin.le_last j)

theorem clampedBasisFun_eq_zero_of_notMem {Ξ : KnotVector} (h : Ξ.IsClampedGrid) (i : ℕ) {x : ℝ}
    (hx : x ∉ Ξ.paramInterval) : clampedBasisFun Ξ i x = 0 := by
  rw [paramInterval_def, Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have hN := h.numBasis_pos; have hadm := h.isAdmissible; have hmono := Ξ.expandedKnot_monotone hadm
  have hfirst : Ξ.firstKnot ≤ Ξ.expandedKnot i := by
    rw [← h.expandedKnot_eq_firstKnot_of_le (idx := 0) (Nat.zero_le _)]; exact hmono (Nat.zero_le i)
  have hlast_eq := h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)
  rcases hx with hlt | hgt
  · rw [clampedBasisFun_eq_basis_of_lt h i (hlt.trans h.firstKnot_lt_lastKnot)]
    exact basis_eq_zero_of_lt hmono (hlt.trans_le hfirst)
  · rw [clampedBasisFun_apply, clampedBasis_eq_basis_of_ne _ _ _ _ (hlast_eq.symm ▸ hgt.ne')]
    exact basis_eq_zero_of_le hmono ((expandedKnot_le_lastKnot hadm _).trans hgt.le)

/-- Global nonnegativity of `BSpline.clampedBasisFun` on any admissible knot grid. -/
theorem clampedBasisFun_nonneg {Ξ : KnotVector} (h : Ξ.IsAdmissible) (i : ℕ) (x : ℝ) :
    0 ≤ clampedBasisFun Ξ i x := by
  rw [clampedBasisFun_apply]
  exact clampedBasis_nonneg (Ξ.expandedKnot_monotone h) _ _ _ _

/-- Partition of unity $\sum_{j=0}^{n(\Xi)-1} B_j^{\Xi}(x) = 1$ on $[a, b]$ for any clamped
grid. -/
theorem sum_clampedBasisFun_eq_one {Ξ : KnotVector} (h : Ξ.IsClampedGrid) {x : ℝ}
    (hx : x ∈ Ξ.paramInterval) : ∑ i : Fin Ξ.numBasis, clampedBasisFun Ξ i.val x = 1 := by
  have hdeg := h.degree_add_one_le_numBasis
  have hlt : Ξ.expandedKnot Ξ.degree < Ξ.expandedKnot ((Ξ.numBasis - 1) + 1) := by
    rw [h.expandedKnot_eq_firstKnot_of_le le_rfl,
      h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)]
    exact h.firstKnot_lt_lastKnot
  have hsum := sum_clampedBasis_eq_one (Ξ.expandedKnot_monotone h.isAdmissible)
    (n := Ξ.numBasis - 1) (by omega) hlt
    (by
      rw [h.expandedKnot_eq_firstKnot_of_le le_rfl,
        h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)]
      exact hx)
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ clampedBasisFun Ξ i x),
    show Ξ.numBasis = (Ξ.numBasis - 1) + 1 by omega]
  simpa only [clampedBasisFun_apply] using hsum

/-- Univariate clamped spline space spanned by `{clampedBasisFun Ξ i | i < Ξ.numBasis}`. -/
noncomputable def splineSpace (Ξ : KnotVector) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin Ξ.numBasis ↦ clampedBasisFun Ξ i.val)

theorem splineSpace_def (Ξ : KnotVector) : splineSpace Ξ =
    Submodule.span ℝ (Set.range fun i : Fin Ξ.numBasis ↦ clampedBasisFun Ξ i.val) := rfl

theorem clampedBasisFun_mem_splineSpace (Ξ : KnotVector) (i : Fin Ξ.numBasis) :
    clampedBasisFun Ξ i.val ∈ splineSpace Ξ := Submodule.subset_span ⟨i, rfl⟩

theorem mem_splineSpace_iff (Ξ : KnotVector) (f : ℝ → ℝ) :
    f ∈ splineSpace Ξ ↔ ∃ c : Fin Ξ.numBasis → ℝ,
      f = fun x ↦ ∑ i : Fin Ξ.numBasis, c i * clampedBasisFun Ξ i.val x := by
  rw [splineSpace_def, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c, funext fun x ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩

/-- Algebraic piecewise-polynomial spline predicate on `Ξ`. -/
def IsPiecewisePolySpline (Ξ : KnotVector) (f : ℝ → ℝ) : Prop :=
  (∀ x ∉ Ξ.paramInterval, f x = 0) ∧
    ∃ P : Fin Ξ.numIntervals → Polynomial ℝ,
      (∀ e, (P e).natDegree ≤ Ξ.degree) ∧
      (∀ e, ∀ x ∈ Set.Ico (Ξ.knot e.castSucc) (Ξ.knot e.succ), f x = (P e).eval x) ∧
      (∀ h : 0 < Ξ.numIntervals,
        f Ξ.lastKnot = (P ⟨Ξ.numIntervals - 1, Nat.sub_lt h one_pos⟩).eval Ξ.lastKnot) ∧
      (∀ i : Fin (Ξ.numIntervals + 1),
        ∀ (_hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals),
        ∀ k, k + Ξ.mult i ≤ Ξ.degree →
          iteratedDeriv k (fun x ↦ (P ⟨i.val - 1, by omega⟩).eval x) (Ξ.knot i) =
            iteratedDeriv k (fun x ↦ (P ⟨i.val, hi_lt⟩).eval x) (Ξ.knot i))

theorem isPiecewisePolySpline_def (Ξ : KnotVector) (f : ℝ → ℝ) :
    IsPiecewisePolySpline Ξ f =
      ((∀ x ∉ Ξ.paramInterval, f x = 0) ∧ ∃ P : Fin Ξ.numIntervals → Polynomial ℝ,
        (∀ e, (P e).natDegree ≤ Ξ.degree) ∧
        (∀ e, ∀ x ∈ Set.Ico (Ξ.knot e.castSucc) (Ξ.knot e.succ), f x = (P e).eval x) ∧
        (∀ h : 0 < Ξ.numIntervals,
          f Ξ.lastKnot = (P ⟨Ξ.numIntervals - 1, Nat.sub_lt h one_pos⟩).eval Ξ.lastKnot) ∧
        (∀ i : Fin (Ξ.numIntervals + 1),
          ∀ (_hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals),
          ∀ k, k + Ξ.mult i ≤ Ξ.degree →
            iteratedDeriv k (fun x ↦ (P ⟨i.val - 1, by omega⟩).eval x) (Ξ.knot i) =
              iteratedDeriv k (fun x ↦ (P ⟨i.val, hi_lt⟩).eval x) (Ξ.knot i))) := rfl

theorem isPiecewisePolySpline_iff (Ξ : KnotVector) (f : ℝ → ℝ) :
    IsPiecewisePolySpline Ξ f ↔
      (∀ x ∉ Ξ.paramInterval, f x = 0) ∧ ∃ P : Fin Ξ.numIntervals → Polynomial ℝ,
        (∀ e, (P e).natDegree ≤ Ξ.degree) ∧
        (∀ e, ∀ x ∈ Set.Ico (Ξ.knot e.castSucc) (Ξ.knot e.succ), f x = (P e).eval x) ∧
        (∀ h : 0 < Ξ.numIntervals,
          f Ξ.lastKnot = (P ⟨Ξ.numIntervals - 1, Nat.sub_lt h one_pos⟩).eval Ξ.lastKnot) ∧
        (∀ i : Fin (Ξ.numIntervals + 1),
          ∀ (_hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals),
          ∀ k, k + Ξ.mult i ≤ Ξ.degree →
            iteratedDeriv k (fun x ↦ (P ⟨i.val - 1, by omega⟩).eval x) (Ξ.knot i) =
              iteratedDeriv k (fun x ↦ (P ⟨i.val, hi_lt⟩).eval x) (Ξ.knot i)) := Iff.rfl

theorem IsPiecewisePolySpline.exists_poly_eq_on_Icc {Ξ : KnotVector} (hadm : Ξ.IsAdmissible)
    (hint : ∀ i : Fin (Ξ.numIntervals + 1),
      0 < i.val → i.val < Ξ.numIntervals → Ξ.mult i ≤ Ξ.degree)
    {f : ℝ → ℝ} (hf : IsPiecewisePolySpline Ξ f) :
    ∃ P : Fin Ξ.numIntervals → Polynomial ℝ,
      (∀ e, (P e).natDegree ≤ Ξ.degree) ∧ (∀ e, ∀ x ∈ Ξ.knotSpan e, f x = (P e).eval x) := by
  obtain ⟨_, P, hdeg, hIco, hlast, hderiv⟩ := hf; refine ⟨P, hdeg, fun e x hx ↦ ?_⟩
  rw [knotSpan_def, Set.mem_Icc] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · by_cases he_last : e.val + 1 = Ξ.numIntervals
    · have he_eq : e = ⟨Ξ.numIntervals - 1, Nat.sub_lt hadm.numIntervals_pos one_pos⟩ := by
        ext; simp; omega
      rw [show e.succ = Fin.last Ξ.numIntervals from Fin.ext he_last, ← lastKnot_def,
        hlast hadm.numIntervals_pos, he_eq]
    · have he_lt : e.succ.val < Ξ.numIntervals := by have := e.isLt; simp; omega
      have hsucc_pos : 0 < e.succ.val := by simp
      have hk0 := hderiv e.succ hsucc_pos he_lt 0 (by simpa using hint e.succ hsucc_pos he_lt)
      simp only [iteratedDeriv_zero] at hk0
      have hright := hIco ⟨e.succ.val, he_lt⟩ (Ξ.knot e.succ)
        ⟨le_rfl, hadm.strictMono_knot (by change e.succ.val < e.succ.val + 1; omega)⟩
      rw [hright, ← hk0, show (⟨e.succ.val - 1, by omega⟩ : Fin Ξ.numIntervals) = e by ext; simp]
  · exact hIco e x ⟨hx.1, hx_lt⟩

/-- Any point in `[firstKnot, lastKnot)` lies in a unique half-open knot span `[t_e, t_{e+1})`. -/
theorem exists_mem_Ico_knotSpan {Ξ : KnotVector} (_hadm : Ξ.IsAdmissible) {x : ℝ}
    (hx : x ∈ Set.Ico Ξ.firstKnot Ξ.lastKnot) :
    ∃ e : Fin Ξ.numIntervals, x ∈ Set.Ico (Ξ.knot e.castSucc) (Ξ.knot e.succ) := by
  let S := Finset.univ.filter fun i : Fin (Ξ.numIntervals + 1) ↦ x < Ξ.knot i
  have hS : S.Nonempty := ⟨Fin.last Ξ.numIntervals, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← Ξ.lastKnot_def]; exact hx.2⟩⟩
  let i := S.min' hS
  have hi_lt : x < Ξ.knot i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hi_pos : 0 < i.val := by
    by_contra hz; have h0 : i = 0 := Fin.ext (by simpa using hz)
    rw [h0, ← firstKnot_def] at hi_lt; exact not_lt_of_ge hx.1 hi_lt
  let e : Fin Ξ.numIntervals := ⟨i.val - 1, by omega⟩
  have he_succ : e.succ = i := by ext; simp [e]; omega
  have he_not : e.castSucc ∉ S := fun hm ↦ by
    have h1 : e.castSucc < i := he_succ ▸ Fin.castSucc_lt_succ
    have h2 : i ≤ e.castSucc := Finset.min'_le S e.castSucc hm
    exact not_le_of_gt h1 h2
  rw [Finset.mem_filter] at he_not; push Not at he_not
  exact ⟨e, he_not (Finset.mem_univ _), he_succ ▸ hi_lt⟩

/-- Half-open knot spans `[t_e, t_{e+1})` are pairwise disjoint. -/
theorem unique_mem_Ico_knotSpan {Ξ : KnotVector} (hadm : Ξ.IsAdmissible)
    {e₁ e₂ : Fin Ξ.numIntervals} {x : ℝ}
    (h₁ : x ∈ Set.Ico (Ξ.knot e₁.castSucc) (Ξ.knot e₁.succ))
    (h₂ : x ∈ Set.Ico (Ξ.knot e₂.castSucc) (Ξ.knot e₂.succ)) : e₁ = e₂ := by
  by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · linarith [h₁.2, h₂.1, hadm.strictMono_knot.monotone (show e₁.succ ≤ e₂.castSucc by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]
  · linarith [h₂.2, h₁.1, hadm.strictMono_knot.monotone (show e₂.succ ≤ e₁.castSucc by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]

end BSpline
