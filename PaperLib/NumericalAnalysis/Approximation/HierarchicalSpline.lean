module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.Basic
public import PaperLib.NumericalAnalysis.Approximation.BSplineSupport

/-!
# Dyadic Hierarchical B-Splines, Periodic Pair Merging, and Isoparametric Lifting

Develops multilevel dyadic hierarchical B-spline infrastructure, cardinal uniform-knot scaling,
periodic-compatible knot sequences, and isoparametric lifting on top of
`PaperLib.NumericalAnalysis.Approximation.{BSpline,BSplineCalculus,BSplineRefinement.Basic}` and
`PaperLib.NumericalAnalysis.Approximation.BSplineSupport`:

1. **Dyadic knot hierarchy & nested spline spaces**: recursive `iteratedNumKnots` and
   `iteratedBisectKnot`, preservation of `IsSimpleOpenKnot`, doubling of `numSpans` and strict
   dyadic halving of span lengths across levels, `closedCell` / `openCell` subdivisions, and
   nestedness of `splineSpaceAtLevel` across any `ℓ₁ ≤ ℓ₂` via `BSpline.refineCoeff`.
2. **Cardinal uniform-knot scaling & dyadic dilation-translation identity**: index-shift invariance,
   local knot congruence, positive-scale affine invariance of `BSpline.basis`, the uniform cardinal
   translation-dilation identity, and its dyadic specialization for interior B-splines at level `ℓ`.
3. **Nested subdomain hierarchy, active mesh, and hierarchical basis**: `IsClosedCellUnion` and
   `IsNestedSubdomainHierarchy`, active hierarchical cells `activeHierarchicalCells` with pairwise
   open-cell disjointness and full covering of `[a, b]`, active basis `activeHierarchicalBasis`
   and `hierarchicalBasis`, proved multilevel linear independence
   `linearIndependent_hierarchicalBasis`, and finest-level span containment
   `hierarchicalBasis_mem_finestSpan`.
4. **Periodic-compatible knots & periodic pair merging**: `IsPeriodicCompatKnot`, periodicity shift
   `t (i + (N - d)) - t i = t N - t d`, periodic B-spline translation identity, merged periodic
   basis `periodicBasis` with partition of unity `sum_periodicBasis_eq_one`, closed-curve endpoint
   compatibility, and periodic subdomain extension `IsPeriodicExtendedDomain`.
5. **Isoparametric hierarchical lifting & concrete witnesses**: `refHierarchicalBasis`, linear
   independence of physical pushforward hierarchical bases, exact dimension equality
   `finrank = card`, a nontrivial 2-level quadratic hierarchical B-spline witness on `[0, 1]`, and
   positive/negative periodic cubic uniform-knot witnesses.

## Main declarations
* `BSpline.iteratedNumKnots`, `BSpline.iteratedBisectKnot`, `BSpline.basisAtLevel`,
  `BSpline.closedCell`, `BSpline.openCell`, `BSpline.splineSpaceAtLevel`,
  `BSpline.isSimpleOpenKnot_iteratedBisectKnot`, `BSpline.numSpans_iteratedNumKnots`,
  `BSpline.iteratedBisectKnot_span_length`, `BSpline.splineSpaceAtLevel_mono`
* `BSpline.basis_shift_knots`, `BSpline.basis_congr_knots`, `BSpline.basis_affine_eval`,
  `BSpline.basis_uniform_eq_cardinal`, `BSpline.basis_dyadic_cardinal`,
  `BSpline.basisAtLevel_uniform_interior_eq_cardinal`
* `BSpline.IsClosedCellUnion`, `BSpline.IsNestedSubdomainHierarchy`,
  `BSpline.activeHierarchicalCells`, `BSpline.disjoint_openCell_activeHierarchicalCells`,
  `BSpline.iUnion_closedCell_activeHierarchicalCells`, `BSpline.activeHierarchicalBasis`,
  `BSpline.hierarchicalBasis`, `BSpline.linearIndependent_hierarchicalBasis`,
  `BSpline.hierarchicalBasis_mem_finestSpan`
* `BSpline.IsPeriodicCompatKnot`, `BSpline.periodicBasis`, `BSpline.sum_periodicBasis_eq_one`,
  `BSpline.periodic_closed_curve_endpoints`, `BSpline.IsPeriodicExtendedDomain`
* `BSpline.refHierarchicalBasis`, `BSpline.linearIndependent_pushforward_hierarchicalBasis`,
  `BSpline.finrank_pushforward_hierarchicalBasis_eq_card`,
  `BSpline.exists_quadratic_hierarchical_witness`, `BSpline.exists_periodic_cubic_witness`,
  `BSpline.exists_not_isPeriodicCompatKnot`

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace BSpline

/-! ### 1. Dyadic Knot Hierarchy, Cells, and Nested Spline Spaces -/

/-- Total knot index bound at dyadic refinement level `ℓ` starting from degree `p` and initial
  last knot index `m₀`. -/
def iteratedNumKnots (p m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | ℓ + 1 => iteratedNumKnots p m₀ ℓ + numSpans p (iteratedNumKnots p m₀ ℓ)

theorem iteratedNumKnots_def (p m₀ : ℕ) :
    iteratedNumKnots p m₀ = Nat.rec m₀ (fun _ ih ↦ ih + numSpans p ih) := by
  funext ℓ; induction ℓ with | zero => rfl | succ _ ih => dsimp; rw [iteratedNumKnots, ih]

@[simp, grind =] theorem iteratedNumKnots_zero (p m₀ : ℕ) : iteratedNumKnots p m₀ 0 = m₀ := rfl

@[simp, grind =] theorem iteratedNumKnots_succ (p m₀ ℓ : ℕ) :
    iteratedNumKnots p m₀ (ℓ + 1) =
      iteratedNumKnots p m₀ ℓ + numSpans p (iteratedNumKnots p m₀ ℓ) := rfl

/-- Dyadic knot sequence at refinement level `ℓ` obtained by iterating `BSpline.bisectKnot`. -/
noncomputable def iteratedBisectKnot (k₀ : ℕ → ℝ) (p m₀ : ℕ) : ℕ → ℕ → ℝ
  | 0 => k₀
  | ℓ + 1 => bisectKnot (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ)

theorem iteratedBisectKnot_def (k₀ : ℕ → ℝ) (p m₀ : ℕ) :
    iteratedBisectKnot k₀ p m₀ =
      Nat.rec k₀ (fun ℓ ih ↦ bisectKnot ih p (iteratedNumKnots p m₀ ℓ)) := by
  funext ℓ; induction ℓ with | zero => rfl | succ _ ih => dsimp; rw [iteratedBisectKnot, ih]

@[simp, grind =] theorem iteratedBisectKnot_zero (k₀ : ℕ → ℝ) (p m₀ : ℕ) :
    iteratedBisectKnot k₀ p m₀ 0 = k₀ := rfl

@[simp, grind =] theorem iteratedBisectKnot_succ (k₀ : ℕ → ℝ) (p m₀ ℓ : ℕ) :
    iteratedBisectKnot k₀ p m₀ (ℓ + 1) =
      bisectKnot (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ) := rfl

/-- Level-`ℓ` B-spline basis function of degree `p` and index `j`. -/
noncomputable def basisAtLevel (k₀ : ℕ → ℝ) (p m₀ ℓ j : ℕ) (x : ℝ) : ℝ :=
  basis (iteratedBisectKnot k₀ p m₀ ℓ) p j x

theorem basisAtLevel_def (k₀ : ℕ → ℝ) (p m₀ ℓ j : ℕ) :
    basisAtLevel k₀ p m₀ ℓ j = basis (iteratedBisectKnot k₀ p m₀ ℓ) p j := rfl

@[simp, grind =] theorem basisAtLevel_apply (k₀ : ℕ → ℝ) (p m₀ ℓ j : ℕ) (x : ℝ) :
    basisAtLevel k₀ p m₀ ℓ j x = basis (iteratedBisectKnot k₀ p m₀ ℓ) p j x := rfl

/-- Closed mesh cell `[k (p + c), k (p + c + 1)]` associated with span index `c`. -/
def closedCell (k : ℕ → ℝ) (p c : ℕ) : Set ℝ := Set.Icc (k (p + c)) (k (p + c + 1))

theorem closedCell_def (k : ℕ → ℝ) (p c : ℕ) :
    closedCell k p c = Set.Icc (k (p + c)) (k (p + c + 1)) := rfl

@[simp, grind =] theorem mem_closedCell (k : ℕ → ℝ) (p c : ℕ) (x : ℝ) :
    x ∈ closedCell k p c ↔ k (p + c) ≤ x ∧ x ≤ k (p + c + 1) := Iff.rfl

/-- Open mesh cell `(k (p + c), k (p + c + 1))` associated with span index `c`. -/
def openCell (k : ℕ → ℝ) (p c : ℕ) : Set ℝ := Set.Ioo (k (p + c)) (k (p + c + 1))

theorem openCell_def (k : ℕ → ℝ) (p c : ℕ) :
    openCell k p c = Set.Ioo (k (p + c)) (k (p + c + 1)) := rfl

@[simp, grind =] theorem mem_openCell (k : ℕ → ℝ) (p c : ℕ) (x : ℝ) :
    x ∈ openCell k p c ↔ k (p + c) < x ∧ x < k (p + c + 1) := Iff.rfl

/-- Level-`ℓ` univariate spline space spanned by `basisAtLevel k₀ p m₀ ℓ j`. -/
noncomputable def splineSpaceAtLevel (k₀ : ℕ → ℝ) (p m₀ ℓ : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    (Set.range fun j : Fin (numBasis p (iteratedNumKnots p m₀ ℓ)) ↦
      basisAtLevel k₀ p m₀ ℓ j.val)

theorem splineSpaceAtLevel_def (k₀ : ℕ → ℝ) (p m₀ ℓ : ℕ) :
    splineSpaceAtLevel k₀ p m₀ ℓ =
      Submodule.span ℝ
        (Set.range fun j : Fin (numBasis p (iteratedNumKnots p m₀ ℓ)) ↦
          basisAtLevel k₀ p m₀ ℓ j.val) := rfl

/-- The lower bound `2 * (p + 1) ≤ iteratedNumKnots p m₀ ℓ` is preserved at all levels `ℓ`. -/
theorem two_mul_le_iteratedNumKnots {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ) :
    2 * (p + 1) ≤ iteratedNumKnots p m₀ ℓ := by
  induction ℓ with | zero => exact hm₀ | succ ℓ ih => rw [iteratedNumKnots_succ]; omega

/-- Each dyadic bisection step doubles the number of active knot spans. -/
theorem numSpans_iteratedNumKnots_succ {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ) :
    numSpans p (iteratedNumKnots p m₀ (ℓ + 1)) = 2 * numSpans p (iteratedNumKnots p m₀ ℓ) := by
  have := two_mul_le_iteratedNumKnots hm₀ ℓ
  rw [iteratedNumKnots_succ, numSpans_def, numSpans_def]; omega

/-- Closed-form number of active knot spans at dyadic level `ℓ`: `2 ^ ℓ * numSpans p m₀`. -/
theorem numSpans_iteratedNumKnots {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ) :
    numSpans p (iteratedNumKnots p m₀ ℓ) = 2 ^ ℓ * numSpans p m₀ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [numSpans_iteratedNumKnots_succ hm₀ ℓ, ih, pow_succ']; ring

/-- Closed-form total knot index bound at level `ℓ`. -/
theorem iteratedNumKnots_eq {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ) :
    iteratedNumKnots p m₀ ℓ = 2 * p + 1 + 2 ^ ℓ * numSpans p m₀ := by
  have := two_mul_le_iteratedNumKnots hm₀ ℓ
  have hS := numSpans_iteratedNumKnots hm₀ ℓ; rw [numSpans_def] at hS; omega

/-- Positivity of the number of active spans at every dyadic level. -/
theorem numSpans_iteratedNumKnots_pos {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ) :
    0 < numSpans p (iteratedNumKnots p m₀ ℓ) := by
  have := two_mul_le_iteratedNumKnots hm₀ ℓ; rw [numSpans_def]; omega

/-- Positivity of the number of active basis functions at every dyadic level. -/
theorem numBasis_iteratedNumKnots_pos {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ) :
    0 < numBasis p (iteratedNumKnots p m₀ ℓ) := by
  have := two_mul_le_iteratedNumKnots hm₀ ℓ; rw [numBasis_def]; omega

/-- Iterated dyadic bisection preserves `BSpline.IsSimpleOpenKnot` at every level `ℓ`. -/
theorem isSimpleOpenKnot_iteratedBisectKnot {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) (ℓ : ℕ) :
    IsSimpleOpenKnot (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ) a b := by
  induction ℓ with
  | zero => exact hk₀
  | succ ℓ ih =>
    simpa only [iteratedBisectKnot_succ, iteratedNumKnots_succ, numSpans_def] using
      isSimpleOpenKnot_bisectKnot ih

/-- Even interior knots at level `ℓ + 1` agree with level-`ℓ` knots. -/
theorem iteratedBisectKnot_even {k₀ : ℕ → ℝ} {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ)
    {c : ℕ} (hc : c ≤ numSpans p (iteratedNumKnots p m₀ ℓ)) :
    iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c) =
      iteratedBisectKnot k₀ p m₀ ℓ (p + c) :=
  iteratedBisectKnot_succ .. ▸ bisectKnot_even (two_mul_le_iteratedNumKnots hm₀ ℓ) hc

/-- Odd interior knots at level `ℓ + 1` are the midpoints of level-`ℓ` spans. -/
theorem iteratedBisectKnot_odd {k₀ : ℕ → ℝ} {p m₀ : ℕ} (ℓ : ℕ)
    {c : ℕ} (hc : c < numSpans p (iteratedNumKnots p m₀ ℓ)) :
    iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c + 1) =
      (iteratedBisectKnot k₀ p m₀ ℓ (p + c) + iteratedBisectKnot k₀ p m₀ ℓ (p + c + 1)) / 2 :=
  iteratedBisectKnot_succ .. ▸ bisectKnot_odd hc

/-- Successor even interior knots at level `ℓ + 1`. -/
theorem iteratedBisectKnot_even_succ {k₀ : ℕ → ℝ} {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀) (ℓ : ℕ)
    {c : ℕ} (hc : c < numSpans p (iteratedNumKnots p m₀ ℓ)) :
    iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c + 2) =
      iteratedBisectKnot k₀ p m₀ ℓ (p + c + 1) :=
  iteratedBisectKnot_succ .. ▸ bisectKnot_even_succ (two_mul_le_iteratedNumKnots hm₀ ℓ) hc

/-- Each child span at level `ℓ + 1` has exact length one-half of its parent span at level `ℓ`. -/
theorem iteratedBisectKnot_span_length_succ {k₀ : ℕ → ℝ} {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀)
    (ℓ : ℕ) {c : ℕ} (hc : c < numSpans p (iteratedNumKnots p m₀ ℓ)) :
    iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c + 1) -
        iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c) =
      (iteratedBisectKnot k₀ p m₀ ℓ (p + c + 1) - iteratedBisectKnot k₀ p m₀ ℓ (p + c)) / 2 ∧
    iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c + 2) -
        iteratedBisectKnot k₀ p m₀ (ℓ + 1) (p + 2 * c + 1) =
      (iteratedBisectKnot k₀ p m₀ ℓ (p + c + 1) - iteratedBisectKnot k₀ p m₀ ℓ (p + c)) / 2 :=
  iteratedBisectKnot_succ .. ▸ bisectKnot_span_length (two_mul_le_iteratedNumKnots hm₀ ℓ) hc

/-- General multilevel dyadic halving of span lengths across `d` refinement steps. -/
theorem iteratedBisectKnot_span_length {k₀ : ℕ → ℝ} {p m₀ : ℕ} (hm₀ : 2 * (p + 1) ≤ m₀)
    (ℓ d c₂ : ℕ) (hc₂ : c₂ < numSpans p (iteratedNumKnots p m₀ (ℓ + d))) :
    iteratedBisectKnot k₀ p m₀ (ℓ + d) (p + c₂ + 1) -
        iteratedBisectKnot k₀ p m₀ (ℓ + d) (p + c₂) =
      (iteratedBisectKnot k₀ p m₀ ℓ (p + c₂ / 2 ^ d + 1) -
          iteratedBisectKnot k₀ p m₀ ℓ (p + c₂ / 2 ^ d)) / (2 ^ d : ℝ) := by
  induction d generalizing c₂ with
  | zero => simp
  | succ d ih =>
    rw [show ℓ + (d + 1) = (ℓ + d) + 1 by omega,
      numSpans_iteratedNumKnots_succ hm₀ (ℓ + d)] at hc₂
    have hc_half : c₂ / 2 < numSpans p (iteratedNumKnots p m₀ (ℓ + d)) := by omega
    have hstep := iteratedBisectKnot_span_length_succ (k₀ := k₀) hm₀ (ℓ + d) hc_half
    have ih_d := ih (c₂ / 2) hc_half
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ih_d
    rcases Nat.even_or_odd' c₂ with ⟨q, rfl | rfl⟩
    · rw [show 2 * q / 2 = q by omega] at hstep ih_d
      rw [show ℓ + (d + 1) = (ℓ + d) + 1 by omega, hstep.1, ih_d, pow_succ]; ring
    · rw [show (2 * q + 1) / 2 = q by omega] at hstep ih_d
      have hlen :
          iteratedBisectKnot k₀ p m₀ (ℓ + (d + 1)) (p + (2 * q + 1) + 1) -
            iteratedBisectKnot k₀ p m₀ (ℓ + (d + 1)) (p + (2 * q + 1)) =
          iteratedBisectKnot k₀ p m₀ (ℓ + d + 1) (p + 2 * q + 2) -
            iteratedBisectKnot k₀ p m₀ (ℓ + d + 1) (p + 2 * q + 1) := rfl
      rw [hlen, hstep.2, ih_d, pow_succ]; ring

/-- Open cells are contained in the corresponding closed cells. -/
theorem openCell_subset_closedCell (k : ℕ → ℝ) (p c : ℕ) :
    openCell k p c ⊆ closedCell k p c := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- Distinct open cells at the same level are disjoint on any monotone knot sequence. -/
theorem disjoint_openCell {k : ℕ → ℝ} (hk : Monotone k) {p c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    Disjoint (openCell k p c₁) (openCell k p c₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hk (by omega : p + c₁ + 1 ≤ p + c₂)) (hx₂.1.trans hx₁.2)
  · exact not_lt_of_ge (hk (by omega : p + c₂ + 1 ≤ p + c₁)) (hx₁.1.trans hx₂.2)

/-- For distinct span indices `c₁ ≠ c₂` at the same level, `openCell k p c₁` is disjoint from
  `closedCell k p c₂`. -/
theorem disjoint_openCell_closedCell {k : ℕ → ℝ} (hk : Monotone k) {p c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    Disjoint (openCell k p c₁) (closedCell k p c₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge ((hk (by omega : p + c₁ + 1 ≤ p + c₂)).trans hx₂.1) hx₁.2
  · exact not_lt_of_ge (hx₂.2.trans (hk (by omega : p + c₂ + 1 ≤ p + c₁))) hx₁.1

/-- Closed cells at a single level cover `Set.Icc a b` for any `IsSimpleOpenKnot`. -/
theorem iUnion_closedCell_eq_Icc {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) :
    ⋃ c ∈ Finset.range (numSpans p m), closedCell k p c = Set.Icc a b := by
  have hm := hk.two_mul_le
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, mem_closedCell, Set.mem_Icc]
  constructor
  · rintro ⟨c, hc, hx1, hx2⟩
    exact ⟨(hk.mem_Icc (p + c)).1.trans hx1, hx2.trans (hk.mem_Icc (p + c + 1)).2⟩
  · rintro ⟨hxa, hxb⟩
    rcases eq_or_lt_of_le hxb with rfl | hx_lt
    · refine ⟨numSpans p m - 1, Nat.sub_lt hk.numSpans_pos zero_lt_one, (hk.mem_Icc _).2, ?_⟩
      rw [show p + (numSpans p m - 1) + 1 = m - p - 1 by rw [numSpans_def]; omega,
        hk.right_clamped le_rfl]
    · let S : Finset ℕ := (Finset.range (numSpans p m)).filter fun c ↦ x < k (p + c + 1)
      have hS : S.Nonempty := by
        refine ⟨numSpans p m - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.sub_lt hk.numSpans_pos zero_lt_one), ?_⟩⟩
        rw [show p + (numSpans p m - 1) + 1 = m - p - 1 by rw [numSpans_def]; omega,
          hk.right_clamped le_rfl]
        exact hx_lt
      let c₀ : ℕ := S.min' hS
      have hc₀ := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hc₀_le : k (p + c₀) ≤ x := by
        cases hc₀_eq : c₀ with
        | zero => simpa [hk.left_clamped le_rfl] using hxa
        | succ r =>
          have hr_not : r ∉ S := fun hr ↦
            Nat.not_lt_of_ge (Finset.min'_le S r hr) (by change r < c₀; omega)
          rw [Finset.mem_filter] at hr_not; push Not at hr_not
          have := hr_not (Finset.mem_range.mpr (by have := Finset.mem_range.mp hc₀.1; omega))
          rwa [show p + r + 1 = p + (r + 1) by omega] at this
      exact ⟨c₀, Finset.mem_range.mp hc₀.1, hc₀_le, hc₀.2.le⟩

/-- Union of the two child closed cells at level `ℓ + 1` equals the parent closed cell at level
  `ℓ`. -/
theorem closedCell_iteratedBisectKnot_union {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) (ℓ : ℕ)
    {c : ℕ} (hc : c < numSpans p (iteratedNumKnots p m₀ ℓ)) :
    closedCell (iteratedBisectKnot k₀ p m₀ (ℓ + 1)) p (2 * c) ∪
        closedCell (iteratedBisectKnot k₀ p m₀ (ℓ + 1)) p (2 * c + 1) =
      closedCell (iteratedBisectKnot k₀ p m₀ ℓ) p c := by
  have hm₀ := hk₀.two_mul_le
  ext x; simp only [Set.mem_union, mem_closedCell]
  rw [iteratedBisectKnot_even hm₀ ℓ hc.le, show p + (2 * c + 1) = p + 2 * c + 1 by omega,
    show p + 2 * c + 1 + 1 = p + 2 * c + 2 by omega, iteratedBisectKnot_odd ℓ hc,
    iteratedBisectKnot_even_succ hm₀ ℓ hc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨h1, by linarith⟩, ⟨by linarith, h2⟩]
  · rintro ⟨h1, h2⟩
    rcases le_or_gt x ((iteratedBisectKnot k₀ p m₀ ℓ (p + c) +
        iteratedBisectKnot k₀ p m₀ ℓ (p + c + 1)) / 2) with hx | hx
    exacts [Or.inl ⟨h1, hx⟩, Or.inr ⟨hx.le, h2⟩]

/-- Child closed cells at level `ℓ + d` are contained in their ancestor `c₂ / 2 ^ d` at level
  `ℓ`. -/
theorem closedCell_iteratedBisectKnot_subset {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) (ℓ d c₂ : ℕ)
    (hc₂ : c₂ < numSpans p (iteratedNumKnots p m₀ (ℓ + d))) :
    closedCell (iteratedBisectKnot k₀ p m₀ (ℓ + d)) p c₂ ⊆
      closedCell (iteratedBisectKnot k₀ p m₀ ℓ) p (c₂ / 2 ^ d) := by
  have hm₀ := hk₀.two_mul_le
  induction d generalizing c₂ with
  | zero => simp
  | succ d ih =>
    rw [show ℓ + (d + 1) = (ℓ + d) + 1 by omega,
      numSpans_iteratedNumKnots_succ hm₀ (ℓ + d)] at hc₂
    have hc_half : c₂ / 2 < numSpans p (iteratedNumKnots p m₀ (ℓ + d)) := by omega
    have hunion := closedCell_iteratedBisectKnot_union hk₀ (ℓ + d) hc_half
    have hsub1 : closedCell (iteratedBisectKnot k₀ p m₀ (ℓ + (d + 1))) p c₂ ⊆
        closedCell (iteratedBisectKnot k₀ p m₀ (ℓ + d)) p (c₂ / 2) := by
      rw [show ℓ + (d + 1) = (ℓ + d) + 1 by omega, ← hunion]
      rcases Nat.even_or_odd' c₂ with ⟨q, rfl | rfl⟩
      · rw [show 2 * q / 2 = q by omega]; exact Set.subset_union_left
      · rw [show (2 * q + 1) / 2 = q by omega]; exact Set.subset_union_right
    have hdiv : (c₂ / 2) / 2 ^ d = c₂ / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact hsub1.trans (hdiv ▸ ih (c₂ / 2) hc_half)

/-- Child open cells at level `ℓ + d` are contained in their ancestor `c₂ / 2 ^ d` at level `ℓ`. -/
theorem openCell_iteratedBisectKnot_subset {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) (ℓ d c₂ : ℕ)
    (hc₂ : c₂ < numSpans p (iteratedNumKnots p m₀ (ℓ + d))) :
    openCell (iteratedBisectKnot k₀ p m₀ (ℓ + d)) p c₂ ⊆
      openCell (iteratedBisectKnot k₀ p m₀ ℓ) p (c₂ / 2 ^ d) := by
  have hm₀ := hk₀.two_mul_le
  induction d generalizing c₂ with
  | zero => simp
  | succ d ih =>
    rw [show ℓ + (d + 1) = (ℓ + d) + 1 by omega,
      numSpans_iteratedNumKnots_succ hm₀ (ℓ + d)] at hc₂
    have hc_half : c₂ / 2 < numSpans p (iteratedNumKnots p m₀ (ℓ + d)) := by omega
    have hsub1 : openCell (iteratedBisectKnot k₀ p m₀ (ℓ + (d + 1))) p c₂ ⊆
        openCell (iteratedBisectKnot k₀ p m₀ (ℓ + d)) p (c₂ / 2) := by
      intro x hx
      rw [show ℓ + (d + 1) = (ℓ + d) + 1 by omega, mem_openCell] at hx; rw [mem_openCell]
      rcases Nat.even_or_odd' c₂ with ⟨q, rfl | rfl⟩
      · have hq : q < numSpans p (iteratedNumKnots p m₀ (ℓ + d)) := by omega
        rw [iteratedBisectKnot_even (k₀ := k₀) hm₀ (ℓ + d) hq.le,
          iteratedBisectKnot_odd (k₀ := k₀) (ℓ + d) hq] at hx
        rw [show 2 * q / 2 = q by omega]; exact ⟨hx.1, by linarith⟩
      · have hq : q < numSpans p (iteratedNumKnots p m₀ (ℓ + d)) := by omega
        rw [show p + (2 * q + 1) = p + 2 * q + 1 by omega,
          show p + 2 * q + 1 + 1 = p + 2 * q + 2 by omega,
          iteratedBisectKnot_odd (k₀ := k₀) (ℓ + d) hq,
          iteratedBisectKnot_even_succ (k₀ := k₀) hm₀ (ℓ + d) hq] at hx
        rw [show (2 * q + 1) / 2 = q by omega]; exact ⟨by linarith, hx.2⟩
    have hdiv : (c₂ / 2) / 2 ^ d = c₂ / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact hsub1.trans (hdiv ▸ ih (c₂ / 2) hc_half)

/-- Any basis function at level `ℓ₁` is a nonnegative linear combination of level-`ℓ₂` basis
  functions whenever `ℓ₁ ≤ ℓ₂`. -/
theorem exists_nonneg_coeffs_basisAtLevel_eq_sum {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) {j : ℕ}
    (hj : j < numBasis p (iteratedNumKnots p m₀ ℓ₁)) :
    ∃ c : ℕ → ℝ, (∀ q, 0 ≤ c q) ∧
      (∀ x : ℝ, basisAtLevel k₀ p m₀ ℓ₁ j x =
        ∑ q ∈ Finset.range (numBasis p (iteratedNumKnots p m₀ ℓ₂)),
          c q * basisAtLevel k₀ p m₀ ℓ₂ q x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ; clear hℓ
  induction d with
  | zero =>
    refine ⟨fun q ↦ if q = j then 1 else 0, fun q ↦ by dsimp; split_ifs <;> norm_num, fun x ↦ ?_⟩
    rw [Nat.add_zero, Finset.sum_eq_single j (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]
    simp
  | succ d ih =>
    obtain ⟨c, hc_nn, hsum⟩ := ih
    let m_d := iteratedNumKnots p m₀ (ℓ₁ + d)
    let k_d := iteratedBisectKnot k₀ p m₀ (ℓ₁ + d)
    have hk_d := isSimpleOpenKnot_iteratedBisectKnot hk₀ (ℓ₁ + d)
    let c' : ℕ → ℝ := fun q ↦
      ∑ r ∈ Finset.range (numBasis p m_d), c r * refineCoeff k_d p m_d r q
    refine ⟨c', fun q ↦ Finset.sum_nonneg fun r hr ↦
      mul_nonneg (hc_nn r) (refineCoeff_nonneg hk_d (Finset.mem_range.mp hr) q), fun x ↦ ?_⟩
    rw [hsum x]
    have hstep (r : ℕ) (hr : r ∈ Finset.range (numBasis p m_d)) :
        c r * basisAtLevel k₀ p m₀ (ℓ₁ + d) r x =
          ∑ q ∈ Finset.range (numBasis p (iteratedNumKnots p m₀ (ℓ₁ + (d + 1)))),
            (c r * refineCoeff k_d p m_d r q) * basisAtLevel k₀ p m₀ (ℓ₁ + (d + 1)) q x := by
      have href := basis_eq_sum_refineCoeff hk_d (Finset.mem_range.mp hr) x
      rw [← basisAtLevel_apply, show m_d + (m_d - 2 * p - 1) - p - 1 =
        numBasis p (iteratedNumKnots p m₀ (ℓ₁ + (d + 1))) by
          rw [numBasis_def, show ℓ₁ + (d + 1) = (ℓ₁ + d) + 1 by omega,
            iteratedNumKnots_succ, numSpans_def]] at href
      rw [href, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [basisAtLevel_apply, show ℓ₁ + (d + 1) = (ℓ₁ + d) + 1 by omega, iteratedBisectKnot_succ]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; simp_rw [c', Finset.sum_mul]

/-- Every level-`ℓ₁` basis function belongs to `splineSpaceAtLevel k₀ p m₀ ℓ₂` for `ℓ₁ ≤ ℓ₂`. -/
theorem basisAtLevel_mem_splineSpaceAtLevel {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) {j : ℕ}
    (hj : j < numBasis p (iteratedNumKnots p m₀ ℓ₁)) :
    basisAtLevel k₀ p m₀ ℓ₁ j ∈ splineSpaceAtLevel k₀ p m₀ ℓ₂ := by
  obtain ⟨c, _, hsum⟩ := exists_nonneg_coeffs_basisAtLevel_eq_sum hk₀ hℓ hj
  have heq : basisAtLevel k₀ p m₀ ℓ₁ j =
      ∑ q : Fin (numBasis p (iteratedNumKnots p m₀ ℓ₂)),
        c q.val • basisAtLevel k₀ p m₀ ℓ₂ q.val := by
    ext x; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsum x, Fin.sum_univ_eq_sum_range (fun q ↦ c q * basisAtLevel k₀ p m₀ ℓ₂ q x)]
  rw [heq]
  exact Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ (c q.val) (Submodule.subset_span ⟨q, rfl⟩)

/-- Nestedness of dyadic spline spaces: `ℓ₁ ≤ ℓ₂` implies
  `splineSpaceAtLevel k₀ p m₀ ℓ₁ ≤ splineSpaceAtLevel k₀ p m₀ ℓ₂`. -/
theorem splineSpaceAtLevel_mono {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    splineSpaceAtLevel k₀ p m₀ ℓ₁ ≤ splineSpaceAtLevel k₀ p m₀ ℓ₂ := by
  rw [splineSpaceAtLevel_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  exact basisAtLevel_mem_splineSpaceAtLevel hk₀ hℓ j.isLt

/-! ### 2. Cardinal Uniform-Knot Scaling and Dyadic Dilation-Translation Identity -/

/-- Index-shift invariance for `BSpline.basis`: shifting the knot sequence by `s` shifts the basis
  index by `s`. -/
theorem basis_shift_knots (k : ℕ → ℝ) (p s i : ℕ) (x : ℝ) :
    basis (fun j ↦ k (j + s)) p i x = basis k p (i + s) x := by
  induction p generalizing i with
  | zero => rw [basis_zero_apply, basis_zero_apply, show i + 1 + s = i + s + 1 by omega]
  | succ p ih =>
    rw [basis_succ_apply, basis_succ_apply, ih i, ih (i + 1),
      show i + 1 + s = i + s + 1 by omega, show i + p + 1 + s = i + s + p + 1 by omega,
      show i + p + 2 + s = i + s + p + 2 by omega]

/-- Local knot congruence for `BSpline.basis`: `basis k p i x` depends only on `k q` for
  `i ≤ q ≤ i + p + 1`. -/
theorem basis_congr_knots {k₁ k₂ : ℕ → ℝ} (p i : ℕ) (x : ℝ)
    (h : ∀ q, i ≤ q → q ≤ i + p + 1 → k₁ q = k₂ q) :
    basis k₁ p i x = basis k₂ p i x := by
  induction p generalizing i with
  | zero =>
    rw [basis_zero_apply, basis_zero_apply, h i le_rfl (by omega), h (i + 1) (by omega) le_rfl]
  | succ p ih =>
    rw [basis_succ_apply, basis_succ_apply, h i le_rfl (by omega),
      h (i + p + 1) (by omega) (by omega), h (i + 1) (by omega) (by omega),
      h (i + p + 2) (by omega) (by omega), ih i (fun q h1 h2 ↦ h q h1 (by omega)),
      ih (i + 1) (fun q h1 h2 ↦ h q (by omega) (by omega))]

/-- Equivalent pullback form of affine invariance for `0 < a`. -/
theorem basis_affine_eval (k : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) (p i : ℕ) (x : ℝ) :
    basis (fun j ↦ b + k j * a) p i x = basis k p i ((x - b) / a) := by
  have h := basis_affine (k := k) ha b p i ((x - b) / a)
  rw [show a * ((x - b) / a) + b = x by field_simp [ha.ne']; ring] at h
  simpa only [mul_comm a, add_comm b] using h

/-- **Cardinal uniform-knot scaling and translation identity**: for `h > 0`,
  `basis (fun j ↦ t₀ + j * h) p i x = basis (fun j : ℕ ↦ (j : ℝ)) p 0 ((x - t₀) / h - i)`. -/
theorem basis_uniform_eq_cardinal (t₀ : ℝ) {h : ℝ} (hh : 0 < h) (p i : ℕ) (x : ℝ) :
    basis (fun j ↦ t₀ + (j : ℝ) * h) p i x =
      basis (fun j : ℕ ↦ (j : ℝ)) p 0 ((x - t₀) / h - (i : ℝ)) := by
  rw [basis_affine_eval (fun j : ℕ ↦ (j : ℝ)) hh t₀ p i x,
    ← Nat.zero_add i, ← basis_shift_knots (fun j : ℕ ↦ (j : ℝ)) p i 0 ((x - t₀) / h),
    Nat.zero_add]
  have hknot : (fun j : ℕ ↦ ((j + i : ℕ) : ℝ)) = fun j : ℕ ↦ (i : ℝ) + (j : ℝ) * 1 := by
    ext j; push_cast; ring
  rw [hknot, basis_affine_eval (fun j : ℕ ↦ (j : ℝ)) zero_lt_one (i : ℝ) p 0 ((x - t₀) / h),
    div_one]

/-- **Dyadic cardinal B-spline identity at level `ℓ`**: for uniform step `h₀ / 2 ^ ℓ`, every
  cardinal B-spline is a translate of a dyadic dilation of `basis (fun j : ℕ ↦ (j : ℝ)) p 0`. -/
theorem basis_dyadic_cardinal (t₀ : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) (p ℓ i : ℕ) (x : ℝ) :
    basis (fun j ↦ t₀ + (j : ℝ) * (h₀ / 2 ^ ℓ)) p i x =
      basis (fun j : ℕ ↦ (j : ℝ)) p 0 ((2 : ℝ) ^ ℓ * (x - t₀) / h₀ - (i : ℝ)) := by
  have hh : 0 < h₀ / (2 : ℝ) ^ ℓ := div_pos hh₀ (pow_pos zero_lt_two ℓ)
  rw [basis_uniform_eq_cardinal t₀ hh p i x,
    show (x - t₀) / (h₀ / (2 : ℝ) ^ ℓ) = (2 : ℝ) ^ ℓ * (x - t₀) / h₀ by field_simp [hh₀.ne']]

/-- Iterated dyadic bisection preserves uniform interior knot spacing `h₀ / 2 ^ ℓ`. -/
theorem iteratedBisectKnot_uniform {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hunif : ∀ c ≤ numSpans p m₀, k₀ (p + c) = a + (c : ℝ) * h₀)
    (ℓ : ℕ) {c : ℕ} (hc : c ≤ numSpans p (iteratedNumKnots p m₀ ℓ)) :
    iteratedBisectKnot k₀ p m₀ ℓ (p + c) = a + (c : ℝ) * (h₀ / 2 ^ ℓ) := by
  have hm₀ := hk₀.two_mul_le
  induction ℓ generalizing c with
  | zero => simpa using hunif c hc
  | succ ℓ ih =>
    rw [numSpans_iteratedNumKnots_succ hm₀ ℓ] at hc
    rcases Nat.even_or_odd' c with ⟨q, rfl | rfl⟩
    · have hq : q ≤ numSpans p (iteratedNumKnots p m₀ ℓ) := by omega
      rw [iteratedBisectKnot_even hm₀ ℓ hq, ih hq, pow_succ']; push_cast; ring
    · have hq : q < numSpans p (iteratedNumKnots p m₀ ℓ) := by omega
      rw [show p + (2 * q + 1) = p + 2 * q + 1 by omega, iteratedBisectKnot_odd ℓ hq,
        ih hq.le, show p + q + 1 = p + (q + 1) by omega, ih (Nat.succ_le_of_lt hq), pow_succ']
      push_cast; ring

/-- Every interior B-spline `basisAtLevel k₀ p m₀ ℓ (p + i)` of a uniform simple open knot
  hierarchy is a translate of a dyadic dilation of `basis (fun j : ℕ ↦ (j : ℝ)) p 0`. -/
theorem basisAtLevel_uniform_interior_eq_cardinal {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ numSpans p m₀, k₀ (p + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + p + 1 ≤ numSpans p (iteratedNumKnots p m₀ ℓ)) (x : ℝ) :
    basisAtLevel k₀ p m₀ ℓ (p + i) x =
      basis (fun j : ℕ ↦ (j : ℝ)) p 0 ((2 : ℝ) ^ ℓ * (x - a) / h₀ - (i : ℝ)) := by
  rw [basisAtLevel_apply, Nat.add_comm p i,
    ← basis_shift_knots (iteratedBisectKnot k₀ p m₀ ℓ) p p i x]
  have hcongr :
      basis (fun j ↦ iteratedBisectKnot k₀ p m₀ ℓ (j + p)) p i x =
        basis (fun j ↦ a + (j : ℝ) * (h₀ / 2 ^ ℓ)) p i x := by
    refine basis_congr_knots p i x fun q hq1 hq2 ↦ ?_
    rw [Nat.add_comm q p]
    exact iteratedBisectKnot_uniform hk₀ hunif ℓ (by omega)
  rw [hcongr, basis_dyadic_cardinal a hh₀ p ℓ i x]

/-! ### 3. Nested Subdomain Hierarchy, Active Mesh, and Hierarchical B-Spline Basis -/

/-- A subset `D ⊆ ℝ` is a union of closed level-`m` mesh cells of `k`. -/
def IsClosedCellUnion (k : ℕ → ℝ) (p m : ℕ) (D : Set ℝ) : Prop :=
  ∃ cells : Finset ℕ, (∀ c ∈ cells, c < numSpans p m) ∧ D = ⋃ c ∈ cells, closedCell k p c

theorem isClosedCellUnion_def (k : ℕ → ℝ) (p m : ℕ) (D : Set ℝ) :
    IsClosedCellUnion k p m D =
      (∃ cells : Finset ℕ, (∀ c ∈ cells, c < numSpans p m) ∧
        D = ⋃ c ∈ cells, closedCell k p c) := rfl

@[simp, grind =] theorem isClosedCellUnion_iff (k : ℕ → ℝ) (p m : ℕ) (D : Set ℝ) :
    IsClosedCellUnion k p m D ↔
      ∃ cells : Finset ℕ, (∀ c ∈ cells, c < numSpans p m) ∧
        D = ⋃ c ∈ cells, closedCell k p c := Iff.rfl

/-- A nested subdomain hierarchy `Ω : ℕ → Set ℝ` of depth `M ≥ 1` on `[a, b]`. -/
def IsNestedSubdomainHierarchy (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (a b : ℝ) (Ω : ℕ → Set ℝ) : Prop :=
  1 ≤ M ∧ Ω 0 = Set.Icc a b ∧ Ω M = ∅ ∧ (∀ ℓ, Ω (ℓ + 1) ⊆ Ω ℓ) ∧
    (∀ ℓ < M, IsClosedCellUnion (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ)
      (Ω (ℓ + 1)))

theorem isNestedSubdomainHierarchy_def (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (a b : ℝ) (Ω : ℕ → Set ℝ) :
    IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω =
      (1 ≤ M ∧ Ω 0 = Set.Icc a b ∧ Ω M = ∅ ∧ (∀ ℓ, Ω (ℓ + 1) ⊆ Ω ℓ) ∧
        (∀ ℓ < M, IsClosedCellUnion (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ)
          (Ω (ℓ + 1)))) := rfl

@[simp, grind =] theorem isNestedSubdomainHierarchy_iff (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (a b : ℝ)
    (Ω : ℕ → Set ℝ) :
    IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω ↔
      1 ≤ M ∧ Ω 0 = Set.Icc a b ∧ Ω M = ∅ ∧ (∀ ℓ, Ω (ℓ + 1) ⊆ Ω ℓ) ∧
        (∀ ℓ < M, IsClosedCellUnion (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ)
          (Ω (ℓ + 1))) := Iff.rfl

/-- Active hierarchical cell index set `𝒬 ⊆ ℕ × ℕ` of pairs `(ℓ, c)`. -/
noncomputable def activeHierarchicalCells (k₀ : ℕ → ℝ) (p m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range M).biUnion fun ℓ ↦
    let kℓ := iteratedBisectKnot k₀ p m₀ ℓ
    (@Finset.filter ℕ
      (fun c ↦ closedCell kℓ p c ⊆ Ω ℓ ∧ ¬ (closedCell kℓ p c ⊆ Ω (ℓ + 1)))
      (Classical.decPred _)
      (Finset.range (numSpans p (iteratedNumKnots p m₀ ℓ)))).map
      ⟨fun c ↦ (ℓ, c), fun _ _ h ↦ by simpa using h⟩

theorem activeHierarchicalCells_def (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    activeHierarchicalCells k₀ p m₀ M Ω =
      (Finset.range M).biUnion fun ℓ ↦
        let kℓ := iteratedBisectKnot k₀ p m₀ ℓ
        (@Finset.filter ℕ
          (fun c ↦ closedCell kℓ p c ⊆ Ω ℓ ∧ ¬ (closedCell kℓ p c ⊆ Ω (ℓ + 1)))
          (Classical.decPred _)
          (Finset.range (numSpans p (iteratedNumKnots p m₀ ℓ)))).map
          ⟨fun c ↦ (ℓ, c), fun _ _ h ↦ by simpa using h⟩ := rfl

@[simp, grind =] theorem mem_activeHierarchicalCells (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (idx : ℕ × ℕ) :
    idx ∈ activeHierarchicalCells k₀ p m₀ M Ω ↔
      idx.1 < M ∧ idx.2 < numSpans p (iteratedNumKnots p m₀ idx.1) ∧
        closedCell (iteratedBisectKnot k₀ p m₀ idx.1) p idx.2 ⊆ Ω idx.1 ∧
          ¬ (closedCell (iteratedBisectKnot k₀ p m₀ idx.1) p idx.2 ⊆ Ω (idx.1 + 1)) := by
  rw [activeHierarchicalCells_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨ℓ, hℓ, hmem⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hmem
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_range] at hc
    exact ⟨Finset.mem_range.mp hℓ, hc.1, hc.2.1, hc.2.2⟩
  · rintro ⟨hℓ, hc, hsub, hnsub⟩
    refine ⟨idx.1, Finset.mem_range.mpr hℓ, Finset.mem_map.mpr ⟨idx.2, ?_, by ext <;> rfl⟩⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_range.mpr hc, hsub, hnsub⟩

/-- Active hierarchical B-spline index set `ℋ ⊆ ℕ × ℕ` of pairs `(ℓ, j)`. -/
noncomputable def activeHierarchicalBasis (k₀ : ℕ → ℝ) (p m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range M).biUnion fun ℓ ↦
    let kℓ := iteratedBisectKnot k₀ p m₀ ℓ
    (@Finset.filter ℕ
      (fun j ↦ Set.Icc (kℓ j) (kℓ (j + p + 1)) ⊆ Ω ℓ ∧
        ¬ (Set.Icc (kℓ j) (kℓ (j + p + 1)) ⊆ Ω (ℓ + 1)))
      (Classical.decPred _)
      (Finset.range (numBasis p (iteratedNumKnots p m₀ ℓ)))).map
      ⟨fun j ↦ (ℓ, j), fun _ _ h ↦ by simpa using h⟩

theorem activeHierarchicalBasis_def (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    activeHierarchicalBasis k₀ p m₀ M Ω =
      (Finset.range M).biUnion fun ℓ ↦
        let kℓ := iteratedBisectKnot k₀ p m₀ ℓ
        (@Finset.filter ℕ
          (fun j ↦ Set.Icc (kℓ j) (kℓ (j + p + 1)) ⊆ Ω ℓ ∧
            ¬ (Set.Icc (kℓ j) (kℓ (j + p + 1)) ⊆ Ω (ℓ + 1)))
          (Classical.decPred _)
          (Finset.range (numBasis p (iteratedNumKnots p m₀ ℓ)))).map
          ⟨fun j ↦ (ℓ, j), fun _ _ h ↦ by simpa using h⟩ := rfl

@[simp, grind =] theorem mem_activeHierarchicalBasis (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (idx : ℕ × ℕ) :
    idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω ↔
      idx.1 < M ∧ idx.2 < numBasis p (iteratedNumKnots p m₀ idx.1) ∧
        Set.Icc (iteratedBisectKnot k₀ p m₀ idx.1 idx.2)
          (iteratedBisectKnot k₀ p m₀ idx.1 (idx.2 + p + 1)) ⊆ Ω idx.1 ∧
        ¬ (Set.Icc (iteratedBisectKnot k₀ p m₀ idx.1 idx.2)
          (iteratedBisectKnot k₀ p m₀ idx.1 (idx.2 + p + 1)) ⊆ Ω (idx.1 + 1)) := by
  rw [activeHierarchicalBasis_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨ℓ, hℓ, hmem⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hmem
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_range] at hj
    exact ⟨Finset.mem_range.mp hℓ, hj.1, hj.2.1, hj.2.2⟩
  · rintro ⟨hℓ, hj, hsub, hnsub⟩
    refine ⟨idx.1, Finset.mem_range.mpr hℓ, Finset.mem_map.mpr ⟨idx.2, ?_, by ext <;> rfl⟩⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_range.mpr hj, hsub, hnsub⟩

/-- Hierarchical B-spline basis function at level `ℓ` and basis index `j`. -/
noncomputable def hierarchicalBasis (k₀ : ℕ → ℝ) (p m₀ ℓ j : ℕ) (x : ℝ) : ℝ :=
  basisAtLevel k₀ p m₀ ℓ j x

theorem hierarchicalBasis_def (k₀ : ℕ → ℝ) (p m₀ ℓ j : ℕ) :
    hierarchicalBasis k₀ p m₀ ℓ j = basisAtLevel k₀ p m₀ ℓ j := rfl

@[simp, grind =] theorem hierarchicalBasis_apply (k₀ : ℕ → ℝ) (p m₀ ℓ j : ℕ) (x : ℝ) :
    hierarchicalBasis k₀ p m₀ ℓ j x = basisAtLevel k₀ p m₀ ℓ j x := rfl

private lemma isClosedCellUnion_bisect_of_isClosedCellUnion {k₀ : ℕ → ℝ} {p m₀ : ℕ} {a b : ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b) {ℓ : ℕ} {D : Set ℝ}
    (hD : IsClosedCellUnion (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ) D) :
    IsClosedCellUnion (iteratedBisectKnot k₀ p m₀ (ℓ + 1)) p
      (iteratedNumKnots p m₀ (ℓ + 1)) D := by
  classical
  obtain ⟨cells, hcells_lt, rfl⟩ := hD
  have hm₀ := hk₀.two_mul_le
  refine ⟨cells.biUnion fun c ↦ {2 * c, 2 * c + 1}, fun c' hc' ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hc_mem⟩ := Finset.mem_biUnion.mp hc'
    have hlt := hcells_lt c hc
    rw [numSpans_iteratedNumKnots_succ hm₀ ℓ]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl <;> omega
  · ext x; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc, hx⟩
      rw [← closedCell_iteratedBisectKnot_union hk₀ ℓ (hcells_lt c hc)] at hx
      rcases hx with hx0 | hx1
      · exact ⟨2 * c, Finset.mem_biUnion.mpr ⟨c, hc, by simp⟩, hx0⟩
      · exact ⟨2 * c + 1, Finset.mem_biUnion.mpr ⟨c, hc, by simp⟩, hx1⟩
    · rintro ⟨c', hc', hx⟩
      obtain ⟨c, hc, hc_mem⟩ := Finset.mem_biUnion.mp hc'
      refine ⟨c, hc, ?_⟩
      rw [← closedCell_iteratedBisectKnot_union hk₀ ℓ (hcells_lt c hc)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      rcases hc_mem with rfl | rfl
      exacts [Or.inl hx, Or.inr hx]

private lemma isClosedCellUnion_at_level {k₀ : ℕ → ℝ} {p m₀ M : ℕ} {a b : ℝ} {Ω : ℕ → Set ℝ}
    (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) {ℓ : ℕ} (hℓ : ℓ ≤ M) :
    IsClosedCellUnion (iteratedBisectKnot k₀ p m₀ ℓ) p (iteratedNumKnots p m₀ ℓ) (Ω ℓ) := by
  cases ℓ with
  | zero =>
    refine ⟨Finset.range (numSpans p m₀), fun c hc ↦ Finset.mem_range.mp hc, ?_⟩
    rw [hΩ.2.1, iteratedBisectKnot_zero, iUnion_closedCell_eq_Icc hk₀]
  | succ ℓ => exact isClosedCellUnion_bisect_of_isClosedCellUnion hk₀ (hΩ.2.2.2.2 ℓ (by omega))

private lemma IsNestedSubdomainHierarchy.antitone {k₀ : ℕ → ℝ} {p m₀ M : ℕ} {a b : ℝ}
    {Ω : ℕ → Set ℝ} (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) {ℓ₁ ℓ₂ : ℕ}
    (hℓ : ℓ₁ ≤ ℓ₂) : Ω ℓ₂ ⊆ Ω ℓ₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction d with
  | zero => simp
  | succ d ih => exact (hΩ.2.2.2.1 (ℓ₁ + d)).trans (ih (Nat.le_add_right ℓ₁ d))

private lemma openCell_disjoint_of_not_closedCell_subset {k₀ : ℕ → ℝ} {p m₀ M : ℕ} {a b : ℝ}
    {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) {ℓ : ℕ} (hℓ : ℓ < M) {c : ℕ}
    (hc : ¬ (closedCell (iteratedBisectKnot k₀ p m₀ ℓ) p c ⊆ Ω (ℓ + 1))) :
    Disjoint (openCell (iteratedBisectKnot k₀ p m₀ ℓ) p c) (Ω (ℓ + 1)) := by
  obtain ⟨cells, _, hcells⟩ := hΩ.2.2.2.2 ℓ hℓ
  have hc_not : c ∉ cells := fun hc_in ↦ hc fun x hx ↦ hcells ▸
    Set.mem_iUnion₂.mpr ⟨c, hc_in, hx⟩
  have hkℓ := isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  rw [hcells, Set.disjoint_iUnion₂_right]
  intro c' hc'
  exact disjoint_openCell_closedCell hkℓ.monotone (fun h ↦ hc_not (h ▸ hc'))

/-- **Pairwise disjointness of active open cells** in `activeHierarchicalCells`. -/
theorem disjoint_openCell_activeHierarchicalCells {k₀ : ℕ → ℝ} {p m₀ M : ℕ} {a b : ℝ}
    {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω)
    {idx₁ idx₂ : ℕ × ℕ} (h₁ : idx₁ ∈ activeHierarchicalCells k₀ p m₀ M Ω)
    (h₂ : idx₂ ∈ activeHierarchicalCells k₀ p m₀ M Ω) (hne : idx₁ ≠ idx₂) :
    Disjoint (openCell (iteratedBisectKnot k₀ p m₀ idx₁.1) p idx₁.2)
      (openCell (iteratedBisectKnot k₀ p m₀ idx₂.1) p idx₂.2) := by
  rw [mem_activeHierarchicalCells] at h₁ h₂
  rcases lt_trichotomy idx₁.1 idx₂.1 with hlt | heq | hgt
  · exact (openCell_disjoint_of_not_closedCell_subset hk₀ hΩ h₁.1 h₁.2.2.2).mono_right
      ((openCell_subset_closedCell _ _ _).trans
        (h₂.2.2.1.trans (hΩ.antitone (by omega : idx₁.1 + 1 ≤ idx₂.1))))
  · rw [heq]; exact disjoint_openCell (isSimpleOpenKnot_iteratedBisectKnot hk₀ idx₂.1).monotone
      (fun h ↦ hne (Prod.ext heq h))
  · exact ((openCell_disjoint_of_not_closedCell_subset hk₀ hΩ h₂.1 h₂.2.2.2).mono_right
      ((openCell_subset_closedCell _ _ _).trans
        (h₁.2.2.1.trans (hΩ.antitone (by omega : idx₂.1 + 1 ≤ idx₁.1))))).symm

/-- **Full covering of `[a, b]` by active hierarchical closed cells**. -/
theorem iUnion_closedCell_activeHierarchicalCells {k₀ : ℕ → ℝ} {p m₀ M : ℕ} {a b : ℝ}
    {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) :
    ⋃ idx ∈ activeHierarchicalCells k₀ p m₀ M Ω,
      closedCell (iteratedBisectKnot k₀ p m₀ idx.1) p idx.2 = Set.Icc a b := by
  classical
  ext x; simp only [Set.mem_iUnion, mem_activeHierarchicalCells]
  constructor
  · rintro ⟨⟨ℓ, c⟩, ⟨_, hc, _, _⟩, hx⟩
    exact (iUnion_closedCell_eq_Icc (isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ)) ▸
      Set.mem_iUnion₂.mpr ⟨c, Finset.mem_range.mpr hc, hx⟩
  · intro hx
    let S : Finset ℕ := (Finset.range M).filter fun ℓ ↦ x ∈ Ω ℓ
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hΩ.1, hΩ.2.1.symm ▸ hx⟩⟩
    let ℓ : ℕ := S.max' hS
    have hℓ_mem := Finset.max'_mem S hS
    have hℓ_lt : ℓ < M := Finset.mem_range.mp (Finset.mem_filter.mp hℓ_mem).1
    have hx_ℓ : x ∈ Ω ℓ := (Finset.mem_filter.mp hℓ_mem).2
    have hx_not_next : x ∉ Ω (ℓ + 1) := by
      by_cases hlt : ℓ + 1 < M
      · have hnot : ℓ + 1 ∉ S := fun h ↦
          Nat.not_lt_of_ge (Finset.le_max' S (ℓ + 1) h) (Nat.lt_succ_self ℓ)
        rw [Finset.mem_filter] at hnot; push Not at hnot
        exact hnot (Finset.mem_range.mpr hlt)
      · rw [show ℓ + 1 = M by omega, hΩ.2.2.1]; exact Set.notMem_empty x
    obtain ⟨cells, hcells_lt, hcells⟩ := isClosedCellUnion_at_level hk₀ hΩ hℓ_lt.le
    rw [hcells, Set.mem_iUnion₂] at hx_ℓ
    obtain ⟨c, hc_mem, hx_c⟩ := hx_ℓ
    refine ⟨(ℓ, c), ⟨hℓ_lt, hcells_lt c hc_mem, ?_, fun hsub ↦ hx_not_next (hsub hx_c)⟩, hx_c⟩
    intro y hy; rw [hcells]; exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, hy⟩

private lemma support_Icc_eq_iUnion_closedCell {k : ℕ → ℝ} {p m j : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) (hj : j < numBasis p m) :
    Set.Icc (k j) (k (j + p + 1)) =
      ⋃ c ∈ Finset.Ico (j - p) (min (j + 1) (numSpans p m)), closedCell k p c := by
  have hm := hk.two_mul_le; rw [numBasis_def] at hj
  have hlo_min : j - p < min (j + 1) (numSpans p m) := by rw [numSpans_def]; omega
  ext x; simp only [Set.mem_Icc, Set.mem_iUnion, Finset.mem_Ico, mem_closedCell]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hx_cell : x ∈ ⋃ c ∈ Finset.range (numSpans p m), closedCell k p c :=
      (iUnion_closedCell_eq_Icc hk).symm ▸
        ⟨(hk.mem_Icc j).1.trans hx1, hx2.trans (hk.mem_Icc (j + p + 1)).2⟩
    simp only [Set.mem_iUnion, Finset.mem_range, mem_closedCell] at hx_cell
    obtain ⟨c, hc, hc1, hc2⟩ := hx_cell
    by_cases h1 : j - p ≤ c
    · by_cases h2 : c < min (j + 1) (numSpans p m)
      · exact ⟨c, ⟨h1, h2⟩, hc1, hc2⟩
      · have hxeq : x = k (p + (j + 1)) := le_antisymm
          ((show k (j + p + 1) = k (p + (j + 1)) by congr 1; omega) ▸ hx2)
          ((hk.monotone (by omega : p + (j + 1) ≤ p + c)).trans hc1)
        refine ⟨min (j + 1) (numSpans p m) - 1, ⟨by omega, by omega⟩,
          hxeq ▸ hk.monotone (by omega : p + (min (j + 1) (numSpans p m) - 1) ≤ p + (j + 1)), ?_⟩
        rw [numSpans_def] at *
        exact hxeq ▸ hk.monotone (by omega : p + (j + 1) ≤
          p + (min (j + 1) (m - 2 * p - 1) - 1) + 1)
    · have hxeq : x = k j := le_antisymm
        (hc2.trans (hk.monotone (by omega : p + c + 1 ≤ j))) hx1
      refine ⟨j - p, ⟨le_rfl, hlo_min⟩, ?_, ?_⟩
      · rw [show p + (j - p) = j by omega]; exact hxeq.symm.le
      · rw [show p + (j - p) + 1 = j + 1 by omega]; exact hxeq ▸ hk.monotone (Nat.le_succ j)
  · rintro ⟨c, ⟨hc1, hc2⟩, hx1, hx2⟩
    rw [numSpans_def] at hc2
    exact ⟨(hk.monotone (by omega : j ≤ p + c)).trans hx1,
      hx2.trans (hk.monotone (by omega : p + c + 1 ≤ j + p + 1))⟩

/-- Vanishing of linear combinations on `(a, b)` implies vanishing of all active hierarchical
  coefficients. -/
theorem eq_zero_of_sum_hierarchicalBasis_eq_zero_on_Ioo {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) (coeff : ℕ × ℕ → ℝ)
    (hsum : ∀ x ∈ Set.Ioo a b,
      ∑ idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω,
        coeff idx * hierarchicalBasis k₀ p m₀ idx.1 idx.2 x = 0) :
    ∀ idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω, coeff idx = 0 := by
  classical
  by_contra hne; push Not at hne
  let nz := (activeHierarchicalBasis k₀ p m₀ M Ω).filter fun idx ↦ coeff idx ≠ 0
  have hnz_ne : nz.Nonempty := by
    obtain ⟨idx, hidx, hcoeff⟩ := hne; exact ⟨idx, Finset.mem_filter.mpr ⟨hidx, hcoeff⟩⟩
  let levels := nz.image Prod.fst
  have hlevels_ne : levels.Nonempty := hnz_ne.image Prod.fst
  obtain ⟨idx₀, hidx₀_nz, hidx₀_lvl⟩ := Finset.mem_image.mp (Finset.min'_mem levels hlevels_ne)
  have hidx₀_mem := (Finset.mem_filter.mp hidx₀_nz).1
  have hcoeff₀ : coeff idx₀ ≠ 0 := (Finset.mem_filter.mp hidx₀_nz).2
  have hmem₀ := (mem_activeHierarchicalBasis k₀ p m₀ M Ω idx₀).mp hidx₀_mem
  have hnot_sub := hmem₀.2.2.2; rw [Set.not_subset] at hnot_sub
  obtain ⟨x₀, hx₀_supp, hx₀_not⟩ := hnot_sub
  have hkℓ₀ := isSimpleOpenKnot_iteratedBisectKnot hk₀ idx₀.1
  rw [support_Icc_eq_iUnion_closedCell hkℓ₀ hmem₀.2.1, Set.mem_iUnion₂] at hx₀_supp
  obtain ⟨c, hc_mem, hx₀_c⟩ := hx₀_supp; rw [Finset.mem_Ico] at hc_mem
  have hc_lt_spans : c < numSpans p (iteratedNumKnots p m₀ idx₀.1) :=
    lt_of_lt_of_le hc_mem.2 (min_le_right _ _)
  have hdisj := openCell_disjoint_of_not_closedCell_subset hk₀ hΩ hmem₀.1
    (fun hsub ↦ hx₀_not (hsub hx₀_c))
  let kℓ₀ := iteratedBisectKnot k₀ p m₀ idx₀.1
  let mℓ₀ := iteratedNumKnots p m₀ idx₀.1
  have hmℓ₀ := hkℓ₀.two_mul_le
  have hcell_lt : kℓ₀ (p + c) < kℓ₀ (p + c + 1) := hkℓ₀.strictMono_span hc_lt_spans
  have hvanish_cell : ∀ x ∈ Set.Ioo (kℓ₀ (p + c)) (kℓ₀ (p + c + 1)),
      ∑ idx ∈ (activeHierarchicalBasis k₀ p m₀ M Ω).filter (fun idx ↦ idx.1 = idx₀.1),
        coeff idx * basis kℓ₀ p idx.2 x = 0 := by
    intro x hx
    have hfull := hsum x ⟨(hkℓ₀.mem_Icc (p + c)).1.trans_lt hx.1,
      hx.2.trans_le (hkℓ₀.mem_Icc (p + c + 1)).2⟩
    rw [← Finset.sum_filter_add_sum_filter_not (activeHierarchicalBasis k₀ p m₀ M Ω)
      (fun idx ↦ idx.1 = idx₀.1)] at hfull
    have hrest_zero :
        ∑ idx ∈ (activeHierarchicalBasis k₀ p m₀ M Ω).filter (fun idx ↦ idx.1 ≠ idx₀.1),
          coeff idx * hierarchicalBasis k₀ p m₀ idx.1 idx.2 x = 0 := by
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      rw [Finset.mem_filter] at hidx
      rcases lt_or_gt_of_ne hidx.2 with hlt | hgt
      · have hcoeff_z : coeff idx = 0 := by
          by_contra hc_nz
          exact absurd (Finset.min'_le levels idx.1
            (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨hidx.1, hc_nz⟩, rfl⟩))
            (not_le_of_gt (hlt.trans_eq hidx₀_lvl))
        rw [hcoeff_z, zero_mul]
      · have hb_z : hierarchicalBasis k₀ p m₀ idx.1 idx.2 x = 0 := by
          by_contra hb_nz
          have hk_idx := isSimpleOpenKnot_iteratedBisectKnot hk₀ idx.1
          rw [hierarchicalBasis_apply, basisAtLevel_apply] at hb_nz
          have hx_supp := Set.Ico_subset_Icc_self (mem_Ico_of_basis_ne_zero hk_idx.monotone hb_nz)
          have hidx_mem := (mem_activeHierarchicalBasis k₀ p m₀ M Ω idx).mp hidx.1
          exact Set.disjoint_left.mp hdisj hx
            (hΩ.antitone (by omega : idx₀.1 + 1 ≤ idx.1) (hidx_mem.2.2.1 hx_supp))
        rw [hb_z, mul_zero]
    rw [hrest_zero, add_zero] at hfull; rw [← hfull]; symm
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    rw [(Finset.mem_filter.mp hidx).2, hierarchicalBasis_apply, basisAtLevel_apply]
  let c' : ℕ → ℝ := fun j ↦
    if h : (idx₀.1, j) ∈ activeHierarchicalBasis k₀ p m₀ M Ω then coeff (idx₀.1, j) else 0
  have hlocal : ∀ x ∈ Set.Ioo (kℓ₀ (p + c)) (kℓ₀ (p + c + 1)),
      ∑ r : Fin (p + 1), c' (p + c - p + r.val) * basis kℓ₀ p (p + c - p + r.val) x = 0 := by
    intro x hx
    rw [sum_fin_eq_activeSpan (Nat.le_add_right p c) (fun i ↦ c' i * basis kℓ₀ p i x)]
    have hsub : activeSpanIndices p (p + c) ⊆ Finset.range (numBasis p mℓ₀) := fun i hi ↦ by
      rw [mem_activeSpanIndices] at hi
      rw [Finset.mem_range, numBasis_def]; rw [numSpans_def] at hc_lt_spans; omega
    have hrange_eq :
        ∑ i ∈ activeSpanIndices p (p + c), c' i * basis kℓ₀ p i x =
          ∑ i ∈ Finset.range (numBasis p mℓ₀), c' i * basis kℓ₀ p i x := by
      refine Finset.sum_subset hsub fun i _ hi ↦ ?_; by_contra hne_zero
      exact hi (mem_activeSpanIndices_of_basis_ne_zero hkℓ₀.monotone ⟨hx.1.le, hx.2⟩
        (right_ne_zero_of_mul hne_zero))
    rw [hrange_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.range (numBasis p mℓ₀))
      (fun i ↦ (idx₀.1, i) ∈ activeHierarchicalBasis k₀ p m₀ M Ω)]
    have hzero :
        ∑ i ∈ (Finset.range (numBasis p mℓ₀)).filter
            (fun i ↦ (idx₀.1, i) ∉ activeHierarchicalBasis k₀ p m₀ M Ω),
          c' i * basis kℓ₀ p i x = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp [c']; split_ifs with hmem
      · exact absurd hmem (Finset.mem_filter.mp hi).2
      · exact zero_mul _
    rw [hzero, add_zero]
    have hfilt :
        ∑ i ∈ (Finset.range (numBasis p mℓ₀)).filter
            (fun i ↦ (idx₀.1, i) ∈ activeHierarchicalBasis k₀ p m₀ M Ω),
          c' i * basis kℓ₀ p i x =
        ∑ idx ∈ (activeHierarchicalBasis k₀ p m₀ M Ω).filter (fun idx ↦ idx.1 = idx₀.1),
          coeff idx * basis kℓ₀ p idx.2 x := by
      refine Finset.sum_bij (fun i _ ↦ (idx₀.1, i))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
        (fun _ _ _ _ h ↦ by simpa using h) (fun idx hidx ↦ ?_) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hidx
        have hmem_idx := (mem_activeHierarchicalBasis k₀ p m₀ M Ω idx).mp hidx.1
        have heq : (idx₀.1, idx.2) = idx := Prod.ext hidx.2.symm rfl
        refine ⟨idx.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, heq ▸ hidx.1⟩, heq⟩
        simpa [mℓ₀, hidx.2] using hmem_idx.2.1
      · dsimp [c']; split_ifs with hmem
        · rfl
        · exact absurd (Finset.mem_filter.mp hi).2 hmem
    rw [hfilt]; exact hvanish_cell x hx
  have hj_lt : idx₀.2 - c < p + 1 := by omega
  have hc'_zero := Fintype.linearIndependent_iff.mp
    (linearIndependent_basis_on_Ioo hkℓ₀.monotone (q := p + c) (Nat.le_add_right p c) hcell_lt)
    (fun r : Fin (p + 1) ↦ c' (p + c - p + r.val))
    (by ext ⟨x, hx⟩; simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using hlocal x hx) ⟨idx₀.2 - c, hj_lt⟩
  rw [show p + c - p + (idx₀.2 - c) = idx₀.2 by omega] at hc'_zero
  dsimp [c'] at hc'_zero; split_ifs at hc'_zero with hmem
  · exact hcoeff₀ hc'_zero
  · exact absurd (show (idx₀.1, idx₀.2) ∈ activeHierarchicalBasis k₀ p m₀ M Ω from hidx₀_mem) hmem

/-- **Linear independence of active hierarchical B-splines on `Set.Icc a b`**. -/
theorem linearIndependent_hierarchicalBasis_on_Icc {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) :
    LinearIndependent ℝ (fun idx : activeHierarchicalBasis k₀ p m₀ M Ω ↦
      fun x : Set.Icc a b ↦ hierarchicalBasis k₀ p m₀ idx.val.1 idx.val.2 x.val) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg
  let coeff : ℕ × ℕ → ℝ := fun idx ↦
    if h : idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω then g ⟨idx, h⟩ else 0
  have hzero := eq_zero_of_sum_hierarchicalBasis_eq_zero_on_Ioo hk₀ hΩ coeff (fun x hx ↦ by
    have hv := congrFun hg ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
    rw [← hv, ← Finset.sum_attach (activeHierarchicalBasis k₀ p m₀ M Ω)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp [coeff]; split_ifs with hmem
    · rfl
    · exact absurd idx.property hmem)
  intro idx; have h := hzero idx.val idx.property; dsimp [coeff] at h
  split_ifs at h with hmem
  · exact h
  · exact absurd idx.property hmem

/-- **Linear independence of active hierarchical B-splines on `ℝ`**. -/
theorem linearIndependent_hierarchicalBasis {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) :
    LinearIndependent ℝ (fun idx : activeHierarchicalBasis k₀ p m₀ M Ω ↦
      hierarchicalBasis k₀ p m₀ idx.val.1 idx.val.2) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg
  refine Fintype.linearIndependent_iff.mp (linearIndependent_hierarchicalBasis_on_Icc hk₀ hΩ) g ?_
  ext ⟨x, _⟩; have hv := congrFun hg x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hv

/-- Every active hierarchical B-spline generator lies in the finest-level spline space
  `splineSpaceAtLevel k₀ p m₀ (M - 1)`. -/
theorem hierarchicalBasis_mem_finestSpan_generator {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω)
    {idx : ℕ × ℕ} (hidx : idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω) :
    hierarchicalBasis k₀ p m₀ idx.1 idx.2 ∈ splineSpaceAtLevel k₀ p m₀ (M - 1) := by
  have hmem := (mem_activeHierarchicalBasis k₀ p m₀ M Ω idx).mp hidx
  have hM := hΩ.1; rw [hierarchicalBasis_def]
  exact basisAtLevel_mem_splineSpaceAtLevel hk₀ (by omega : idx.1 ≤ M - 1) hmem.2.1

/-- **Finest-level span containment**: every linear combination of `activeHierarchicalBasis` lies
  in `splineSpaceAtLevel k₀ p m₀ (M - 1)`. -/
theorem hierarchicalBasis_mem_finestSpan {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) (c : ℕ × ℕ → ℝ) :
    (fun x ↦ ∑ idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω,
        c idx * hierarchicalBasis k₀ p m₀ idx.1 idx.2 x) ∈
      splineSpaceAtLevel k₀ p m₀ (M - 1) := by
  have heq :
      (fun x ↦ ∑ idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω,
          c idx * hierarchicalBasis k₀ p m₀ idx.1 idx.2 x) =
        ∑ idx ∈ activeHierarchicalBasis k₀ p m₀ M Ω,
          c idx • hierarchicalBasis k₀ p m₀ idx.1 idx.2 := by
    ext x; rw [Finset.sum_apply]; simp [smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun idx hidx ↦
    Submodule.smul_mem _ (c idx) (hierarchicalBasis_mem_finestSpan_generator hk₀ hΩ hidx)

/-! ### 4. Periodic-Compatible Knot Sequences and Periodic Pair Merging -/

/-- A knot sequence `t : ℕ → ℝ` is periodic-compatible for degree `d` and basis count `N`. -/
def IsPeriodicCompatKnot (t : ℕ → ℝ) (d N : ℕ) : Prop :=
  d ≤ N ∧ Monotone t ∧ t d < t N ∧
    ∀ i < 2 * d, t (i + 1) - t i = t (i + (N - d) + 1) - t (i + (N - d))

theorem isPeriodicCompatKnot_def (t : ℕ → ℝ) (d N : ℕ) :
    IsPeriodicCompatKnot t d N =
      (d ≤ N ∧ Monotone t ∧ t d < t N ∧
        ∀ i < 2 * d, t (i + 1) - t i = t (i + (N - d) + 1) - t (i + (N - d))) := rfl

@[simp, grind =] theorem isPeriodicCompatKnot_iff (t : ℕ → ℝ) (d N : ℕ) :
    IsPeriodicCompatKnot t d N ↔
      d ≤ N ∧ Monotone t ∧ t d < t N ∧
        ∀ i < 2 * d, t (i + 1) - t i = t (i + (N - d) + 1) - t (i + (N - d)) := Iff.rfl

theorem IsPeriodicCompatKnot.le {t : ℕ → ℝ} {d N : ℕ} (ht : IsPeriodicCompatKnot t d N) :
    d ≤ N := ht.1

theorem IsPeriodicCompatKnot.monotone {t : ℕ → ℝ} {d N : ℕ} (ht : IsPeriodicCompatKnot t d N) :
    Monotone t := ht.2.1

theorem IsPeriodicCompatKnot.lt_endpoints {t : ℕ → ℝ} {d N : ℕ}
    (ht : IsPeriodicCompatKnot t d N) : t d < t N := ht.2.2.1

/-- Periodicity shift identity `t (i + (N - d)) - t i = t N - t d` for all `i ≤ 2 * d`. -/
theorem IsPeriodicCompatKnot.shift_sub {t : ℕ → ℝ} {d N : ℕ} (ht : IsPeriodicCompatKnot t d N)
    {i : ℕ} (hi : i ≤ 2 * d) : t (i + (N - d)) - t i = t N - t d := by
  have hdN := ht.le
  have hconst : ∀ j ≤ 2 * d, t (j + (N - d)) - t j = t (N - d) - t 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := ht.2.2.2 j (by omega)
      rw [show j + 1 + (N - d) = j + (N - d) + 1 by omega]
      linarith [ih (by omega)]
  have hd_eq : t N - t d = t (N - d) - t 0 := by
    have := hconst d (by omega); rwa [show d + (N - d) = N by omega] at this
  rw [hconst i hi, hd_eq]

/-- Periodic B-spline translation identity: for `i < d`,
  `basis t d i x = basis t d (N - d + i) (x + (t N - t d))`. -/
theorem IsPeriodicCompatKnot.basis_shift {t : ℕ → ℝ} {d N : ℕ}
    (ht : IsPeriodicCompatKnot t d N) {i : ℕ} (hi : i < d) (x : ℝ) :
    basis t d i x = basis t d (N - d + i) (x + (t N - t d)) := by
  let T : ℝ := t N - t d
  have h1 : basis t d i x = basis (fun r ↦ t r + T) d i (x + T) := by
    simpa only [one_mul] using (basis_affine (k := t) zero_lt_one T d i x).symm
  have h2 : basis t d (N - d + i) (x + T) = basis (fun r ↦ t (r + (N - d))) d i (x + T) := by
    rw [Nat.add_comm (N - d) i, ← basis_shift_knots t d (N - d) i (x + T)]
  rw [h1, h2]
  refine basis_congr_knots d i (x + T) fun q _ hq2 ↦ ?_
  have hdiff := ht.shift_sub (i := q) (by omega); dsimp only [T]; linarith

/-- Merged periodic B-spline basis function on `[t d, t N)`. -/
noncomputable def periodicBasis (t : ℕ → ℝ) (d N i : ℕ) (x : ℝ) : ℝ :=
  if i < d then basis t d i x + basis t d (N - d + i) x else basis t d i x

theorem periodicBasis_def (t : ℕ → ℝ) (d N i : ℕ) :
    periodicBasis t d N i = fun x ↦
      if i < d then basis t d i x + basis t d (N - d + i) x else basis t d i x := rfl

@[simp, grind =] theorem periodicBasis_apply (t : ℕ → ℝ) (d N i : ℕ) (x : ℝ) :
    periodicBasis t d N i x =
      if i < d then basis t d i x + basis t d (N - d + i) x else basis t d i x := rfl

/-- Nonnegativity of `periodicBasis` on any monotone knot sequence. -/
theorem periodicBasis_nonneg {t : ℕ → ℝ} (ht : Monotone t) (d N i : ℕ) (x : ℝ) :
    0 ≤ periodicBasis t d N i x := by
  rw [periodicBasis_apply]; split_ifs
  · exact add_nonneg (basis_nonneg ht d i x) (basis_nonneg ht d (N - d + i) x)
  · exact basis_nonneg ht d i x

private lemma sum_periodicBasis_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) {d N : ℕ} (h2d : 2 * d ≤ N) (x : ℝ) (ctrl : ℕ → E)
    (hctrl : ∀ i < d, ctrl i = ctrl (N - d + i)) :
    (∑ i ∈ Finset.range (N - d), periodicBasis t d N i x • ctrl i) =
      ∑ j ∈ Finset.range N, basis t d j x • ctrl j := by
  have h1 : (∑ i ∈ Finset.range (N - d), periodicBasis t d N i x • ctrl i) =
      (∑ i ∈ Finset.range (N - d), basis t d i x • ctrl i) +
        ∑ i ∈ Finset.range d, basis t d (N - d + i) x • ctrl (N - d + i) := by
    have hite : ∑ i ∈ Finset.range (N - d), periodicBasis t d N i x • ctrl i =
        (∑ i ∈ Finset.range (N - d), basis t d i x • ctrl i) +
          ∑ i ∈ Finset.range (N - d),
            (if i < d then basis t d (N - d + i) x • ctrl i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [periodicBasis_apply]; split_ifs
      · rw [add_smul]
      · rw [add_zero]
    rw [hite]; congr 1
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d ≤ N - d))
      (fun i _ hi ↦ by rw [Finset.mem_range] at hi; rw [ite_eq_right hi])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt := Finset.mem_range.mp hi; rw [ite_eq_left hi_lt, hctrl i hi_lt]
  have h2 : ∑ j ∈ Finset.range N, basis t d j x • ctrl j =
      (∑ i ∈ Finset.range (N - d), basis t d i x • ctrl i) +
        ∑ i ∈ Finset.range d, basis t d (N - d + i) x • ctrl (N - d + i) := by
    have hdecomp : Finset.range N = Finset.range (N - d) ∪ Finset.Ico (N - d) N := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hdecomp, Finset.sum_union (by rw [Finset.disjoint_left]; simp; omega)]; congr 1
    refine Finset.sum_bij (fun j _ ↦ j - (N - d))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨N - d + i, Finset.mem_Ico.mpr ⟨by omega,
        by rw [Finset.mem_range] at hi; omega⟩, by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [show N - d + (j - (N - d)) = j by omega])
  rw [h1, h2]

/-- Partition of unity for `periodicBasis` on `Set.Ico (t d) (t N)` when `2 * d ≤ N`. -/
theorem sum_periodicBasis_eq_one {t : ℕ → ℝ} {d N : ℕ} (ht : IsPeriodicCompatKnot t d N)
    (h2d : 2 * d ≤ N) {x : ℝ} (hx : x ∈ Set.Ico (t d) (t N)) :
    ∑ i ∈ Finset.range (N - d), periodicBasis t d N i x = 1 := by
  have hdN : d < N := ht.monotone.reflect_lt ht.lt_endpoints
  have hsplit := sum_periodicBasis_smul_eq t h2d x (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [smul_eq_mul, mul_one] at hsplit; rw [hsplit]
  have hsum := sum_basis_eq_one ht.monotone (p := d) (n := N - 1) (by omega)
    (by rwa [show N - 1 + 1 = N by omega])
  rwa [show N - 1 + 1 = N by omega] at hsum

private lemma basis_eq_zero_of_le_knot_lt {t : ℕ → ℝ} (ht : Monotone t) :
    ∀ p j : ℕ, ∀ {x : ℝ}, 1 ≤ p → x ≤ t j → x < t (j + p) → basis t p j x = 0 := by
  intro p; induction p with
  | zero => intro j x hp; omega
  | succ p ih =>
    intro j x _ hx1 hx2
    rcases lt_or_eq_of_le hx1 with hx_lt | rfl
    · exact basis_eq_zero_of_lt ht hx_lt
    · rw [basis_succ_apply]
      have hterm1 : (if t (j + p + 1) = t j then 0
          else (t j - t j) / (t (j + p + 1) - t j) * basis t p j (t j)) = 0 := by
        split_ifs <;> simp
      rw [hterm1, zero_add]
      rcases eq_or_ne p 0 with rfl | hp_ne
      · rw [basis_eq_zero_of_lt ht (by simpa using hx2), mul_zero, ite_self]
      · rw [ih (j + 1) (x := t j) (Nat.pos_of_ne_zero hp_ne) (ht (Nat.le_succ j))
          (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx2), mul_zero, ite_self]

/-- **Closed-curve endpoint compatibility**: when the first `d` and last `d` control points
  coincide (`∀ i < d, ctrl i = ctrl (N - d + i)`) and `t d < t (2 * d)` with `1 ≤ d` and
  `2 * d ≤ N`, the spline curve agrees at `t d` and `t N` and equals the periodic merged spline. -/
theorem periodic_closed_curve_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℕ → ℝ} {d N : ℕ} (ht : IsPeriodicCompatKnot t d N) (hd : 1 ≤ d) (h2d : 2 * d ≤ N)
    (htd : t d < t (2 * d)) (ctrl : ℕ → E)
    (hctrl : ∀ i < d, ctrl i = ctrl (N - d + i)) :
    (∑ j ∈ Finset.range N, basis t d j (t d) • ctrl j) =
      (∑ j ∈ Finset.range N, basis t d j (t N) • ctrl j) ∧
    (∑ i ∈ Finset.range (N - d), periodicBasis t d N i (t d) • ctrl i) =
      (∑ i ∈ Finset.range (N - d), periodicBasis t d N i (t N) • ctrl i) := by
  have hge_zero : ∀ j, d ≤ j → basis t d j (t d) = 0 := fun j hj ↦
    basis_eq_zero_of_le_knot_lt ht.monotone d j hd (ht.monotone hj)
      (htd.trans_le (ht.monotone (by omega : 2 * d ≤ j + d)))
  have hlt_zero : ∀ j < N - d, basis t d j (t N) = 0 := fun j hj ↦
    basis_eq_zero_of_le ht.monotone (ht.monotone (by omega : j + d + 1 ≤ N))
  have hf_eq : (∑ j ∈ Finset.range N, basis t d j (t d) • ctrl j) =
      ∑ j ∈ Finset.range N, basis t d j (t N) • ctrl j := by
    have hL : (∑ j ∈ Finset.range N, basis t d j (t d) • ctrl j) =
        ∑ i ∈ Finset.range d, basis t d i (t d) • ctrl i := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega : d ≤ N)) fun j _ hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [hge_zero j (by omega), zero_smul]
    have hR : (∑ j ∈ Finset.range N, basis t d j (t N) • ctrl j) =
        ∑ i ∈ Finset.range d, basis t d (N - d + i) (t N) • ctrl (N - d + i) := by
      have hsub : Finset.Ico (N - d) N ⊆ Finset.range N := fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      rw [← Finset.sum_subset hsub (fun j hj hnot ↦ by
        rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
        rw [hlt_zero j (by omega), zero_smul])]
      refine Finset.sum_bij (fun j _ ↦ j - (N - d))
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨N - d + i, Finset.mem_Ico.mpr ⟨by omega,
          by rw [Finset.mem_range] at hi; omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [show N - d + (j - (N - d)) = j by omega])
    rw [hL, hR]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt := Finset.mem_range.mp hi; have hsh := ht.basis_shift hi_lt (t d)
    rw [show t d + (t N - t d) = t N by ring] at hsh; rw [hsh, hctrl i hi_lt]
  refine ⟨hf_eq, ?_⟩
  rw [sum_periodicBasis_smul_eq t h2d (t d) ctrl hctrl,
    sum_periodicBasis_smul_eq t h2d (t N) ctrl hctrl, hf_eq]

/-- Periodic subdomain extension predicate: `Ω` agrees on `r`-balls around `a` and `b`. -/
def IsPeriodicExtendedDomain (Ω : Set ℝ) (a b r : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ r → (a + s ∈ Ω ↔ b + s ∈ Ω)

theorem isPeriodicExtendedDomain_def (Ω : Set ℝ) (a b r : ℝ) :
    IsPeriodicExtendedDomain Ω a b r =
      (∀ s : ℝ, |s| ≤ r → (a + s ∈ Ω ↔ b + s ∈ Ω)) := rfl

@[simp, grind =] theorem isPeriodicExtendedDomain_iff (Ω : Set ℝ) (a b r : ℝ) :
    IsPeriodicExtendedDomain Ω a b r ↔ ∀ s : ℝ, |s| ≤ r → (a + s ∈ Ω ↔ b + s ∈ Ω) := Iff.rfl

/-- Periodic extended domains preserve support containment across the periodic seam. -/
theorem isPeriodicExtendedDomain_support_subset_iff {t : ℕ → ℝ} {d N : ℕ}
    (ht : IsPeriodicCompatKnot t d N) {Ω : Set ℝ} {r : ℝ}
    (hΩ : IsPeriodicExtendedDomain Ω (t d) (t N) r)
    (hr₁ : t d - t 0 ≤ r) (hr₂ : t (2 * d) - t d ≤ r) {i : ℕ} (hi : i < d) :
    Set.Icc (t i) (t (i + d + 1)) ⊆ Ω ↔ Set.Icc (t (N - d + i)) (t (N + i + 1)) ⊆ Ω := by
  have hL : t (N - d + i) = t i + (t N - t d) := by
    have := ht.shift_sub (i := i) (by omega); rw [Nat.add_comm i (N - d)] at this; linarith
  have hR : t (N + i + 1) = t (i + d + 1) + (t N - t d) := by
    have := ht.shift_sub (i := i + d + 1) (by omega); have hle := ht.le
    rw [show i + d + 1 + (N - d) = N + i + 1 by omega] at this; linarith
  constructor
  · intro hsub y hy
    have hs : |y - t N| ≤ r := abs_le.mpr
      ⟨by linarith [hy.1, hL, ht.monotone (Nat.zero_le i), hr₁],
       by linarith [hy.2, hR, ht.monotone (by omega : i + d + 1 ≤ 2 * d), hr₂]⟩
    have hmem := (hΩ (y - t N) hs).mp (by
      rw [show t d + (y - t N) = y - (t N - t d) by ring]
      exact hsub ⟨by linarith [hy.1, hL], by linarith [hy.2, hR]⟩)
    rwa [add_sub_cancel] at hmem
  · intro hsub x hx
    have hs : |x - t d| ≤ r := abs_le.mpr
      ⟨by linarith [hx.1, ht.monotone (Nat.zero_le i), hr₁],
       by linarith [hx.2, ht.monotone (by omega : i + d + 1 ≤ 2 * d), hr₂]⟩
    have hmem := (hΩ (x - t d) hs).mpr (by
      rw [show t N + (x - t d) = x + (t N - t d) by ring]
      exact hsub ⟨by linarith [hx.1, hL], by linarith [hx.2, hR]⟩)
    rwa [add_sub_cancel] at hmem

/-! ### 5. Isoparametric Hierarchical Lifting and Concrete Witnesses -/

/-- Reference hierarchical B-spline basis restricted to `Set.Icc a b`. -/
noncomputable def refHierarchicalBasis (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (a b : ℝ)
    (Ω : ℕ → Set ℝ) (idx : activeHierarchicalBasis k₀ p m₀ M Ω) (ξ : Set.Icc a b) : ℝ :=
  hierarchicalBasis k₀ p m₀ idx.val.1 idx.val.2 ξ.val

theorem refHierarchicalBasis_def (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (a b : ℝ) (Ω : ℕ → Set ℝ) :
    refHierarchicalBasis k₀ p m₀ M a b Ω = fun idx ξ ↦
      hierarchicalBasis k₀ p m₀ idx.val.1 idx.val.2 ξ.val := rfl

@[simp, grind =] theorem refHierarchicalBasis_apply (k₀ : ℕ → ℝ) (p m₀ M : ℕ) (a b : ℝ)
    (Ω : ℕ → Set ℝ) (idx : activeHierarchicalBasis k₀ p m₀ M Ω) (ξ : Set.Icc a b) :
    refHierarchicalBasis k₀ p m₀ M a b Ω idx ξ =
      hierarchicalBasis k₀ p m₀ idx.val.1 idx.val.2 ξ.val := rfl

/-- **Linear independence of the isoparametrically lifted physical hierarchical basis**. -/
theorem linearIndependent_pushforward_hierarchicalBasis {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} {Γ : Type*} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) (F : Set.Icc a b ≃ Γ) :
    LinearIndependent ℝ
      (Isoparametric.pushforward F (refHierarchicalBasis k₀ p m₀ M a b Ω)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  refine Fintype.linearIndependent_iff.mp (linearIndependent_hierarchicalBasis_on_Icc hk₀ hΩ) g ?_
  ext ξ; have hv := congrFun hg (F ξ)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Isoparametric.pushforward_apply_map, refHierarchicalBasis_apply] using hv

/-- **Exact dimension equality** between the physical isoparametric hierarchical B-spline space and
  `(activeHierarchicalBasis k₀ p m₀ M Ω).card`. -/
theorem finrank_pushforward_hierarchicalBasis_eq_card {k₀ : ℕ → ℝ} {p m₀ M : ℕ}
    {a b : ℝ} {Ω : ℕ → Set ℝ} {Γ : Type*} (hk₀ : IsSimpleOpenKnot k₀ p m₀ a b)
    (hΩ : IsNestedSubdomainHierarchy k₀ p m₀ M a b Ω) (F : Set.Icc a b ≃ Γ) :
    Module.finrank ℝ (Isoparametric.space F (refHierarchicalBasis k₀ p m₀ M a b Ω)) =
      (activeHierarchicalBasis k₀ p m₀ M Ω).card := by
  have hli : LinearIndependent ℝ (refHierarchicalBasis k₀ p m₀ M a b Ω) :=
    linearIndependent_hierarchicalBasis_on_Icc hk₀ hΩ
  rw [Isoparametric.finrank_space_eq_finrank_refSpace, Isoparametric.refSpace_def,
    finrank_span_eq_card hli, Fintype.card_coe]

/-- **Concrete 2-level quadratic (`p = 2`) hierarchical B-spline witness on `[0, 1]`**:
  refining `[0, 1/2]` gives 3 active cells covering `[0, 1]`, 5 linearly independent basis
  functions, and physical isoparametric dimension `5`. -/
theorem exists_quadratic_hierarchical_witness :
    let k₀ : ℕ → ℝ := clampedUniformKnot 3 2 0 1
    let Ω : ℕ → Set ℝ := fun ℓ ↦
      if ℓ = 0 then Set.Icc 0 1 else if ℓ = 1 then Set.Icc 0 (1 / 2) else ∅
    IsSimpleOpenKnot k₀ 2 7 0 1 ∧ IsNestedSubdomainHierarchy k₀ 2 7 2 0 1 Ω ∧
      (activeHierarchicalCells k₀ 2 7 2 Ω).card = 3 ∧
      (activeHierarchicalBasis k₀ 2 7 2 Ω).card = 5 ∧
      (⋃ idx ∈ activeHierarchicalCells k₀ 2 7 2 Ω,
        closedCell (iteratedBisectKnot k₀ 2 7 idx.1) 2 idx.2) = Set.Icc 0 1 ∧
      LinearIndependent ℝ (fun idx : activeHierarchicalBasis k₀ 2 7 2 Ω ↦
        hierarchicalBasis k₀ 2 7 idx.val.1 idx.val.2) ∧
      Module.finrank ℝ (Isoparametric.space (Equiv.refl (Set.Icc (0 : ℝ) 1))
        (refHierarchicalBasis k₀ 2 7 2 0 1 Ω)) = 5 := by
  intro k₀ Ω
  have hk₀ : IsSimpleOpenKnot k₀ 2 7 0 1 := by
    refine ⟨by decide, zero_lt_one, monotone_clampedUniformKnot 3 2 zero_le_one,
      fun j hj ↦ clampedUniformKnot_of_le 3 2 0 1 hj, ?_,
      fun j hj ↦ clampedUniformKnot_of_ge (by decide) 0 1 hj⟩
    intro i hi j hj hij; rw [Set.mem_Icc] at hi hj
    have hcases (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ 4) : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;>
      rcases hcases j hj.1 hj.2 with rfl | rfl | rfl <;>
      first | omega | (norm_num [k₀, clampedUniformKnot_def])
  have hk0_2 : k₀ 2 = 0 := hk₀.left_clamped le_rfl
  have hk0_3 : k₀ 3 = 1 / 2 := by norm_num [k₀, clampedUniformKnot_def]
  have hk0_4 : k₀ 4 = 1 := hk₀.right_clamped le_rfl
  have hk0_5 : k₀ 5 = 1 := hk₀.right_clamped (by decide)
  have hk0_6 : k₀ 6 = 1 := hk₀.right_clamped (by decide)
  let k₁ := iteratedBisectKnot k₀ 2 7 1
  have hk1 := isSimpleOpenKnot_iteratedBisectKnot hk₀ 1
  have hk1_3 : k₁ 3 = 1 / 4 := by
    have h := iteratedBisectKnot_odd (k₀ := k₀) (p := 2) (m₀ := 7) 0 (c := 0) (by decide)
    change k₁ 3 = (k₀ 2 + k₀ 3) / 2 at h; rw [hk0_2, hk0_3] at h; linarith
  have hk1_4 : k₁ 4 = 1 / 2 := by
    simpa [k₁, hk0_3] using iteratedBisectKnot_even (k₀ := k₀) (p := 2) (m₀ := 7)
      (by decide) 0 (c := 1) (by decide)
  have hk1_5 : k₁ 5 = 3 / 4 := by
    have h := iteratedBisectKnot_odd (k₀ := k₀) (p := 2) (m₀ := 7) 0 (c := 1) (by decide)
    change k₁ 5 = (k₀ 3 + k₀ 4) / 2 at h; rw [hk0_3, hk0_4] at h; linarith
  have hk1_6 : k₁ 6 = 1 := hk1.right_clamped le_rfl
  have hk1_7 : k₁ 7 = 1 := hk1.right_clamped (by decide)
  have hk1_8 : k₁ 8 = 1 := hk1.right_clamped (by decide)
  have hΩ0 : Ω 0 = Set.Icc 0 1 := rfl
  have hΩ1 : Ω 1 = Set.Icc 0 (1 / 2) := by simp [Ω]
  have hΩ2 : Ω 2 = ∅ := by simp [Ω]
  have hΩ : IsNestedSubdomainHierarchy k₀ 2 7 2 0 1 Ω := by
    refine ⟨by decide, hΩ0, hΩ2, fun ℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · rcases eq_or_ne ℓ 0 with rfl | h0
      · rw [hΩ0, hΩ1]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
      · rcases eq_or_ne ℓ 1 with rfl | h1
        · rw [hΩ2]; exact Set.empty_subset _
        · have : Ω (ℓ + 1) = ∅ := by simp [Ω, h0]
          rw [this]; exact Set.empty_subset _
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · refine ⟨{0}, fun c hc ↦ by simp only [Finset.mem_singleton] at hc; subst hc; decide, ?_⟩
        rw [hΩ1]; ext x; simp only [Set.mem_Icc, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
          exists_eq_left, mem_closedCell, iteratedBisectKnot_zero, hk0_2, hk0_3]
      · rw [hΩ2]; refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  have hok0 (i j : ℕ) (hij : i ≤ j) (hv : 1 / 2 < k₀ j) :
      Set.Icc (iteratedBisectKnot k₀ 2 7 0 i) (iteratedBisectKnot k₀ 2 7 0 j) ⊆ Ω 0 ∧
        ¬ Set.Icc (iteratedBisectKnot k₀ 2 7 0 i) (iteratedBisectKnot k₀ 2 7 0 j) ⊆ Ω 1 := by
    rw [iteratedBisectKnot_zero, hΩ0, hΩ1, Set.Icc_subset_Icc_iff (hk₀.monotone hij),
      Set.Icc_subset_Icc_iff (hk₀.monotone hij)]
    exact ⟨⟨(hk₀.mem_Icc i).1, (hk₀.mem_Icc j).2⟩, fun h ↦ by linarith [h.2]⟩
  have hok1 (i j : ℕ) (hij : i ≤ j) (hv : k₁ j ≤ 1 / 2) :
      Set.Icc (k₁ i) (k₁ j) ⊆ Ω 1 ∧ ¬ Set.Icc (k₁ i) (k₁ j) ⊆ Ω 2 := by
    rw [hΩ1, hΩ2, Set.Icc_subset_Icc_iff (hk1.monotone hij)]
    exact ⟨⟨(hk1.mem_Icc i).1, hv⟩, fun h ↦ Set.notMem_empty (k₁ i) (h ⟨le_rfl, hk1.monotone hij⟩)⟩
  have hno1 (i j : ℕ) (hij : i ≤ j) (hv : 1 / 2 < k₁ j) (h : Set.Icc (k₁ i) (k₁ j) ⊆ Ω 1) :
      False := by
    rw [hΩ1, Set.Icc_subset_Icc_iff (hk1.monotone hij)] at h; linarith [h.2]
  have hcells : activeHierarchicalCells k₀ 2 7 2 Ω = {(0, 1), (1, 0), (1, 1)} := by
    ext ⟨ℓ, c⟩; rw [mem_activeHierarchicalCells]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, closedCell_def]
    constructor
    · rintro ⟨hℓ, hc, hsub, hnsub⟩
      rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · have hc' : c = 0 ∨ c = 1 := by rw [iteratedNumKnots_zero, numSpans_def] at hc; omega
        rcases hc' with rfl | rfl
        · exfalso; apply hnsub; rw [iteratedBisectKnot_zero, hΩ1]
          rw [Set.Icc_subset_Icc_iff (hk₀.monotone (by decide))]
          exact ⟨(hk₀.mem_Icc 2).1, by rw [hk0_3]⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
          rw [iteratedNumKnots_succ, iteratedNumKnots_zero, numSpans_def, numSpans_def] at hc; omega
        rcases hc' with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd hsub (hno1 4 5 (by decide) (by rw [hk1_5]; norm_num))
        · exact absurd hsub (hno1 5 6 (by decide) (by rw [hk1_6]; norm_num))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, by decide, hok0 3 4 (by decide) (by rw [hk0_4]; norm_num)⟩
      · exact ⟨by decide, by decide, hok1 2 3 (by decide) (by rw [hk1_3]; norm_num)⟩
      · exact ⟨by decide, by decide, hok1 3 4 (by decide) (by rw [hk1_4])⟩
  have hbasis : activeHierarchicalBasis k₀ 2 7 2 Ω =
      {(0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} := by
    ext ⟨ℓ, j⟩; rw [mem_activeHierarchicalBasis]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hℓ, hj, hsub, hnsub⟩
      rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
          rw [iteratedNumKnots_zero, numBasis_def] at hj; omega
        rcases hj' with rfl | rfl | rfl | rfl
        · exfalso; apply hnsub; rw [iteratedBisectKnot_zero, hΩ1]
          rw [Set.Icc_subset_Icc_iff (hk₀.monotone (by decide))]
          exact ⟨(hk₀.mem_Icc 0).1, by rw [hk0_3]⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
          rw [iteratedNumKnots_succ, iteratedNumKnots_zero, numSpans_def, numBasis_def] at hj; omega
        rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact absurd hsub (hno1 2 5 (by decide) (by rw [hk1_5]; norm_num))
        · exact absurd hsub (hno1 3 6 (by decide) (by rw [hk1_6]; norm_num))
        · exact absurd hsub (hno1 4 7 (by decide) (by rw [hk1_7]; norm_num))
        · exact absurd hsub (hno1 5 8 (by decide) (by rw [hk1_8]; norm_num))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, by decide, hok0 1 4 (by decide) (by rw [hk0_4]; norm_num)⟩
      · exact ⟨by decide, by decide, hok0 2 5 (by decide) (by rw [hk0_5]; norm_num)⟩
      · exact ⟨by decide, by decide, hok0 3 6 (by decide) (by rw [hk0_6]; norm_num)⟩
      · exact ⟨by decide, by decide, hok1 0 3 (by decide) (by rw [hk1_3]; norm_num)⟩
      · exact ⟨by decide, by decide, hok1 1 4 (by decide) (by rw [hk1_4])⟩
  have hcard_cells : (activeHierarchicalCells k₀ 2 7 2 Ω).card = 3 := by rw [hcells]; decide
  have hcard_basis : (activeHierarchicalBasis k₀ 2 7 2 Ω).card = 5 := by rw [hbasis]; decide
  have hfinrank : Module.finrank ℝ (Isoparametric.space (Equiv.refl (Set.Icc (0 : ℝ) 1))
      (refHierarchicalBasis k₀ 2 7 2 0 1 Ω)) = 5 := by
    rw [finrank_pushforward_hierarchicalBasis_eq_card hk₀ hΩ, hcard_basis]
  exact ⟨hk₀, hΩ, hcard_cells, hcard_basis, iUnion_closedCell_activeHierarchicalCells hk₀ hΩ,
    linearIndependent_hierarchicalBasis hk₀ hΩ, hfinrank⟩

/-- **Concrete periodic cubic (`d = 3`, `N = 6`) uniform-knot witness**: verifies
  `IsPeriodicCompatKnot`, partition of unity on `[3, 6)`, and closed-curve endpoint matching. -/
theorem exists_periodic_cubic_witness :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ)
    IsPeriodicCompatKnot t 3 6 ∧
      (∀ x ∈ Set.Ico (3 : ℝ) 6, ∑ i ∈ Finset.range 3, periodicBasis t 3 6 i x = 1) ∧
      (∀ (ctrl : ℕ → ℝ), (∀ i < 3, ctrl i = ctrl (3 + i)) →
        (∑ j ∈ Finset.range 6, basis t 3 j 3 * ctrl j) =
          ∑ j ∈ Finset.range 6, basis t 3 j 6 * ctrl j) := by
  intro t
  have ht : IsPeriodicCompatKnot t 3 6 :=
    ⟨by decide, fun _ _ h ↦ Nat.cast_le.mpr h, by norm_num [t], fun i _ ↦ by
      simp only [t]; push_cast; ring⟩
  refine ⟨ht, fun x hx ↦ sum_periodicBasis_eq_one ht (by decide) hx, fun ctrl hctrl ↦ ?_⟩
  have hpts := (periodic_closed_curve_endpoints ht (by decide) (by decide) (by norm_num [t])
    ctrl hctrl).1
  simpa only [t, smul_eq_mul, mul_comm, Nat.cast_ofNat] using hpts

/-- **Negative periodic compatibility witness**: perturbing a single boundary knot breaks
  `IsPeriodicCompatKnot` even on a monotone sequence with `t 3 < t 6`. -/
theorem exists_not_isPeriodicCompatKnot :
    ∃ (t : ℕ → ℝ) (d N : ℕ), d ≤ N ∧ Monotone t ∧ t d < t N ∧ ¬ IsPeriodicCompatKnot t d N := by
  let t : ℕ → ℝ := fun j ↦ if j = 1 then 1 / 2 else (j : ℝ)
  refine ⟨t, 3, 6, by decide, ?_, by norm_num [t], fun ht ↦ ?_⟩
  · intro i j hij; dsimp [t]; split_ifs with h1 h2
    · exact le_rfl
    · have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
      linarith
    · have : i = 0 := by omega
      subst this; norm_num
    · exact Nat.cast_le.mpr hij
  · have hdiff := ht.2.2.2 0 (by decide); norm_num [t] at hdiff

end BSpline

end
