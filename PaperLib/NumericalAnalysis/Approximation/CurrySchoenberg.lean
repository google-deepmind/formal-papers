module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Curry–Schoenberg Integral-Normalized B-Splines and Greville Abscissae

Develops univariate Curry–Schoenberg (integral-normalized) B-splines and Greville abscissae (knot
averages) on `ℕ`-indexed knot sequences, building on `BSpline`, `BSplineCalculus`,
`BSplineRiesz.Marsden`, and `BSplineRefinement.Basic`:

1. **Curry–Schoenberg B-splines (`BSpline.currySchoenberg`)**: integral-normalized B-splines
   `M_{i,q}(x) = ((q + 1) / (k (i + q + 1) - k i)) * N_{i,q}(x)` guarded on coalesced knots,
   degree-`0` step formula, nonnegativity, strict interior positivity, half-open support, Borel
   measurability, interval integrability, unit-integral normalization, and `(∃ x, currySchoenberg
   k q i x ≠ 0) ↔ k i < k (i + q + 1)`.
2. **B-spline derivative telescoping and open-knot specializations**: global right-hand derivatives
   `HasDerivWithinAt ... (Set.Ici x) x` and interior two-sided derivatives `HasDerivAt` / `deriv`
   expressing the derivative of `BSpline.basis k (p + 1) i` as `currySchoenberg k p i x -
   currySchoenberg k p (i + 1) x`, endpoint vanishing `currySchoenberg k p 0 = 0` and
   `currySchoenberg k p N = 0` on `(p + 2)`-clamped open knots, boundary and spline-series
   differentiation formulas, active count `N - 1` with unit integrals over `[k 0, k N]`, and
   `BSpline.IsSimpleOpenKnot` specializations.
3. **Greville abscissae (`BSpline.greville`)**: knot averages `(∑ j ∈ Icc 1 p, k (i + j)) / p`,
   forward difference, monotonicity and strict monotonicity, local knot bounds `k (i + 1) ≤
   greville k p i ≤ k (i + p)`, clamped endpoint values, subleading Marsden coefficient, linear and
   affine reproduction via Marsden's identity, and the affine knot-perturbation shift identity.
4. **Concrete benchmarks and sharpness witnesses**: quadratic `clampedUniformKnot` benchmarks on
   `[0, 1]`, coalesced-knot vanishing sharpness, and interior-knot non-differentiability sharpness.

## Main declarations

* `BSpline.currySchoenberg`, `BSpline.currySchoenberg_nonneg`,
  `BSpline.currySchoenberg_pos_on_Ioo`, `BSpline.mem_Ico_of_currySchoenberg_ne_zero`,
  `BSpline.measurable_currySchoenberg`, `BSpline.intervalIntegrable_currySchoenberg`,
  `BSpline.integral_currySchoenberg_eq_one`, `BSpline.integral_currySchoenberg_of_subset`,
  `BSpline.exists_currySchoenberg_ne_zero_iff`
* `BSpline.hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg`,
  `BSpline.hasDerivAt_basis_succ_eq_sub_currySchoenberg`,
  `BSpline.deriv_basis_succ_eq_sub_currySchoenberg`,
  `BSpline.currySchoenberg_zero_of_clamped_left`, `BSpline.currySchoenberg_eq_zero_of_knot_eq`,
  `BSpline.deriv_basis_succ_zero_eq_neg_currySchoenberg`,
  `BSpline.deriv_basis_succ_pred_eq_currySchoenberg`,
  `BSpline.deriv_sum_basis_succ_eq_sum_currySchoenberg`,
  `BSpline.card_active_currySchoenberg_eq`, `BSpline.integral_currySchoenberg_open_eq_one`,
  `BSpline.sum_integral_currySchoenberg_open_eq`
* `BSpline.greville`, `BSpline.greville_succ_sub`, `BSpline.greville_monotone`,
  `BSpline.greville_strictMono_of_lt`, `BSpline.knot_add_one_le_greville`,
  `BSpline.greville_le_knot_add`, `BSpline.greville_clamped_left`,
  `BSpline.greville_clamped_right`, `BSpline.marsdenPoly_coeff_sub_one`,
  `BSpline.sum_greville_mul_basis`, `BSpline.sum_affine_greville_mul_basis`,
  `BSpline.sum_greville_mul_clampedBasis`, `BSpline.greville_add_mul`
* `BSpline.quadratic_clampedUniformKnot_currySchoenberg_witness`,
  `BSpline.exists_currySchoenberg_repeated_knot_zero`,
  `BSpline.not_differentiableAt_basis_interior_knot`,
  `BSpline.quadratic_clampedUniformKnot_greville_witness`

## References

* Bernd Hofmann, Thomas F. Eibert, Francesco P. Andriulli, Simon B. Adrian, *An Explicit
  Higher-Order Dual Basis for a Multiplicatively Calderón Preconditioned Electric Field Integral
  Equation*, arXiv:2607.08848 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial

namespace BSpline

/-! ### 1. Curry–Schoenberg Integral-Normalized B-Splines -/

/-- Univariate Curry–Schoenberg (integral-normalized) B-spline $M_{i,q}(x)$ of degree `q : ℕ` at
index `i : ℕ` over a knot sequence `k : ℕ → ℝ`, guarded to vanish when `k (i + q + 1) = k i`. -/
noncomputable def currySchoenberg (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) : ℝ :=
  if k (i + q + 1) = k i then 0
  else (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x

theorem currySchoenberg_def (k : ℕ → ℝ) (q i : ℕ) :
    currySchoenberg k q i = fun x ↦
      if k (i + q + 1) = k i then 0
      else (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x := rfl

@[simp, grind =] theorem currySchoenberg_apply (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) :
    currySchoenberg k q i x =
      if k (i + q + 1) = k i then 0
      else (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x := rfl

/-- Pointwise vanishing of `BSpline.currySchoenberg k q i x` when `k (i + q + 1) = k i`. -/
theorem currySchoenberg_of_eq {k : ℕ → ℝ} {q i : ℕ} (h : k (i + q + 1) = k i) (x : ℝ) :
    currySchoenberg k q i x = 0 := by rw [currySchoenberg_apply, ite_eq_left h]

/-- Scaling formula for `BSpline.currySchoenberg k q i x` when `k (i + q + 1) ≠ k i`. -/
theorem currySchoenberg_of_ne {k : ℕ → ℝ} {q i : ℕ} (h : k (i + q + 1) ≠ k i) (x : ℝ) :
    currySchoenberg k q i x =
      (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x := by
  rw [currySchoenberg_apply, ite_eq_right h]

/-- Explicit step-function formula for a degree-`0` Curry–Schoenberg B-spline. -/
theorem currySchoenberg_zero_apply (k : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    currySchoenberg k 0 i x =
      if k (i + 1) = k i then 0
      else if k i ≤ x ∧ x < k (i + 1) then (k (i + 1) - k i)⁻¹ else 0 := by
  rw [currySchoenberg_apply, Nat.add_zero, basis_zero_apply]; split_ifs <;> simp [one_div]

private lemma currySchoenberg_eq_div_mul (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) :
    currySchoenberg k q i x =
      (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x := by
  rw [currySchoenberg_apply]; split_ifs with h <;> [rw [h, sub_self, div_zero, zero_mul]; rfl]

/-- Global nonnegativity of `BSpline.currySchoenberg` on any monotone knot sequence. -/
theorem currySchoenberg_nonneg {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) (x : ℝ) :
    0 ≤ currySchoenberg k q i x := by
  rw [currySchoenberg_apply]; split_ifs with h
  · exact le_rfl
  · have hlt : k i < k (i + q + 1) := lt_of_le_of_ne (hk (by omega)) (Ne.symm h)
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hlt).le) (basis_nonneg hk q i x)

/-- Strict positivity of `BSpline.currySchoenberg k q i x` on `Set.Ioo (k i) (k (i + q + 1))`. -/
theorem currySchoenberg_pos_on_Ioo {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k i) (k (i + q + 1))) : 0 < currySchoenberg k q i x := by
  have hlt : k i < k (i + q + 1) := hx.1.trans hx.2
  rw [currySchoenberg_of_ne hlt.ne']
  exact mul_pos (div_pos (by positivity) (sub_pos.mpr hlt)) (basis_pos_on_Ioo_of_monotone hk hx)

/-- Support containment on monotone `k`: `currySchoenberg k q i x ≠ 0` implies
`x ∈ Set.Ico (k i) (k (i + q + 1))`. -/
theorem mem_Ico_of_currySchoenberg_ne_zero {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {x : ℝ}
    (hx : currySchoenberg k q i x ≠ 0) : x ∈ Set.Ico (k i) (k (i + q + 1)) :=
  mem_Ico_of_basis_ne_zero hk fun hb ↦ hx (by rw [currySchoenberg_eq_div_mul, hb, mul_zero])

/-- Vanishing of `BSpline.currySchoenberg k q i x` for `x < k i` on monotone `k`. -/
theorem currySchoenberg_eq_zero_of_lt {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {x : ℝ}
    (hx : x < k i) : currySchoenberg k q i x = 0 := by
  by_contra hne; exact not_le_of_gt hx (mem_Ico_of_currySchoenberg_ne_zero hk hne).1

/-- Vanishing of `BSpline.currySchoenberg k q i x` for `k (i + q + 1) ≤ x` on monotone `k`. -/
theorem currySchoenberg_eq_zero_of_le {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {x : ℝ}
    (hx : k (i + q + 1) ≤ x) : currySchoenberg k q i x = 0 := by
  by_contra hne; exact not_lt_of_ge hx (mem_Ico_of_currySchoenberg_ne_zero hk hne).2

/-- Vanishing of `BSpline.currySchoenberg k q i x` outside `Set.Ico (k i) (k (i + q + 1))`. -/
theorem currySchoenberg_eq_zero_of_notMem {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ico (k i) (k (i + q + 1))) : currySchoenberg k q i x = 0 := by
  by_contra hne; exact hx (mem_Ico_of_currySchoenberg_ne_zero hk hne)

/-- Borel measurability of `BSpline.currySchoenberg k q i` for every `k : ℕ → ℝ` and `q, i : ℕ`. -/
theorem measurable_currySchoenberg (k : ℕ → ℝ) (q i : ℕ) : Measurable (currySchoenberg k q i) := by
  rw [currySchoenberg_def]
  by_cases h : k (i + q + 1) = k i
  · simp [h, measurable_const]
  · simp only [h, ↓reduceIte]; exact (measurable_basis k q i).const_mul _

/-- Interval integrability of `BSpline.currySchoenberg k q i` over `[a, b]` on monotone `k`. -/
theorem intervalIntegrable_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) (a b : ℝ) :
    IntervalIntegrable (currySchoenberg k q i) MeasureTheory.volume a b := by
  rw [currySchoenberg_def]
  by_cases h : k (i + q + 1) = k i
  · simp [h]
  · simp only [h, ↓reduceIte]; exact (intervalIntegrable_basis hk q i a b).const_mul _

/-- **Unit-integral normalization** of an active Curry–Schoenberg B-spline over
`[k i, k (i + q + 1)]`. -/
theorem integral_currySchoenberg_eq_one {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ}
    (hlt : k i < k (i + q + 1)) : ∫ x in k i..k (i + q + 1), currySchoenberg k q i x = 1 := by
  have hfun : currySchoenberg k q i =
      fun x ↦ (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * basis k q i x :=
    funext (currySchoenberg_of_ne hlt.ne')
  rw [hfun, intervalIntegral.integral_const_mul, integral_basis_eq hk q i]
  field_simp [sub_ne_zero.mpr hlt.ne', (by positivity : ((q + 1 : ℕ) : ℝ) ≠ 0)]

/-- Unit-integral normalization of an active Curry–Schoenberg B-spline over any `[a, b]`
containing `[k i, k (i + q + 1)]`. -/
theorem integral_currySchoenberg_of_subset {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ}
    (hlt : k i < k (i + q + 1)) {a b : ℝ} (ha : a ≤ k i) (hb : k (i + q + 1) ≤ b) :
    ∫ x in a..b, currySchoenberg k q i x = 1 := by
  have hfun : currySchoenberg k q i =
      fun x ↦ (((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)) * basis k q i x :=
    funext (currySchoenberg_of_ne hlt.ne')
  rw [hfun, intervalIntegral.integral_const_mul, integral_basis_of_subset hk ha hb]
  field_simp [sub_ne_zero.mpr hlt.ne', (by positivity : ((q + 1 : ℕ) : ℝ) ≠ 0)]

/-- On monotone `k`, `currySchoenberg k q i` is nonvanishing iff `k i < k (i + q + 1)`. -/
theorem exists_currySchoenberg_ne_zero_iff {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) :
    (∃ x, currySchoenberg k q i x ≠ 0) ↔ k i < k (i + q + 1) :=
  ⟨fun ⟨_, hx⟩ ↦ (mem_Ico_of_currySchoenberg_ne_zero hk hx).1.trans_lt
      (mem_Ico_of_currySchoenberg_ne_zero hk hx).2,
   fun hlt ↦ ⟨(k i + k (i + q + 1)) / 2,
      (currySchoenberg_pos_on_Ioo hk ⟨by linarith, by linarith⟩).ne'⟩⟩

/-! ### 2. Exact B-Spline Derivative Telescoping and Open-Knot Specializations -/

private def extendKnot (k : ℕ → ℝ) (z : ℤ) : ℝ := if z < 0 then k 0 else k z.toNat

private lemma monotone_extendKnot {k : ℕ → ℝ} (hk : Monotone k) : Monotone (extendKnot k) := by
  intro a b hab; dsimp only [extendKnot]
  split_ifs <;> first | exact le_rfl | exact hk (Nat.zero_le _) | omega | exact hk (by omega)

private lemma extendKnot_natCast (k : ℕ → ℝ) (n : ℕ) : extendKnot k (n : ℤ) = k n := by
  simp [extendKnot]

private lemma zBasis_extendKnot_eq_basis (k : ℕ → ℝ) (q j : ℕ) (x : ℝ) :
    zBasis (extendKnot k) q ((j : ℤ) + 1) x = basis k q j x := by
  have h := zBasis_eq_basis_shift (extendKnot k) 1 q j x
  rw [show (1 : ℤ) + (j : ℤ) = (j : ℤ) + 1 by omega] at h
  rw [h]; congr 1; ext r; rw [show (1 : ℤ) + (r : ℤ) - 1 = (r : ℤ) by omega, extendKnot_natCast]

private lemma zBasisDeriv_extendKnot_eq_sub_currySchoenberg (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) :
    zBasisDeriv (extendKnot k) p ((i : ℤ) + 1) x =
      currySchoenberg k p i x - currySchoenberg k p (i + 1) x := by
  rw [zBasisDeriv_apply, zBasis_extendKnot_eq_basis,
    show ((i : ℤ) + 1) + 1 = ((i + 1 : ℕ) : ℤ) + 1 by omega, zBasis_extendKnot_eq_basis,
    show ((i : ℤ) + 1) + (p : ℤ) = ((i + p + 1 : ℕ) : ℤ) by omega,
    show ((i : ℤ) + 1) - 1 = (i : ℤ) by omega,
    show ((i + p + 1 : ℕ) : ℤ) + 1 = ((i + 1 + p + 1 : ℕ) : ℤ) by omega,
    show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by omega,
    extendKnot_natCast, extendKnot_natCast, extendKnot_natCast, extendKnot_natCast,
    currySchoenberg_eq_div_mul, currySchoenberg_eq_div_mul]
  push_cast; rfl

private def localKnot (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) (z : ℤ) : ℝ :=
  if z < (i : ℤ) then min (k i) (x - 1)
  else if z ≤ ((i + p + 2 : ℕ) : ℤ) then k z.toNat
  else max (k (i + p + 2)) (x + 1)

private lemma monotone_localKnot {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) (x : ℝ) :
    Monotone (localKnot k p i x) := by
  intro a b hab; dsimp only [localKnot]
  split_ifs with ha1 hb1 hb2 ha2 hb2
  · exact le_rfl
  · exact (min_le_left _ _).trans (hk (by omega))
  · exact (min_le_left _ _).trans ((hk (by omega : i ≤ i + p + 2)).trans (le_max_left _ _))
  · omega
  · exact hk (by omega)
  · exact (hk (by omega : a.toNat ≤ i + p + 2)).trans (le_max_left _ _)
  · omega
  · omega
  · exact le_rfl

private lemma localKnot_eq_extendKnot {k : ℕ → ℝ} {p i : ℕ} {x : ℝ} {z : ℤ}
    (hz : z ∈ Finset.Icc (i : ℤ) ((i + p + 2 : ℕ) : ℤ)) :
    localKnot k p i x z = extendKnot k z := by
  rw [Finset.mem_Icc] at hz; dsimp only [localKnot, extendKnot]
  rw [ite_eq_right (by omega), ite_eq_left hz.2, ite_eq_right (by omega)]

/-- **Global right-derivative recursion via Curry–Schoenberg splines**: on monotone `k`,
`BSpline.basis k (p + 1) i` has right-hand derivative
`currySchoenberg k p i x - currySchoenberg k p (i + 1) x` on `Set.Ici x` at every `x : ℝ`. -/
theorem hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k)
    (p i : ℕ) (x : ℝ) :
    HasDerivWithinAt (BSpline.basis k (p + 1) i)
      (currySchoenberg k p i x - currySchoenberg k p (i + 1) x) (Set.Ici x) x := by
  have hfun : BSpline.basis k (p + 1) i = zBasis (extendKnot k) (p + 1) ((i : ℤ) + 1) :=
    funext fun y ↦ (zBasis_extendKnot_eq_basis k (p + 1) i y).symm
  rw [hfun, ← zBasisDeriv_extendKnot_eq_sub_currySchoenberg]
  exact hasDerivWithinAt_Ici_zBasis_succ (monotone_extendKnot hk) p ((i : ℤ) + 1) x

/-- **Two-sided derivative recursion via Curry–Schoenberg splines**: on monotone `k`, at every
`x : ℝ` avoiding `k j` (`i ≤ j ≤ i + p + 2`), `BSpline.basis k (p + 1) i` has derivative
`currySchoenberg k p i x - currySchoenberg k p (i + 1) x`. -/
theorem hasDerivAt_basis_succ_eq_sub_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    {x : ℝ} (hx : ∀ j ∈ Finset.Icc i (i + p + 2), x ≠ k j) :
    HasDerivAt (BSpline.basis k (p + 1) i)
      (currySchoenberg k p i x - currySchoenberg k p (i + 1) x) x := by
  let t := localKnot k p i x
  have ht_mono : Monotone t := monotone_localKnot hk p i x
  have hfun : BSpline.basis k (p + 1) i = zBasis t (p + 1) ((i : ℤ) + 1) := funext fun y ↦ by
    rw [← zBasis_extendKnot_eq_basis]
    exact (zBasis_congr_knots (p + 1) ((i : ℤ) + 1) y fun z hz ↦ localKnot_eq_extendKnot
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hz).1; omega,
        by have := (Finset.mem_Icc.mp hz).2; omega⟩)).symm
  have hderiv_eq : zBasisDeriv t p ((i : ℤ) + 1) x =
      currySchoenberg k p i x - currySchoenberg k p (i + 1) x := by
    dsimp only [t]
    rw [← zBasisDeriv_extendKnot_eq_sub_currySchoenberg, zBasisDeriv_apply, zBasisDeriv_apply,
      zBasis_congr_knots p ((i : ℤ) + 1) x fun z hz ↦ localKnot_eq_extendKnot
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hz).1; omega,
          by have := (Finset.mem_Icc.mp hz).2; omega⟩),
      zBasis_congr_knots p (((i : ℤ) + 1) + 1) x fun z hz ↦ localKnot_eq_extendKnot
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hz).1; omega,
          by have := (Finset.mem_Icc.mp hz).2; omega⟩),
      localKnot_eq_extendKnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      localKnot_eq_extendKnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      localKnot_eq_extendKnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      localKnot_eq_extendKnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have htl : t ((i : ℤ) - 1) < x := by
    dsimp only [t, localKnot]; rw [ite_eq_left (by omega)]
    exact (min_le_right _ _).trans_lt (by linarith)
  have htu : x < t (((i + p + 2 : ℕ) : ℤ) + 1) := by
    dsimp only [t, localKnot]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact (by linarith : x < x + 1).trans_le (le_max_right _ _)
  obtain ⟨m, hm_Icc, hxm⟩ := exists_mem_Ico_knot_span ht_mono
    (l := (i : ℤ) - 1) (u := ((i + p + 2 : ℕ) : ℤ) + 1) ⟨htl.le, htu⟩
  rw [Finset.mem_Icc] at hm_Icc
  have hxm_lt : t (m - 1) < x := by
    rcases eq_or_lt_of_le hm_Icc.1 with hEq | hLt
    · rwa [show m - 1 = (i : ℤ) - 1 by omega]
    · have hm_mem : (m - 1).toNat ∈ Finset.Icc i (i + p + 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htm : t (m - 1) = k (m - 1).toNat := by
        dsimp only [t, localKnot]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact lt_of_le_of_ne hxm.1 (htm ▸ (hx _ hm_mem).symm)
  rw [hfun, ← hderiv_eq]
  exact hasDerivAt_zBasis_succ ht_mono p ((i : ℤ) + 1) ⟨hxm_lt, hxm.2⟩

/-- Pointwise `deriv` formula for `BSpline.basis k (p + 1) i` away from `k j`
(`i ≤ j ≤ i + p + 2`). -/
theorem deriv_basis_succ_eq_sub_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {x : ℝ}
    (hx : ∀ j ∈ Finset.Icc i (i + p + 2), x ≠ k j) :
    deriv (BSpline.basis k (p + 1) i) x =
      currySchoenberg k p i x - currySchoenberg k p (i + 1) x :=
  (hasDerivAt_basis_succ_eq_sub_currySchoenberg hk hx).deriv

/-- Function-level vanishing `currySchoenberg k q i = 0` when `k i = k (i + q + 1)`. -/
theorem currySchoenberg_eq_zero_of_knot_eq {k : ℕ → ℝ} {q i : ℕ} (h : k i = k (i + q + 1)) :
    currySchoenberg k q i = 0 := funext fun x ↦ currySchoenberg_of_eq h.symm x

/-- Left-endpoint vanishing `currySchoenberg k p 0 = 0` when `k 0 = k (p + 1)`. -/
theorem currySchoenberg_zero_of_clamped_left {k : ℕ → ℝ} {p : ℕ} (h0 : k 0 = k (p + 1)) :
    currySchoenberg k p 0 = 0 := currySchoenberg_eq_zero_of_knot_eq (by simpa using h0)

/-- Right-hand derivative specialization for `basis k (p + 1) 0` when `k 0 = k (p + 1)`. -/
theorem hasDerivWithinAt_Ici_basis_succ_zero_eq_neg_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k)
    {p : ℕ} (h0 : k 0 = k (p + 1)) (x : ℝ) :
    HasDerivWithinAt (BSpline.basis k (p + 1) 0) (-currySchoenberg k p 1 x) (Set.Ici x) x := by
  have hd := hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg hk p 0 x
  rwa [currySchoenberg_of_eq (by simpa using h0.symm) x, zero_sub] at hd

/-- Two-sided `HasDerivAt` specialization for `basis k (p + 1) 0` when `k 0 = k (p + 1)`. -/
theorem hasDerivAt_basis_succ_zero_eq_neg_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ}
    (h0 : k 0 = k (p + 1)) {x : ℝ} (hx : ∀ j ∈ Finset.Icc 0 (p + 2), x ≠ k j) :
    HasDerivAt (BSpline.basis k (p + 1) 0) (-currySchoenberg k p 1 x) x := by
  have hd := hasDerivAt_basis_succ_eq_sub_currySchoenberg hk (p := p) (i := 0) (by simpa using hx)
  rwa [currySchoenberg_of_eq (by simpa using h0.symm) x, zero_sub] at hd

/-- Pointwise `deriv` specialization for `basis k (p + 1) 0` when `k 0 = k (p + 1)`. -/
theorem deriv_basis_succ_zero_eq_neg_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ}
    (h0 : k 0 = k (p + 1)) {x : ℝ} (hx : ∀ j ∈ Finset.Icc 0 (p + 2), x ≠ k j) :
    deriv (BSpline.basis k (p + 1) 0) x = -currySchoenberg k p 1 x :=
  (hasDerivAt_basis_succ_zero_eq_neg_currySchoenberg hk h0 hx).deriv

/-- Right-hand derivative specialization for `basis k (p + 1) (N - 1)` when `1 ≤ N` and
`k N = k (N + p + 1)`. -/
theorem hasDerivWithinAt_Ici_basis_succ_pred_eq_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k)
    {p N : ℕ} (hN_pos : 1 ≤ N) (hN : k N = k (N + p + 1)) (x : ℝ) :
    HasDerivWithinAt (BSpline.basis k (p + 1) (N - 1))
      (currySchoenberg k p (N - 1) x) (Set.Ici x) x := by
  have hd := hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg hk p (N - 1) x
  rwa [Nat.sub_add_cancel hN_pos, currySchoenberg_of_eq hN.symm x, sub_zero] at hd

/-- Two-sided `HasDerivAt` specialization for `basis k (p + 1) (N - 1)` when `1 ≤ N` and
`k N = k (N + p + 1)`. -/
theorem hasDerivAt_basis_succ_pred_eq_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hN_pos : 1 ≤ N) (hN : k N = k (N + p + 1)) {x : ℝ}
    (hx : ∀ j ∈ Finset.Icc (N - 1) (N + p + 1), x ≠ k j) :
    HasDerivAt (BSpline.basis k (p + 1) (N - 1)) (currySchoenberg k p (N - 1) x) x := by
  have hd := hasDerivAt_basis_succ_eq_sub_currySchoenberg hk (p := p) (i := N - 1)
    (by rwa [show N - 1 + p + 2 = N + p + 1 by omega])
  rwa [Nat.sub_add_cancel hN_pos, currySchoenberg_of_eq hN.symm x, sub_zero] at hd

/-- Pointwise `deriv` specialization for `basis k (p + 1) (N - 1)` when `1 ≤ N` and
`k N = k (N + p + 1)`. -/
theorem deriv_basis_succ_pred_eq_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hN_pos : 1 ≤ N) (hN : k N = k (N + p + 1)) {x : ℝ}
    (hx : ∀ j ∈ Finset.Icc (N - 1) (N + p + 1), x ≠ k j) :
    deriv (BSpline.basis k (p + 1) (N - 1)) x = currySchoenberg k p (N - 1) x :=
  (hasDerivAt_basis_succ_pred_eq_currySchoenberg hk hN_pos hN hx).deriv

private lemma sum_mul_sub_eq_sum_Icc_diff {c G : ℕ → ℝ} {N : ℕ} (hN_pos : 1 ≤ N)
    (hG0 : G 0 = 0) (hGN : G N = 0) :
    ∑ i ∈ Finset.range N, c i * (G i - G (i + 1)) =
      ∑ i ∈ Finset.Icc 1 (N - 1), (c i - c (i - 1)) * G i := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (fun i ↦ c i * G i), hG0, mul_zero, add_zero,
    Finset.sum_range_succ (fun i ↦ c i * G (i + 1)), hGN, mul_zero, add_zero,
    ← Finset.sum_sub_distrib, Nat.add_sub_cancel]
  clear hN_pos hGN; induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel]; ring

/-- Right-hand derivative telescoping for a degree-`(p + 1)` B-spline expansion on an open knot
sequence (`k 0 = k (p + 1)` and `k N = k (N + p + 1)` with `1 ≤ N`). -/
theorem hasDerivWithinAt_Ici_sum_basis_succ_eq_sum_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k)
    {p N : ℕ} (hN_pos : 1 ≤ N) (h0 : k 0 = k (p + 1)) (hN : k N = k (N + p + 1))
    (c : ℕ → ℝ) (x : ℝ) :
    HasDerivWithinAt (fun y ↦ ∑ i ∈ Finset.range N, c i * BSpline.basis k (p + 1) i y)
      (∑ i ∈ Finset.Icc 1 (N - 1), (c i - c (i - 1)) * currySchoenberg k p i x) (Set.Ici x) x := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.range N) fun i _ ↦
    (hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg hk p i x).const_mul (c i)
  rwa [sum_mul_sub_eq_sum_Icc_diff hN_pos (currySchoenberg_of_eq (by simpa using h0.symm) x)
    (currySchoenberg_of_eq hN.symm x)] at hd

/-- Two-sided `HasDerivAt` telescoping for a degree-`(p + 1)` B-spline expansion on an open knot
sequence away from `k j` (`0 ≤ j ≤ N + p + 1`). -/
theorem hasDerivAt_sum_basis_succ_eq_sum_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hN_pos : 1 ≤ N) (h0 : k 0 = k (p + 1)) (hN : k N = k (N + p + 1)) (c : ℕ → ℝ) {x : ℝ}
    (hx : ∀ j ∈ Finset.Icc 0 (N + p + 1), x ≠ k j) :
    HasDerivAt (fun y ↦ ∑ i ∈ Finset.range N, c i * BSpline.basis k (p + 1) i y)
      (∑ i ∈ Finset.Icc 1 (N - 1), (c i - c (i - 1)) * currySchoenberg k p i x) x := by
  have hd := HasDerivAt.fun_sum (u := Finset.range N) fun i hi ↦
    (hasDerivAt_basis_succ_eq_sub_currySchoenberg hk (p := p) (i := i) fun j hj ↦ hx j
      (Finset.mem_Icc.mpr ⟨Nat.zero_le j, by
        have := Finset.mem_range.mp hi; have := (Finset.mem_Icc.mp hj).2; omega⟩)).const_mul (c i)
  rwa [sum_mul_sub_eq_sum_Icc_diff hN_pos (currySchoenberg_of_eq (by simpa using h0.symm) x)
    (currySchoenberg_of_eq hN.symm x)] at hd

/-- Pointwise `deriv` telescoping for a degree-`(p + 1)` B-spline expansion on an open knot
sequence away from `k j` (`0 ≤ j ≤ N + p + 1`). -/
theorem deriv_sum_basis_succ_eq_sum_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hN_pos : 1 ≤ N) (h0 : k 0 = k (p + 1)) (hN : k N = k (N + p + 1)) (c : ℕ → ℝ) {x : ℝ}
    (hx : ∀ j ∈ Finset.Icc 0 (N + p + 1), x ≠ k j) :
    deriv (fun y ↦ ∑ i ∈ Finset.range N, c i * BSpline.basis k (p + 1) i y) x =
      ∑ i ∈ Finset.Icc 1 (N - 1), (c i - c (i - 1)) * currySchoenberg k p i x :=
  (hasDerivAt_sum_basis_succ_eq_sum_currySchoenberg hk hN_pos h0 hN c hx).deriv

/-- Among `i ≤ N` on an open knot configuration, `currySchoenberg k p i` is nonvanishing iff
`i ∈ Finset.Icc 1 (N - 1)`. -/
theorem exists_currySchoenberg_ne_zero_iff_mem_Icc {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (h0 : k 0 = k (p + 1)) (hN : k N = k (N + p + 1))
    (hact : ∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p + 1)) {i : ℕ} (hi : i ≤ N) :
    (∃ x, currySchoenberg k p i x ≠ 0) ↔ i ∈ Finset.Icc 1 (N - 1) := by
  rw [exists_currySchoenberg_ne_zero_iff hk, Finset.mem_Icc]
  refine ⟨fun hlt ↦ ?_, fun ⟨hi1, hi2⟩ ↦ hact i hi1 hi2⟩
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · rw [Nat.zero_add] at hlt; exact absurd hlt (by linarith)
  · rcases eq_or_lt_of_le hi with rfl | hiN
    · exact absurd hlt (by linarith)
    · exact ⟨hi1, by omega⟩

/-- Exact count `N - 1` of active Curry–Schoenberg spline indices in `Finset.range (N + 1)` for a
degree-`(p + 1)` open knot configuration with `1 ≤ N`. -/
theorem card_active_currySchoenberg_eq {k : ℕ → ℝ} {p N : ℕ} (hN_pos : 1 ≤ N)
    (h0 : k 0 = k (p + 1)) (hN : k N = k (N + p + 1))
    (hact : ∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p + 1)) :
    ((Finset.range (N + 1)).filter fun i ↦ k i < k (i + p + 1)).card = N - 1 := by
  have hfilt : ((Finset.range (N + 1)).filter fun i ↦ k i < k (i + p + 1)) =
      Finset.Icc 1 (N - 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    refine ⟨fun ⟨hi_lt, hlt⟩ ↦ ?_, fun ⟨hi1, hi2⟩ ↦ ⟨by omega, hact i hi1 hi2⟩⟩
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [Nat.zero_add] at hlt; exact absurd hlt (by linarith)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi_lt) with rfl | hiN
      · exact absurd hlt (by linarith)
      · exact ⟨hi1, by omega⟩
  rw [hfilt, Nat.card_Icc]; omega

/-- On an open knot configuration with `k N = k (N + p + 1)` and `k i < k (i + p + 1)` for
`1 ≤ i ≤ N - 1`, all `N - 1` active Curry–Schoenberg splines integrate to `1` over `[k 0, k N]`. -/
theorem integral_currySchoenberg_open_eq_one {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hN : k N = k (N + p + 1)) (hact : ∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p + 1))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) :
    ∫ x in k 0..k N, currySchoenberg k p i x = 1 :=
  integral_currySchoenberg_of_subset hk (hact i hi1 hi2) (hk (Nat.zero_le i))
    ((hk (by omega : i + p + 1 ≤ N + p + 1)).trans hN.symm.le)

/-- The sum of the integrals over `[k 0, k N]` of `currySchoenberg k p i` across `0 ≤ i ≤ N` on an
open knot configuration (`1 ≤ N`) equals `N - 1`. -/
theorem sum_integral_currySchoenberg_open_eq {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hN_pos : 1 ≤ N) (h0 : k 0 = k (p + 1)) (hN : k N = k (N + p + 1))
    (hact : ∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p + 1)) :
    ∑ i ∈ Finset.range (N + 1), ∫ x in k 0..k N, currySchoenberg k p i x = ((N - 1 : ℕ) : ℝ) := by
  have hsub : Finset.Icc 1 (N - 1) ⊆ Finset.range (N + 1) := fun i hi ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  rw [← Finset.sum_subset hsub fun i hi hnot ↦ by
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mem_Icc] at hnot
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [currySchoenberg_zero_of_clamped_left h0]; simp
    · have hiN : i = N := by omega
      subst hiN; rw [currySchoenberg_eq_zero_of_knot_eq hN]; simp,
    Finset.sum_congr rfl fun i hi ↦
      integral_currySchoenberg_open_eq_one hk hN hact
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,
    Finset.sum_const, Nat.card_Icc, show N - 1 + 1 - 1 = N - 1 by omega, nsmul_eq_mul, mul_one]

/-- Left-endpoint vanishing `currySchoenberg k p 0 = 0` on `IsSimpleOpenKnot k (p + 1) m a b`. -/
theorem IsSimpleOpenKnot.currySchoenberg_zero {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k (p + 1) m a b) : currySchoenberg k p 0 = 0 :=
  currySchoenberg_zero_of_clamped_left
    ((hk.left_clamped (Nat.zero_le _)).trans (hk.left_clamped le_rfl).symm)

/-- Right-endpoint vanishing `currySchoenberg k p (numBasis (p + 1) m) = 0` on
`IsSimpleOpenKnot k (p + 1) m a b`. -/
theorem IsSimpleOpenKnot.currySchoenberg_numBasis {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k (p + 1) m a b) : currySchoenberg k p (numBasis (p + 1) m) = 0 := by
  rw [numBasis_def]
  exact currySchoenberg_eq_zero_of_knot_eq
    ((hk.right_clamped le_rfl).trans (hk.right_clamped (by omega)).symm)

/-- Unit integral over `[a, b]` for every active Curry–Schoenberg spline
(`1 ≤ i ≤ numBasis (p + 1) m - 1`) on `IsSimpleOpenKnot k (p + 1) m a b`. -/
theorem IsSimpleOpenKnot.integral_currySchoenberg_eq_one {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k (p + 1) m a b) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ numBasis (p + 1) m - 1) : ∫ x in a..b, currySchoenberg k p i x = 1 := by
  have hm := hk.two_mul_le; rw [numBasis_def] at hi2
  have hlt : k i < k (i + p + 1) := by
    have hlo : max (p + 1) i ∈ Set.Icc (p + 1) (m - (p + 1) - 1) :=
      ⟨le_max_left _ _, max_le (by omega) (by omega)⟩
    have hhi : min (i + p + 1) (m - (p + 1) - 1) ∈ Set.Icc (p + 1) (m - (p + 1) - 1) :=
      ⟨le_min (by omega) (by omega), min_le_right _ _⟩
    exact (hk.monotone (le_max_right (p + 1) i)).trans_lt
      ((hk.strictMonoOn hlo hhi (by omega)).trans_le (hk.monotone (min_le_left _ _)))
  exact integral_currySchoenberg_of_subset hk.monotone hlt
    (hk.mem_Icc i).1 (hk.mem_Icc (i + p + 1)).2

/-! ### 3. Greville Abscissae, Marsden Linear Reproduction, and Perturbation Shift -/

/-- The **Greville abscissa** (knot average) $\xi_{i,p}$ of degree `p : ℕ` and index `i : ℕ` for a
knot sequence `k : ℕ → ℝ`, equal to `k i` at `p = 0` and `(∑ j ∈ Icc 1 p, k (i + j)) / p` for
`0 < p`. -/
noncomputable def greville (k : ℕ → ℝ) (p i : ℕ) : ℝ :=
  if p = 0 then k i else (∑ j ∈ Finset.Icc 1 p, k (i + j)) / (p : ℝ)

theorem greville_def (k : ℕ → ℝ) (p i : ℕ) :
    greville k p i = if p = 0 then k i else (∑ j ∈ Finset.Icc 1 p, k (i + j)) / (p : ℝ) := rfl

@[simp, grind =] theorem greville_zero (k : ℕ → ℝ) (i : ℕ) : greville k 0 i = k i := rfl

/-- Knot-average formula for `BSpline.greville k p i` when `0 < p`. -/
theorem greville_of_pos (k : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    greville k p i = (∑ j ∈ Finset.Icc 1 p, k (i + j)) / (p : ℝ) := by
  rw [greville_def, ite_eq_right hp.ne']

/-- Evaluation of `BSpline.greville` at degree `1`: `greville k 1 i = k (i + 1)`. -/
theorem greville_one (k : ℕ → ℝ) (i : ℕ) : greville k 1 i = k (i + 1) := by
  rw [greville_of_pos k Nat.one_pos, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]

/-- Forward difference `greville k p (i + 1) - greville k p i = (k (i + p + 1) - k (i + 1)) / p`
for `0 < p`. -/
theorem greville_succ_sub (k : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    greville k p (i + 1) - greville k p i = (k (i + p + 1) - k (i + 1)) / (p : ℝ) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [greville_of_pos k (Nat.succ_pos q), greville_of_pos k (Nat.succ_pos q), ← sub_div]
  congr 1; clear hp; induction q with
  | zero => simp
  | succ q ih =>
    rw [show Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show i + 1 + (q + 2) = i + (q + 2) + 1 by omega,
      show i + (q + 2) = i + (q + 1) + 1 by omega]; linarith

/-- Index monotonicity of `BSpline.greville k p` on any monotone knot sequence `k`. -/
theorem greville_monotone {k : ℕ → ℝ} (hk : Monotone k) (p : ℕ) : Monotone (greville k p) := by
  intro i₁ i₂ hi
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp
  · simpa using hk hi
  · rw [greville_of_pos k hp, greville_of_pos k hp]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ ↦ hk (Nat.add_le_add_right hi j)) (Nat.cast_nonneg p)

/-- Strict step monotonicity `greville k p i < greville k p (i + 1)` when `0 < p` and
`k (i + 1) < k (i + p + 1)`. -/
theorem greville_strictMono_of_lt {k : ℕ → ℝ} {p i : ℕ} (hp : 0 < p)
    (hlt : k (i + 1) < k (i + p + 1)) : greville k p i < greville k p (i + 1) := by
  linarith [greville_succ_sub k hp i, div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hp)]

/-- Lower knot bound `k (i + 1) ≤ greville k p i` on monotone `k` for `0 < p`. -/
theorem knot_add_one_le_greville {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    k (i + 1) ≤ greville k p i := by
  rw [greville_of_pos k hp, le_div_iff₀ (Nat.cast_pos.mpr hp)]
  have hle : ∑ _j ∈ Finset.Icc 1 p, k (i + 1) ≤ ∑ j ∈ Finset.Icc 1 p, k (i + j) :=
    Finset.sum_le_sum fun j hj ↦ hk (by have := (Finset.mem_Icc.mp hj).1; omega)
  simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm] using hle

/-- Upper knot bound `greville k p i ≤ k (i + p)` on monotone `k` for `0 < p`. -/
theorem greville_le_knot_add {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    greville k p i ≤ k (i + p) := by
  rw [greville_of_pos k hp, div_le_iff₀ (Nat.cast_pos.mpr hp)]
  have hle : ∑ j ∈ Finset.Icc 1 p, k (i + j) ≤ ∑ _j ∈ Finset.Icc 1 p, k (i + p) :=
    Finset.sum_le_sum fun j hj ↦ hk (by have := (Finset.mem_Icc.mp hj).2; omega)
  simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm] using hle

/-- Enclosure `greville k p i ∈ Set.Icc (k (i + 1)) (k (i + p))` on monotone `k` for `0 < p`. -/
theorem greville_mem_Icc {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    greville k p i ∈ Set.Icc (k (i + 1)) (k (i + p)) :=
  ⟨knot_add_one_le_greville hk hp i, greville_le_knot_add hk hp i⟩

/-- Left-clamped endpoint value `greville k p 0 = a` whenever `k j = a` for all `j ≤ p`. -/
theorem greville_clamped_left {k : ℕ → ℝ} {p : ℕ} {a : ℝ} (ha : ∀ j ≤ p, k j = a) :
    greville k p 0 = a := by
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp
  · exact ha 0 le_rfl
  · rw [greville_of_pos k hp,
      Finset.sum_congr rfl fun j hj ↦ by rw [Nat.zero_add, ha j (Finset.mem_Icc.mp hj).2],
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_div_cancel_left₀ a (Nat.cast_ne_zero.mpr hp.ne')]

/-- Right-clamped endpoint value `greville k p (N - 1) = b` whenever `0 < p`, `1 ≤ N`, and
`k j = b` for all `N ≤ j ≤ N + p`. -/
theorem greville_clamped_right {k : ℕ → ℝ} {p N : ℕ} {b : ℝ} (hp : 0 < p) (hN : 1 ≤ N)
    (hb : ∀ j, N ≤ j → j ≤ N + p → k j = b) : greville k p (N - 1) = b := by
  rw [greville_of_pos k hp,
    Finset.sum_congr rfl fun j hj ↦ hb (N - 1 + j)
      (by have := (Finset.mem_Icc.mp hj).1; omega) (by have := (Finset.mem_Icc.mp hj).2; omega),
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_div_cancel_left₀ b (Nat.cast_ne_zero.mpr hp.ne')]

/-- Left-endpoint Greville abscissa `greville k p 0 = a` on `IsSimpleOpenKnot k p m a b`. -/
theorem IsSimpleOpenKnot.greville_zero_idx {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) : greville k p 0 = a :=
  greville_clamped_left fun _ hj ↦ hk.left_clamped hj

/-- Right-endpoint Greville abscissa `greville k p (numBasis p m - 1) = b` on
`IsSimpleOpenKnot k p m a b` (`0 < p`). -/
theorem IsSimpleOpenKnot.greville_last_idx {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) (hp : 0 < p) : greville k p (numBasis p m - 1) = b := by
  have hm := hk.two_mul_le; rw [numBasis_def]
  exact greville_clamped_right hp (by omega) fun _ hj _ ↦ hk.right_clamped hj

/-- Strict monotonicity of the active Greville abscissae on `Set.Iio (numBasis p m)` for
`IsSimpleOpenKnot k p m a b` (`0 < p`). -/
theorem IsSimpleOpenKnot.strictMonoOn_greville {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) (hp : 0 < p) :
    StrictMonoOn (greville k p) (Set.Iio (numBasis p m)) := by
  have hm := hk.two_mul_le; intro i₁ hi₁ i₂ hi₂ hlt
  rw [Set.mem_Iio, numBasis_def] at hi₁ hi₂
  have hstep : k (i₁ + 1) < k (i₁ + p + 1) := by
    have hlo : max p (i₁ + 1) ∈ Set.Icc p (m - p - 1) :=
      ⟨le_max_left _ _, max_le (by omega) (by omega)⟩
    have hhi : min (i₁ + p + 1) (m - p - 1) ∈ Set.Icc p (m - p - 1) :=
      ⟨le_min (by omega) (by omega), min_le_right _ _⟩
    exact (hk.monotone (le_max_right p (i₁ + 1))).trans_lt
      ((hk.strictMonoOn hlo hhi (by omega)).trans_le (hk.monotone (min_le_left _ _)))
  exact (greville_strictMono_of_lt hp hstep).trans_le
    (greville_monotone hk.monotone p (Nat.succ_le_of_lt hlt))

private lemma marsdenPoly_coeff_of_gt (k : ℕ → ℝ) (p i : ℕ) {m : ℕ} (hm : p < m) :
    (marsdenPoly k p i).coeff m = 0 := by
  induction p generalizing m with
  | zero => rw [marsdenPoly_zero, coeff_one, ite_eq_right hm.ne']
  | succ p ih =>
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [marsdenPoly_succ_right, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      ih (by omega), ih (by omega), mul_zero, sub_zero]

/-- Leading degree-`p` polynomial coefficient of `BSpline.marsdenPoly k p i`. -/
theorem marsdenPoly_coeff_self (k : ℕ → ℝ) (p i : ℕ) :
    (marsdenPoly k p i).coeff p = (-1 : ℝ) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [marsdenPoly_succ_right, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      marsdenPoly_coeff_of_gt k p i (Nat.lt_succ_self p), ih, mul_zero, zero_sub, pow_succ]; ring

/-- Subleading degree-`(p - 1)` polynomial coefficient of `BSpline.marsdenPoly k p i` (`0 < p`). -/
theorem marsdenPoly_coeff_sub_one (k : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    (marsdenPoly k p i).coeff (p - 1) =
      (-1 : ℝ) ^ (p - 1) * ∑ j ∈ Finset.Icc 1 p, k (i + j) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [Nat.add_sub_cancel]; induction q with
  | zero =>
    rw [marsdenPoly_succ_right, marsdenPoly_zero, mul_one, coeff_sub, coeff_C_zero, coeff_X_zero,
      Finset.Icc_self, Finset.sum_singleton]; simp
  | succ q ih =>
    rw [marsdenPoly_succ_right, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      marsdenPoly_coeff_self, ih (Nat.succ_pos q),
      show Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show i + (q + 1) + 1 = i + (q + 2) by omega, pow_succ]; ring

/-- **Linear reproduction via Greville abscissae**: on monotone `k` with `0 < p`, `p ≤ n`, and
`x ∈ Set.Ico (k p) (k (n + 1))`, `∑ i ∈ range (n + 1), greville k p i * basis k p i x = x`. -/
theorem sum_greville_mul_basis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (k p) (k (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), greville k p i * BSpline.basis k p i x = x := by
  have hpoly : ∑ i ∈ Finset.range (n + 1), C (BSpline.basis k p i x) * marsdenPoly k p i =
      marsdenPoly (fun _ ↦ x) p 0 := by
    rw [marsdenPoly_def, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun y _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    simpa [mul_comm] using sum_marsdenPoly_mul_basis hk hpn hx y
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (p - 1)) hpoly
  rw [finsetSum_coeff] at hcoeff
  simp_rw [coeff_C_mul, marsdenPoly_coeff_sub_one _ hp] at hcoeff
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hcoeff
  have hsum_eq : ∑ i ∈ Finset.range (n + 1),
      BSpline.basis k p i x * (∑ j ∈ Finset.Icc 1 p, k (i + j)) = (p : ℝ) * x := by
    apply mul_left_cancel₀ (pow_ne_zero (p - 1) (by norm_num : (-1 : ℝ) ≠ 0))
    rw [Finset.mul_sum, ← hcoeff]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show ∑ i ∈ Finset.range (n + 1), greville k p i * BSpline.basis k p i x =
      (∑ i ∈ Finset.range (n + 1),
        BSpline.basis k p i x * ∑ j ∈ Finset.Icc 1 p, k (i + j)) / (p : ℝ) by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [greville_of_pos k hp]; ring,
    hsum_eq, mul_div_cancel_left₀ x (Nat.cast_ne_zero.mpr hp.ne')]

/-- **Affine function reproduction at Greville abscissae** on `Set.Ico (k p) (k (n + 1))`. -/
theorem sum_affine_greville_mul_basis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hp : 0 < p)
    (hpn : p ≤ n) (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (k p) (k (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), (α * greville k p i + β) * BSpline.basis k p i x = α * x + β := by
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_greville_mul_basis hk hp hpn hx, sum_basis_eq_one hk hpn hx, mul_one]

/-- Closed-interval linear reproduction via Greville abscissae for `BSpline.clampedBasis` on
`Set.Icc (k p) (k (n + 1))` when `k (n + r) = k (n + 1)` for `1 ≤ r ≤ p`. -/
theorem sum_greville_mul_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hp : 0 < p)
    (hpn : p ≤ n) (hk_lt : k p < k (n + 1)) (hclamp : ∀ r ∈ Finset.Icc 1 p, k (n + r) = k (n + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), greville k p i * clampedBasis k p n i x = x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [Finset.sum_eq_single n
      (fun i _ hi ↦ by rw [clampedBasis_right hk_lt, ite_eq_right hi, mul_zero])
      (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn),
      clampedBasis_right hk_lt, ite_eq_left rfl, mul_one, greville_of_pos k hp,
      Finset.sum_congr rfl fun r hr ↦ hclamp r hr, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  · rw [Finset.sum_congr rfl fun i _ ↦ by rw [clampedBasis_eq_basis_of_lt k p n i hlt]]
    exact sum_greville_mul_basis hk hp hpn ⟨hx.1, hlt⟩

/-- **Affine knot-perturbation shift identity** for Greville abscissae (`0 < p`). -/
theorem greville_add_mul (k : ℕ → ℝ) (φ : ℝ → ℝ) (Δ : ℝ) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    greville (fun m ↦ k m + Δ * φ (k m)) p i =
      greville k p i + (Δ / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 p, φ (k (i + j)) := by
  rw [greville_of_pos _ hp, greville_of_pos k hp, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-! ### 4. Concrete Benchmarks and Sharpness Witnesses -/

/-- **Quadratic uniform clamped Curry–Schoenberg benchmark** on `clampedUniformKnot 3 2 0 1`. -/
theorem quadratic_clampedUniformKnot_currySchoenberg_witness :
    let k := clampedUniformKnot 3 2 0 1
    currySchoenberg k 1 0 = 0 ∧ currySchoenberg k 1 4 = 0 ∧
      (∀ i ∈ Finset.Icc 1 3, ∫ x in (0 : ℝ)..1, currySchoenberg k 1 i x = 1) ∧
      (∀ i ∈ Finset.range 4, ∫ x in (0 : ℝ)..1, currySchoenberg k 2 i x = 1) ∧
      deriv (BSpline.basis k 2 0) (1 / 4) = -currySchoenberg k 1 1 (1 / 4) ∧
      deriv (BSpline.basis k 2 0) (1 / 4) = -2 := by
  intro k
  have hk_mono : Monotone k := monotone_clampedUniformKnot 3 2 zero_le_one
  have hk0 : k 0 = 0 := clampedUniformKnot_of_le 3 2 0 1 (by decide)
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 3 2 0 1 (by decide)
  have hk2 : k 2 = 0 := clampedUniformKnot_of_le 3 2 0 1 (by decide)
  have hk3 : k 3 = 1 / 2 := by dsimp only [k]; rw [clampedUniformKnot_def]; norm_num
  have hk4 : k 4 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk5 : k 5 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk6 : k 6 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hint1 : ∀ i ∈ Finset.Icc 1 3, ∫ x in (0 : ℝ)..1, currySchoenberg k 1 i x = 1 := by
    intro i hi; rw [← hk0, ← hk4]
    refine integral_currySchoenberg_open_eq_one hk_mono (N := 4) (by rw [hk4, hk6]) ?_
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    intro j hj1 hj2; have hj3 : j ≤ 3 := hj2
    interval_cases j <;> norm_num [hk1, hk2, hk3, hk4, hk5]
  have hint2 : ∀ i ∈ Finset.range 4, ∫ x in (0 : ℝ)..1, currySchoenberg k 2 i x = 1 := by
    intro i hi; rw [Finset.mem_range] at hi; interval_cases i
    · exact integral_currySchoenberg_of_subset hk_mono (by norm_num [hk0, hk3])
        (by norm_num [hk0]) (by norm_num [hk3])
    · exact integral_currySchoenberg_of_subset hk_mono (by norm_num [hk1, hk4])
        (by norm_num [hk1]) (by norm_num [hk4])
    · exact integral_currySchoenberg_of_subset hk_mono (by norm_num [hk2, hk5])
        (by norm_num [hk2]) (by norm_num [hk5])
    · exact integral_currySchoenberg_of_subset hk_mono (by norm_num [hk3, hk6])
        (by norm_num [hk3]) (by norm_num [hk6])
  have hx_ne : ∀ j ∈ Finset.Icc 0 3, (1 / 4 : ℝ) ≠ k j := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, hj3⟩
    interval_cases j <;> norm_num [hk0, hk1, hk2, hk3]
  have hderiv_eq : deriv (BSpline.basis k 2 0) (1 / 4) = -currySchoenberg k 1 1 (1 / 4) :=
    deriv_basis_succ_zero_eq_neg_currySchoenberg hk_mono (by rw [hk0, hk2]) hx_ne
  have hcs1_val : currySchoenberg k 1 1 (1 / 4) = 2 := by
    have hb0_1 : BSpline.basis k 0 1 (1 / 4) = 0 :=
      basis_eq_zero_of_eq hk_mono (by rw [hk1, hk2]) _
    have hb0_2 : BSpline.basis k 0 2 (1 / 4) = 1 := by rw [basis_zero_apply, hk2, hk3]; norm_num
    have hb1_1 : BSpline.basis k 1 1 (1 / 4) = 1 / 2 := by
      rw [basis_succ_apply, hb0_1, hb0_2, hk1, hk2, hk3]; norm_num
    rw [currySchoenberg_of_ne (by norm_num [hk1, hk3]), hb1_1, hk1, hk3]; norm_num
  exact ⟨currySchoenberg_zero_of_clamped_left (by rw [hk0, hk2]),
    currySchoenberg_eq_zero_of_knot_eq (by rw [hk4, hk6]),
    hint1, hint2, hderiv_eq, by rw [hderiv_eq, hcs1_val]⟩

/-- **Sharpness of `k i < k (i + q + 1)` in `integral_currySchoenberg_eq_one`**: on a monotone
clamped uniform knot sequence with `k i = k (i + q + 1)`, `currySchoenberg k q i = 0`. -/
theorem exists_currySchoenberg_repeated_knot_zero :
    ∃ (k : ℕ → ℝ) (q i : ℕ),
      Monotone k ∧ k i = k (i + q + 1) ∧ currySchoenberg k q i = 0 ∧
        ∫ x in (0 : ℝ)..1, currySchoenberg k q i x = 0 := by
  let k := clampedUniformKnot 3 2 0 1
  have hk02 : k 0 = k 2 := by
    dsimp only [k]
    rw [clampedUniformKnot_of_le 3 2 0 1 (by decide), clampedUniformKnot_of_le 3 2 0 1 (by decide)]
  have hzero : currySchoenberg k 1 0 = 0 := currySchoenberg_zero_of_clamped_left hk02
  exact ⟨k, 1, 0, monotone_clampedUniformKnot 3 2 zero_le_one, hk02, hzero, by rw [hzero]; simp⟩

/-- **Sharpness of knot avoidance in `hasDerivAt_basis_succ_eq_sub_currySchoenberg`**: at the
interior knot `1 / 2`, `basis (clampedUniformKnot 2 1 0 1) 1 1` has right derivative `-2` yet is
not two-sided differentiable. -/
theorem not_differentiableAt_basis_interior_knot :
    let k := clampedUniformKnot 2 1 0 1
    HasDerivWithinAt (BSpline.basis k 1 1) (-2) (Set.Ici (1 / 2)) (1 / 2) ∧
      ¬ DifferentiableAt ℝ (BSpline.basis k 1 1) (1 / 2) := by
  intro k
  have hk_mono : Monotone k := monotone_clampedUniformKnot 2 1 zero_le_one
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 2 1 0 1 (by decide)
  have hk2 : k 2 = 1 / 2 := by dsimp only [k]; rw [clampedUniformKnot_def]; norm_num
  have hk3 : k 3 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hR : HasDerivWithinAt (BSpline.basis k 1 1) (-2) (Set.Ici (1 / 2)) (1 / 2) := by
    have hd := hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg hk_mono 0 1 (1 / 2)
    have hcs1 : currySchoenberg k 0 1 (1 / 2) = 0 :=
      currySchoenberg_eq_zero_of_le hk_mono (by norm_num [hk2])
    have hcs2 : currySchoenberg k 0 2 (1 / 2) = 2 := by
      rw [currySchoenberg_zero_apply, hk2, hk3]; norm_num
    rwa [hcs1, hcs2, show (0 : ℝ) - 2 = -2 by norm_num] at hd
  refine ⟨hR, fun hdiff ↦ ?_⟩
  have hL : HasDerivWithinAt (BSpline.basis k 1 1) 2 (Set.Iic (1 / 2)) (1 / 2) := by
    have hlin : HasDerivWithinAt (fun y : ℝ ↦ 2 * y) 2 (Set.Iic (1 / 2)) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).hasDerivWithinAt
    have heq_half : BSpline.basis k 1 1 (1 / 2) = 2 * (1 / 2 : ℝ) := by
      rw [basis_succ_apply, basis_zero_apply, basis_zero_apply, hk1, hk2, hk3]; norm_num
    refine hlin.congr_of_eventuallyEq ?_ heq_half
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y hy1 hy2
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hy1) with rfl | hylt
    · exact heq_half
    · have hb0_1 : BSpline.basis k 0 1 y = 1 := by
        rw [basis_zero_apply, hk1, hk2, ite_eq_left ⟨(Set.mem_Ioi.mp hy2).le, hylt⟩]
      have hb0_2 : BSpline.basis k 0 2 y = 0 :=
        basis_eq_zero_of_lt hk_mono (by simpa [hk2] using hylt)
      rw [basis_succ_apply, hb0_1, hb0_2, hk1, hk2]; norm_num; ring
  have hdR := (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  have hdL := (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  linarith

/-- **Quadratic uniform clamped Greville benchmark** on `clampedUniformKnot 3 2 0 1`. -/
theorem quadratic_clampedUniformKnot_greville_witness :
    let k := clampedUniformKnot 3 2 0 1
    greville k 2 0 = 0 ∧ greville k 2 1 = 1 / 4 ∧ greville k 2 2 = 3 / 4 ∧ greville k 2 3 = 1 ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1,
        ∑ i ∈ Finset.range 4, greville k 2 i * BSpline.basis k 2 i x = x := by
  intro k
  have hk_mono : Monotone k := monotone_clampedUniformKnot 3 2 zero_le_one
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 3 2 0 1 (by decide)
  have hk2 : k 2 = 0 := clampedUniformKnot_of_le 3 2 0 1 (by decide)
  have hk3 : k 3 = 1 / 2 := by dsimp only [k]; rw [clampedUniformKnot_def]; norm_num
  have hk4 : k 4 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk5 : k 5 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hpair (i : ℕ) : greville k 2 i = (k (i + 1) + k (i + 2)) / 2 := by
    rw [greville_of_pos k (by decide : 0 < 2),
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨by rw [hpair, hk1, hk2]; norm_num, by rw [hpair, hk2, hk3]; norm_num,
    by rw [hpair, hk3, hk4]; norm_num, by rw [hpair, hk4, hk5]; norm_num,
    fun x hx ↦ sum_greville_mul_basis hk_mono (by decide) (by decide) (by rwa [hk2, hk4])⟩

end BSpline
