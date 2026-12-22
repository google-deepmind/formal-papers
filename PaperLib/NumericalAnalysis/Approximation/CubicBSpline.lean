module

public import PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Basis
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Standard Uniform Cubic B-Splines

Develops the standard uniform (cardinal) cubic B-spline basis
$C_j(a, h, s) = 6\,B_3((s - (a + j h)) / h)$ centered at $s_j = a + j h$ via
`BSpline.cardinalBasis 3`:

1. **Cox–de Boor identification, piecewise cubic formula, and symmetries**:
   `BSpline.cardinalCubic`, `BSpline.cardinalCubic_eq_zBasis` (equivalence with
   $6\,B_{j, 3}(s)$ on uniform knots $t_k = a + (k - 1) h$ for $h > 0$),
   `BSpline.cardinalCubic_eq_piecewise` (via Schoenberg's truncated-power formula),
   `BSpline.cardinalCubic_affine`, `BSpline.cardinalCubic_reflect`, compact support
   $[s_{j - 2}, s_{j + 2}]$, nonnegativity, and nodal values $C_j(s_j) = 4$,
   $C_j(s_{j \pm 1}) = 1$, and $C_j(s_k) = 0$ for $|k - j| \ge 2$.
2. **$C^2(\mathbb{R})$ regularity and nodal derivatives**: `BSpline.contDiff_cardinalCubic`
   (derived from `BSpline.hasDerivAt_cardinalBasis_succ` and `continuous_cardinalBasis_of_one_le`)
   and exact nodal first and second derivatives $C_j'(s_{j \mp 1}) = \pm 3 / h$, $C_j'(s_j) = 0$,
   $C_j''(s_{j \mp 1}) = 6 / h^2$, and $C_j''(s_j) = -12 / h^2$.
3. **Cubic polynomial representation on $[a, a + M h]$**: explicit B-spline expansions of
   $\{1, ((s - a) / h), ((s - a) / h)^2, ((s - a) / h)^3\}$ and representation of every
   polynomial $P \in \mathbb{R}[X]$ of degree $\le 3$ as
   $\sum_{k = -1}^{M + 1} Q(k)\,C_k(a, h, s)$ with $\deg Q \le 3$.

## Main declarations

* `BSpline.cardinalCubic`, `BSpline.cardinalCubic_def`, `BSpline.cardinalCubic_apply`,
  `BSpline.cardinalCubic_eq_zBasis`, `BSpline.cardinalCubic_eq_piecewise`,
  `BSpline.cardinalCubic_affine`, `BSpline.cardinalCubic_reflect`,
  `BSpline.cardinalCubic_eq_zero_of_le_left`, `BSpline.cardinalCubic_eq_zero_of_right_le`,
  `BSpline.support_cardinalCubic_subset_Ioo`, `BSpline.support_cardinalCubic_subset_Icc`,
  `BSpline.cardinalCubic_nonneg`, `BSpline.cardinalCubic_node_self`,
  `BSpline.cardinalCubic_node_sub_one`, `BSpline.cardinalCubic_node_add_one`,
  `BSpline.cardinalCubic_node_eq_zero`.
* `BSpline.contDiff_cardinalCubic`, `BSpline.deriv_cardinalCubic_node_sub_one`,
  `BSpline.deriv_cardinalCubic_node_self`, `BSpline.deriv_cardinalCubic_node_add_one`,
  `BSpline.deriv_cardinalCubic_node_eq_zero`, `BSpline.deriv2_cardinalCubic_node_sub_one`,
  `BSpline.deriv2_cardinalCubic_node_self`, `BSpline.deriv2_cardinalCubic_node_add_one`,
  `BSpline.deriv2_cardinalCubic_node_eq_zero`.
* `BSpline.sum_cardinalCubic_one`, `BSpline.sum_cardinalCubic_id`,
  `BSpline.sum_cardinalCubic_sq`, `BSpline.sum_cardinalCubic_cube`,
  `BSpline.exists_cardinalCubic_rep_of_natDegree_le_three`.

## References

* Nizamudheen V, Riyasudheen TK, Noufal Asharaf, Shefeeq T, *Modified Cubic B-spline Based
  Differential Quadrature Methods for Time-fractional Black-Scholes Equation*, arXiv:2508.06780
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Polynomial
open scoped ContDiff Topology

namespace BSpline

/-! ### 1. Definition, Cox–de Boor Bridge, Piecewise Formula, and Symmetries -/

/-- The standard cardinal (uniform) cubic B-spline $C_j(a, h, s)$ centered at $s_j = a + j h$ with
support $[s_{j-2}, s_{j+2}]$ and peak value $C_j(s_j) = 4$, defined via the centered cardinal
B-spline `BSpline.cardinalBasis 3` by $C_j(a, h, s) = 6\,B_3((s - (a + j h)) / h)$. -/
noncomputable def cardinalCubic (a h : ℝ) (j : ℤ) (s : ℝ) : ℝ :=
  6 * cardinalBasis 3 ((s - (a + (j : ℝ) * h)) / h)

/-- Unapplied definitional equality for `BSpline.cardinalCubic`. -/
theorem cardinalCubic_def (a h : ℝ) (j : ℤ) :
    cardinalCubic a h j = fun s ↦ 6 * cardinalBasis 3 ((s - (a + (j : ℝ) * h)) / h) := by
  delta cardinalCubic
  rfl

/-- Applied definitional equality for `BSpline.cardinalCubic`. -/
@[simp]
theorem cardinalCubic_apply (a h : ℝ) (j : ℤ) (s : ℝ) :
    cardinalCubic a h j s = 6 * cardinalBasis 3 ((s - (a + (j : ℝ) * h)) / h) := by
  delta cardinalCubic
  rfl

private lemma zBasis_affine_shift_scale (t₀ : ℤ → ℝ) {a h : ℝ} (hh : 0 < h)
    (d : ℕ) (k : ℤ) (s : ℝ) :
    zBasis (fun m : ℤ ↦ a + t₀ m * h) d k s = zBasis t₀ d k ((s - a) / h) := by
  induction d generalizing k with
  | zero =>
      have h1 : a + t₀ (k - 1) * h ≤ s ↔ t₀ (k - 1) ≤ (s - a) / h := by
        rw [le_div_iff₀ hh]; constructor <;> intro h <;> linarith
      have h2 : s < a + t₀ k * h ↔ (s - a) / h < t₀ k := by
        rw [div_lt_iff₀ hh]; constructor <;> intro h <;> linarith
      simp [zBasis_zero, h1, h2]
  | succ d ih =>
      rw [zBasis_succ, zBasis_succ, ih k, ih (k + 1)]
      have hl : (s - (a + t₀ (k - 1) * h)) / ((a + t₀ (k + ↑d) * h) - (a + t₀ (k - 1) * h)) =
          ((s - a) / h - t₀ (k - 1)) / (t₀ (k + ↑d) - t₀ (k - 1)) := by
        have hnum : s - (a + t₀ (k - 1) * h) = ((s - a) / h - t₀ (k - 1)) * h := by
          field_simp [hh.ne']; ring
        have hden : (a + t₀ (k + ↑d) * h) - (a + t₀ (k - 1) * h) =
            (t₀ (k + ↑d) - t₀ (k - 1)) * h := by ring
        rw [hnum, hden, mul_div_mul_right _ _ hh.ne']
      have hr : ((a + t₀ (k + ↑d + 1) * h) - s) / ((a + t₀ (k + ↑d + 1) * h) - (a + t₀ k * h)) =
          (t₀ (k + ↑d + 1) - (s - a) / h) / (t₀ (k + ↑d + 1) - t₀ k) := by
        have hnum : (a + t₀ (k + ↑d + 1) * h) - s =
            (t₀ (k + ↑d + 1) - (s - a) / h) * h := by
          field_simp [hh.ne']; ring
        have hden : (a + t₀ (k + ↑d + 1) * h) - (a + t₀ k * h) =
            (t₀ (k + ↑d + 1) - t₀ k) * h := by ring
        rw [hnum, hden, mul_div_mul_right _ _ hh.ne']
      rw [hl, hr]

/-- Equivalence with the Cox–de Boor uniform-knot B-spline: for $h > 0$,
`BSpline.cardinalCubic a h j s` equals $6\,B_{j, 3}(s)$ on the uniform knot sequence
$t_k = a + (k - 1) h$. -/
theorem cardinalCubic_eq_zBasis {a h : ℝ} (hh : 0 < h) (j : ℤ) (s : ℝ) :
    cardinalCubic a h j s = 6 * zBasis (fun k : ℤ ↦ a + (k - 1 : ℤ) * h) 3 j s := by
  have hk_eq : (fun k : ℤ ↦ a + (k - 1 : ℤ) * h) =
      fun k : ℤ ↦ a + cardinalKnot 3 k * h := by
    ext k
    rw [cardinalKnot_apply]
    push_cast
    ring
  rw [hk_eq, zBasis_affine_shift_scale (cardinalKnot 3) hh 3 j s,
    zBasis_cardinalKnot_eq_cardinalBasis_sub 3 j ((s - a) / h), cardinalCubic_apply]
  congr 2
  field_simp [hh.ne']
  ring

/-- Closed-form piecewise cubic representation of `BSpline.cardinalCubic a h j s` in terms of the
normalized local coordinate $u = (s - (a + j h)) / h$, proved directly from Schoenberg's
truncated-power formula `BSpline.cardinalBasis_succ_eq_truncated_powers`. -/
theorem cardinalCubic_eq_piecewise (a h : ℝ) (j : ℤ) (s : ℝ) :
    cardinalCubic a h j s =
      let u := (s - (a + (j : ℝ) * h)) / h
      if u < -2 then 0
      else if u < -1 then (u + 2) ^ 3
      else if u < 0 then (u + 2) ^ 3 - 4 * (u + 1) ^ 3
      else if u < 1 then (2 - u) ^ 3 - 4 * (1 - u) ^ 3
      else if u < 2 then (2 - u) ^ 3
      else 0 := by
  set u : ℝ := (s - (a + (j : ℝ) * h)) / h
  have htp0 := cardinalBasis_succ_eq_truncated_powers 2 u
  have htp : 6 * cardinalBasis 3 u =
      (max 0 (u + 2)) ^ 3 - 4 * (max 0 (u + 1)) ^ 3 + 6 * (max 0 u) ^ 3 -
        4 * (max 0 (u - 1)) ^ 3 + (max 0 (u - 2)) ^ 3 := by
    rw [show cardinalBasis 3 u = cardinalBasis (2 + 1) u from rfl, htp0]
    simp only [Nat.cast_add, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    have h42 : Nat.choose (2 + 2) 2 = 6 := by decide
    rw [h42]
    norm_num
    ring_nf
  rw [cardinalCubic_apply, htp]
  by_cases hm2 : u < -2
  · simp [hm2, max_eq_left (by linarith : u + 2 ≤ 0), max_eq_left (by linarith : u + 1 ≤ 0),
      max_eq_left (by linarith : u ≤ 0), max_eq_left (by linarith : u - 1 ≤ 0),
      max_eq_left (by linarith : u - 2 ≤ 0)]
  by_cases hm1 : u < -1
  · simp [hm2, hm1, max_eq_right (by linarith : 0 ≤ u + 2),
      max_eq_left (by linarith : u + 1 ≤ 0), max_eq_left (by linarith : u ≤ 0),
      max_eq_left (by linarith : u - 1 ≤ 0), max_eq_left (by linarith : u - 2 ≤ 0)]
  by_cases h0 : u < 0
  · simp [hm2, hm1, h0, max_eq_right (by linarith : 0 ≤ u + 2),
      max_eq_right (by linarith : 0 ≤ u + 1), max_eq_left (by linarith : u ≤ 0),
      max_eq_left (by linarith : u - 1 ≤ 0), max_eq_left (by linarith : u - 2 ≤ 0)]
  by_cases h1 : u < 1
  · simp [hm2, hm1, h0, h1, max_eq_right (by linarith : 0 ≤ u + 2),
      max_eq_right (by linarith : 0 ≤ u + 1), max_eq_right (by linarith : 0 ≤ u),
      max_eq_left (by linarith : u - 1 ≤ 0), max_eq_left (by linarith : u - 2 ≤ 0)]
    ring
  by_cases h2 : u < 2
  · simp [hm2, hm1, h0, h1, h2, max_eq_right (by linarith : 0 ≤ u + 2),
      max_eq_right (by linarith : 0 ≤ u + 1), max_eq_right (by linarith : 0 ≤ u),
      max_eq_right (by linarith : 0 ≤ u - 1), max_eq_left (by linarith : u - 2 ≤ 0)]
    ring
  · simp [hm2, hm1, h0, h1, h2, max_eq_right (by linarith : 0 ≤ u + 2),
      max_eq_right (by linarith : 0 ≤ u + 1), max_eq_right (by linarith : 0 ≤ u),
      max_eq_right (by linarith : 0 ≤ u - 1), max_eq_right (by linarith : 0 ≤ u - 2)]
    ring

/-- Affine translation-and-scaling invariance of `BSpline.cardinalCubic`. -/
theorem cardinalCubic_affine (a h : ℝ) (j : ℤ) (s : ℝ) :
    cardinalCubic a h j s = cardinalCubic 0 1 0 ((s - (a + (j : ℝ) * h)) / h) := by
  simp [cardinalCubic_apply]

/-- Reflection symmetry $C_{M - k}(a, h, a + M h - (s - a)) = C_k(a, h, s)$ on uniform grids. -/
theorem cardinalCubic_reflect (a h : ℝ) (M : ℕ) (k : ℤ) (s : ℝ) :
    cardinalCubic a h ((M : ℤ) - k) (a + (M : ℝ) * h - (s - a)) = cardinalCubic a h k s := by
  rw [cardinalCubic_apply, cardinalCubic_apply]
  have hnum : a + (M : ℝ) * h - (s - a) - (a + (((M : ℤ) - k : ℤ) : ℝ) * h) =
      -(s - (a + (k : ℝ) * h)) := by
    push_cast; ring
  rw [hnum, neg_div, cardinalBasis_neg_of_one_le (by decide)]

/-- `BSpline.cardinalCubic a h j s` vanishes for $s \le a + (j - 2) h$ when $h > 0$. -/
theorem cardinalCubic_eq_zero_of_le_left {a h : ℝ} (hh : 0 < h) (j : ℤ) {s : ℝ}
    (hs : s ≤ a + (j - 2 : ℤ) * h) : cardinalCubic a h j s = 0 := by
  rw [cardinalCubic_apply]
  have hu : (s - (a + (j : ℝ) * h)) / h ≤ -2 := by
    rw [div_le_iff₀ hh]; push_cast at hs; linarith
  rcases lt_or_eq_of_le hu with hlt | heq
  · rw [cardinalBasis_eq_zero_of_lt_left 3 (by linarith), mul_zero]
  · have hz := (cardinalBasis_eq_zero_endpoints (p := 3) (by decide)).2
    have hm2 : (-(((3 : ℕ) : ℝ) + 1) / 2 : ℝ) = -2 := by norm_num
    rw [heq, ← hm2, neg_div, hz, mul_zero]

/-- `BSpline.cardinalCubic a h j s` vanishes for $a + (j + 2) h \le s$ when $h > 0$. -/
theorem cardinalCubic_eq_zero_of_right_le {a h : ℝ} (hh : 0 < h) (j : ℤ) {s : ℝ}
    (hs : a + (j + 2 : ℤ) * h ≤ s) : cardinalCubic a h j s = 0 := by
  rw [cardinalCubic_apply]
  have hu : 2 ≤ (s - (a + (j : ℝ) * h)) / h := by
    rw [le_div_iff₀ hh]; push_cast at hs; linarith
  rw [cardinalBasis_eq_zero_of_right_le 3 (by linarith), mul_zero]

/-- Open support containment $\mathrm{supp}(C_j(a, h, \cdot)) \subseteq
(a + (j - 2) h, a + (j + 2) h)$ for $h > 0$. -/
theorem support_cardinalCubic_subset_Ioo {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    Function.support (cardinalCubic a h j) ⊆
      Set.Ioo (a + (j - 2 : ℤ) * h) (a + (j + 2 : ℤ) * h) := by
  intro s hs
  rw [Function.mem_support] at hs
  refine ⟨?_, ?_⟩
  · by_contra hle; exact hs (cardinalCubic_eq_zero_of_le_left hh j (not_lt.mp hle))
  · by_contra hle; exact hs (cardinalCubic_eq_zero_of_right_le hh j (not_lt.mp hle))

/-- Closed support containment $\mathrm{supp}(C_j(a, h, \cdot)) \subseteq
[a + (j - 2) h, a + (j + 2) h]$ for $h > 0$. -/
theorem support_cardinalCubic_subset_Icc {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    Function.support (cardinalCubic a h j) ⊆
      Set.Icc (a + (j - 2 : ℤ) * h) (a + (j + 2 : ℤ) * h) :=
  (support_cardinalCubic_subset_Ioo hh j).trans Set.Ioo_subset_Icc_self

/-- Nonnegativity $0 \le C_j(a, h, s)$ for all $a, h, s \in \mathbb{R}$. -/
theorem cardinalCubic_nonneg (a h : ℝ) (j : ℤ) (s : ℝ) :
    0 ≤ cardinalCubic a h j s := by
  rw [cardinalCubic_apply]
  exact mul_nonneg (by norm_num) (cardinalBasis_nonneg 3 _)

/-- Nodal evaluation $C_j(a, h, a + j h) = 4$. -/
theorem cardinalCubic_node_self (a h : ℝ) (j : ℤ) :
    cardinalCubic a h j (a + (j : ℝ) * h) = 4 := by
  rw [cardinalCubic_eq_piecewise]
  have hu : (a + (j : ℝ) * h - (a + (j : ℝ) * h)) / h = 0 := by simp
  dsimp only; rw [hu]; norm_num

/-- Nodal evaluation $C_j(a, h, a + (j - 1) h) = 1$ for $h > 0$. -/
theorem cardinalCubic_node_sub_one {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    cardinalCubic a h j (a + (j - 1 : ℤ) * h) = 1 := by
  rw [cardinalCubic_eq_piecewise]
  have hu : (a + (j - 1 : ℤ) * h - (a + (j : ℝ) * h)) / h = -1 := by
    push_cast; field_simp [hh.ne']; ring
  dsimp only; rw [hu]; norm_num

/-- Nodal evaluation $C_j(a, h, a + (j + 1) h) = 1$ for $h > 0$. -/
theorem cardinalCubic_node_add_one {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    cardinalCubic a h j (a + (j + 1 : ℤ) * h) = 1 := by
  rw [cardinalCubic_eq_piecewise]
  have hu : (a + (j + 1 : ℤ) * h - (a + (j : ℝ) * h)) / h = 1 := by
    push_cast; field_simp [hh.ne']; ring
  dsimp only; rw [hu]; norm_num

/-- Nodal vanishing $C_j(a, h, a + k h) = 0$ whenever $2 \le |k - j|$ and $h > 0$. -/
theorem cardinalCubic_node_eq_zero {a h : ℝ} (hh : 0 < h) (j k : ℤ) (hk : 2 ≤ |k - j|) :
    cardinalCubic a h j (a + (k : ℝ) * h) = 0 := by
  rcases le_abs.mp hk with h1 | h2
  · refine cardinalCubic_eq_zero_of_right_le hh j ?_
    push_cast; nlinarith [show (j : ℝ) + 2 ≤ (k : ℝ) by exact_mod_cast (by omega : j + 2 ≤ k)]
  · refine cardinalCubic_eq_zero_of_le_left hh j ?_
    push_cast; nlinarith [show (k : ℝ) ≤ (j : ℝ) - 2 by exact_mod_cast (by omega : k ≤ j - 2)]

/-! ### 2. $C^2(\mathbb{R})$ Regularity and Nodal Derivatives -/

private lemma hasDerivAt_cardinalBasis_three (u : ℝ) :
    HasDerivAt (cardinalBasis 3) (cardinalBasis 2 (u + 1 / 2) - cardinalBasis 2 (u - 1 / 2)) u :=
  hasDerivAt_cardinalBasis_succ (p := 2) (by decide) u

private lemma hasDerivAt_cardinalBasis_three_deriv (u : ℝ) :
    HasDerivAt (fun x ↦ cardinalBasis 2 (x + 1 / 2) - cardinalBasis 2 (x - 1 / 2))
      (cardinalBasis 1 (u + 1) - 2 * cardinalBasis 1 u + cardinalBasis 1 (u - 1)) u := by
  have hp : HasDerivAt (fun x ↦ cardinalBasis 2 (x + 1 / 2))
      (cardinalBasis 1 (u + 1) - cardinalBasis 1 u) u := by
    have h := (hasDerivAt_cardinalBasis_succ (p := 1) le_rfl (u + 1 / 2)).comp u
      ((hasDerivAt_id' u).add_const (1 / 2 : ℝ))
    have hcomp : (cardinalBasis (1 + 1) ∘ fun x ↦ x + 1 / 2) =
        fun x ↦ cardinalBasis 2 (x + 1 / 2) := rfl
    rw [hcomp, mul_one, show u + 1 / 2 + 1 / 2 = u + 1 by ring,
      show u + 1 / 2 - 1 / 2 = u by ring] at h
    exact h
  have hm : HasDerivAt (fun x ↦ cardinalBasis 2 (x - 1 / 2))
      (cardinalBasis 1 u - cardinalBasis 1 (u - 1)) u := by
    have h := (hasDerivAt_cardinalBasis_succ (p := 1) le_rfl (u - 1 / 2)).comp u
      ((hasDerivAt_id' u).sub_const (1 / 2 : ℝ))
    have hcomp : (cardinalBasis (1 + 1) ∘ fun x ↦ x - 1 / 2) =
        fun x ↦ cardinalBasis 2 (x - 1 / 2) := rfl
    rw [hcomp, mul_one, show u - 1 / 2 + 1 / 2 = u by ring,
      show u - 1 / 2 - 1 / 2 = u - 1 by ring] at h
    exact h
  exact (hp.sub hm).congr_deriv (by ring)

private lemma contDiff_cardinalBasis_three : ContDiff ℝ 2 (cardinalBasis 3) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_cardinalBasis_three u).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
  rw [contDiff_one_iff_deriv]
  have hd1 : deriv (cardinalBasis 3) =
      fun x ↦ cardinalBasis 2 (x + 1 / 2) - cardinalBasis 2 (x - 1 / 2) :=
    funext fun x ↦ (hasDerivAt_cardinalBasis_three x).deriv
  refine ⟨fun u ↦ hd1 ▸ (hasDerivAt_cardinalBasis_three_deriv u).differentiableAt, ?_⟩
  have hd2 : deriv (deriv (cardinalBasis 3)) =
      fun u ↦ cardinalBasis 1 (u + 1) - 2 * cardinalBasis 1 u + cardinalBasis 1 (u - 1) := by
    ext u
    rw [hd1]
    exact (hasDerivAt_cardinalBasis_three_deriv u).deriv
  rw [hd2]
  have hc1 : Continuous (cardinalBasis 1) := continuous_cardinalBasis_of_one_le le_rfl
  exact ((hc1.comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul hc1)).add (hc1.comp (continuous_id.sub continuous_const))

private lemma hasDerivAt_cardinalCubic (a h : ℝ) (j : ℤ) (s : ℝ) :
    HasDerivAt (cardinalCubic a h j)
      (6 * (cardinalBasis 2 ((s - (a + (j : ℝ) * h)) / h + 1 / 2) -
        cardinalBasis 2 ((s - (a + (j : ℝ) * h)) / h - 1 / 2)) / h) s := by
  rw [cardinalCubic_def]
  have hu : HasDerivAt (fun x ↦ (x - (a + (j : ℝ) * h)) / h) (1 / h) s := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).sub_const (a + (j : ℝ) * h)).div_const h
  have hcomp := (hasDerivAt_cardinalBasis_three ((s - (a + (j : ℝ) * h)) / h)).comp s hu
  simpa [Function.comp_def, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    hcomp.const_mul 6

private lemma hasDerivAt_deriv_cardinalCubic (a h : ℝ) (j : ℤ) (s : ℝ) :
    HasDerivAt (deriv (cardinalCubic a h j))
      (6 * (cardinalBasis 1 ((s - (a + (j : ℝ) * h)) / h + 1) -
        2 * cardinalBasis 1 ((s - (a + (j : ℝ) * h)) / h) +
        cardinalBasis 1 ((s - (a + (j : ℝ) * h)) / h - 1)) / h ^ 2) s := by
  have hfun : deriv (cardinalCubic a h j) = fun x ↦
      6 * (cardinalBasis 2 ((x - (a + (j : ℝ) * h)) / h + 1 / 2) -
        cardinalBasis 2 ((x - (a + (j : ℝ) * h)) / h - 1 / 2)) / h :=
    funext fun x ↦ (hasDerivAt_cardinalCubic a h j x).deriv
  rw [hfun]
  have hu : HasDerivAt (fun x ↦ (x - (a + (j : ℝ) * h)) / h) (1 / h) s := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).sub_const (a + (j : ℝ) * h)).div_const h
  have hcomp := (hasDerivAt_cardinalBasis_three_deriv ((s - (a + (j : ℝ) * h)) / h)).comp s hu
  simpa [Function.comp_def, div_eq_mul_inv, sq, mul_assoc, mul_left_comm, mul_comm] using
    (hcomp.const_mul 6).div_const h

/-- Every uniform cubic B-spline `BSpline.cardinalCubic a h j` belongs to $C^2(\mathbb{R})$. -/
theorem contDiff_cardinalCubic (a h : ℝ) (j : ℤ) :
    ContDiff ℝ 2 (cardinalCubic a h j) := by
  rw [cardinalCubic_def]
  exact ContDiff.mul contDiff_const (contDiff_cardinalBasis_three.comp
    ((contDiff_id.sub contDiff_const).div_const h))

/-- Nodal first derivative $C_j'(a, h, a + (j - 1) h) = 3 / h$ for $h > 0$. -/
theorem deriv_cardinalCubic_node_sub_one {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    deriv (cardinalCubic a h j) (a + (j - 1 : ℤ) * h) = 3 / h := by
  rw [(hasDerivAt_cardinalCubic a h j _).deriv]
  have hu : (a + (j - 1 : ℤ) * h - (a + (j : ℝ) * h)) / h = -1 := by
    push_cast; field_simp [hh.ne']; ring
  have hz : cardinalBasis 2 (-1 - 1 / 2 : ℝ) = 0 := by
    have he := (cardinalBasis_eq_zero_endpoints (p := 2) (by decide)).2
    have hnum : (-1 - 1 / 2 : ℝ) = -(((2 : ℕ) : ℝ) + 1) / 2 := by norm_num
    rwa [hnum, neg_div]
  have hhalf : cardinalBasis 2 (-1 + 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (-1 + 1 / 2 : ℝ) = -1 / 2 by norm_num]
    exact cardinalBasis_two_half.2
  rw [hu, hz, hhalf]
  ring

/-- Nodal first derivative $C_j'(a, h, a + j h) = 0$. -/
theorem deriv_cardinalCubic_node_self (a h : ℝ) (j : ℤ) :
    deriv (cardinalCubic a h j) (a + (j : ℝ) * h) = 0 := by
  rw [(hasDerivAt_cardinalCubic a h j _).deriv]
  have hu : (a + (j : ℝ) * h - (a + (j : ℝ) * h)) / h = 0 := by simp
  have hm : cardinalBasis 2 (0 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (0 - 1 / 2 : ℝ) = -1 / 2 by norm_num]
    exact cardinalBasis_two_half.2
  have hp : cardinalBasis 2 (0 + 1 / 2 : ℝ) = 1 / 2 := by
    rw [zero_add]
    exact cardinalBasis_two_half.1
  rw [hu, hp, hm]
  ring

/-- Nodal first derivative $C_j'(a, h, a + (j + 1) h) = -3 / h$ for $h > 0$. -/
theorem deriv_cardinalCubic_node_add_one {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    deriv (cardinalCubic a h j) (a + (j + 1 : ℤ) * h) = -(3 / h) := by
  rw [(hasDerivAt_cardinalCubic a h j _).deriv]
  have hu : (a + (j + 1 : ℤ) * h - (a + (j : ℝ) * h)) / h = 1 := by
    push_cast; field_simp [hh.ne']; ring
  have hz : cardinalBasis 2 (1 + 1 / 2 : ℝ) = 0 := by
    have he := (cardinalBasis_eq_zero_endpoints (p := 2) (by decide)).1
    rwa [show (1 + 1 / 2 : ℝ) = (((2 : ℕ) : ℝ) + 1) / 2 by norm_num]
  have hhalf : cardinalBasis 2 (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact cardinalBasis_two_half.1
  rw [hu, hz, hhalf]
  ring

/-- Nodal first derivative vanishing $C_j'(a, h, a + k h) = 0$ for $2 \le |k - j|$ and $h > 0$. -/
theorem deriv_cardinalCubic_node_eq_zero {a h : ℝ} (hh : 0 < h) (j k : ℤ) (hk : 2 ≤ |k - j|) :
    deriv (cardinalCubic a h j) (a + (k : ℝ) * h) = 0 := by
  rw [(hasDerivAt_cardinalCubic a h j _).deriv]
  have hu : (a + (k : ℝ) * h - (a + (j : ℝ) * h)) / h = ((k - j : ℤ) : ℝ) := by
    push_cast; field_simp [hh.ne']; ring
  rw [hu]
  rcases le_abs.mp hk with hge | hle
  · have hgeR : (2 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by exact_mod_cast hge
    push_cast
    rw [cardinalBasis_eq_zero_of_right_le 2 (by norm_num; linarith),
      cardinalBasis_eq_zero_of_right_le 2 (by norm_num; linarith)]
    ring
  · have hleR : (2 : ℝ) ≤ (j : ℝ) - (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ j - k)
    have hp : cardinalBasis 2 (((k - j : ℤ) : ℝ) + 1 / 2) = 0 := by
      rw [← cardinalBasis_neg_of_one_le (p := 2) (by decide)]
      apply cardinalBasis_eq_zero_of_right_le 2
      push_cast; norm_num; linarith
    have hm : cardinalBasis 2 (((k - j : ℤ) : ℝ) - 1 / 2) = 0 := by
      rw [← cardinalBasis_neg_of_one_le (p := 2) (by decide)]
      apply cardinalBasis_eq_zero_of_right_le 2
      push_cast; norm_num; linarith
    rw [hp, hm]
    ring

/-- Nodal second derivative $C_j''(a, h, a + (j - 1) h) = 6 / h^2$ for $h > 0$. -/
theorem deriv2_cardinalCubic_node_sub_one {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    deriv (deriv (cardinalCubic a h j)) (a + (j - 1 : ℤ) * h) = 6 / h ^ 2 := by
  rw [(hasDerivAt_deriv_cardinalCubic a h j _).deriv]
  have hu : (a + (j - 1 : ℤ) * h - (a + (j : ℝ) * h)) / h = -1 := by
    push_cast; field_simp [hh.ne']; ring
  rw [hu]
  simp only [cardinalBasis_one_apply]
  norm_num

/-- Nodal second derivative $C_j''(a, h, a + j h) = -12 / h^2$. -/
theorem deriv2_cardinalCubic_node_self (a h : ℝ) (j : ℤ) :
    deriv (deriv (cardinalCubic a h j)) (a + (j : ℝ) * h) = -(12 / h ^ 2) := by
  rw [(hasDerivAt_deriv_cardinalCubic a h j _).deriv]
  have hu : (a + (j : ℝ) * h - (a + (j : ℝ) * h)) / h = 0 := by simp
  rw [hu]
  simp only [cardinalBasis_one_apply]
  norm_num
  ring

/-- Nodal second derivative $C_j''(a, h, a + (j + 1) h) = 6 / h^2$ for $h > 0$. -/
theorem deriv2_cardinalCubic_node_add_one {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    deriv (deriv (cardinalCubic a h j)) (a + (j + 1 : ℤ) * h) = 6 / h ^ 2 := by
  rw [(hasDerivAt_deriv_cardinalCubic a h j _).deriv]
  have hu : (a + (j + 1 : ℤ) * h - (a + (j : ℝ) * h)) / h = 1 := by
    push_cast; field_simp [hh.ne']; ring
  rw [hu]
  simp only [cardinalBasis_one_apply]
  norm_num

/-- Nodal second derivative vanishing $C_j''(a, h, a + k h) = 0$ for $2 \le |k - j|$ and $h > 0$. -/
theorem deriv2_cardinalCubic_node_eq_zero {a h : ℝ} (hh : 0 < h) (j k : ℤ) (hk : 2 ≤ |k - j|) :
    deriv (deriv (cardinalCubic a h j)) (a + (k : ℝ) * h) = 0 := by
  rw [(hasDerivAt_deriv_cardinalCubic a h j _).deriv]
  have hu : (a + (k : ℝ) * h - (a + (j : ℝ) * h)) / h = ((k - j : ℤ) : ℝ) := by
    push_cast; field_simp [hh.ne']; ring
  rw [hu]
  simp only [cardinalBasis_one_apply]
  rcases le_abs.mp hk with hge | hle
  · have hgeR : (2 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by exact_mod_cast hge
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    simp only [max_eq_left (by linarith : 1 - ((k : ℝ) - (j : ℝ) + 1) ≤ 0),
      max_eq_left (by linarith : 1 - ((k : ℝ) - (j : ℝ)) ≤ 0),
      max_eq_left (by linarith : 1 - ((k : ℝ) - (j : ℝ) - 1) ≤ 0)]
    ring
  · have hleR : (k : ℝ) - (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : k - j ≤ -2)
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    simp only [max_eq_left (by linarith : 1 - -((k : ℝ) - (j : ℝ) + 1) ≤ 0),
      max_eq_left (by linarith : 1 - -((k : ℝ) - (j : ℝ)) ≤ 0),
      max_eq_left (by linarith : 1 - -((k : ℝ) - (j : ℝ) - 1) ≤ 0)]
    ring

/-! ### 3. Polynomial Representation on $[a, a + M h]$ via Standard Cubic B-Splines -/

private lemma sum_unitCubic_poly_span (c : ℤ → ℝ) (M : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (M : ℝ)) :
    ∃ m : ℤ, 0 ≤ m ∧ (m : ℝ) ≤ x ∧ x ≤ (m + 1 : ℤ) ∧
      ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), c k * cardinalCubic 0 1 k x =
        ∑ r ∈ Finset.Icc (-1 : ℤ) 2, c (m + r) * cardinalCubic 0 1 (m + r) x := by
  have hx0 : 0 ≤ x := hx.1
  have hxM : x ≤ (M : ℝ) := hx.2
  by_cases hM0 : M = 0
  · subst hM0
    have hx_eq : x = 0 := le_antisymm (by simpa using hxM) hx0
    refine ⟨0, le_rfl, by simp [hx_eq], by simp [hx_eq], ?_⟩
    have hIcc1 : Finset.Icc (-1 : ℤ) (((0 : ℕ) : ℤ) + 1) = {-1, 0, 1} := by decide
    have hIcc2 : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
    rw [hIcc1, hIcc2, hx_eq]
    have hc2 : cardinalCubic 0 1 2 0 = 0 := by rw [cardinalCubic_eq_piecewise]; norm_num
    have hsum1 : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), c k * cardinalCubic 0 1 k 0 =
        c (-1) * cardinalCubic 0 1 (-1) 0 + c 0 * cardinalCubic 0 1 0 0 +
          c 1 * cardinalCubic 0 1 1 0 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have hsum2 : ∑ r ∈ ({-1, 0, 1, 2} : Finset ℤ), c (0 + r) * cardinalCubic 0 1 (0 + r) 0 =
        c (-1) * cardinalCubic 0 1 (-1) 0 + c 0 * cardinalCubic 0 1 0 0 +
          c 1 * cardinalCubic 0 1 1 0 + c 2 * cardinalCubic 0 1 2 0 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [zero_add]
      ring
    rw [hsum1, hsum2, hc2, mul_zero, add_zero]
  · by_cases hx_top : x = (M : ℝ)
    · refine ⟨(M : ℤ) - 1, by omega, by push_cast; linarith, by push_cast; linarith, ?_⟩
      have hsub : Finset.Icc (((M : ℤ) - 1) + (-1)) (((M : ℤ) - 1) + 2) ⊆
          Finset.Icc (-1 : ℤ) ((M : ℤ) + 1) := by
        intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      rw [← Finset.sum_subset hsub]
      · symm
        refine Finset.sum_bij (s := Finset.Icc (-1 : ℤ) 2)
          (t := Finset.Icc (((M : ℤ) - 1) + (-1)) (((M : ℤ) - 1) + 2))
          (g := fun k ↦ c k * cardinalCubic 0 1 k x)
          (fun r _ ↦ ((M : ℤ) - 1) + r)
          (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - ((M : ℤ) - 1), by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        have hk_le : k ≤ (M : ℤ) - 3 := by omega
        have hzero : cardinalCubic 0 1 k x = 0 := by
          refine cardinalCubic_eq_zero_of_right_le zero_lt_one k ?_
          rw [hx_top]; push_cast
          linarith [show (k : ℝ) + 2 ≤ (M : ℝ) by exact_mod_cast (by omega : k + 2 ≤ (M : ℤ))]
        rw [hzero, mul_zero]
    · have hx_lt : x < (M : ℝ) := lt_of_le_of_ne hxM hx_top
      let m : ℤ := ⌊x⌋
      have hm_le : (m : ℝ) ≤ x := Int.floor_le x
      have hx_lt_m1 : x < (m + 1 : ℤ) := by push_cast; exact Int.lt_floor_add_one x
      have hm_ge : 0 ≤ m := Int.floor_nonneg.mpr hx0
      have hm_lt_M : m < (M : ℤ) := by exact_mod_cast (hm_le.trans_lt hx_lt)
      refine ⟨m, hm_ge, hm_le, hx_lt_m1.le, ?_⟩
      have hsub : Finset.Icc (m + (-1)) (m + 2) ⊆ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1) := by
        intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      rw [← Finset.sum_subset hsub]
      · symm
        refine Finset.sum_bij (s := Finset.Icc (-1 : ℤ) 2)
          (t := Finset.Icc (m + (-1)) (m + 2))
          (g := fun k ↦ c k * cardinalCubic 0 1 k x)
          (fun r _ ↦ m + r)
          (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - m, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        have hzero : cardinalCubic 0 1 k x = 0 := by
          by_cases hk_low : k ≤ m - 2
          · refine cardinalCubic_eq_zero_of_right_le zero_lt_one k ?_
            push_cast
            linarith [show (k : ℝ) + 2 ≤ (m : ℝ) by exact_mod_cast (by omega : k + 2 ≤ m)]
          · refine cardinalCubic_eq_zero_of_le_left zero_lt_one k ?_
            have hle_int : m + 1 ≤ k - 2 := by omega
            have hle_real : ((m + 1 : ℤ) : ℝ) ≤ ((k - 2 : ℤ) : ℝ) := Int.cast_le.mpr hle_int
            linarith
        rw [hzero, mul_zero]

private lemma sum_local_cardinalCubic_basis (m : ℤ) {x : ℝ}
    (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m + 1 : ℤ)) :
    let t := x - (m : ℝ)
    cardinalCubic 0 1 (m - 1) x = (1 - t) ^ 3 ∧
      cardinalCubic 0 1 m x = 4 - 6 * t ^ 2 + 3 * t ^ 3 ∧
      cardinalCubic 0 1 (m + 1) x = 1 + 3 * t + 3 * t ^ 2 - 3 * t ^ 3 ∧
      cardinalCubic 0 1 (m + 2) x = t ^ 3 := by
  intro t
  have ht0 : 0 ≤ t := sub_nonneg.mpr hlo
  have ht1 : t ≤ 1 := by dsimp [t]; push_cast at hhi; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cardinalCubic_eq_piecewise]
    have hu : (x - (0 + ((m - 1 : ℤ) : ℝ) * 1)) / 1 = t + 1 := by dsimp [t]; push_cast; ring
    dsimp only; rw [hu]
    rcases eq_or_lt_of_le ht1 with h1 | hlt1
    · rw [h1]; norm_num
    · simp [show ¬ (t + 1 < -2) by linarith, show ¬ (t + 1 < -1) by linarith,
        show ¬ (t + 1 < 0) by linarith, show ¬ (t + 1 < 1) by linarith,
        show t + 1 < 2 by linarith]; ring
  · rw [cardinalCubic_eq_piecewise]
    have hu : (x - (0 + (m : ℝ) * 1)) / 1 = t := by dsimp [t]; ring
    dsimp only; rw [hu]
    rcases eq_or_lt_of_le ht1 with h1 | hlt1
    · rw [h1]; norm_num
    · simp [show ¬ (t < -2) by linarith, show ¬ (t < -1) by linarith,
        show ¬ (t < 0) by linarith, hlt1]; ring
  · rw [cardinalCubic_eq_piecewise]
    have hu : (x - (0 + ((m + 1 : ℤ) : ℝ) * 1)) / 1 = t - 1 := by dsimp [t]; push_cast; ring
    dsimp only; rw [hu]
    rcases eq_or_lt_of_le ht1 with h1 | hlt1
    · rw [h1]; norm_num
    · simp [show ¬ (t - 1 < -2) by linarith, show ¬ (t - 1 < -1) by linarith,
        show t - 1 < 0 by linarith]; ring
  · rw [cardinalCubic_eq_piecewise]
    have hu : (x - (0 + ((m + 2 : ℤ) : ℝ) * 1)) / 1 = t - 2 := by dsimp [t]; push_cast; ring
    dsimp only; rw [hu]
    rcases eq_or_lt_of_le ht0 with h0 | hpos0
    · rw [← h0]; norm_num
    · rcases eq_or_lt_of_le ht1 with h1 | hlt1
      · rw [h1]; norm_num
      · simp [show ¬ (t - 2 < -2) by linarith, show t - 2 < -1 by linarith]

private lemma sum_Icc_neg_one_two (f : ℤ → ℝ) :
    ∑ r ∈ Finset.Icc (-1 : ℤ) 2, f r = f (-1) + f 0 + f 1 + f 2 := by
  have h : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
  rw [h]
  simp [add_assoc]

private lemma cardinalCubic_scale_sum_eq {a h : ℝ} (hh : 0 < h) (M : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc a (a + (M : ℝ) * h)) (c : ℤ → ℝ) (P : ℝ → ℝ)
    (hP : ∀ m : ℤ, ∀ x : ℝ, (m : ℝ) ≤ x → x ≤ (m + 1 : ℤ) →
      c (m - 1) * (1 - (x - (m : ℝ))) ^ 3 +
        c m * (4 - 6 * (x - (m : ℝ)) ^ 2 + 3 * (x - (m : ℝ)) ^ 3) +
        c (m + 1) * (1 + 3 * (x - (m : ℝ)) + 3 * (x - (m : ℝ)) ^ 2 - 3 * (x - (m : ℝ)) ^ 3) +
        c (m + 2) * (x - (m : ℝ)) ^ 3 = P x) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), c k * cardinalCubic a h k s =
      P ((s - a) / h) := by
  set x := (s - a) / h
  have hx : x ∈ Set.Icc (0 : ℝ) (M : ℝ) := by
    refine ⟨div_nonneg (sub_nonneg.mpr hs.1) hh.le, ?_⟩
    rw [div_le_iff₀ hh]; linarith [hs.2]
  have hshift : ∀ k : ℤ, cardinalCubic a h k s = cardinalCubic 0 1 k x := by
    intro k
    rw [cardinalCubic_affine a h k s, cardinalCubic_affine 0 1 k x]
    congr 1; simp only [x]; field_simp [hh.ne']; ring
  simp_rw [hshift]
  obtain ⟨m, _, hlo, hhi, hsum⟩ := sum_unitCubic_poly_span c M hx
  rw [hsum, sum_Icc_neg_one_two]
  obtain ⟨hb0, hb1, hb2, hb3⟩ := sum_local_cardinalCubic_basis m hlo hhi
  have hm1 : m + (-1 : ℤ) = m - 1 := by ring
  have hm0 : m + (0 : ℤ) = m := by ring
  rw [hm1, hm0, hb0, hb1, hb2, hb3]
  exact hP m x hlo hhi

/-- Exact representation of the constant $1$ on $[a, a + M h]$ ($h > 0$) in terms of standard
uniform cubic B-splines. -/
theorem sum_cardinalCubic_one {a h : ℝ} (hh : 0 < h) (M : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc a (a + (M : ℝ) * h)) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), (1 / 6 : ℝ) * cardinalCubic a h k s = 1 :=
  cardinalCubic_scale_sum_eq hh M hs (fun _ ↦ (1 / 6 : ℝ)) (fun _ ↦ 1) fun _ _ _ _ ↦ by ring

/-- Exact representation of the normalized linear monomial $(s - a) / h$ on $[a, a + M h]$
($h > 0$) in terms of standard uniform cubic B-splines. -/
theorem sum_cardinalCubic_id {a h : ℝ} (hh : 0 < h) (M : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc a (a + (M : ℝ) * h)) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), ((k : ℝ) / 6) * cardinalCubic a h k s =
      (s - a) / h :=
  cardinalCubic_scale_sum_eq hh M hs (fun k : ℤ ↦ (k : ℝ) / 6) (fun x ↦ x)
    fun _ _ _ _ ↦ by push_cast; ring

/-- Exact representation of the normalized quadratic monomial $((s - a) / h)^2$ on $[a, a + M h]$
($h > 0$) in terms of standard uniform cubic B-splines. -/
theorem sum_cardinalCubic_sq {a h : ℝ} (hh : 0 < h) (M : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc a (a + (M : ℝ) * h)) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        ((3 * (k : ℝ) ^ 2 - 1) / 18) * cardinalCubic a h k s =
      ((s - a) / h) ^ 2 :=
  cardinalCubic_scale_sum_eq hh M hs (fun k : ℤ ↦ (3 * (k : ℝ) ^ 2 - 1) / 18) (fun x ↦ x ^ 2)
    fun _ _ _ _ ↦ by push_cast; ring

/-- Exact representation of the normalized cubic monomial $((s - a) / h)^3$ on $[a, a + M h]$
($h > 0$) in terms of standard uniform cubic B-splines. -/
theorem sum_cardinalCubic_cube {a h : ℝ} (hh : 0 < h) (M : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc a (a + (M : ℝ) * h)) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        (((k : ℝ) ^ 3 - (k : ℝ)) / 6) * cardinalCubic a h k s =
      ((s - a) / h) ^ 3 :=
  cardinalCubic_scale_sum_eq hh M hs (fun k : ℤ ↦ ((k : ℝ) ^ 3 - (k : ℝ)) / 6) (fun x ↦ x ^ 3)
    fun _ _ _ _ ↦ by push_cast; ring

/-- Every polynomial $P \in \mathbb{R}[X]$ of degree $\le 3$ admits a representation on
$[a, a + M h]$ ($h > 0$) as $\sum_{k = -1}^{M + 1} Q(k)\,C_k(a, h, s)$ for a polynomial
$Q \in \mathbb{R}[X]$ of degree $\le 3$. -/
theorem exists_cardinalCubic_rep_of_natDegree_le_three {a h : ℝ} (hh : 0 < h) (M : ℕ)
    (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 3 ∧ ∀ s ∈ Set.Icc a (a + (M : ℝ) * h),
      ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), Q.eval (k : ℝ) * cardinalCubic a h k s =
        P.eval s := by
  let P0 : ℝ[X] := P.comp (C a + C h * X)
  have hP0_deg : P0.natDegree ≤ 3 :=
    (natDegree_comp_le).trans (by
      have hlin : (C a + C h * X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
      nlinarith)
  let α₀ := P0.coeff 0
  let α₁ := P0.coeff 1
  let α₂ := P0.coeff 2
  let α₃ := P0.coeff 3
  let Q : ℝ[X] :=
    C (α₀ / 6 - α₂ / 18) + C (α₁ / 6 - α₃ / 6) * X + C (α₂ / 6) * X ^ 2 + C (α₃ / 6) * X ^ 3
  refine ⟨Q, ?_, fun s hs ↦ ?_⟩
  · have hd0 : (C (α₀ / 6 - α₂ / 18) : ℝ[X]).natDegree ≤ 3 := by simp
    have hd1 : (C (α₁ / 6 - α₃ / 6) * X : ℝ[X]).natDegree ≤ 3 :=
      (natDegree_mul_le).trans (by simp)
    have hd2 : (C (α₂ / 6) * X ^ 2 : ℝ[X]).natDegree ≤ 3 :=
      (natDegree_mul_le).trans (by simp)
    have hd3 : (C (α₃ / 6) * X ^ 3 : ℝ[X]).natDegree ≤ 3 :=
      (natDegree_mul_le).trans (by simp)
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hd0 hd1)) hd2))
      hd3)
  · have hQ_eval : ∀ k : ℤ, Q.eval (k : ℝ) =
        α₀ * (1 / 6) + α₁ * ((k : ℝ) / 6) + α₂ * ((3 * (k : ℝ) ^ 2 - 1) / 18) +
          α₃ * (((k : ℝ) ^ 3 - (k : ℝ)) / 6) := by
      intro k; dsimp [Q]; simp; ring
    have hP_eval : P.eval s = P0.eval ((s - a) / h) := by
      dsimp [P0]; rw [eval_comp]; congr 1; simp; field_simp [hh.ne']; ring
    have hP0_expand : P0.eval ((s - a) / h) =
        α₀ + α₁ * ((s - a) / h) + α₂ * ((s - a) / h) ^ 2 + α₃ * ((s - a) / h) ^ 3 := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP0_deg)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, α₀, α₁, α₂, α₃]
      ring
    have hs0 : ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        (α₀ * (1 / 6)) * cardinalCubic a h k s = α₀ * 1 := by
      simp_rw [mul_assoc α₀]; rw [← Finset.mul_sum, sum_cardinalCubic_one hh M hs]
    have hs1 : ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        (α₁ * ((k : ℝ) / 6)) * cardinalCubic a h k s = α₁ * ((s - a) / h) := by
      simp_rw [mul_assoc α₁]; rw [← Finset.mul_sum, sum_cardinalCubic_id hh M hs]
    have hs2 : ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        (α₂ * ((3 * (k : ℝ) ^ 2 - 1) / 18)) * cardinalCubic a h k s =
          α₂ * ((s - a) / h) ^ 2 := by
      simp_rw [mul_assoc α₂]; rw [← Finset.mul_sum, sum_cardinalCubic_sq hh M hs]
    have hs3 : ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        (α₃ * (((k : ℝ) ^ 3 - (k : ℝ)) / 6)) * cardinalCubic a h k s =
          α₃ * ((s - a) / h) ^ 3 := by
      simp_rw [mul_assoc α₃]; rw [← Finset.mul_sum, sum_cardinalCubic_cube hh M hs]
    simp_rw [hQ_eval, add_mul, Finset.sum_add_distrib]
    rw [hs0, hs1, hs2, hs3, hP_eval, hP0_expand]
    ring

end BSpline
