module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Combination

/-!
# McCormick Envelopes, Convex-Hull Exactness, and Unit-Symmetric Perspective Projections

Foundational theory of McCormick convex/concave envelopes for continuous bilinear products
`w = x * y` on compact rectangles `[xL, xU] × [yL, yU]`, the Al-Khayyal--Falk convex-hull theorem,
and the unit-by-symmetric specialization `[0, 1] × [-K, K]` with exact perspective projection and
factor recovery.

## Main definitions

- `PaperLib.Optimization.mccormickLower`, `PaperLib.Optimization.mccormickUpper`: convex
  underestimator and concave overestimator of `x * y` on `[xL, xU] × [yL, yU]`.
- `PaperLib.Optimization.IsMcCormickEnv`: box and four affine McCormick envelope inequalities.
- `PaperLib.Optimization.bilinearGraph`, `PaperLib.Optimization.mccormickPolytope`: restricted
  bilinear surface patch and 3D McCormick polytope in `ℝ × ℝ × ℝ`.
- `PaperLib.Optimization.IsUnitSymMcCormick`, `PaperLib.Optimization.IsVecUnitSymMcCormick`:
  scalar and coordinatewise unit-by-symmetric `[0, 1] × [-K, K]` McCormick systems.
- `PaperLib.Optimization.perspectiveRecover`, `PaperLib.Optimization.vecPerspectiveRecover`:
  scalar and coordinatewise perspective factor-recovery maps (`0` at `x = 0`, `w / x` otherwise).

## Main results

- **Soundness, boundary exactness, and midpoint gaps**:
  `PaperLib.Optimization.isMcCormickEnv_iff_bounds`, `PaperLib.Optimization.mccormickLower_le_mul`,
  `PaperLib.Optimization.mul_le_mccormickUpper`,
  `PaperLib.Optimization.mccormickLower_le_mccormickUpper`,
  `PaperLib.Optimization.isMcCormickEnv_mul`,
  `PaperLib.Optimization.bilinearGraph_subset_mccormickPolytope`,
  `PaperLib.Optimization.eq_mul_of_isMcCormickEnv_of_eq_left`,
  `PaperLib.Optimization.eq_mul_of_isMcCormickEnv_of_eq_right`,
  `PaperLib.Optimization.isMcCormickEnv_iff_eq_mul_of_eq_left`,
  `PaperLib.Optimization.isMcCormickEnv_iff_eq_mul_of_eq_right`,
  `PaperLib.Optimization.mul_sub_mccormickLower_le`,
  `PaperLib.Optimization.mccormickUpper_sub_mul_le`,
  `PaperLib.Optimization.mccormickUpper_sub_mccormickLower_le`,
  `PaperLib.Optimization.mul_sub_mccormickLower_midpoint`,
  `PaperLib.Optimization.mccormickUpper_sub_mul_midpoint`,
  `PaperLib.Optimization.mccormickUpper_sub_mccormickLower_midpoint`,
  `PaperLib.Optimization.isGreatest_mul_sub_mccormickLower`,
  `PaperLib.Optimization.isGreatest_mccormickUpper_sub_mul`,
  `PaperLib.Optimization.isGreatest_mccormickUpper_sub_mccormickLower`.
- **Polyhedral geometry and convex-hull theorem**:
  `PaperLib.Optimization.mccormickPolytope_nonempty_iff`,
  `PaperLib.Optimization.convex_mccormickPolytope`,
  `PaperLib.Optimization.isClosed_mccormickPolytope`,
  `PaperLib.Optimization.isCompact_mccormickPolytope`,
  `PaperLib.Optimization.convexHull_bilinearGraph_eq_mccormickPolytope`.
- **Unit-symmetric perspective projection and fiber structure**:
  `PaperLib.Optimization.isUnitSymMcCormick_iff_isMcCormickEnv`,
  `PaperLib.Optimization.mem_Icc_of_isUnitSymMcCormick`,
  `PaperLib.Optimization.perspectiveRecover_mem_Icc`,
  `PaperLib.Optimization.mul_perspectiveRecover`,
  `PaperLib.Optimization.isUnitSymMcCormick_perspectiveRecover`,
  `PaperLib.Optimization.exists_isUnitSymMcCormick_iff`,
  `PaperLib.Optimization.exists_eq_mul_mem_Icc_iff`,
  `PaperLib.Optimization.exists_isUnitSymMcCormick_iff_exists_eq_mul`,
  `PaperLib.Optimization.smul_vecPerspectiveRecover`,
  `PaperLib.Optimization.exists_isVecUnitSymMcCormick_iff`,
  `PaperLib.Optimization.exists_isVecUnitSymMcCormick_iff_exists_eq_smul`,
  `PaperLib.Optimization.exists_isUnitSymMcCormick_mul_ne`.

## References

- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs:
  Part I -- Convex underestimating problems*, Mathematical Programming (1976),
  DOI: 10.1007/bf01580665.
- F. A. Al-Khayyal and J. E. Falk, *Jointly Constrained Biconvex Programming*,
  Mathematics of Operations Research 8(2) (1983), DOI: 10.1287/moor.8.2.273.
- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete
  and Continuous Nonconvex Problems*, Springer (1999), DOI: 10.1007/978-1-4757-4388-3.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer (2002), DOI: 10.1007/978-1-4757-3532-1.
* Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu, Chaoyue Zhao, *A Distributionally Robust
  Optimization Framework for Stochastic Assessment of Power System Flexibility in Economic
  Dispatch*, arXiv:2407.14947 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Continuous Box McCormick Envelopes, Soundness, and Boundary Exactness -/

section ContinuousEnvelope

/-- The McCormick convex underestimator of `x * y` on `[xL, xU] × [yL, yU]`, given by
`max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)`. -/
def mccormickLower (xL xU yL yU x y : ℝ) : ℝ :=
  max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)

lemma mccormickLower_def (xL xU yL yU x y : ℝ) :
    mccormickLower xL xU yL yU x y =
      max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU) := by rfl

@[grind =]
lemma mccormickLower_apply (xL xU yL yU x y : ℝ) :
    mccormickLower xL xU yL yU x y =
      max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU) := by rfl

/-- The McCormick concave overestimator of `x * y` on `[xL, xU] × [yL, yU]`, given by
`min (yU * x + xL * y - xL * yU) (yL * x + xU * y - xU * yL)`. -/
def mccormickUpper (xL xU yL yU x y : ℝ) : ℝ :=
  min (yU * x + xL * y - xL * yU) (yL * x + xU * y - xU * yL)

lemma mccormickUpper_def (xL xU yL yU x y : ℝ) :
    mccormickUpper xL xU yL yU x y =
      min (yU * x + xL * y - xL * yU) (yL * x + xU * y - xU * yL) := by rfl

@[grind =]
lemma mccormickUpper_apply (xL xU yL yU x y : ℝ) :
    mccormickUpper xL xU yL yU x y =
      min (yU * x + xL * y - xL * yU) (yL * x + xU * y - xU * yL) := by rfl

/-- Factor-swap symmetry of `mccormickLower`. -/
theorem mccormickLower_swap (xL xU yL yU x y : ℝ) :
    mccormickLower xL xU yL yU x y = mccormickLower yL yU xL xU y x := by
  simp only [mccormickLower_apply]
  congr 1 <;> ring

/-- Factor-swap symmetry of `mccormickUpper`. -/
theorem mccormickUpper_swap (xL xU yL yU x y : ℝ) :
    mccormickUpper xL xU yL yU x y = mccormickUpper yL yU xL xU y x := by
  simp only [mccormickUpper_apply, min_comm]
  congr 1 <;> ring

/-- Predicate asserting that `(x, y, w)` satisfies the box bounds `x ∈ [xL, xU]`, `y ∈ [yL, yU]`
and all four McCormick affine product inequalities for `w ≈ x * y`. -/
def IsMcCormickEnv (xL xU yL yU x y w : ℝ) : Prop :=
  xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
    yL * x + xL * y - xL * yL ≤ w ∧
    yU * x + xU * y - xU * yU ≤ w ∧
    w ≤ yU * x + xL * y - xL * yU ∧
    w ≤ yL * x + xU * y - xU * yL

lemma isMcCormickEnv_def (xL xU yL yU x y w : ℝ) :
    IsMcCormickEnv xL xU yL yU x y w =
      (xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
        yL * x + xL * y - xL * yL ≤ w ∧
        yU * x + xU * y - xU * yU ≤ w ∧
        w ≤ yU * x + xL * y - xL * yU ∧
        w ≤ yL * x + xU * y - xU * yL) := by rfl

@[grind =]
lemma isMcCormickEnv_iff {xL xU yL yU x y w : ℝ} :
    IsMcCormickEnv xL xU yL yU x y w ↔
      xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
        yL * x + xL * y - xL * yL ≤ w ∧
        yU * x + xU * y - xU * yU ≤ w ∧
        w ≤ yU * x + xL * y - xL * yU ∧
        w ≤ yL * x + xU * y - xU * yL := Iff.rfl

/-- `IsMcCormickEnv` is equivalent to box membership together with sandwiching `w` between
`mccormickLower` and `mccormickUpper`. -/
theorem isMcCormickEnv_iff_bounds {xL xU yL yU x y w : ℝ} :
    IsMcCormickEnv xL xU yL yU x y w ↔
      xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
        mccormickLower xL xU yL yU x y ≤ w ∧ w ≤ mccormickUpper xL xU yL yU x y := by
  simp only [isMcCormickEnv_iff, mccormickLower_apply, mccormickUpper_apply, max_le_iff,
    le_min_iff, and_assoc]

/-- Factor-swap symmetry of `IsMcCormickEnv`. -/
theorem isMcCormickEnv_swap {xL xU yL yU x y w : ℝ} :
    IsMcCormickEnv xL xU yL yU x y w ↔ IsMcCormickEnv yL yU xL xU y x w := by
  rw [isMcCormickEnv_iff_bounds, isMcCormickEnv_iff_bounds, mccormickLower_swap,
    mccormickUpper_swap]
  tauto

/-- The restricted bilinear graph `{(x, y, w) ∈ ℝ³ | x ∈ [xL, xU], y ∈ [yL, yU], w = x * y}`. -/
def bilinearGraph (xL xU yL yU : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | xL ≤ p.1 ∧ p.1 ≤ xU ∧ yL ≤ p.2.1 ∧ p.2.1 ≤ yU ∧ p.2.2 = p.1 * p.2.1}

lemma bilinearGraph_def (xL xU yL yU : ℝ) :
    bilinearGraph xL xU yL yU =
      {p | xL ≤ p.1 ∧ p.1 ≤ xU ∧ yL ≤ p.2.1 ∧ p.2.1 ≤ yU ∧ p.2.2 = p.1 * p.2.1} := by rfl

@[grind =]
lemma mem_bilinearGraph_iff {xL xU yL yU : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ bilinearGraph xL xU yL yU ↔
      xL ≤ p.1 ∧ p.1 ≤ xU ∧ yL ≤ p.2.1 ∧ p.2.1 ≤ yU ∧ p.2.2 = p.1 * p.2.1 := Iff.rfl

/-- The McCormick polytope `{(x, y, w) ∈ ℝ³ | IsMcCormickEnv xL xU yL yU x y w}`. -/
def mccormickPolytope (xL xU yL yU : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | IsMcCormickEnv xL xU yL yU p.1 p.2.1 p.2.2}

lemma mccormickPolytope_def (xL xU yL yU : ℝ) :
    mccormickPolytope xL xU yL yU =
      {p | IsMcCormickEnv xL xU yL yU p.1 p.2.1 p.2.2} := by rfl

@[simp, grind =]
lemma mem_mccormickPolytope_iff {xL xU yL yU : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ mccormickPolytope xL xU yL yU ↔ IsMcCormickEnv xL xU yL yU p.1 p.2.1 p.2.2 := Iff.rfl

/-- Soundness of the McCormick convex underestimator: `mccormickLower xL xU yL yU x y ≤ x * y`
for all `(x, y) ∈ [xL, xU] × [yL, yU]`. -/
theorem mccormickLower_le_mul {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickLower xL xU yL yU x y ≤ x * y := by
  rw [mccormickLower_apply, max_le_iff]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Soundness of the McCormick concave overestimator: `x * y ≤ mccormickUpper xL xU yL yU x y`
for all `(x, y) ∈ [xL, xU] × [yL, yU]`. -/
theorem mul_le_mccormickUpper {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    x * y ≤ mccormickUpper xL xU yL yU x y := by
  rw [mccormickUpper_apply, le_min_iff]
  exact ⟨by nlinarith, by nlinarith⟩

/-- On `[xL, xU] × [yL, yU]`, the McCormick lower envelope never exceeds the upper envelope. -/
theorem mccormickLower_le_mccormickUpper {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickLower xL xU yL yU x y ≤ mccormickUpper xL xU yL yU x y :=
  (mccormickLower_le_mul hxL hxU hyL hyU).trans (mul_le_mccormickUpper hxL hxU hyL hyU)

/-- Every exact bilinear product `w = x * y` on `[xL, xU] × [yL, yU]` satisfies `IsMcCormickEnv`. -/
theorem isMcCormickEnv_mul {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    IsMcCormickEnv xL xU yL yU x y (x * y) :=
  isMcCormickEnv_iff_bounds.mpr ⟨hxL, hxU, hyL, hyU,
    mccormickLower_le_mul hxL hxU hyL hyU, mul_le_mccormickUpper hxL hxU hyL hyU⟩

/-- The restricted bilinear graph over `[xL, xU] × [yL, yU]` is contained in the McCormick
polytope. -/
theorem bilinearGraph_subset_mccormickPolytope (xL xU yL yU : ℝ) :
    bilinearGraph xL xU yL yU ⊆ mccormickPolytope xL xU yL yU := by
  rintro ⟨x, y, w⟩ h
  simp only [mem_bilinearGraph_iff] at h
  rcases h with ⟨hxL, hxU, hyL, hyU, rfl⟩
  exact isMcCormickEnv_mul hxL hxU hyL hyU

/-- Boundary exactness on the vertical edges `x = xL` and `x = xU`: any point of the McCormick
envelope with `x = xL ∨ x = xU` satisfies `w = x * y`. -/
theorem eq_mul_of_isMcCormickEnv_of_eq_left {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickEnv xL xU yL yU x y w) (hx : x = xL ∨ x = xU) :
    w = x * y := by
  rcases h with ⟨_, _, _, _, hL1, hL2, hU1, hU2⟩
  rcases hx with rfl | rfl <;> linarith

/-- Boundary exactness on the horizontal edges `y = yL` and `y = yU`: any point of the McCormick
envelope with `y = yL ∨ y = yU` satisfies `w = x * y`. -/
theorem eq_mul_of_isMcCormickEnv_of_eq_right {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickEnv xL xU yL yU x y w) (hy : y = yL ∨ y = yU) :
    w = x * y := by
  rcases h with ⟨_, _, _, _, hL1, hL2, hU1, hU2⟩
  rcases hy with rfl | rfl <;> linarith

/-- Exact equivalence characterization of `IsMcCormickEnv` when `x = xL ∨ x = xU`. -/
theorem isMcCormickEnv_iff_eq_mul_of_eq_left {xL xU yL yU x y w : ℝ}
    (hx : x = xL ∨ x = xU) :
    IsMcCormickEnv xL xU yL yU x y w ↔
      xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧ w = x * y := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, eq_mul_of_isMcCormickEnv_of_eq_left h hx⟩, ?_⟩
  rintro ⟨hxL, hxU, hyL, hyU, rfl⟩
  exact isMcCormickEnv_mul hxL hxU hyL hyU

/-- Exact equivalence characterization of `IsMcCormickEnv` when `y = yL ∨ y = yU`. -/
theorem isMcCormickEnv_iff_eq_mul_of_eq_right {xL xU yL yU x y w : ℝ}
    (hy : y = yL ∨ y = yU) :
    IsMcCormickEnv xL xU yL yU x y w ↔
      xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧ w = x * y := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, eq_mul_of_isMcCormickEnv_of_eq_right h hy⟩, ?_⟩
  rintro ⟨hxL, hxU, hyL, hyU, rfl⟩
  exact isMcCormickEnv_mul hxL hxU hyL hyU

private lemma interval_prod_le_sq_div_four (a b t : ℝ) :
    (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
  have hsq : 0 ≤ (t - (a + b) / 2) ^ 2 := sq_nonneg _
  linarith

private lemma le_of_sq_le_sq_of_nonneg {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) :
    u ≤ v := by
  by_contra! hlt
  have hpos : 0 < u - v := sub_pos.mpr hlt
  have hsum : 0 < u + v := by linarith
  nlinarith [mul_pos hpos hsum]

/-- Uniform underestimation gap bound: on `[xL, xU] × [yL, yU]`, the error
`x * y - mccormickLower xL xU yL yU x y` is at most `(xU - xL) * (yU - yL) / 4`. -/
theorem mul_sub_mccormickLower_le {xL xU yL yU x y : ℝ}
    (hx : x ∈ Set.Icc xL xU) (hy : y ∈ Set.Icc yL yU) :
    x * y - mccormickLower xL xU yL yU x y ≤ (xU - xL) * (yU - yL) / 4 := by
  have he_nonneg : 0 ≤ x * y - mccormickLower xL xU yL yU x y :=
    sub_nonneg.mpr (mccormickLower_le_mul hx.1 hx.2 hy.1 hy.2)
  have h1 : x * y - mccormickLower xL xU yL yU x y ≤ (x - xL) * (y - yL) := by
    have hle : yL * x + xL * y - xL * yL ≤ mccormickLower xL xU yL yU x y := le_max_left _ _
    linarith
  have h2 : x * y - mccormickLower xL xU yL yU x y ≤ (xU - x) * (yU - y) := by
    have hle : yU * x + xU * y - xU * yU ≤ mccormickLower xL xU yL yU x y := le_max_right _ _
    linarith
  have hprod : (x * y - mccormickLower xL xU yL yU x y) ^ 2 ≤
      ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) := by
    calc (x * y - mccormickLower xL xU yL yU x y) ^ 2
        ≤ ((x - xL) * (y - yL)) * ((xU - x) * (yU - y)) := by
          simpa only [sq] using mul_le_mul h1 h2 he_nonneg
            (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1))
      _ = ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) := by ring
  have hbox : ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) ≤
      ((xU - xL) * (yU - yL) / 4) ^ 2 := by
    calc ((x - xL) * (xU - x)) * ((y - yL) * (yU - y))
        ≤ ((xU - xL) ^ 2 / 4) * ((yU - yL) ^ 2 / 4) :=
          mul_le_mul (interval_prod_le_sq_div_four xL xU x) (interval_prod_le_sq_div_four yL yU y)
            (mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)) (by positivity)
      _ = ((xU - xL) * (yU - yL) / 4) ^ 2 := by ring
  refine le_of_sq_le_sq_of_nonneg ?_ (hprod.trans hbox)
  exact div_nonneg (mul_nonneg (by linarith [hx.1, hx.2]) (by linarith [hy.1, hy.2])) (by norm_num)

/-- Uniform overestimation gap bound: on `[xL, xU] × [yL, yU]`, the error
`mccormickUpper xL xU yL yU x y - x * y` is at most `(xU - xL) * (yU - yL) / 4`. -/
theorem mccormickUpper_sub_mul_le {xL xU yL yU x y : ℝ}
    (hx : x ∈ Set.Icc xL xU) (hy : y ∈ Set.Icc yL yU) :
    mccormickUpper xL xU yL yU x y - x * y ≤ (xU - xL) * (yU - yL) / 4 := by
  have he_nonneg : 0 ≤ mccormickUpper xL xU yL yU x y - x * y :=
    sub_nonneg.mpr (mul_le_mccormickUpper hx.1 hx.2 hy.1 hy.2)
  have h1 : mccormickUpper xL xU yL yU x y - x * y ≤ (x - xL) * (yU - y) := by
    have hle : mccormickUpper xL xU yL yU x y ≤ yU * x + xL * y - xL * yU := min_le_left _ _
    linarith
  have h2 : mccormickUpper xL xU yL yU x y - x * y ≤ (xU - x) * (y - yL) := by
    have hle : mccormickUpper xL xU yL yU x y ≤ yL * x + xU * y - xU * yL := min_le_right _ _
    linarith
  have hprod : (mccormickUpper xL xU yL yU x y - x * y) ^ 2 ≤
      ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) := by
    calc (mccormickUpper xL xU yL yU x y - x * y) ^ 2
        ≤ ((x - xL) * (yU - y)) * ((xU - x) * (y - yL)) := by
          simpa only [sq] using mul_le_mul h1 h2 he_nonneg
            (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.2))
      _ = ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) := by ring
  have hbox : ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) ≤
      ((xU - xL) * (yU - yL) / 4) ^ 2 := by
    calc ((x - xL) * (xU - x)) * ((y - yL) * (yU - y))
        ≤ ((xU - xL) ^ 2 / 4) * ((yU - yL) ^ 2 / 4) :=
          mul_le_mul (interval_prod_le_sq_div_four xL xU x) (interval_prod_le_sq_div_four yL yU y)
            (mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)) (by positivity)
      _ = ((xU - xL) * (yU - yL) / 4) ^ 2 := by ring
  refine le_of_sq_le_sq_of_nonneg ?_ (hprod.trans hbox)
  exact div_nonneg (mul_nonneg (by linarith [hx.1, hx.2]) (by linarith [hy.1, hy.2])) (by norm_num)

/-- Uniform envelope width bound: on `[xL, xU] × [yL, yU]`, the total envelope width
`mccormickUpper xL xU yL yU x y - mccormickLower xL xU yL yU x y` is at most
`(xU - xL) * (yU - yL) / 2`. -/
theorem mccormickUpper_sub_mccormickLower_le {xL xU yL yU x y : ℝ}
    (hx : x ∈ Set.Icc xL xU) (hy : y ∈ Set.Icc yL yU) :
    mccormickUpper xL xU yL yU x y - mccormickLower xL xU yL yU x y ≤
      (xU - xL) * (yU - yL) / 2 := by
  linarith [mul_sub_mccormickLower_le hx hy, mccormickUpper_sub_mul_le hx hy]

/-- At the box midpoint `((xL + xU) / 2, (yL + yU) / 2)`, the underestimation error equals
`(xU - xL) * (yU - yL) / 4`. -/
theorem mul_sub_mccormickLower_midpoint (xL xU yL yU : ℝ) :
    (xL + xU) / 2 * ((yL + yU) / 2) -
        mccormickLower xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) =
      (xU - xL) * (yU - yL) / 4 := by
  have hEq : yU * ((xL + xU) / 2) + xU * ((yL + yU) / 2) - xU * yU =
      yL * ((xL + xU) / 2) + xL * ((yL + yU) / 2) - xL * yL := by ring
  rw [mccormickLower_apply, hEq, max_self]
  ring

/-- At the box midpoint `((xL + xU) / 2, (yL + yU) / 2)`, the overestimation error equals
`(xU - xL) * (yU - yL) / 4`. -/
theorem mccormickUpper_sub_mul_midpoint (xL xU yL yU : ℝ) :
    mccormickUpper xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) -
        (xL + xU) / 2 * ((yL + yU) / 2) =
      (xU - xL) * (yU - yL) / 4 := by
  have hEq : yL * ((xL + xU) / 2) + xU * ((yL + yU) / 2) - xU * yL =
      yU * ((xL + xU) / 2) + xL * ((yL + yU) / 2) - xL * yU := by ring
  rw [mccormickUpper_apply, hEq, min_self]
  ring

/-- At the box midpoint `((xL + xU) / 2, (yL + yU) / 2)`, the total envelope width equals
`(xU - xL) * (yU - yL) / 2`. -/
theorem mccormickUpper_sub_mccormickLower_midpoint (xL xU yL yU : ℝ) :
    mccormickUpper xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) -
        mccormickLower xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) =
      (xU - xL) * (yU - yL) / 2 := by
  linarith [mul_sub_mccormickLower_midpoint xL xU yL yU,
    mccormickUpper_sub_mul_midpoint xL xU yL yU]

/-- When `xL ≤ xU` and `yL ≤ yU`, the maximum underestimation gap over
`[xL, xU] × [yL, yU]` is `(xU - xL) * (yU - yL) / 4`, attained at the midpoint. -/
theorem isGreatest_mul_sub_mccormickLower {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    IsGreatest ((fun p : ℝ × ℝ ↦ p.1 * p.2 - mccormickLower xL xU yL yU p.1 p.2) ''
      (Set.Icc xL xU ×ˢ Set.Icc yL yU)) ((xU - xL) * (yU - yL) / 4) := by
  refine ⟨⟨((xL + xU) / 2, (yL + yU) / 2),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    mul_sub_mccormickLower_midpoint xL xU yL yU⟩, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx_mem, hy_mem⟩, rfl⟩
  exact mul_sub_mccormickLower_le hx_mem hy_mem

/-- When `xL ≤ xU` and `yL ≤ yU`, the maximum overestimation gap over
`[xL, xU] × [yL, yU]` is `(xU - xL) * (yU - yL) / 4`, attained at the midpoint. -/
theorem isGreatest_mccormickUpper_sub_mul {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    IsGreatest ((fun p : ℝ × ℝ ↦ mccormickUpper xL xU yL yU p.1 p.2 - p.1 * p.2) ''
      (Set.Icc xL xU ×ˢ Set.Icc yL yU)) ((xU - xL) * (yU - yL) / 4) := by
  refine ⟨⟨((xL + xU) / 2, (yL + yU) / 2),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    mccormickUpper_sub_mul_midpoint xL xU yL yU⟩, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx_mem, hy_mem⟩, rfl⟩
  exact mccormickUpper_sub_mul_le hx_mem hy_mem

/-- When `xL ≤ xU` and `yL ≤ yU`, the maximum total envelope width over
`[xL, xU] × [yL, yU]` is `(xU - xL) * (yU - yL) / 2`, attained at the midpoint. -/
theorem isGreatest_mccormickUpper_sub_mccormickLower {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) :
    IsGreatest ((fun p : ℝ × ℝ ↦
        mccormickUpper xL xU yL yU p.1 p.2 - mccormickLower xL xU yL yU p.1 p.2) ''
      (Set.Icc xL xU ×ˢ Set.Icc yL yU)) ((xU - xL) * (yU - yL) / 2) := by
  refine ⟨⟨((xL + xU) / 2, (yL + yU) / 2),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    mccormickUpper_sub_mccormickLower_midpoint xL xU yL yU⟩, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx_mem, hy_mem⟩, rfl⟩
  exact mccormickUpper_sub_mccormickLower_le hx_mem hy_mem

end ContinuousEnvelope

/-! ### 2. Polyhedral Geometry and the Al-Khayyal--Falk Convex-Hull Theorem -/

section ConvexHullTheorem

/-- The McCormick polytope `mccormickPolytope xL xU yL yU` is nonempty if and only if
`xL ≤ xU ∧ yL ≤ yU`. -/
theorem mccormickPolytope_nonempty_iff {xL xU yL yU : ℝ} :
    (mccormickPolytope xL xU yL yU).Nonempty ↔ xL ≤ xU ∧ yL ≤ yU := by
  refine ⟨fun ⟨⟨x, y, _⟩, h⟩ ↦ ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2.1⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  exact ⟨(xL, yL, xL * yL), isMcCormickEnv_mul le_rfl hx le_rfl hy⟩

/-- The McCormick polytope `mccormickPolytope xL xU yL yU` is convex in `ℝ × ℝ × ℝ`. -/
theorem convex_mccormickPolytope (xL xU yL yU : ℝ) :
    Convex ℝ (mccormickPolytope xL xU yL yU) := by
  rintro ⟨x₁, y₁, w₁⟩ h₁ ⟨x₂, y₂, w₂⟩ h₂ a b ha hb hab
  simp only [mem_mccormickPolytope_iff, isMcCormickEnv_iff] at h₁ h₂
  rcases h₁ with ⟨hxL₁, hxU₁, hyL₁, hyU₁, hL1₁, hL2₁, hU1₁, hU2₁⟩
  rcases h₂ with ⟨hxL₂, hxU₂, hyL₂, hyU₂, hL1₂, hL2₂, hU1₂, hU2₂⟩
  simp only [mem_mccormickPolytope_iff, isMcCormickEnv_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hxL₁ ha, mul_le_mul_of_nonneg_left hxL₂ hb,
      show a * xL + b * xL = xL by linear_combination xL * hab]
  · linarith [mul_le_mul_of_nonneg_left hxU₁ ha, mul_le_mul_of_nonneg_left hxU₂ hb,
      show a * xU + b * xU = xU by linear_combination xU * hab]
  · linarith [mul_le_mul_of_nonneg_left hyL₁ ha, mul_le_mul_of_nonneg_left hyL₂ hb,
      show a * yL + b * yL = yL by linear_combination yL * hab]
  · linarith [mul_le_mul_of_nonneg_left hyU₁ ha, mul_le_mul_of_nonneg_left hyU₂ hb,
      show a * yU + b * yU = yU by linear_combination yU * hab]
  · linarith [mul_le_mul_of_nonneg_left hL1₁ ha, mul_le_mul_of_nonneg_left hL1₂ hb,
      show a * (xL * yL) + b * (xL * yL) = xL * yL by linear_combination xL * yL * hab]
  · linarith [mul_le_mul_of_nonneg_left hL2₁ ha, mul_le_mul_of_nonneg_left hL2₂ hb,
      show a * (xU * yU) + b * (xU * yU) = xU * yU by linear_combination xU * yU * hab]
  · linarith [mul_le_mul_of_nonneg_left hU1₁ ha, mul_le_mul_of_nonneg_left hU1₂ hb,
      show a * (xL * yU) + b * (xL * yU) = xL * yU by linear_combination xL * yU * hab]
  · linarith [mul_le_mul_of_nonneg_left hU2₁ ha, mul_le_mul_of_nonneg_left hU2₂ hb,
      show a * (xU * yL) + b * (xU * yL) = xU * yL by linear_combination xU * yL * hab]

/-- The McCormick polytope `mccormickPolytope xL xU yL yU` is closed in `ℝ × ℝ × ℝ`. -/
theorem isClosed_mccormickPolytope (xL xU yL yU : ℝ) :
    IsClosed (mccormickPolytope xL xU yL yU) := by
  have cx : Continuous fun p : ℝ × ℝ × ℝ ↦ p.1 := continuous_fst
  have cy : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.1 := continuous_fst.comp continuous_snd
  have cw : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hEq : mccormickPolytope xL xU yL yU =
      {p | xL ≤ p.1} ∩ ({p | p.1 ≤ xU} ∩ ({p | yL ≤ p.2.1} ∩ ({p | p.2.1 ≤ yU} ∩
        ({p | yL * p.1 + xL * p.2.1 - xL * yL ≤ p.2.2} ∩
          ({p | yU * p.1 + xU * p.2.1 - xU * yU ≤ p.2.2} ∩
            ({p | p.2.2 ≤ yU * p.1 + xL * p.2.1 - xL * yU} ∩
              {p | p.2.2 ≤ yL * p.1 + xU * p.2.1 - xU * yL})))))) := by
    ext p; simp [mccormickPolytope_def, isMcCormickEnv_iff]
  rw [hEq]
  refine (isClosed_le continuous_const cx).inter <|
    (isClosed_le cx continuous_const).inter <|
    (isClosed_le continuous_const cy).inter <|
    (isClosed_le cy continuous_const).inter <|
    (isClosed_le (by fun_prop) cw).inter <|
    (isClosed_le (by fun_prop) cw).inter <|
    (isClosed_le cw (by fun_prop)).inter (isClosed_le cw (by fun_prop))

/-- The McCormick polytope `mccormickPolytope xL xU yL yU` is compact in `ℝ × ℝ × ℝ`. -/
theorem isCompact_mccormickPolytope (xL xU yL yU : ℝ) :
    IsCompact (mccormickPolytope xL xU yL yU) := by
  let Mx : ℝ := max |xL| |xU|
  let My : ℝ := max |yL| |yU|
  let Mw : ℝ := (|yL| + |yU|) * Mx + |xL| * My + |xL| * (|yL| + |yU|)
  have hbox : IsCompact (Set.Icc xL xU ×ˢ (Set.Icc yL yU ×ˢ Set.Icc (-Mw) Mw)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_mccormickPolytope xL xU yL yU) ?_
  rintro ⟨x, y, w⟩ hmem
  rw [mem_mccormickPolytope_iff, isMcCormickEnv_iff] at hmem
  rcases hmem with ⟨hxL, hxU, hyL, hyU, hL1, _, hU1, _⟩
  have hx_abs : |x| ≤ Mx := abs_le.mpr ⟨by
    linarith [neg_abs_le xL, le_max_left |xL| |xU|], by
    linarith [le_abs_self xU, le_max_right |xL| |xU|]⟩
  have hy_abs : |y| ≤ My := abs_le.mpr ⟨by
    linarith [neg_abs_le yL, le_max_left |yL| |yU|], by
    linarith [le_abs_self yU, le_max_right |yL| |yU|]⟩
  have h_xLy : |xL * y| ≤ |xL| * My := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_abs (abs_nonneg xL)
  refine ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩, ?_, ?_⟩
  · have h_yLx : |yL * x| ≤ |yL| * Mx := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx_abs (abs_nonneg yL)
    have hMw : |yL| * Mx + |xL| * My + |xL| * |yL| ≤ Mw := by
      dsimp [Mw]; nlinarith [abs_nonneg yU, abs_nonneg xL, le_max_left |xL| |xU|]
    linarith [neg_abs_le (yL * x), neg_abs_le (xL * y), le_abs_self (xL * yL), abs_mul xL yL]
  · have h_yUx : |yU * x| ≤ |yU| * Mx := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx_abs (abs_nonneg yU)
    have hMw : |yU| * Mx + |xL| * My + |xL| * |yU| ≤ Mw := by
      dsimp [Mw]; nlinarith [abs_nonneg yL, abs_nonneg xL, le_max_left |xL| |xU|]
    linarith [le_abs_self (yU * x), le_abs_self (xL * y), neg_abs_le (xL * yU), abs_mul xL yU]

/-- **Al-Khayyal--Falk Convex-Hull Theorem**: whenever `xL ≤ xU` and `yL ≤ yU`, the convex hull of
the restricted bilinear graph over `[xL, xU] × [yL, yU]` equals the McCormick polytope. -/
theorem convexHull_bilinearGraph_eq_mccormickPolytope {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) :
    convexHull ℝ (bilinearGraph xL xU yL yU) = mccormickPolytope xL xU yL yU := by
  refine Set.Subset.antisymm
    (convexHull_min (bilinearGraph_subset_mccormickPolytope xL xU yL yU)
      (convex_mccormickPolytope xL xU yL yU)) ?_
  rintro ⟨x, y, w⟩ hmem
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · have hx_eq : x = xL := le_antisymm hmem.2.1 hmem.1
    have hw_eq : w = x * y := eq_mul_of_isMcCormickEnv_of_eq_left hmem (Or.inl hx_eq)
    exact subset_convexHull ℝ _ ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hw_eq⟩
  rcases eq_or_lt_of_le hy with rfl | hy_lt
  · have hy_eq : y = yL := le_antisymm hmem.2.2.2.1 hmem.2.2.1
    have hw_eq : w = x * y := eq_mul_of_isMcCormickEnv_of_eq_right hmem (Or.inl hy_eq)
    exact subset_convexHull ℝ _ ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hw_eq⟩
  let D : ℝ := (xU - xL) * (yU - yL)
  have hD : 0 < D := mul_pos (sub_pos.mpr hx_lt) (sub_pos.mpr hy_lt)
  have hD_ne : D ≠ 0 := hD.ne'
  rcases hmem with ⟨_, _, _, _, hL1, hL2, hU1, hU2⟩
  let corner : Fin 4 → ℝ × ℝ × ℝ :=
    ![(xL, yL, xL * yL), (xU, yL, xU * yL), (xL, yU, xL * yU), (xU, yU, xU * yU)]
  let θ : Fin 4 → ℝ :=
    ![(w - (yU * x + xU * y - xU * yU)) / D,
      (yU * x + xL * y - xL * yU - w) / D,
      (yL * x + xU * y - xU * yL - w) / D,
      (w - (yL * x + xL * y - xL * yL)) / D]
  have hθ_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ θ i := by
    intro i _
    fin_cases i <;> exact div_nonneg (by linarith) hD.le
  have hθ_sum : ∑ i : Fin 4, θ i = 1 := by
    simp only [Fin.sum_univ_four, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [← add_div, ← add_div, ← add_div, div_eq_iff hD_ne]
    dsimp [D]
    ring
  have hcorner_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      corner i ∈ convexHull ℝ (bilinearGraph xL xU yL yU) := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> simp [corner, mem_bilinearGraph_iff, hx, hy]
  have hcomb : ∑ i : Fin 4, θ i • corner i = (x, y, w) := by
    simp only [Fin.sum_univ_four, θ, corner, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ⟨?_, ?_⟩⟩ <;> { field_simp [hD_ne]; dsimp [D]; ring }
  rw [← hcomb]
  exact (convex_convexHull ℝ (bilinearGraph xL xU yL yU)).sum_mem hθ_nonneg hθ_sum hcorner_mem

end ConvexHullTheorem

/-! ### 3. Unit-by-Symmetric `[0, 1] × [-K, K]` Specialization and Perspective Projection -/

section UnitSymPerspective

/-- The four-inequality unit-by-symmetric McCormick system for `w ≈ x * y` on
`(x, y) ∈ [0, 1] × [-K, K]`: `-x * K ≤ w`, `y + x * K - K ≤ w`, `w ≤ y - x * K + K`, and
`w ≤ x * K`. -/
def IsUnitSymMcCormick (K x y w : ℝ) : Prop :=
  -x * K ≤ w ∧ y + x * K - K ≤ w ∧ w ≤ y - x * K + K ∧ w ≤ x * K

lemma isUnitSymMcCormick_def (K x y w : ℝ) :
    IsUnitSymMcCormick K x y w =
      (-x * K ≤ w ∧ y + x * K - K ≤ w ∧ w ≤ y - x * K + K ∧ w ≤ x * K) := by rfl

@[grind =]
lemma isUnitSymMcCormick_iff {K x y w : ℝ} :
    IsUnitSymMcCormick K x y w ↔
      -x * K ≤ w ∧ y + x * K - K ≤ w ∧ w ≤ y - x * K + K ∧ w ≤ x * K := Iff.rfl

/-- For `x ∈ [0, 1]` and `y ∈ [-K, K]`, `IsUnitSymMcCormick K x y w` coincides with the general
McCormick envelope `IsMcCormickEnv 0 1 (-K) K x y w`. -/
theorem isUnitSymMcCormick_iff_isMcCormickEnv {K x y w : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hyL : -K ≤ y) (hyU : y ≤ K) :
    IsUnitSymMcCormick K x y w ↔ IsMcCormickEnv 0 1 (-K) K x y w := by
  simp only [isUnitSymMcCormick_iff, isMcCormickEnv_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hx0, hx1, hyL, hyU, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨_, _, _, _, hL1, hL2, hU1, hU2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Whenever `0 < K`, the four inequalities of `IsUnitSymMcCormick K x y w` automatically force
both box bounds `0 ≤ x ≤ 1` and `-K ≤ y ≤ K`. -/
theorem mem_Icc_of_isUnitSymMcCormick {K x y w : ℝ}
    (hK : 0 < K) (h : IsUnitSymMcCormick K x y w) :
    (0 ≤ x ∧ x ≤ 1) ∧ (-K ≤ y ∧ y ≤ K) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have hx0 : 0 ≤ x := by
    have h2xK : 0 ≤ 2 * x * K := by linarith
    nlinarith [h2xK]
  have hx1 : x ≤ 1 := by
    have h2x1K : 2 * (x - 1) * K ≤ 0 := by linarith
    nlinarith [h2x1K]
  exact ⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩

/-- When `0 < K`, `IsUnitSymMcCormick K x y w` is unconditionally equivalent to
`IsMcCormickEnv 0 1 (-K) K x y w`. -/
theorem isUnitSymMcCormick_iff_isMcCormickEnv_of_pos {K x y w : ℝ} (hK : 0 < K) :
    IsUnitSymMcCormick K x y w ↔ IsMcCormickEnv 0 1 (-K) K x y w := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (isUnitSymMcCormick_iff_isMcCormickEnv h.1 h.2.1 h.2.2.1 h.2.2.2.1).mpr h⟩
  obtain ⟨⟨hx0, hx1⟩, ⟨hyL, hyU⟩⟩ := mem_Icc_of_isUnitSymMcCormick hK h
  exact (isUnitSymMcCormick_iff_isMcCormickEnv hx0 hx1 hyL hyU).mp h

/-- Soundness of `IsUnitSymMcCormick` on `[0, 1] × [-K, K]`: `(x, y, x * y)` satisfies the
unit-by-symmetric McCormick system whenever `x ∈ [0, 1]` and `y ∈ [-K, K]`. -/
theorem isUnitSymMcCormick_mul {K x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc (-K) K) :
    IsUnitSymMcCormick K x y (x * y) :=
  (isUnitSymMcCormick_iff_isMcCormickEnv hx.1 hx.2 hy.1 hy.2).mpr
    (isMcCormickEnv_mul hx.1 hx.2 hy.1 hy.2)

/-- Explicit `y`-fiber characterization: once `(x, w)` lies in the wedge `-x * K ≤ w ≤ x * K`,
`IsUnitSymMcCormick K x y w` holds if and only if `y ∈ [w - (1 - x) * K, w + (1 - x) * K]`. -/
theorem isUnitSymMcCormick_iff_mem_fiber {K x y w : ℝ}
    (hL : -x * K ≤ w) (hU : w ≤ x * K) :
    IsUnitSymMcCormick K x y w ↔
      y ∈ Set.Icc (w - (1 - x) * K) (w + (1 - x) * K) := by
  simp only [isUnitSymMcCormick_iff, Set.mem_Icc]
  exact ⟨fun ⟨_, h2, h3, _⟩ ↦ ⟨by linarith [h2], by linarith [h3]⟩,
    fun ⟨hy1, hy2⟩ ↦ ⟨hL, by linarith [hy1], by linarith [hy2], hU⟩⟩

/-- Perspective recovery map `π(x, w)` returning `0` at `x = 0` and `w / x` for `x ≠ 0`. -/
noncomputable def perspectiveRecover (x w : ℝ) : ℝ :=
  if x = 0 then 0 else w / x

lemma perspectiveRecover_def (x w : ℝ) :
    perspectiveRecover x w = if x = 0 then 0 else w / x := by rfl

@[simp]
lemma perspectiveRecover_zero (w : ℝ) : perspectiveRecover 0 w = 0 := by
  simp [perspectiveRecover_def]

@[simp]
lemma perspectiveRecover_of_ne_zero {x : ℝ} (hx : x ≠ 0) (w : ℝ) :
    perspectiveRecover x w = w / x := by
  simp [perspectiveRecover_def, hx]

@[simp]
lemma perspectiveRecover_zero_right (x : ℝ) : perspectiveRecover x 0 = 0 := by
  simp [perspectiveRecover_def]

/-- Whenever `0 ≤ K`, `0 ≤ x`, and `-x * K ≤ w ≤ x * K`, the perspective-recovered multiplier
`perspectiveRecover x w` belongs to `[-K, K]`. -/
theorem perspectiveRecover_mem_Icc {K x w : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hL : -x * K ≤ w) (hU : w ≤ x * K) :
    perspectiveRecover x w ∈ Set.Icc (-K) K := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hK]
  · rw [perspectiveRecover_of_ne_zero hx_pos.ne', Set.mem_Icc, le_div_iff₀ hx_pos,
      div_le_iff₀ hx_pos]
    exact ⟨by linarith, by linarith⟩

/-- If `x = 0 → w = 0`, then `x * perspectiveRecover x w = w`. -/
theorem mul_perspectiveRecover_of_imp_eq_zero {x w : ℝ} (h : x = 0 → w = 0) :
    x * perspectiveRecover x w = w := by
  by_cases hx : x = 0
  · simp [hx, h hx]
  · rw [perspectiveRecover_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- Whenever `-x * K ≤ w ≤ x * K`, the perspective recovery satisfies
`x * perspectiveRecover x w = w`. -/
theorem mul_perspectiveRecover {K x w : ℝ} (hL : -x * K ≤ w) (hU : w ≤ x * K) :
    x * perspectiveRecover x w = w := by
  refine mul_perspectiveRecover_of_imp_eq_zero fun hx ↦ ?_
  subst hx
  linarith

/-- Whenever `0 ≤ K`, `x ∈ [0, 1]`, and `-x * K ≤ w ≤ x * K`, the recovered pair
`(perspectiveRecover x w, w)` satisfies `IsUnitSymMcCormick K x (perspectiveRecover x w) w`. -/
theorem isUnitSymMcCormick_perspectiveRecover {K x w : ℝ}
    (hK : 0 ≤ K) (hx : x ∈ Set.Icc 0 1) (hL : -x * K ≤ w) (hU : w ≤ x * K) :
    IsUnitSymMcCormick K x (perspectiveRecover x w) w := by
  have hy : perspectiveRecover x w ∈ Set.Icc (-K) K :=
    perspectiveRecover_mem_Icc hK hx.1 hL hU
  have hw : x * perspectiveRecover x w = w := mul_perspectiveRecover hL hU
  simpa only [hw] using isUnitSymMcCormick_mul hx hy

/-- **Exact `(x, w)`-projection of the unit-by-symmetric McCormick envelope**: for `0 ≤ K` and
`x ∈ [0, 1]`, there exists `y ∈ [-K, K]` satisfying `IsUnitSymMcCormick K x y w` if and only if
`-x * K ≤ w ∧ w ≤ x * K`. -/
theorem exists_isUnitSymMcCormick_iff {K x w : ℝ}
    (hK : 0 ≤ K) (hx : x ∈ Set.Icc 0 1) :
    (∃ y ∈ Set.Icc (-K) K, IsUnitSymMcCormick K x y w) ↔ -x * K ≤ w ∧ w ≤ x * K := by
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hL, hU⟩ ↦ ?_⟩
  exact ⟨perspectiveRecover x w, perspectiveRecover_mem_Icc hK hx.1 hL hU,
    isUnitSymMcCormick_perspectiveRecover hK hx hL hU⟩

/-- For `0 ≤ K` and `0 ≤ x`, there exists `y ∈ [-K, K]` with `w = x * y` if and only if
`-x * K ≤ w ∧ w ≤ x * K`. -/
theorem exists_eq_mul_mem_Icc_iff {K x w : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    (∃ y ∈ Set.Icc (-K) K, w = x * y) ↔ -x * K ≤ w ∧ w ≤ x * K := by
  refine ⟨fun ⟨y, hy, hw⟩ ↦ ?_, fun ⟨hL, hU⟩ ↦
    ⟨perspectiveRecover x w, perspectiveRecover_mem_Icc hK hx hL hU,
      (mul_perspectiveRecover hL hU).symm⟩⟩
  subst hw
  exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩

/-- Projection exactness between the unit-by-symmetric McCormick relaxation and the true bilinear
product on `[0, 1] × [-K, K]`. -/
theorem exists_isUnitSymMcCormick_iff_exists_eq_mul {K x w : ℝ}
    (hK : 0 ≤ K) (hx : x ∈ Set.Icc 0 1) :
    (∃ y ∈ Set.Icc (-K) K, IsUnitSymMcCormick K x y w) ↔
      ∃ y ∈ Set.Icc (-K) K, w = x * y := by
  rw [exists_isUnitSymMcCormick_iff hK hx, exists_eq_mul_mem_Icc_iff hK hx.1]

/-- Coordinatewise unit-by-symmetric McCormick system for a scalar `x ∈ [0, 1]` multiplying a
vector `γ : ι → ℝ` into `w : ι → ℝ`. -/
def IsVecUnitSymMcCormick {ι : Type*} (K x : ℝ) (γ w : ι → ℝ) : Prop :=
  ∀ i, IsUnitSymMcCormick K x (γ i) (w i)

lemma isVecUnitSymMcCormick_def {ι : Type*} (K x : ℝ) (γ w : ι → ℝ) :
    IsVecUnitSymMcCormick K x γ w = ∀ i, IsUnitSymMcCormick K x (γ i) (w i) := by rfl

lemma isVecUnitSymMcCormick_iff {ι : Type*} {K x : ℝ} {γ w : ι → ℝ} :
    IsVecUnitSymMcCormick K x γ w ↔ ∀ i, IsUnitSymMcCormick K x (γ i) (w i) := Iff.rfl

/-- Coordinatewise perspective recovery map
`vecPerspectiveRecover x w i = perspectiveRecover x (w i)`. -/
noncomputable def vecPerspectiveRecover {ι : Type*} (x : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  perspectiveRecover x (w i)

lemma vecPerspectiveRecover_def {ι : Type*} (x : ℝ) (w : ι → ℝ) (i : ι) :
    vecPerspectiveRecover x w i = perspectiveRecover x (w i) := by rfl

@[simp, grind =]
lemma vecPerspectiveRecover_apply {ι : Type*} (x : ℝ) (w : ι → ℝ) (i : ι) :
    vecPerspectiveRecover x w i = perspectiveRecover x (w i) := by rfl

/-- Coordinatewise box membership `vecPerspectiveRecover x w i ∈ [-K, K]` under the wedge bounds
`-x * K ≤ w i ≤ x * K`. -/
theorem vecPerspectiveRecover_mem_Icc {ι : Type*} {K x : ℝ} {w : ι → ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hw : ∀ i, -x * K ≤ w i ∧ w i ≤ x * K) (i : ι) :
    vecPerspectiveRecover x w i ∈ Set.Icc (-K) K :=
  perspectiveRecover_mem_Icc hK hx (hw i).1 (hw i).2

/-- Exact vector product recovery `x • vecPerspectiveRecover x w = w` under
`-x * K ≤ w i ≤ x * K`. -/
theorem smul_vecPerspectiveRecover {ι : Type*} {K x : ℝ} {w : ι → ℝ}
    (hw : ∀ i, -x * K ≤ w i ∧ w i ≤ x * K) :
    x • vecPerspectiveRecover x w = w := by
  ext i
  exact mul_perspectiveRecover (hw i).1 (hw i).2

/-- Coordinatewise McCormick feasibility of `vecPerspectiveRecover x w` for `0 ≤ K`, `x ∈ [0, 1]`,
and `-x * K ≤ w i ≤ x * K`. -/
theorem isVecUnitSymMcCormick_vecPerspectiveRecover {ι : Type*} {K x : ℝ} {w : ι → ℝ}
    (hK : 0 ≤ K) (hx : x ∈ Set.Icc 0 1) (hw : ∀ i, -x * K ≤ w i ∧ w i ≤ x * K) :
    IsVecUnitSymMcCormick K x (vecPerspectiveRecover x w) w :=
  fun i ↦ isUnitSymMcCormick_perspectiveRecover hK hx (hw i).1 (hw i).2

/-- Soundness of `IsVecUnitSymMcCormick` on exact scalar multiples `x • γ`. -/
theorem isVecUnitSymMcCormick_smul {ι : Type*} {K x : ℝ} {γ : ι → ℝ}
    (hx : x ∈ Set.Icc 0 1) (hγ : ∀ i, γ i ∈ Set.Icc (-K) K) :
    IsVecUnitSymMcCormick K x γ (x • γ) :=
  fun i ↦ isUnitSymMcCormick_mul hx (hγ i)

/-- **Exact vectorized `(x, w)`-projection**: for `0 ≤ K` and `x ∈ [0, 1]`, there exists
`γ : ι → [-K, K]` satisfying `IsVecUnitSymMcCormick K x γ w` if and only if
`∀ i, -x * K ≤ w i ∧ w i ≤ x * K`. -/
theorem exists_isVecUnitSymMcCormick_iff {ι : Type*} {K x : ℝ} {w : ι → ℝ}
    (hK : 0 ≤ K) (hx : x ∈ Set.Icc 0 1) :
    (∃ γ : ι → ℝ, (∀ i, γ i ∈ Set.Icc (-K) K) ∧ IsVecUnitSymMcCormick K x γ w) ↔
      ∀ i, -x * K ≤ w i ∧ w i ≤ x * K := by
  refine ⟨fun ⟨_, _, h⟩ i ↦ ⟨(h i).1, (h i).2.2.2⟩, fun hw ↦ ?_⟩
  exact ⟨vecPerspectiveRecover x w, vecPerspectiveRecover_mem_Icc hK hx.1 hw,
    isVecUnitSymMcCormick_vecPerspectiveRecover hK hx hw⟩

/-- Vectorized projection equivalence between `IsVecUnitSymMcCormick` and the exact bilinear
relation `w = x • γ` for `0 ≤ K` and `x ∈ [0, 1]`. -/
theorem exists_isVecUnitSymMcCormick_iff_exists_eq_smul {ι : Type*} {K x : ℝ} {w : ι → ℝ}
    (hK : 0 ≤ K) (hx : x ∈ Set.Icc 0 1) :
    (∃ γ : ι → ℝ, (∀ i, γ i ∈ Set.Icc (-K) K) ∧ IsVecUnitSymMcCormick K x γ w) ↔
      ∃ γ : ι → ℝ, (∀ i, γ i ∈ Set.Icc (-K) K) ∧ w = x • γ := by
  rw [exists_isVecUnitSymMcCormick_iff hK hx]
  refine ⟨fun hw ↦ ⟨vecPerspectiveRecover x w, vecPerspectiveRecover_mem_Icc hK hx.1 hw,
    (smul_vecPerspectiveRecover hw).symm⟩, fun ⟨γ, hγ, hw⟩ i ↦ ?_⟩
  subst hw
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hγ i).1, hx.1], by nlinarith [(hγ i).2, hx.1]⟩

/-- Explicit interior-fiber mismatch: for `0 < K` and `x ∈ (0, 1)`, the boundary fiber multiplier
`y = (1 - x) * K` belongs to `[-K, K]` and satisfies `IsUnitSymMcCormick K x y 0`, yet
`0 < x * y`. -/
theorem isUnitSymMcCormick_zero_sub_mul {K x : ℝ} (hK : 0 < K) (hx : x ∈ Set.Ioo 0 1) :
    (1 - x) * K ∈ Set.Icc (-K) K ∧
      IsUnitSymMcCormick K x ((1 - x) * K) 0 ∧
      0 < x * ((1 - x) * K) := by
  rcases hx with ⟨hx0, hx1⟩
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, mul_pos hx0 (mul_pos (sub_pos.mpr hx1) hK)⟩
  simp only [isUnitSymMcCormick_iff]
  exact ⟨by nlinarith, by linarith, by nlinarith, by nlinarith⟩

/-- **Non-singleton fiber / LP-vertex mismatch witness**: for every `0 < K` and `x ∈ (0, 1)`,
there exists `y ∈ [-K, K]` satisfying `IsUnitSymMcCormick K x y 0` with `0 < x * y` and hence
`x * y ≠ 0`. -/
theorem exists_isUnitSymMcCormick_mul_ne {K x : ℝ} (hK : 0 < K) (hx : x ∈ Set.Ioo 0 1) :
    ∃ y ∈ Set.Icc (-K) K, IsUnitSymMcCormick K x y 0 ∧ 0 < x * y ∧ x * y ≠ 0 := by
  obtain ⟨hy_mem, hmc, hpos⟩ := isUnitSymMcCormick_zero_sub_mul hK hx
  exact ⟨(1 - x) * K, hy_mem, hmc, hpos, hpos.ne'⟩

/-- Concrete numerical witness on `[0, 2] × [1, 5]` and `[0, 1] × [-4, 4]` verifying midpoint
envelope tightness (`mccormickLower = 1`, `mccormickUpper = 5` at `(1, 3)`), interior fiber
bilinear mismatch at `(x, y, w) = (1 / 2, 2, 0)`, and exact perspective recovery. -/
private theorem mccormick_midpoint_and_perspective_witness :
    mccormickLower 0 2 1 5 1 3 = 1 ∧
      mccormickUpper 0 2 1 5 1 3 = 5 ∧
      IsUnitSymMcCormick 4 (1 / 2) 2 0 ∧
      (1 / 2 : ℝ) * 2 ≠ 0 ∧
      perspectiveRecover (1 / 2) 0 = 0 := by
  refine ⟨by norm_num [mccormickLower_apply], by norm_num [mccormickUpper_apply], ?_, by norm_num,
    by simp⟩
  simp only [isUnitSymMcCormick_iff]
  norm_num

end UnitSymPerspective

end PaperLib.Optimization
