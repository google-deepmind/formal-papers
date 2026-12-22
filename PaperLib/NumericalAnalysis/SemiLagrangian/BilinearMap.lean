module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Planar $Q^1$ Bilinear Interpolation and Lagrangian Deformation Geometry

This module develops reusable two-dimensional $Q^1$ bilinear function theory, nodal corner
interpolation, and bilinear Lagrangian cell-deformation geometry on `ℝ × ℝ`:

1. **Axis-aligned planar rectangles (`rectSet`)**: measurability, compactness, closedness,
   convexity, corner membership, finiteness of Lebesgue measure, and exact area formulas.
2. **Planar bilinear functions (`IsBilinearFunction`)**: algebraic closure, $C^\infty$ smoothness,
   exact partial derivatives, affineness along horizontal and vertical lines, and the sharp
   four-corner convex-hull extremum principle on `rectSet`.
3. **Nodal $Q^1$ corner interpolation (`q1CornerInterp`)**: bilinearity, exact corner evaluations,
   existence and uniqueness on `ℝ × ℝ`, exact reproduction of bilinear functions, affine edge
   traces, conforming inter-element continuity across shared vertical and horizontal edges, and
   the anisotropic $O((x_R - x_L)^2 + (y_T - y_B)^2)$ error bound with constant $1/8$ for $C^2$
   functions.
4. **Bilinear Lagrangian deformation maps (`bilinearDeformMap`, `bilinearJacobianDet`)**: explicit
   Fréchet derivative (`bilinearDeformFDeriv`) and determinant identity, bilinearity of the
   Jacobian determinant (`isBilinearFunction_bilinearJacobianDet`), leading-order backward
   divergence expansion, deformed corner signed triangle areas (`planarCross`,
   `quadCornerAreaLB`, `quadCornerAreaRB`, `quadCornerAreaLT`, `quadCornerAreaRT`) and their
   equivalence with pointwise Jacobian positivity on `rectSet`, small-step Lipschitz global
   injectivity, exact image-volume integral identity, measurable-subset volume positivity, and
   non-degeneracy / mesh-folding sharpness witnesses.

## Main declarations

- `NumericalAnalysis.rectSet`, `NumericalAnalysis.measurableSet_rectSet`,
  `NumericalAnalysis.isCompact_rectSet`, `NumericalAnalysis.convex_rectSet`,
  `NumericalAnalysis.volume_rectSet_ne_top`, `NumericalAnalysis.volume_real_rectSet`,
  `NumericalAnalysis.volume_real_rectSet_pos`.
- `NumericalAnalysis.IsBilinearFunction`, `NumericalAnalysis.isBilinearFunction_iff`,
  `NumericalAnalysis.IsBilinearFunction.contDiff`,
  `NumericalAnalysis.IsBilinearFunction.min_corners_le`,
  `NumericalAnalysis.IsBilinearFunction.le_max_corners`.
- `NumericalAnalysis.q1CornerInterp`, `NumericalAnalysis.isBilinearFunction_q1CornerInterp`,
  `NumericalAnalysis.IsBilinearFunction.eq_of_eq_on_corners`,
  `NumericalAnalysis.existsUnique_isBilinearFunction_corners`,
  `NumericalAnalysis.IsBilinearFunction.q1CornerInterp_eq`,
  `NumericalAnalysis.q1CornerInterp_shared_vertical_edge`,
  `NumericalAnalysis.q1CornerInterp_shared_horizontal_edge`,
  `NumericalAnalysis.abs_sub_q1CornerInterp_le`.
- `NumericalAnalysis.bilinearDeformMap`, `NumericalAnalysis.bilinearDeformFDeriv`,
  `NumericalAnalysis.bilinearJacobianDet`, `NumericalAnalysis.hasFDerivAt_bilinearDeformMap`,
  `NumericalAnalysis.det_bilinearDeformFDeriv`, `NumericalAnalysis.det_fderiv_bilinearDeformMap`,
  `NumericalAnalysis.isBilinearFunction_bilinearJacobianDet`,
  `NumericalAnalysis.bilinearJacobianDet_neg_eq`.
- `NumericalAnalysis.planarCross`, `NumericalAnalysis.quadCornerAreaLB`,
  `NumericalAnalysis.quadCornerAreaRB`, `NumericalAnalysis.quadCornerAreaLT`,
  `NumericalAnalysis.quadCornerAreaRT`,
  `NumericalAnalysis.two_mul_quadCornerAreaLB_bilinearDeformMap`,
  `NumericalAnalysis.two_mul_quadCornerAreaRB_bilinearDeformMap`,
  `NumericalAnalysis.two_mul_quadCornerAreaLT_bilinearDeformMap`,
  `NumericalAnalysis.two_mul_quadCornerAreaRT_bilinearDeformMap`,
  `NumericalAnalysis.quadCornerAreas_pos_iff_forall_rectSet_bilinearJacobianDet_pos`.
- `NumericalAnalysis.injOn_bilinearDeformMap_of_lipschitzOnWith`,
  `NumericalAnalysis.volume_real_image_bilinearDeformMap_eq_integral`,
  `NumericalAnalysis.volume_real_image_bilinearDeformMap_pos`,
  `NumericalAnalysis.exists_positive_bilinearDeformMap_witness`,
  `NumericalAnalysis.exists_three_corners_pos_fourth_neg_witness`,
  `NumericalAnalysis.exists_folding_zero_volume_bilinearDeformMap_witness`.

## References

* Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, Jianxian Qiu, *Non-splitting Eulerian-Lagrangian WENO
  schemes for two-dimensional nonlinear convection-diffusion equations*, arXiv:2406.01479 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

open MeasureTheory Set

/-! ### 1. Axis-Aligned Planar Rectangles (`rectSet`) -/

section RectSet

/-- Closed axis-aligned planar rectangle $[x_L, x_R] \times [y_B, y_T] \subset \mathbb{R} \times
\mathbb{R}$. -/
def rectSet (xL xR yB yT : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc xL xR ×ˢ Set.Icc yB yT

theorem rectSet_def (xL xR yB yT : ℝ) :
    rectSet xL xR yB yT = Set.Icc xL xR ×ˢ Set.Icc yB yT :=
  rfl

theorem rectSet_eq_Icc (xL xR yB yT : ℝ) :
    rectSet xL xR yB yT = Set.Icc (xL, yB) (xR, yT) :=
  Set.Icc_prod_Icc xL xR yB yT

@[simp, grind =]
theorem mem_rectSet_iff {xL xR yB yT : ℝ} {p : ℝ × ℝ} :
    p ∈ rectSet xL xR yB yT ↔ (xL ≤ p.1 ∧ p.1 ≤ xR) ∧ (yB ≤ p.2 ∧ p.2 ≤ yT) :=
  Set.mem_prod

theorem mem_rectSet_bottomLeft {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) :
    (xL, yB) ∈ rectSet xL xR yB yT :=
  ⟨⟨le_rfl, hx⟩, ⟨le_rfl, hy⟩⟩

theorem mem_rectSet_bottomRight {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) :
    (xR, yB) ∈ rectSet xL xR yB yT :=
  ⟨⟨hx, le_rfl⟩, ⟨le_rfl, hy⟩⟩

theorem mem_rectSet_topLeft {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) :
    (xL, yT) ∈ rectSet xL xR yB yT :=
  ⟨⟨le_rfl, hx⟩, ⟨hy, le_rfl⟩⟩

theorem mem_rectSet_topRight {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) :
    (xR, yT) ∈ rectSet xL xR yB yT :=
  ⟨⟨hx, le_rfl⟩, ⟨hy, le_rfl⟩⟩

theorem rectSet_nonempty_iff {xL xR yB yT : ℝ} :
    (rectSet xL xR yB yT).Nonempty ↔ xL ≤ xR ∧ yB ≤ yT := by
  rw [rectSet_def, Set.prod_nonempty_iff, Set.nonempty_Icc, Set.nonempty_Icc]

/-- Every closed axis-aligned planar rectangle is Borel measurable. -/
theorem measurableSet_rectSet (xL xR yB yT : ℝ) : MeasurableSet (rectSet xL xR yB yT) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Every closed axis-aligned planar rectangle is compact. -/
theorem isCompact_rectSet (xL xR yB yT : ℝ) : IsCompact (rectSet xL xR yB yT) :=
  isCompact_Icc.prod isCompact_Icc

/-- Every closed axis-aligned planar rectangle is closed. -/
theorem isClosed_rectSet (xL xR yB yT : ℝ) : IsClosed (rectSet xL xR yB yT) :=
  isClosed_Icc.prod isClosed_Icc

/-- Every closed axis-aligned planar rectangle is convex over `ℝ`. -/
theorem convex_rectSet (xL xR yB yT : ℝ) : Convex ℝ (rectSet xL xR yB yT) :=
  (convex_Icc xL xR).prod (convex_Icc yB yT)

/-- Every closed axis-aligned planar rectangle has finite two-dimensional Lebesgue measure. -/
theorem volume_rectSet_ne_top (xL xR yB yT : ℝ) : volume (rectSet xL xR yB yT) ≠ ⊤ :=
  (isCompact_rectSet xL xR yB yT).measure_lt_top.ne

/-- The real-valued Lebesgue area of `[xL, xR] × [yB, yT]` equals `(xR - xL) * (yT - yB)`
whenever `xL ≤ xR` and `yB ≤ yT`. -/
theorem volume_real_rectSet {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) :
    volume.real (rectSet xL xR yB yT) = (xR - xL) * (yT - yB) := by
  rw [rectSet_def, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le hx, Real.volume_real_Icc_of_le hy]

/-- Non-degenerate rectangles (`xL < xR`, `yB < yT`) have strictly positive Lebesgue area. -/
theorem volume_real_rectSet_pos {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT) :
    0 < volume.real (rectSet xL xR yB yT) := by
  rw [volume_real_rectSet hx.le hy.le]
  exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)

end RectSet

/-! ### 2. Planar Bilinear ($Q^1$) Functions (`IsBilinearFunction`) -/

section BilinearFunction

/-- A scalar function $q : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ belongs to the planar
bilinear space $Q^1(\mathbb{R}^2)$ if $q(x, y) = c_0 + c_1 x + c_2 y + c_3 x y$ for constants
$c_0, c_1, c_2, c_3 \in \mathbb{R}$. -/
def IsBilinearFunction (q : ℝ × ℝ → ℝ) : Prop :=
  ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ p : ℝ × ℝ, q p = c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.1 * p.2

theorem isBilinearFunction_def (q : ℝ × ℝ → ℝ) :
    IsBilinearFunction q =
      (∃ c₀ c₁ c₂ c₃ : ℝ, ∀ p : ℝ × ℝ, q p = c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.1 * p.2) :=
  rfl

theorem isBilinearFunction_iff {q : ℝ × ℝ → ℝ} :
    IsBilinearFunction q ↔
      ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ p : ℝ × ℝ, q p = c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.1 * p.2 :=
  Iff.rfl

/-- Every constant function on `ℝ × ℝ` is bilinear. -/
theorem isBilinearFunction_const (c : ℝ) : IsBilinearFunction (fun _ ↦ c) :=
  ⟨c, 0, 0, 0, fun _ ↦ by ring⟩

theorem isBilinearFunction_zero : IsBilinearFunction 0 :=
  isBilinearFunction_const 0

/-- The first coordinate projection `(x, y) ↦ x` is bilinear. -/
theorem isBilinearFunction_fst : IsBilinearFunction Prod.fst :=
  ⟨0, 1, 0, 0, fun _ ↦ by ring⟩

/-- The second coordinate projection `(x, y) ↦ y` is bilinear. -/
theorem isBilinearFunction_snd : IsBilinearFunction Prod.snd :=
  ⟨0, 0, 1, 0, fun _ ↦ by ring⟩

/-- The coordinate product `(x, y) ↦ x * y` is bilinear. -/
theorem isBilinearFunction_mul_coords : IsBilinearFunction (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
  ⟨0, 0, 0, 1, fun _ ↦ by ring⟩

/-- Pointwise sums of planar bilinear functions are bilinear. -/
theorem IsBilinearFunction.add {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁ : IsBilinearFunction q₁) (hq₂ : IsBilinearFunction q₂) :
    IsBilinearFunction (fun p ↦ q₁ p + q₂ p) := by
  rcases hq₁ with ⟨a₀, a₁, a₂, a₃, ha⟩
  rcases hq₂ with ⟨b₀, b₁, b₂, b₃, hb⟩
  exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, fun p ↦ by dsimp only; rw [ha p, hb p]; ring⟩

/-- Pointwise negations of planar bilinear functions are bilinear. -/
theorem IsBilinearFunction.neg {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q) :
    IsBilinearFunction (fun p ↦ -q p) := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  exact ⟨-c₀, -c₁, -c₂, -c₃, fun p ↦ by dsimp only; rw [hc p]; ring⟩

/-- Pointwise differences of planar bilinear functions are bilinear. -/
theorem IsBilinearFunction.sub {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁ : IsBilinearFunction q₁) (hq₂ : IsBilinearFunction q₂) :
    IsBilinearFunction (fun p ↦ q₁ p - q₂ p) := by
  simpa only [sub_eq_add_neg] using hq₁.add hq₂.neg

/-- Scalar multiples of planar bilinear functions are bilinear. -/
theorem IsBilinearFunction.smul (c : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q) :
    IsBilinearFunction (fun p ↦ c * q p) := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  exact ⟨c * c₀, c * c₁, c * c₂, c * c₃, fun p ↦ by dsimp only; rw [hc p]; ring⟩

/-- Every planar bilinear function is $C^\infty$ smooth (`ContDiff ℝ n` for every `n`). -/
theorem IsBilinearFunction.contDiff {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q)
    {n : WithTop ℕ∞} : ContDiff ℝ n q := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hq_eq : q = fun p : ℝ × ℝ ↦ c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.1 * p.2 := funext hc
  rw [hq_eq]
  fun_prop

theorem IsBilinearFunction.differentiable {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q) :
    Differentiable ℝ q :=
  (hq.contDiff (n := 1)).differentiable one_ne_zero

theorem IsBilinearFunction.differentiableAt {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q)
    {p : ℝ × ℝ} : DifferentiableAt ℝ q p :=
  hq.differentiable p

theorem IsBilinearFunction.continuous {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q) :
    Continuous q :=
  (hq.contDiff (n := 0)).continuous

private lemma hasDerivAt_bilinear_x (c₀ c₁ c₂ c₃ x y : ℝ) :
    HasDerivAt (fun s ↦ c₀ + c₁ * s + c₂ * y + c₃ * s * y) (c₁ + c₃ * y) x := by
  have h : HasDerivAt (fun s ↦ (c₀ + c₁ * s) + c₂ * y + (c₃ * y) * s)
      ((0 + c₁ * 1) + 0 + (c₃ * y) * 1) x :=
    (((hasDerivAt_const x c₀).add ((hasDerivAt_id' x).const_mul c₁)).add
      (hasDerivAt_const x (c₂ * y))).add ((hasDerivAt_id' x).const_mul (c₃ * y))
  have hfn : (fun s ↦ c₀ + c₁ * s + c₂ * y + c₃ * s * y) =
      fun s ↦ (c₀ + c₁ * s) + c₂ * y + (c₃ * y) * s := funext fun _ ↦ by ring
  rw [hfn]
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_bilinear_y (c₀ c₁ c₂ c₃ x y : ℝ) :
    HasDerivAt (fun s ↦ c₀ + c₁ * x + c₂ * s + c₃ * x * s) (c₂ + c₃ * x) y := by
  have h : HasDerivAt (fun s ↦ (c₀ + c₁ * x) + c₂ * s + (c₃ * x) * s)
      (0 + c₂ * 1 + (c₃ * x) * 1) y :=
    ((hasDerivAt_const y (c₀ + c₁ * x)).add ((hasDerivAt_id' y).const_mul c₂)).add
      ((hasDerivAt_id' y).const_mul (c₃ * x))
  have hfn : (fun s ↦ c₀ + c₁ * x + c₂ * s + c₃ * x * s) =
      fun s ↦ (c₀ + c₁ * x) + c₂ * s + (c₃ * x) * s := funext fun _ ↦ by ring
  rw [hfn]
  exact h.congr_deriv (by ring)

theorem IsBilinearFunction.hasDerivAt_horizontal {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) (x y : ℝ) :
    HasDerivAt (fun s ↦ q (s, y)) (deriv (fun s ↦ q (s, y)) x) x := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hd : HasDerivAt (fun s ↦ q (s, y)) (c₁ + c₃ * y) x := by
    simpa only [fun s ↦ hc (s, y)] using hasDerivAt_bilinear_x c₀ c₁ c₂ c₃ x y
  rwa [hd.deriv]

theorem IsBilinearFunction.hasDerivAt_vertical {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) (x y : ℝ) :
    HasDerivAt (fun s ↦ q (x, s)) (deriv (fun s ↦ q (x, s)) y) y := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hd : HasDerivAt (fun s ↦ q (x, s)) (c₂ + c₃ * x) y := by
    simpa only [fun s ↦ hc (x, s)] using hasDerivAt_bilinear_y c₀ c₁ c₂ c₃ x y
  rwa [hd.deriv]

theorem IsBilinearFunction.exists_coeffs_and_derivs {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) :
    ∃ c₀ c₁ c₂ c₃ : ℝ,
      (∀ p : ℝ × ℝ, q p = c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.1 * p.2) ∧
      (∀ p : ℝ × ℝ, deriv (fun s ↦ q (s, p.2)) p.1 = c₁ + c₃ * p.2) ∧
      (∀ p : ℝ × ℝ, deriv (fun s ↦ q (p.1, s)) p.2 = c₂ + c₃ * p.1) := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  refine ⟨c₀, c₁, c₂, c₃, hc, fun p ↦ ?_, fun p ↦ ?_⟩
  · simpa only [fun s ↦ hc (s, p.2)] using (hasDerivAt_bilinear_x c₀ c₁ c₂ c₃ p.1 p.2).deriv
  · simpa only [fun s ↦ hc (p.1, s)] using (hasDerivAt_bilinear_y c₀ c₁ c₂ c₃ p.1 p.2).deriv

/-- Restricting a planar bilinear function to any horizontal line `x ↦ q (x, y₀)` yields an
affine function of `x`. -/
theorem IsBilinearFunction.exists_affine_horizontal {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) (y₀ : ℝ) :
    ∃ a b : ℝ, ∀ x : ℝ, q (x, y₀) = a + b * x := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  exact ⟨c₀ + c₂ * y₀, c₁ + c₃ * y₀, fun x ↦ by rw [hc (x, y₀)]; ring⟩

/-- Restricting a planar bilinear function to any vertical line `y ↦ q (x₀, y)` yields an
affine function of `y`. -/
theorem IsBilinearFunction.exists_affine_vertical {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) (x₀ : ℝ) :
    ∃ a b : ℝ, ∀ y : ℝ, q (x₀, y) = a + b * y := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  exact ⟨c₀ + c₁ * x₀, c₂ + c₃ * x₀, fun y ↦ by rw [hc (x₀, y)]; ring⟩

theorem IsBilinearFunction.horizontal_affine_comb {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) (x₀ x₁ y θ : ℝ) :
    q ((1 - θ) * x₀ + θ * x₁, y) = (1 - θ) * q (x₀, y) + θ * q (x₁, y) := by
  obtain ⟨a, b, hab⟩ := hq.exists_affine_horizontal y
  rw [hab, hab, hab]; ring

theorem IsBilinearFunction.vertical_affine_comb {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) (x y₀ y₁ η : ℝ) :
    q (x, (1 - η) * y₀ + η * y₁) = (1 - η) * q (x, y₀) + η * q (x, y₁) := by
  obtain ⟨a, b, hab⟩ := hq.exists_affine_vertical x
  rw [hab, hab, hab]; ring

theorem IsBilinearFunction.deriv_horizontal_eq_slope {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (x y : ℝ) :
    deriv (fun s ↦ q (s, y)) x = (q (x₁, y) - q (x₀, y)) / (x₁ - x₀) := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hd : HasDerivAt (fun s ↦ q (s, y)) (c₁ + c₃ * y) x := by
    simpa only [fun s ↦ hc (s, y)] using hasDerivAt_bilinear_x c₀ c₁ c₂ c₃ x y
  rw [hd.deriv, hc (x₁, y), hc (x₀, y)]
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hne]
  ring

theorem IsBilinearFunction.deriv_vertical_eq_slope {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) {y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) (x y : ℝ) :
    deriv (fun s ↦ q (x, s)) y = (q (x, y₁) - q (x, y₀)) / (y₁ - y₀) := by
  rcases hq with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hd : HasDerivAt (fun s ↦ q (x, s)) (c₂ + c₃ * x) y := by
    simpa only [fun s ↦ hc (x, s)] using hasDerivAt_bilinear_y c₀ c₁ c₂ c₃ x y
  rw [hd.deriv, hc (x, y₁), hc (x, y₀)]
  have hne : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  field_simp [hne]
  ring

private lemma exists_unit_weight_of_mem_Icc {a b t : ℝ} (ht : a ≤ t ∧ t ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ t = (1 - θ) * a + θ * b := by
  by_cases hab : a = b
  · subst hab
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith [ht.1, ht.2]
  · have hlt : a < b := lt_of_le_of_ne (ht.1.trans ht.2) hab
    have hpos : 0 < b - a := sub_pos.mpr hlt
    refine ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.mpr ht.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right ht.2 a), ?_⟩
    field_simp [hpos.ne']
    ring

/-- **Convex-Hull Minimum Principle for Planar Bilinear Functions**: on any rectangle
`rectSet xL xR yB yT`, a bilinear function attains values bounded below by the minimum of its
four corner values. -/
theorem IsBilinearFunction.min_corners_le {xL xR yB yT : ℝ} {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) {p : ℝ × ℝ} (hp : p ∈ rectSet xL xR yB yT) :
    min (min (q (xL, yB)) (q (xR, yB))) (min (q (xL, yT)) (q (xR, yT))) ≤ q p := by
  rw [mem_rectSet_iff] at hp
  obtain ⟨ξ, hξ0, hξ1, hx_eq⟩ := exists_unit_weight_of_mem_Icc hp.1
  obtain ⟨η, hη0, hη1, hy_eq⟩ := exists_unit_weight_of_mem_Icc hp.2
  have hp_eq : p = ((1 - ξ) * xL + ξ * xR, (1 - η) * yB + η * yT) :=
    Prod.ext hx_eq hy_eq
  rw [hp_eq, hq.vertical_affine_comb, hq.horizontal_affine_comb, hq.horizontal_affine_comb]
  set m := min (min (q (xL, yB)) (q (xR, yB))) (min (q (xL, yT)) (q (xR, yT)))
  have hLB : m ≤ q (xL, yB) := (min_le_left _ _).trans (min_le_left _ _)
  have hRB : m ≤ q (xR, yB) := (min_le_left _ _).trans (min_le_right _ _)
  have hLT : m ≤ q (xL, yT) := (min_le_right _ _).trans (min_le_left _ _)
  have hRT : m ≤ q (xR, yT) := (min_le_right _ _).trans (min_le_right _ _)
  have h1ξ : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ1
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have hB : m ≤ (1 - ξ) * q (xL, yB) + ξ * q (xR, yB) := by
    calc m = (1 - ξ) * m + ξ * m := by ring
      _ ≤ (1 - ξ) * q (xL, yB) + ξ * q (xR, yB) :=
        add_le_add (mul_le_mul_of_nonneg_left hLB h1ξ) (mul_le_mul_of_nonneg_left hRB hξ0)
  have hT : m ≤ (1 - ξ) * q (xL, yT) + ξ * q (xR, yT) := by
    calc m = (1 - ξ) * m + ξ * m := by ring
      _ ≤ (1 - ξ) * q (xL, yT) + ξ * q (xR, yT) :=
        add_le_add (mul_le_mul_of_nonneg_left hLT h1ξ) (mul_le_mul_of_nonneg_left hRT hξ0)
  calc m = (1 - η) * m + η * m := by ring
    _ ≤ (1 - η) * ((1 - ξ) * q (xL, yB) + ξ * q (xR, yB)) +
          η * ((1 - ξ) * q (xL, yT) + ξ * q (xR, yT)) :=
      add_le_add (mul_le_mul_of_nonneg_left hB h1η) (mul_le_mul_of_nonneg_left hT hη0)

/-- **Convex-Hull Maximum Principle for Planar Bilinear Functions**: on any rectangle
`rectSet xL xR yB yT`, a bilinear function attains values bounded above by the maximum of its
four corner values. -/
theorem IsBilinearFunction.le_max_corners {xL xR yB yT : ℝ} {q : ℝ × ℝ → ℝ}
    (hq : IsBilinearFunction q) {p : ℝ × ℝ} (hp : p ∈ rectSet xL xR yB yT) :
    q p ≤ max (max (q (xL, yB)) (q (xR, yB))) (max (q (xL, yT)) (q (xR, yT))) := by
  have hmin := hq.neg.min_corners_le hp
  simp only [min_neg_neg, neg_le_neg_iff] at hmin
  exact hmin

end BilinearFunction

/-! ### 3. Nodal $Q^1$ Corner Interpolant (`q1CornerInterp`) and $C^2$ Error Bound -/

section Q1CornerInterp

/-- Planar nodal $Q^1$ bilinear corner interpolant on `[xL, xR] × [yB, yT]` taking prescribed
nodal values `vLB`, `vRB`, `vLT`, `vRT` at `(xL, yB)`, `(xR, yB)`, `(xL, yT)`, `(xR, yT)`. -/
noncomputable def q1CornerInterp
    (xL xR yB yT vLB vRB vLT vRT : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((xR - p.1) / (xR - xL)) * ((yT - p.2) / (yT - yB)) * vLB +
    ((p.1 - xL) / (xR - xL)) * ((yT - p.2) / (yT - yB)) * vRB +
    ((xR - p.1) / (xR - xL)) * ((p.2 - yB) / (yT - yB)) * vLT +
    ((p.1 - xL) / (xR - xL)) * ((p.2 - yB) / (yT - yB)) * vRT

theorem q1CornerInterp_def (xL xR yB yT vLB vRB vLT vRT : ℝ) (p : ℝ × ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT p =
      ((xR - p.1) / (xR - xL)) * ((yT - p.2) / (yT - yB)) * vLB +
      ((p.1 - xL) / (xR - xL)) * ((yT - p.2) / (yT - yB)) * vRB +
      ((xR - p.1) / (xR - xL)) * ((p.2 - yB) / (yT - yB)) * vLT +
      ((p.1 - xL) / (xR - xL)) * ((p.2 - yB) / (yT - yB)) * vRT :=
  rfl

/-- Every nodal $Q^1$ corner interpolant belongs to `IsBilinearFunction`. -/
theorem isBilinearFunction_q1CornerInterp (xL xR yB yT vLB vRB vLT vRT : ℝ) :
    IsBilinearFunction (q1CornerInterp xL xR yB yT vLB vRB vLT vRT) := by
  set rx := (xR - xL)⁻¹
  set ry := (yT - yB)⁻¹
  refine ⟨rx * ry * (xR * yT * vLB - xL * yT * vRB - xR * yB * vLT + xL * yB * vRT),
    rx * ry * (-yT * vLB + yT * vRB + yB * vLT - yB * vRT),
    rx * ry * (-xR * vLB + xL * vRB + xR * vLT - xL * vRT),
    rx * ry * (vLB - vRB - vLT + vRT), fun p ↦ ?_⟩
  simp only [q1CornerInterp_def, div_eq_mul_inv, rx, ry]
  ring

@[simp, grind =]
theorem q1CornerInterp_bottomLeft {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (xL, yB) = vLB := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp [q1CornerInterp_def, div_self hx0, div_self hy0]

@[simp, grind =]
theorem q1CornerInterp_bottomRight {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (xR, yB) = vRB := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp [q1CornerInterp_def, div_self hx0, div_self hy0]

@[simp, grind =]
theorem q1CornerInterp_topLeft {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (xL, yT) = vLT := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp [q1CornerInterp_def, div_self hx0, div_self hy0]

@[simp, grind =]
theorem q1CornerInterp_topRight {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (xR, yT) = vRT := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp [q1CornerInterp_def, div_self hx0, div_self hy0]

/-- **Uniqueness of Planar $Q^1$ Corner Interpolation**: on a non-degenerate rectangle
(`xL < xR`, `yB < yT`), any two planar bilinear functions agreeing at the four corners are
equal everywhere on `ℝ × ℝ`. -/
theorem IsBilinearFunction.eq_of_eq_on_corners {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁ : IsBilinearFunction q₁) (hq₂ : IsBilinearFunction q₂)
    (hLB : q₁ (xL, yB) = q₂ (xL, yB)) (hRB : q₁ (xR, yB) = q₂ (xR, yB))
    (hLT : q₁ (xL, yT) = q₂ (xL, yT)) (hRT : q₁ (xR, yT) = q₂ (xR, yT)) :
    q₁ = q₂ := by
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := hq₁.sub hq₂
  have hLB0 : c₀ + c₁ * xL + c₂ * yB + c₃ * xL * yB = 0 := by have := hc (xL, yB); linarith
  have hRB0 : c₀ + c₁ * xR + c₂ * yB + c₃ * xR * yB = 0 := by have := hc (xR, yB); linarith
  have hLT0 : c₀ + c₁ * xL + c₂ * yT + c₃ * xL * yT = 0 := by have := hc (xL, yT); linarith
  have hRT0 : c₀ + c₁ * xR + c₂ * yT + c₃ * xR * yT = 0 := by have := hc (xR, yT); linarith
  have hx_ne : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy_ne : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  have hc₃ : c₃ = 0 :=
    (mul_eq_zero.mp (show (xR - xL) * (yT - yB) * c₃ = 0 by linarith)).resolve_left
      (mul_ne_zero hx_ne hy_ne)
  subst hc₃
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp (show (xR - xL) * c₁ = 0 by linarith)).resolve_left hx_ne
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp (show (yT - yB) * c₂ = 0 by linarith)).resolve_left hy_ne
  subst hc₁; subst hc₂
  have hc₀ : c₀ = 0 := by linarith
  subst hc₀
  funext p; have := hc p; linarith

/-- **Existence and Uniqueness of Planar $Q^1$ Nodal Interpolation**: for `xL < xR` and `yB < yT`,
there exists a unique planar bilinear function on `ℝ × ℝ` taking prescribed values at the four
corners of `rectSet xL xR yB yT`. -/
theorem existsUnique_isBilinearFunction_corners {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) (vLB vRB vLT vRT : ℝ) :
    ∃! q : ℝ × ℝ → ℝ, IsBilinearFunction q ∧
      q (xL, yB) = vLB ∧ q (xR, yB) = vRB ∧ q (xL, yT) = vLT ∧ q (xR, yT) = vRT := by
  refine ⟨q1CornerInterp xL xR yB yT vLB vRB vLT vRT,
    ⟨isBilinearFunction_q1CornerInterp ..,
      q1CornerInterp_bottomLeft hx hy .., q1CornerInterp_bottomRight hx hy ..,
      q1CornerInterp_topLeft hx hy .., q1CornerInterp_topRight hx hy ..⟩, ?_⟩
  rintro q ⟨hq, h1, h2, h3, h4⟩
  exact hq.eq_of_eq_on_corners hx hy (isBilinearFunction_q1CornerInterp ..)
    (h1.trans (q1CornerInterp_bottomLeft hx hy ..).symm)
    (h2.trans (q1CornerInterp_bottomRight hx hy ..).symm)
    (h3.trans (q1CornerInterp_topLeft hx hy ..).symm)
    (h4.trans (q1CornerInterp_topRight hx hy ..).symm)

/-- **Exact $Q^1$ Reproduction**: `q1CornerInterp` reproduces every `IsBilinearFunction`
identically on all of `ℝ × ℝ` when `xL < xR` and `yB < yT`. -/
theorem IsBilinearFunction.q1CornerInterp_eq {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) {q : ℝ × ℝ → ℝ} (hq : IsBilinearFunction q) (p : ℝ × ℝ) :
    q1CornerInterp xL xR yB yT (q (xL, yB)) (q (xR, yB)) (q (xL, yT)) (q (xR, yT)) p = q p := by
  refine congrFun
    ((isBilinearFunction_q1CornerInterp ..).eq_of_eq_on_corners hx hy hq ?_ ?_ ?_ ?_) p
  · exact q1CornerInterp_bottomLeft hx hy ..
  · exact q1CornerInterp_bottomRight hx hy ..
  · exact q1CornerInterp_topLeft hx hy ..
  · exact q1CornerInterp_topRight hx hy ..

/-- Affine formula for `q1CornerInterp` along the bottom edge `y = yB`. -/
theorem q1CornerInterp_bottom_edge {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT x : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (x, yB) =
      (1 - (x - xL) / (xR - xL)) * vLB + ((x - xL) / (xR - xL)) * vRB := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp only [q1CornerInterp_def, sub_self, zero_div, mul_zero, zero_mul, add_zero, div_self hy0,
    mul_one]
  field_simp [hx0]; ring

/-- Affine formula for `q1CornerInterp` along the top edge `y = yT`. -/
theorem q1CornerInterp_top_edge {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT x : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (x, yT) =
      (1 - (x - xL) / (xR - xL)) * vLT + ((x - xL) / (xR - xL)) * vRT := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp only [q1CornerInterp_def, sub_self, zero_div, mul_zero, zero_mul, zero_add, div_self hy0,
    mul_one]
  field_simp [hx0]; ring

/-- Affine formula for `q1CornerInterp` along the left edge `x = xL`. -/
theorem q1CornerInterp_left_edge {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT y : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (xL, y) =
      (1 - (y - yB) / (yT - yB)) * vLB + ((y - yB) / (yT - yB)) * vLT := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp only [q1CornerInterp_def, sub_self, zero_div, zero_mul, add_zero, div_self hx0, one_mul]
  field_simp [hy0]; ring

/-- Affine formula for `q1CornerInterp` along the right edge `x = xR`. -/
theorem q1CornerInterp_right_edge {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    (vLB vRB vLT vRT y : ℝ) :
    q1CornerInterp xL xR yB yT vLB vRB vLT vRT (xR, y) =
      (1 - (y - yB) / (yT - yB)) * vRB + ((y - yB) / (yT - yB)) * vRT := by
  have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
  simp only [q1CornerInterp_def, sub_self, zero_div, zero_mul, zero_add, div_self hx0, one_mul]
  field_simp [hy0]; ring

/-- **Conforming Inter-Element Continuity Across a Shared Vertical Edge**: on horizontally
adjacent cells `[xL, xM] × [yB, yT]` and `[xM, xR] × [yB, yT]` sharing nodal values `vMB`, `vMT`
at `(xM, yB)` and `(xM, yT)`, the two $Q^1$ interpolants agree at every point `(xM, y)`. -/
theorem q1CornerInterp_shared_vertical_edge {xL xM xR yB yT : ℝ}
    (hxL : xL < xM) (hxR : xM < xR) (hy : yB < yT) (vLB vMB vRB vLT vMT vRT y : ℝ) :
    q1CornerInterp xL xM yB yT vLB vMB vLT vMT (xM, y) =
      q1CornerInterp xM xR yB yT vMB vRB vMT vRT (xM, y) := by
  rw [q1CornerInterp_right_edge hxL hy, q1CornerInterp_left_edge hxR hy]

/-- **Conforming Inter-Element Continuity Across a Shared Horizontal Edge**: on vertically
adjacent cells `[xL, xR] × [yB, yM]` and `[xL, xR] × [yM, yT]` sharing nodal values `vLM`, `vRM`
at `(xL, yM)` and `(xR, yM)`, the two $Q^1$ interpolants agree at every point `(x, yM)`. -/
theorem q1CornerInterp_shared_horizontal_edge {xL xR yB yM yT : ℝ}
    (hx : xL < xR) (hyB : yB < yM) (hyT : yM < yT) (vLB vRB vLM vRM vLT vRT x : ℝ) :
    q1CornerInterp xL xR yB yM vLB vRB vLM vRM (x, yM) =
      q1CornerInterp xL xR yM yT vLM vRM vLT vRT (x, yM) := by
  rw [q1CornerInterp_top_edge hx hyB, q1CornerInterp_bottom_edge hx hyT]

/-- One-dimensional Rolle error bound for linear endpoint interpolation on `[a, b]`. -/
private lemma abs_sub_linear_interp_1d_le {a b M t : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hM : ∀ s ∈ Set.Icc a b, |deriv (deriv g) s| ≤ M)
    (ht : t ∈ Set.Icc a b) :
    |g t - ((1 - (t - a) / (b - a)) * g a + ((t - a) / (b - a)) * g b)| ≤
      (1 / 8) * M * (b - a) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · simp only [sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero, abs_zero]
    positivity
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · simp only [div_self hba.ne', sub_self, zero_mul, one_mul, zero_add, abs_zero]
    positivity
  set L : ℝ → ℝ := fun s ↦ (1 - (s - a) / (b - a)) * g a + ((s - a) / (b - a)) * g b
  have hta_ne : t - a ≠ 0 := sub_ne_zero.mpr hta.ne'
  have htb_ne : t - b ≠ 0 := sub_ne_zero.mpr htb.ne
  set K : ℝ := (g t - L t) / ((t - a) * (t - b))
  set φ : ℝ → ℝ := fun s ↦ g s - L s - K * ((s - a) * (s - b))
  have hg_diff : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hg'_diff : Differentiable ℝ (deriv g) :=
    ((show ContDiff ℝ (1 + 1) g from hg).deriv').differentiable one_ne_zero
  have hL_deriv : ∀ s, HasDerivAt L ((g b - g a) / (b - a)) s := fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ (u - a) / (b - a)) (1 / (b - a)) s := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id' s).sub_const a).mul_const (b - a)⁻¹
    convert ((hasDerivAt_const s (1 : ℝ)).sub hd).mul_const (g a) |>.add
      (hd.mul_const (g b)) using 1
    field_simp [hba.ne']
    ring
  have hquad_deriv : ∀ s, HasDerivAt (fun u ↦ K * ((u - a) * (u - b)))
      (K * (2 * s - a - b)) s := fun s ↦ by
    have hmul : HasDerivAt (fun u ↦ K * ((u - a) * (u - b)))
        (K * ((1 - 0) * (s - b) + (s - a) * (1 - 0))) s :=
      (((hasDerivAt_id' s).sub (hasDerivAt_const s a)).mul
        ((hasDerivAt_id' s).sub (hasDerivAt_const s b))).const_mul K
    exact hmul.congr_deriv (by ring)
  have hφ_deriv : ∀ s, HasDerivAt φ
      (deriv g s - (g b - g a) / (b - a) - K * (2 * s - a - b)) s := fun s ↦
    ((hg_diff s).hasDerivAt.sub (hL_deriv s)).sub (hquad_deriv s)
  have hφ_cont : Continuous φ :=
    Differentiable.continuous fun s ↦ (hφ_deriv s).differentiableAt
  have hφa : φ a = 0 := by simp [φ, L]
  have hφb : φ b = 0 := by simp [φ, L, div_self hba.ne']
  have hφt : φ t = 0 := by
    simp only [φ, K]
    rw [div_mul_cancel₀ _ (mul_ne_zero hta_ne htb_ne)]; ring
  obtain ⟨c₁, hc₁_mem, hc₁_zero⟩ :=
    exists_deriv_eq_zero hta hφ_cont.continuousOn (by rw [hφa, hφt])
  obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ :=
    exists_deriv_eq_zero htb hφ_cont.continuousOn (by rw [hφt, hφb])
  have hc₁_lt_c₂ : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
  have hφ'_eq : deriv φ = fun s ↦ deriv g s - (g b - g a) / (b - a) - K * (2 * s - a - b) :=
    funext fun s ↦ (hφ_deriv s).deriv
  have hφ'_deriv : ∀ s, HasDerivAt (deriv φ) (deriv (deriv g) s - 2 * K) s := fun s ↦ by
    rw [hφ'_eq]
    have hlin : HasDerivAt (fun u : ℝ ↦ K * (2 * u - a - b)) (2 * K) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ K * (2 * u - a - b)) (K * (2 * 1 - 0 - 0)) s :=
        ((((hasDerivAt_id' s).const_mul (2 : ℝ)).sub (hasDerivAt_const s a)).sub
          (hasDerivAt_const s b)).const_mul K
      exact h1.congr_deriv (by ring)
    exact ((hg'_diff s).hasDerivAt.sub_const ((g b - g a) / (b - a))).sub hlin
  have hφ'_cont : Continuous (deriv φ) :=
    Differentiable.continuous fun s ↦ (hφ'_deriv s).differentiableAt
  obtain ⟨ζ, hζ_mem, hζ_zero⟩ :=
    exists_deriv_eq_zero hc₁_lt_c₂ hφ'_cont.continuousOn (by rw [hc₁_zero, hc₂_zero])
  rw [(hφ'_deriv ζ).deriv] at hζ_zero
  have hζ_Icc : ζ ∈ Set.Icc a b :=
    ⟨(hc₁_mem.1.trans hζ_mem.1).le, (hζ_mem.2.trans hc₂_mem.2).le⟩
  have hK_eq : K = deriv (deriv g) ζ / 2 := by linarith
  have hgt_eq : g t - L t = K * ((t - a) * (t - b)) := by
    simp only [K]
    exact (div_mul_cancel₀ _ (mul_ne_zero hta_ne htb_ne)).symm
  have hprod_le : |(t - a) * (t - b)| ≤ (b - a) ^ 2 / 4 := by
    have hneg : (t - a) * (t - b) = -((t - a) * (b - t)) := by ring
    rw [hneg, abs_neg, abs_of_pos (mul_pos (sub_pos.mpr hta) (sub_pos.mpr htb))]
    have hsq : 0 ≤ ((t - a) - (b - t)) ^ 2 := sq_nonneg _
    linarith
  calc |g t - L t|
      = |deriv (deriv g) ζ / 2| * |(t - a) * (t - b)| := by
        rw [hgt_eq, hK_eq, abs_mul]
    _ = (|deriv (deriv g) ζ| / 2) * |(t - a) * (t - b)| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (M / 2) * ((b - a) ^ 2 / 4) :=
        mul_le_mul (div_le_div_of_nonneg_right (hM ζ hζ_Icc) (by norm_num)) hprod_le
          (abs_nonneg _) (by positivity)
    _ = (1 / 8) * M * (b - a) ^ 2 := by ring

/-- **Anisotropic $Q^1$ Nodal Interpolation Error Bound**: for a $C^2$ function
`f : ℝ × ℝ → ℝ` whose pure second partial derivatives on `rectSet xL xR yB yT` (`xL < xR`,
`yB < yT`) satisfy `|∂_x^2 f| ≤ Mxx` and `|∂_y^2 f| ≤ Myy`, the nodal $Q^1$ corner interpolant
satisfies
`|f p - q1CornerInterp ... p| ≤ (1 / 8) * Mxx * (xR - xL) ^ 2 + (1 / 8) * Myy * (yT - yB) ^ 2`
for every `p ∈ rectSet xL xR yB yT`. -/
theorem abs_sub_q1CornerInterp_le {xL xR yB yT Mxx Myy : ℝ}
    (hx : xL < xR) (hy : yB < yT) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hMxx : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun x ↦ f (x, q.2)) q.1| ≤ Mxx)
    (hMyy : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun y ↦ f (q.1, y)) q.2| ≤ Myy)
    {p : ℝ × ℝ} (hp : p ∈ rectSet xL xR yB yT) :
    |f p - q1CornerInterp xL xR yB yT
        (f (xL, yB)) (f (xR, yB)) (f (xL, yT)) (f (xR, yT)) p| ≤
      (1 / 8) * Mxx * (xR - xL) ^ 2 + (1 / 8) * Myy * (yT - yB) ^ 2 := by
  rcases p with ⟨x, y⟩
  rw [mem_rectSet_iff] at hp
  set ξ := (x - xL) / (xR - xL)
  set η := (y - yB) / (yT - yB)
  have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.mpr hp.2.1) (sub_pos.mpr hy).le
  have h1η0 : 0 ≤ 1 - η :=
    sub_nonneg.mpr ((div_le_one (sub_pos.mpr hy)).mpr (sub_le_sub_right hp.2.2 yB))
  have hfy : ContDiff ℝ 2 (fun s ↦ f (x, s)) := hf.comp (by fun_prop)
  have hfxB : ContDiff ℝ 2 (fun s ↦ f (s, yB)) := hf.comp (by fun_prop)
  have hfxT : ContDiff ℝ 2 (fun s ↦ f (s, yT)) := hf.comp (by fun_prop)
  have herr_y : |f (x, y) - ((1 - η) * f (x, yB) + η * f (x, yT))| ≤
      (1 / 8) * Myy * (yT - yB) ^ 2 :=
    abs_sub_linear_interp_1d_le hy hfy (fun s hs ↦ hMyy (x, s) ⟨hp.1, hs⟩) hp.2
  have herr_xB : |f (x, yB) - ((1 - ξ) * f (xL, yB) + ξ * f (xR, yB))| ≤
      (1 / 8) * Mxx * (xR - xL) ^ 2 :=
    abs_sub_linear_interp_1d_le hx hfxB
      (fun s hs ↦ hMxx (s, yB) ⟨hs, ⟨le_rfl, hy.le⟩⟩) hp.1
  have herr_xT : |f (x, yT) - ((1 - ξ) * f (xL, yT) + ξ * f (xR, yT))| ≤
      (1 / 8) * Mxx * (xR - xL) ^ 2 :=
    abs_sub_linear_interp_1d_le hx hfxT
      (fun s hs ↦ hMxx (s, yT) ⟨hs, ⟨hy.le, le_rfl⟩⟩) hp.1
  set Iy := (1 - η) * f (x, yB) + η * f (x, yT)
  set Q := q1CornerInterp xL xR yB yT (f (xL, yB)) (f (xR, yB)) (f (xL, yT)) (f (xR, yT)) (x, y)
  have hsplit : f (x, y) - Q = (f (x, y) - Iy) + (Iy - Q) := by ring
  have hIyQ : Iy - Q =
      (1 - η) * (f (x, yB) - ((1 - ξ) * f (xL, yB) + ξ * f (xR, yB))) +
        η * (f (x, yT) - ((1 - ξ) * f (xL, yT) + ξ * f (xR, yT))) := by
    have hx0 : xR - xL ≠ 0 := sub_ne_zero.mpr hx.ne'
    have hy0 : yT - yB ≠ 0 := sub_ne_zero.mpr hy.ne'
    simp only [Iy, Q, q1CornerInterp_def, ξ, η]
    field_simp [hx0, hy0]
    ring
  have herr_x : |Iy - Q| ≤ (1 / 8) * Mxx * (xR - xL) ^ 2 := by
    rw [hIyQ]
    calc |(1 - η) * (f (x, yB) - ((1 - ξ) * f (xL, yB) + ξ * f (xR, yB))) +
            η * (f (x, yT) - ((1 - ξ) * f (xL, yT) + ξ * f (xR, yT)))|
        ≤ |(1 - η) * (f (x, yB) - ((1 - ξ) * f (xL, yB) + ξ * f (xR, yB)))| +
            |η * (f (x, yT) - ((1 - ξ) * f (xL, yT) + ξ * f (xR, yT)))| := abs_add_le _ _
      _ = (1 - η) * |f (x, yB) - ((1 - ξ) * f (xL, yB) + ξ * f (xR, yB))| +
            η * |f (x, yT) - ((1 - ξ) * f (xL, yT) + ξ * f (xR, yT))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1η0, abs_of_nonneg hη0]
      _ ≤ (1 - η) * ((1 / 8) * Mxx * (xR - xL) ^ 2) +
            η * ((1 / 8) * Mxx * (xR - xL) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left herr_xB h1η0)
            (mul_le_mul_of_nonneg_left herr_xT hη0)
      _ = (1 / 8) * Mxx * (xR - xL) ^ 2 := by ring
  rw [hsplit]
  linarith [abs_add_le (f (x, y) - Iy) (Iy - Q)]

end Q1CornerInterp

/-! ### 4. Bilinear Lagrangian Deformation Map, Jacobian Determinant, and Corner Areas -/

section BilinearDeform

/-- Planar Lagrangian cell-deformation map `(x, y) ↦ (x + τ * α(x, y), y + τ * β(x, y))`. -/
def bilinearDeformMap (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + τ * α p, p.2 + τ * β p)

theorem bilinearDeformMap_def (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    bilinearDeformMap α β τ p = (p.1 + τ * α p, p.2 + τ * β p) :=
  rfl

@[simp, grind =]
theorem bilinearDeformMap_fst (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    (bilinearDeformMap α β τ p).1 = p.1 + τ * α p :=
  rfl

@[simp, grind =]
theorem bilinearDeformMap_snd (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    (bilinearDeformMap α β τ p).2 = p.2 + τ * β p :=
  rfl

@[simp, grind =]
theorem bilinearDeformMap_zero (α β : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bilinearDeformMap α β 0 p = p := by
  ext <;> simp

/-- Explicit Fréchet derivative operator of `bilinearDeformMap α β τ` at `p : ℝ × ℝ`. -/
noncomputable def bilinearDeformFDeriv (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (((1 + τ * deriv (fun x ↦ α (x, p.2)) p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((τ * deriv (fun y ↦ α (p.1, y)) p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  (((τ * deriv (fun x ↦ β (x, p.2)) p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((1 + τ * deriv (fun y ↦ β (p.1, y)) p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp, grind =]
theorem bilinearDeformFDeriv_fst (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p w : ℝ × ℝ) :
    (bilinearDeformFDeriv α β τ p w).1 =
      (1 + τ * deriv (fun x ↦ α (x, p.2)) p.1) * w.1 +
        (τ * deriv (fun y ↦ α (p.1, y)) p.2) * w.2 :=
  rfl

@[simp, grind =]
theorem bilinearDeformFDeriv_snd (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p w : ℝ × ℝ) :
    (bilinearDeformFDeriv α β τ p w).2 =
      (τ * deriv (fun x ↦ β (x, p.2)) p.1) * w.1 +
        (1 + τ * deriv (fun y ↦ β (p.1, y)) p.2) * w.2 :=
  rfl

/-- Jacobian determinant `(1 + τ ∂_x α)(1 + τ ∂_y β) - τ^2 ∂_y α ∂_x β` of
`bilinearDeformMap α β τ` at `p : ℝ × ℝ`. -/
noncomputable def bilinearJacobianDet (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + τ * deriv (fun x ↦ α (x, p.2)) p.1) * (1 + τ * deriv (fun y ↦ β (p.1, y)) p.2) -
    τ ^ 2 * deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1

theorem bilinearJacobianDet_def (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    bilinearJacobianDet α β τ p =
      (1 + τ * deriv (fun x ↦ α (x, p.2)) p.1) * (1 + τ * deriv (fun y ↦ β (p.1, y)) p.2) -
        τ ^ 2 * deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1 :=
  rfl

@[simp, grind =]
theorem bilinearJacobianDet_zero (α β : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bilinearJacobianDet α β 0 p = 1 := by
  simp [bilinearJacobianDet_def]

/-- Leading-order backward-time (`τ = -dt`) expansion of `bilinearJacobianDet`:
`1 - dt * (∂_x α + ∂_y β) + dt^2 * (∂_x α ∂_y β - ∂_y α ∂_x β)`. -/
theorem bilinearJacobianDet_neg_eq (α β : ℝ × ℝ → ℝ) (dt : ℝ) (p : ℝ × ℝ) :
    bilinearJacobianDet α β (-dt) p =
      1 - dt * (deriv (fun x ↦ α (x, p.2)) p.1 + deriv (fun y ↦ β (p.1, y)) p.2) +
        dt ^ 2 * (deriv (fun x ↦ α (x, p.2)) p.1 * deriv (fun y ↦ β (p.1, y)) p.2 -
          deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1) := by
  rw [bilinearJacobianDet_def]
  ring

private lemma hasFDerivAt_scalar_planar {γ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ p) :
    HasFDerivAt γ
      (deriv (fun x ↦ γ (x, p.2)) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y ↦ γ (p.1, y)) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hL := hγ.hasFDerivAt
  have hx : HasDerivAt (fun x : ℝ ↦ γ (x, p.2)) ((fderiv ℝ γ p) (1, 0)) p.1 := by
    have hin : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact hL.comp_hasDerivAt p.1 hin
  have hy : HasDerivAt (fun y : ℝ ↦ γ (p.1, y)) ((fderiv ℝ γ p) (0, 1)) p.2 := by
    have hin : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact hL.comp_hasDerivAt p.2 hin
  convert hL using 1
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_rhs => rw [hw]
  rw [map_add, map_smul, map_smul, hx.deriv, hy.deriv]
  simp [mul_comm]

/-- **Fréchet Derivative of `bilinearDeformMap`**: whenever `α` and `β` are differentiable at `p`,
`bilinearDeformMap α β τ` has Fréchet derivative `bilinearDeformFDeriv α β τ p` at `p`. -/
theorem hasFDerivAt_bilinearDeformMap {α β : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) (τ : ℝ) :
    HasFDerivAt (bilinearDeformMap α β τ) (bilinearDeformFDeriv α β τ p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + τ * α q)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + τ • (deriv (fun x ↦ α (x, p.2)) p.1 •
        ContinuousLinearMap.fst ℝ ℝ ℝ + deriv (fun y ↦ α (p.1, y)) p.2 •
        ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.add ((hasFDerivAt_scalar_planar hα).const_mul τ)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 + τ * β q)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + τ • (deriv (fun x ↦ β (x, p.2)) p.1 •
        ContinuousLinearMap.fst ℝ ℝ ℝ + deriv (fun y ↦ β (p.1, y)) p.2 •
        ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_snd.add ((hasFDerivAt_scalar_planar hβ).const_mul τ)
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp [bilinearDeformFDeriv]

/-- The continuous-linear-map determinant `(bilinearDeformFDeriv α β τ p).det` equals
`bilinearJacobianDet α β τ p`. -/
theorem det_bilinearDeformFDeriv (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    (bilinearDeformFDeriv α β τ p).det = bilinearJacobianDet α β τ p := by
  have hr0 (v : ℝ × ℝ) : (Module.Basis.finTwoProd ℝ).repr v 0 = v.1 :=
    congrFun (Module.Basis.coe_finTwoProd_repr v) 0
  have hr1 (v : ℝ × ℝ) : (Module.Basis.finTwoProd ℝ).repr v 1 = v.2 :=
    congrFun (Module.Basis.coe_finTwoProd_repr v) 1
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, hr0, hr1,
    bilinearDeformFDeriv_fst, bilinearDeformFDeriv_snd, bilinearJacobianDet_def]
  ring

theorem linearMap_det_bilinearDeformFDeriv (α β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    LinearMap.det (bilinearDeformFDeriv α β τ p).toLinearMap = bilinearJacobianDet α β τ p :=
  det_bilinearDeformFDeriv α β τ p

/-- Whenever `α` and `β` are differentiable at `p`, `(fderiv ℝ (bilinearDeformMap α β τ) p).det`
equals `bilinearJacobianDet α β τ p`. -/
theorem det_fderiv_bilinearDeformMap {α β : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) (τ : ℝ) :
    (fderiv ℝ (bilinearDeformMap α β τ) p).det = bilinearJacobianDet α β τ p := by
  rw [(hasFDerivAt_bilinearDeformMap hα hβ τ).fderiv, det_bilinearDeformFDeriv]

theorem IsBilinearFunction.contDiff_bilinearDeformMap {α β : ℝ × ℝ → ℝ}
    (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (bilinearDeformMap α β τ) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.1 + τ * α p) :=
    contDiff_fst.add (contDiff_const.mul hα.contDiff)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 + τ * β p) :=
    contDiff_snd.add (contDiff_const.mul hβ.contDiff)
  exact h1.prodMk h2

theorem IsBilinearFunction.bilinearDeformMap_horizontal_affine {α β : ℝ × ℝ → ℝ}
    (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ x₀ x₁ y θ : ℝ) :
    bilinearDeformMap α β τ ((1 - θ) * x₀ + θ * x₁, y) =
      (1 - θ) • bilinearDeformMap α β τ (x₀, y) + θ • bilinearDeformMap α β τ (x₁, y) := by
  ext
  · simp only [bilinearDeformMap_fst, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      hα.horizontal_affine_comb]
    ring
  · simp only [bilinearDeformMap_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      hβ.horizontal_affine_comb]
    ring

theorem IsBilinearFunction.bilinearDeformMap_vertical_affine {α β : ℝ × ℝ → ℝ}
    (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ x y₀ y₁ η : ℝ) :
    bilinearDeformMap α β τ (x, (1 - η) * y₀ + η * y₁) =
      (1 - η) • bilinearDeformMap α β τ (x, y₀) + η • bilinearDeformMap α β τ (x, y₁) := by
  ext
  · simp only [bilinearDeformMap_fst, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      hα.vertical_affine_comb]
    ring
  · simp only [bilinearDeformMap_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      hβ.vertical_affine_comb]
    ring

theorem IsBilinearFunction.isBilinearFunction_deformFst {α β : ℝ × ℝ → ℝ}
    (hα : IsBilinearFunction α) (τ : ℝ) :
    IsBilinearFunction (fun p ↦ (bilinearDeformMap α β τ p).1) :=
  isBilinearFunction_fst.add (hα.smul τ)

theorem IsBilinearFunction.isBilinearFunction_deformSnd {α β : ℝ × ℝ → ℝ}
    (hβ : IsBilinearFunction β) (τ : ℝ) :
    IsBilinearFunction (fun p ↦ (bilinearDeformMap α β τ p).2) :=
  isBilinearFunction_snd.add (hβ.smul τ)

theorem IsBilinearFunction.deriv_deform_fst_x {α : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α)
    (β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    deriv (fun s ↦ (bilinearDeformMap α β τ (s, p.2)).1) p.1 =
      1 + τ * deriv (fun x ↦ α (x, p.2)) p.1 := by
  have hd : HasDerivAt (fun s ↦ s + τ * α (s, p.2)) (1 + τ * deriv (fun x ↦ α (x, p.2)) p.1) p.1 :=
    (hasDerivAt_id' p.1).add ((hα.hasDerivAt_horizontal p.1 p.2).const_mul τ)
  simpa only [bilinearDeformMap_fst] using hd.deriv

theorem IsBilinearFunction.deriv_deform_fst_y {α : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α)
    (β : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    deriv (fun s ↦ (bilinearDeformMap α β τ (p.1, s)).1) p.2 =
      τ * deriv (fun y ↦ α (p.1, y)) p.2 := by
  have hd : HasDerivAt (fun s ↦ p.1 + τ * α (p.1, s))
      (0 + τ * deriv (fun y ↦ α (p.1, y)) p.2) p.2 :=
    (hasDerivAt_const p.2 p.1).add ((hα.hasDerivAt_vertical p.1 p.2).const_mul τ)
  simpa only [bilinearDeformMap_fst, zero_add] using hd.deriv

theorem IsBilinearFunction.deriv_deform_snd_x (α : ℝ × ℝ → ℝ) {β : ℝ × ℝ → ℝ}
    (hβ : IsBilinearFunction β) (τ : ℝ) (p : ℝ × ℝ) :
    deriv (fun s ↦ (bilinearDeformMap α β τ (s, p.2)).2) p.1 =
      τ * deriv (fun x ↦ β (x, p.2)) p.1 := by
  have hd : HasDerivAt (fun s ↦ p.2 + τ * β (s, p.2))
      (0 + τ * deriv (fun x ↦ β (x, p.2)) p.1) p.1 :=
    (hasDerivAt_const p.1 p.2).add ((hβ.hasDerivAt_horizontal p.1 p.2).const_mul τ)
  simpa only [bilinearDeformMap_snd, zero_add] using hd.deriv

theorem IsBilinearFunction.deriv_deform_snd_y (α : ℝ × ℝ → ℝ) {β : ℝ × ℝ → ℝ}
    (hβ : IsBilinearFunction β) (τ : ℝ) (p : ℝ × ℝ) :
    deriv (fun s ↦ (bilinearDeformMap α β τ (p.1, s)).2) p.2 =
      1 + τ * deriv (fun y ↦ β (p.1, y)) p.2 := by
  have hd : HasDerivAt (fun s ↦ s + τ * β (p.1, s)) (1 + τ * deriv (fun y ↦ β (p.1, y)) p.2) p.2 :=
    (hasDerivAt_id' p.2).add ((hβ.hasDerivAt_vertical p.1 p.2).const_mul τ)
  simpa only [bilinearDeformMap_snd] using hd.deriv

/-- **Bilinearity of the Planar Bilinear Deformation Jacobian**: whenever `α` and `β` are planar
bilinear functions, `bilinearJacobianDet α β τ` is also a planar bilinear function (in fact
affine, since the quadratic $x y$ cross-terms cancel identically). -/
theorem isBilinearFunction_bilinearJacobianDet {α β : ℝ × ℝ → ℝ}
    (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    IsBilinearFunction (bilinearJacobianDet α β τ) := by
  obtain ⟨_, a₁, a₂, a₃, _, hαx, hαy⟩ := hα.exists_coeffs_and_derivs
  obtain ⟨_, b₁, b₂, b₃, _, hβx, hβy⟩ := hβ.exists_coeffs_and_derivs
  refine ⟨(1 + τ * a₁) * (1 + τ * b₂) - τ ^ 2 * a₂ * b₁,
    τ * ((1 + τ * a₁) * b₃ - τ * a₃ * b₁),
    τ * ((1 + τ * b₂) * a₃ - τ * a₂ * b₃), 0, fun p ↦ ?_⟩
  rw [bilinearJacobianDet_def, hαx, hαy, hβx, hβy]; ring

/-- Two-dimensional scalar cross product (2×2 determinant) `u.1 * v.2 - u.2 * v.1` on `ℝ × ℝ`. -/
def planarCross (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

theorem planarCross_def (u v : ℝ × ℝ) : planarCross u v = u.1 * v.2 - u.2 * v.1 :=
  rfl

@[simp, grind =]
theorem planarCross_self (u : ℝ × ℝ) : planarCross u u = 0 := by
  simp only [planarCross_def]; ring

theorem planarCross_antisymm (u v : ℝ × ℝ) : planarCross u v = -planarCross v u := by
  simp only [planarCross_def]; ring

theorem planarCross_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    planarCross (c • u) v = c * planarCross u v := by
  simp only [planarCross_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem planarCross_smul_right (c : ℝ) (u v : ℝ × ℝ) :
    planarCross u (c • v) = c * planarCross u v := by
  simp only [planarCross_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Signed area of the bottom-left corner triangle `(V_LB, V_RB, V_LT)` of the deformed
quadrilateral under `Φ : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def quadCornerAreaLB (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  (1 / 2) * planarCross (Φ (xR, yB) - Φ (xL, yB)) (Φ (xL, yT) - Φ (xL, yB))

/-- Signed area of the bottom-right corner triangle `(V_RB, V_RT, V_LB)` of the deformed
quadrilateral under `Φ : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def quadCornerAreaRB (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  (1 / 2) * planarCross (Φ (xR, yT) - Φ (xR, yB)) (Φ (xL, yB) - Φ (xR, yB))

/-- Signed area of the top-left corner triangle `(V_LT, V_LB, V_RT)` of the deformed
quadrilateral under `Φ : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def quadCornerAreaLT (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  (1 / 2) * planarCross (Φ (xL, yB) - Φ (xL, yT)) (Φ (xR, yT) - Φ (xL, yT))

/-- Signed area of the top-right corner triangle `(V_RT, V_LT, V_RB)` of the deformed
quadrilateral under `Φ : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def quadCornerAreaRT (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  (1 / 2) * planarCross (Φ (xL, yT) - Φ (xR, yT)) (Φ (xR, yB) - Φ (xR, yT))

theorem quadCornerAreaLB_def (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) :
    quadCornerAreaLB xL xR yB yT Φ =
      (1 / 2) * planarCross (Φ (xR, yB) - Φ (xL, yB)) (Φ (xL, yT) - Φ (xL, yB)) :=
  rfl

theorem quadCornerAreaRB_def (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) :
    quadCornerAreaRB xL xR yB yT Φ =
      (1 / 2) * planarCross (Φ (xR, yT) - Φ (xR, yB)) (Φ (xL, yB) - Φ (xR, yB)) :=
  rfl

theorem quadCornerAreaLT_def (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) :
    quadCornerAreaLT xL xR yB yT Φ =
      (1 / 2) * planarCross (Φ (xL, yB) - Φ (xL, yT)) (Φ (xR, yT) - Φ (xL, yT)) :=
  rfl

theorem quadCornerAreaRT_def (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) :
    quadCornerAreaRT xL xR yB yT Φ =
      (1 / 2) * planarCross (Φ (xL, yT) - Φ (xR, yT)) (Φ (xR, yB) - Φ (xR, yT)) :=
  rfl

/-- Diagonal-split area consistency: the two opposite-corner area sums coincide for any vertex map
`Φ : ℝ × ℝ → ℝ × ℝ`. -/
theorem quadCornerAreaLB_add_quadCornerAreaRT (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) :
    quadCornerAreaLB xL xR yB yT Φ + quadCornerAreaRT xL xR yB yT Φ =
      quadCornerAreaRB xL xR yB yT Φ + quadCornerAreaLT xL xR yB yT Φ := by
  simp only [quadCornerAreaLB_def, quadCornerAreaRB_def, quadCornerAreaLT_def,
    quadCornerAreaRT_def, planarCross_def, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma bilinear_edge_add_x {γ : ℝ × ℝ → ℝ} (hγ : IsBilinearFunction γ)
    (xL xR y₀ x : ℝ) :
    γ (xR, y₀) = γ (xL, y₀) + (xR - xL) * deriv (fun s ↦ γ (s, y₀)) x := by
  rcases hγ with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hd : HasDerivAt (fun s ↦ γ (s, y₀)) (c₁ + c₃ * y₀) x := by
    simpa only [fun s ↦ hc (s, y₀)] using hasDerivAt_bilinear_x c₀ c₁ c₂ c₃ x y₀
  rw [hd.deriv, hc (xR, y₀), hc (xL, y₀)]; ring

private lemma bilinear_edge_add_y {γ : ℝ × ℝ → ℝ} (hγ : IsBilinearFunction γ)
    (x₀ yB yT y : ℝ) :
    γ (x₀, yT) = γ (x₀, yB) + (yT - yB) * deriv (fun s ↦ γ (x₀, s)) y := by
  rcases hγ with ⟨c₀, c₁, c₂, c₃, hc⟩
  have hd : HasDerivAt (fun s ↦ γ (x₀, s)) (c₂ + c₃ * x₀) y := by
    simpa only [fun s ↦ hc (x₀, s)] using hasDerivAt_bilinear_y c₀ c₁ c₂ c₃ x₀ y
  rw [hd.deriv, hc (x₀, yT), hc (x₀, yB)]; ring

/-- Twice the bottom-left corner signed area equals `(xR - xL) * (yT - yB)` times the Jacobian
determinant at `(xL, yB)`. -/
theorem two_mul_quadCornerAreaLB_bilinearDeformMap (xL xR yB yT : ℝ)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    2 * quadCornerAreaLB xL xR yB yT (bilinearDeformMap α β τ) =
      (xR - xL) * (yT - yB) * bilinearJacobianDet α β τ (xL, yB) := by
  simp only [quadCornerAreaLB_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
    bilinearDeformMap_fst, bilinearDeformMap_snd, bilinearJacobianDet_def]
  rw [bilinear_edge_add_x hα xL xR yB xL, bilinear_edge_add_x hβ xL xR yB xL,
    bilinear_edge_add_y hα xL yB yT yB, bilinear_edge_add_y hβ xL yB yT yB]; ring

/-- Twice the bottom-right corner signed area equals `(xR - xL) * (yT - yB)` times the Jacobian
determinant at `(xR, yB)`. -/
theorem two_mul_quadCornerAreaRB_bilinearDeformMap (xL xR yB yT : ℝ)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    2 * quadCornerAreaRB xL xR yB yT (bilinearDeformMap α β τ) =
      (xR - xL) * (yT - yB) * bilinearJacobianDet α β τ (xR, yB) := by
  simp only [quadCornerAreaRB_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
    bilinearDeformMap_fst, bilinearDeformMap_snd, bilinearJacobianDet_def]
  rw [bilinear_edge_add_x hα xR xL yB xR, bilinear_edge_add_x hβ xR xL yB xR,
    bilinear_edge_add_y hα xR yB yT yB, bilinear_edge_add_y hβ xR yB yT yB]; ring

/-- Twice the top-left corner signed area equals `(xR - xL) * (yT - yB)` times the Jacobian
determinant at `(xL, yT)`. -/
theorem two_mul_quadCornerAreaLT_bilinearDeformMap (xL xR yB yT : ℝ)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    2 * quadCornerAreaLT xL xR yB yT (bilinearDeformMap α β τ) =
      (xR - xL) * (yT - yB) * bilinearJacobianDet α β τ (xL, yT) := by
  simp only [quadCornerAreaLT_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
    bilinearDeformMap_fst, bilinearDeformMap_snd, bilinearJacobianDet_def]
  rw [bilinear_edge_add_x hα xL xR yT xL, bilinear_edge_add_x hβ xL xR yT xL,
    bilinear_edge_add_y hα xL yT yB yT, bilinear_edge_add_y hβ xL yT yB yT]; ring

/-- Twice the top-right corner signed area equals `(xR - xL) * (yT - yB)` times the Jacobian
determinant at `(xR, yT)`. -/
theorem two_mul_quadCornerAreaRT_bilinearDeformMap (xL xR yB yT : ℝ)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    2 * quadCornerAreaRT xL xR yB yT (bilinearDeformMap α β τ) =
      (xR - xL) * (yT - yB) * bilinearJacobianDet α β τ (xR, yT) := by
  simp only [quadCornerAreaRT_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
    bilinearDeformMap_fst, bilinearDeformMap_snd, bilinearJacobianDet_def]
  rw [bilinear_edge_add_x hα xR xL yT xR, bilinear_edge_add_x hβ xR xL yT xR,
    bilinear_edge_add_y hα xR yT yB yT, bilinear_edge_add_y hβ xR yT yB yT]; ring

/-- **Four-Corner Area Positivity Criterion**: for `xL < xR`, `yB < yT`, and planar bilinear
displacements `α, β`, all four corner signed triangle areas of the deformed quadrilateral are
strictly positive if and only if `0 < bilinearJacobianDet α β τ p` holds at every point
`p ∈ rectSet xL xR yB yT`. -/
theorem quadCornerAreas_pos_iff_forall_rectSet_bilinearJacobianDet_pos
    {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    (0 < quadCornerAreaLB xL xR yB yT (bilinearDeformMap α β τ) ∧
      0 < quadCornerAreaRB xL xR yB yT (bilinearDeformMap α β τ) ∧
      0 < quadCornerAreaLT xL xR yB yT (bilinearDeformMap α β τ) ∧
      0 < quadCornerAreaRT xL xR yB yT (bilinearDeformMap α β τ)) ↔
      ∀ p ∈ rectSet xL xR yB yT, 0 < bilinearJacobianDet α β τ p := by
  have harea : 0 < (xR - xL) * (yT - yB) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  have hLB := two_mul_quadCornerAreaLB_bilinearDeformMap xL xR yB yT hα hβ τ
  have hRB := two_mul_quadCornerAreaRB_bilinearDeformMap xL xR yB yT hα hβ τ
  have hLT := two_mul_quadCornerAreaLT_bilinearDeformMap xL xR yB yT hα hβ τ
  have hRT := two_mul_quadCornerAreaRT_bilinearDeformMap xL xR yB yT hα hβ τ
  constructor
  · rintro ⟨haLB, haRB, haLT, haRT⟩ p hp
    have hjLB : 0 < bilinearJacobianDet α β τ (xL, yB) :=
      pos_of_mul_pos_right (by linarith) harea.le
    have hjRB : 0 < bilinearJacobianDet α β τ (xR, yB) :=
      pos_of_mul_pos_right (by linarith) harea.le
    have hjLT : 0 < bilinearJacobianDet α β τ (xL, yT) :=
      pos_of_mul_pos_right (by linarith) harea.le
    have hjRT : 0 < bilinearJacobianDet α β τ (xR, yT) :=
      pos_of_mul_pos_right (by linarith) harea.le
    have hmin : 0 < min (min (bilinearJacobianDet α β τ (xL, yB))
        (bilinearJacobianDet α β τ (xR, yB)))
        (min (bilinearJacobianDet α β τ (xL, yT))
          (bilinearJacobianDet α β τ (xR, yT))) :=
      lt_min (lt_min hjLB hjRB) (lt_min hjLT hjRT)
    exact hmin.trans_le ((isBilinearFunction_bilinearJacobianDet hα hβ τ).min_corners_le hp)
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_pos harea (hall _ (mem_rectSet_bottomLeft hx.le hy.le)); linarith
    · have := mul_pos harea (hall _ (mem_rectSet_bottomRight hx.le hy.le)); linarith
    · have := mul_pos harea (hall _ (mem_rectSet_topLeft hx.le hy.le)); linarith
    · have := mul_pos harea (hall _ (mem_rectSet_topRight hx.le hy.le)); linarith

/-- Non-strict counterpart: all four corner signed areas are nonnegative if and only if
`0 ≤ bilinearJacobianDet α β τ p` holds throughout `rectSet xL xR yB yT`. -/
theorem quadCornerAreas_nonneg_iff_forall_rectSet_bilinearJacobianDet_nonneg
    {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) (τ : ℝ) :
    (0 ≤ quadCornerAreaLB xL xR yB yT (bilinearDeformMap α β τ) ∧
      0 ≤ quadCornerAreaRB xL xR yB yT (bilinearDeformMap α β τ) ∧
      0 ≤ quadCornerAreaLT xL xR yB yT (bilinearDeformMap α β τ) ∧
      0 ≤ quadCornerAreaRT xL xR yB yT (bilinearDeformMap α β τ)) ↔
      ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β τ p := by
  have harea : 0 < (xR - xL) * (yT - yB) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  have hLB := two_mul_quadCornerAreaLB_bilinearDeformMap xL xR yB yT hα hβ τ
  have hRB := two_mul_quadCornerAreaRB_bilinearDeformMap xL xR yB yT hα hβ τ
  have hLT := two_mul_quadCornerAreaLT_bilinearDeformMap xL xR yB yT hα hβ τ
  have hRT := two_mul_quadCornerAreaRT_bilinearDeformMap xL xR yB yT hα hβ τ
  constructor
  · rintro ⟨haLB, haRB, haLT, haRT⟩ p hp
    have hjLB : 0 ≤ bilinearJacobianDet α β τ (xL, yB) :=
      nonneg_of_mul_nonneg_right (by linarith) harea
    have hjRB : 0 ≤ bilinearJacobianDet α β τ (xR, yB) :=
      nonneg_of_mul_nonneg_right (by linarith) harea
    have hjLT : 0 ≤ bilinearJacobianDet α β τ (xL, yT) :=
      nonneg_of_mul_nonneg_right (by linarith) harea
    have hjRT : 0 ≤ bilinearJacobianDet α β τ (xR, yT) :=
      nonneg_of_mul_nonneg_right (by linarith) harea
    have hmin : 0 ≤ min (min (bilinearJacobianDet α β τ (xL, yB))
        (bilinearJacobianDet α β τ (xR, yB)))
        (min (bilinearJacobianDet α β τ (xL, yT))
          (bilinearJacobianDet α β τ (xR, yT))) :=
      le_min (le_min hjLB hjRB) (le_min hjLT hjRT)
    exact hmin.trans ((isBilinearFunction_bilinearJacobianDet hα hβ τ).min_corners_le hp)
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_nonneg harea.le (hall _ (mem_rectSet_bottomLeft hx.le hy.le)); linarith
    · have := mul_nonneg harea.le (hall _ (mem_rectSet_bottomRight hx.le hy.le)); linarith
    · have := mul_nonneg harea.le (hall _ (mem_rectSet_topLeft hx.le hy.le)); linarith
    · have := mul_nonneg harea.le (hall _ (mem_rectSet_topRight hx.le hy.le)); linarith

/-! ### 5. Small-Step Global Injectivity, Image Volume Formula, and Sharpness Witnesses -/

/-- Lower Lipschitz separation bound for `bilinearDeformMap α β τ` when `α` and `β` are
`LipschitzOnWith L` on `s : Set (ℝ × ℝ)`. -/
theorem dist_le_mul_dist_bilinearDeformMap_of_lipschitzOnWith {s : Set (ℝ × ℝ)} {L : NNReal}
    {α β : ℝ × ℝ → ℝ} (hα : LipschitzOnWith L α s) (hβ : LipschitzOnWith L β s)
    (τ : ℝ) {p q : ℝ × ℝ} (hp : p ∈ s) (hq : q ∈ s) :
    (1 - |τ| * (L : ℝ)) * dist p q ≤
      dist (bilinearDeformMap α β τ p) (bilinearDeformMap α β τ q) := by
  have hαd : |α p - α q| ≤ (L : ℝ) * dist p q := by
    simpa [Real.dist_eq] using hα.dist_le_mul p hp q hq
  have hβd : |β p - β q| ≤ (L : ℝ) * dist p q := by
    simpa [Real.dist_eq] using hβ.dist_le_mul p hp q hq
  have h1 : |p.1 - q.1| - |τ| * (L : ℝ) * dist p q ≤
      |(bilinearDeformMap α β τ p).1 - (bilinearDeformMap α β τ q).1| := by
    have htri := abs_add_le ((p.1 - q.1) + τ * (α p - α q)) (-(τ * (α p - α q)))
    have hmul : |τ| * |α p - α q| ≤ |τ| * ((L : ℝ) * dist p q) :=
      mul_le_mul_of_nonneg_left hαd (abs_nonneg τ)
    rw [show (p.1 - q.1) + τ * (α p - α q) + -(τ * (α p - α q)) = p.1 - q.1 by ring,
      abs_neg, abs_mul,
      show (p.1 - q.1) + τ * (α p - α q) = p.1 + τ * α p - (q.1 + τ * α q) by ring] at htri
    simp only [bilinearDeformMap_fst]; linarith
  have h2 : |p.2 - q.2| - |τ| * (L : ℝ) * dist p q ≤
      |(bilinearDeformMap α β τ p).2 - (bilinearDeformMap α β τ q).2| := by
    have htri := abs_add_le ((p.2 - q.2) + τ * (β p - β q)) (-(τ * (β p - β q)))
    have hmul : |τ| * |β p - β q| ≤ |τ| * ((L : ℝ) * dist p q) :=
      mul_le_mul_of_nonneg_left hβd (abs_nonneg τ)
    rw [show (p.2 - q.2) + τ * (β p - β q) + -(τ * (β p - β q)) = p.2 - q.2 by ring,
      abs_neg, abs_mul,
      show (p.2 - q.2) + τ * (β p - β q) = p.2 + τ * β p - (q.2 + τ * β q) by ring] at htri
    simp only [bilinearDeformMap_snd]; linarith
  simp only [Prod.dist_eq, Real.dist_eq] at h1 h2 ⊢
  rcases le_total |p.1 - q.1| |p.2 - q.2| with hle | hle
  · rw [max_eq_right hle] at h2 ⊢
    have hmax := le_max_right |(bilinearDeformMap α β τ p).1 - (bilinearDeformMap α β τ q).1|
      |(bilinearDeformMap α β τ p).2 - (bilinearDeformMap α β τ q).2|
    nlinarith
  · rw [max_eq_left hle] at h1 ⊢
    have hmax := le_max_left |(bilinearDeformMap α β τ p).1 - (bilinearDeformMap α β τ q).1|
      |(bilinearDeformMap α β τ p).2 - (bilinearDeformMap α β τ q).2|
    nlinarith

/-- **Small-`τ` Global Injectivity on `rectSet`**: if `α` and `β` are `LipschitzOnWith L` on
`rectSet xL xR yB yT` and `|τ| * L < 1`, then `bilinearDeformMap α β τ` is injective on
`rectSet xL xR yB yT`. -/
theorem injOn_bilinearDeformMap_of_lipschitzOnWith {xL xR yB yT : ℝ} {L : NNReal}
    {α β : ℝ × ℝ → ℝ}
    (hα : LipschitzOnWith L α (rectSet xL xR yB yT))
    (hβ : LipschitzOnWith L β (rectSet xL xR yB yT))
    {τ : ℝ} (hτ : |τ| * (L : ℝ) < 1) :
    Set.InjOn (bilinearDeformMap α β τ) (rectSet xL xR yB yT) := by
  intro p hp q hq heq
  have hsep := dist_le_mul_dist_bilinearDeformMap_of_lipschitzOnWith hα hβ τ hp hq
  rw [heq, dist_self] at hsep
  have hpos : 0 < 1 - |τ| * (L : ℝ) := sub_pos.mpr hτ
  have hd0 : dist p q ≤ 0 := nonpos_of_mul_nonpos_right hsep hpos
  exact dist_le_zero.mp hd0

/-- Quantitative Jacobian lower bound: when all four partial derivatives of `α` and `β` at `p`
have magnitude at most `M` and `2 * |τ| * M ≤ 1`, one has
`1 - 2 * |τ| * M ≤ bilinearJacobianDet α β τ p` (in particular strictly positive when
`2 * |τ| * M < 1`). -/
theorem bilinearJacobianDet_ge_of_abs_deriv_le {α β : ℝ × ℝ → ℝ} {τ M : ℝ} {p : ℝ × ℝ}
    (hαx : |deriv (fun x ↦ α (x, p.2)) p.1| ≤ M)
    (hαy : |deriv (fun y ↦ α (p.1, y)) p.2| ≤ M)
    (hβx : |deriv (fun x ↦ β (x, p.2)) p.1| ≤ M)
    (hβy : |deriv (fun y ↦ β (p.1, y)) p.2| ≤ M)
    (hτM : 2 * |τ| * M ≤ 1) :
    1 - 2 * |τ| * M ≤ bilinearJacobianDet α β τ p := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hαx
  have hτM1 : |τ| * M ≤ 1 := by linarith [mul_nonneg (abs_nonneg τ) hM0]
  have h1 : 1 - |τ| * M ≤ 1 + τ * deriv (fun x ↦ α (x, p.2)) p.1 := by
    have hmul : |τ * deriv (fun x ↦ α (x, p.2)) p.1| ≤ |τ| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hαx (abs_nonneg τ)
    linarith [neg_abs_le (τ * deriv (fun x ↦ α (x, p.2)) p.1)]
  have h2 : 1 - |τ| * M ≤ 1 + τ * deriv (fun y ↦ β (p.1, y)) p.2 := by
    have hmul : |τ * deriv (fun y ↦ β (p.1, y)) p.2| ≤ |τ| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hβy (abs_nonneg τ)
    linarith [neg_abs_le (τ * deriv (fun y ↦ β (p.1, y)) p.2)]
  have hprod : (1 - |τ| * M) * (1 - |τ| * M) ≤
      (1 + τ * deriv (fun x ↦ α (x, p.2)) p.1) * (1 + τ * deriv (fun y ↦ β (p.1, y)) p.2) :=
    mul_le_mul h1 h2 (sub_nonneg.mpr hτM1) ((sub_nonneg.mpr hτM1).trans h1)
  have hcross : τ ^ 2 * deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1 ≤
      (|τ| * M) ^ 2 := by
    calc τ ^ 2 * deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1
        ≤ |τ ^ 2 * deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1| :=
          le_abs_self _
      _ = |τ| ^ 2 * (|deriv (fun y ↦ α (p.1, y)) p.2| * |deriv (fun x ↦ β (x, p.2)) p.1|) := by
          rw [abs_mul, abs_mul, abs_pow]; ring
      _ ≤ |τ| ^ 2 * (M * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hαy hβx (abs_nonneg _) hM0) (sq_nonneg _)
      _ = (|τ| * M) ^ 2 := by ring
  rw [bilinearJacobianDet_def]
  linarith

/-- **Exact Image-Volume Formula**: for a measurable subset `S ⊆ rectSet xL xR yB yT` on which
`bilinearDeformMap α β τ` is injective with nonnegative Jacobian determinant (with `α, β`
differentiable on `rectSet`), the Lebesgue area `volume.real (bilinearDeformMap α β τ '' S)`
equals `∫ p in S, bilinearJacobianDet α β τ p`, and the integrand is integrable on `S`. -/
theorem volume_real_image_bilinearDeformMap_eq_integral {xL xR yB yT : ℝ}
    {α β : ℝ × ℝ → ℝ}
    (hα : ∀ p ∈ rectSet xL xR yB yT, DifferentiableAt ℝ α p)
    (hβ : ∀ p ∈ rectSet xL xR yB yT, DifferentiableAt ℝ β p)
    {τ : ℝ} {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ rectSet xL xR yB yT)
    (hinj : Set.InjOn (bilinearDeformMap α β τ) S)
    (hJ : ∀ p ∈ S, 0 ≤ bilinearJacobianDet α β τ p) :
    IntegrableOn (bilinearJacobianDet α β τ) S volume ∧
      volume.real (bilinearDeformMap α β τ '' S) = ∫ p in S, bilinearJacobianDet α β τ p := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set Φ := bilinearDeformMap α β τ
  have hfderiv : ∀ p ∈ S, HasFDerivWithinAt Φ (bilinearDeformFDeriv α β τ p) S p := fun p hp ↦
    (hasFDerivAt_bilinearDeformMap (hα p (hS_sub hp)) (hβ p (hS_sub hp)) τ).hasFDerivWithinAt
  have hΦ_cont : ContinuousOn Φ (rectSet xL xR yB yT) := fun p hp ↦
    (hasFDerivAt_bilinearDeformMap (hα p hp) (hβ p hp) τ).continuousAt.continuousWithinAt
  have hK : IsCompact (Φ '' rectSet xL xR yB yT) :=
    (isCompact_rectSet xL xR yB yT).image_of_continuousOn hΦ_cont
  have hvol_lt : volume (Φ '' S) < ⊤ :=
    (measure_mono (Set.image_mono hS_sub)).trans_lt hK.measure_lt_top
  have hone_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Φ '' S) volume :=
    integrableOn_const (hs := hvol_lt.ne)
  have hJ_int_abs : IntegrableOn
      (fun p ↦ |(bilinearDeformFDeriv α β τ p).det| • (1 : ℝ)) S volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas hfderiv hinj
      (fun _ ↦ (1 : ℝ))).mp hone_int
  have hJ_congr : Set.EqOn (bilinearJacobianDet α β τ)
      (fun p ↦ |(bilinearDeformFDeriv α β τ p).det| • (1 : ℝ)) S := fun p hp ↦ by
    simp [det_bilinearDeformFDeriv, abs_of_nonneg (hJ p hp)]
  have hJ_int : IntegrableOn (bilinearJacobianDet α β τ) S volume :=
    hJ_int_abs.congr_fun hJ_congr.symm hS_meas
  refine ⟨hJ_int, ?_⟩
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas hfderiv hinj
    (fun _ : ℝ × ℝ ↦ (1 : ℝ))
  have h1 : ∫ _ in Φ '' S, (1 : ℝ) = volume.real (Φ '' S) := by simp
  rw [← h1, hchg]
  refine setIntegral_congr_fun hS_meas fun p hp ↦ ?_
  simp [det_bilinearDeformFDeriv, abs_of_nonneg (hJ p hp)]

/-- **Image-Volume Positivity under `bilinearDeformMap`**: if `bilinearDeformMap α β τ` is
injective on `rectSet xL xR yB yT` with `0 < bilinearJacobianDet α β τ p` on `rectSet` (for
differentiable `α, β`), then every measurable subset `S ⊆ rectSet xL xR yB yT` with
`0 < volume.real S` has `0 < volume.real (bilinearDeformMap α β τ '' S)`. -/
theorem volume_real_image_bilinearDeformMap_pos {xL xR yB yT : ℝ}
    {α β : ℝ × ℝ → ℝ}
    (hα : ∀ p ∈ rectSet xL xR yB yT, DifferentiableAt ℝ α p)
    (hβ : ∀ p ∈ rectSet xL xR yB yT, DifferentiableAt ℝ β p)
    {τ : ℝ} (hinj : Set.InjOn (bilinearDeformMap α β τ) (rectSet xL xR yB yT))
    (hJ : ∀ p ∈ rectSet xL xR yB yT, 0 < bilinearJacobianDet α β τ p)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ rectSet xL xR yB yT) (hS_pos : 0 < volume.real S) :
    0 < volume.real (bilinearDeformMap α β τ '' S) := by
  obtain ⟨hJ_int, hvol_eq⟩ := volume_real_image_bilinearDeformMap_eq_integral hα hβ hS_meas
    hS_sub (hinj.mono hS_sub) (fun p hp ↦ (hJ p (hS_sub hp)).le)
  rw [hvol_eq, setIntegral_pos_iff_support_of_nonneg_ae _ hJ_int]
  · have hsupp : Function.support (bilinearJacobianDet α β τ) ∩ S = S := by
      ext p
      simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      exact fun hp ↦ (hJ p (hS_sub hp)).ne'
    rw [hsupp]
    by_contra h0
    have hzero : volume S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    simp [Measure.real, hzero] at hS_pos
  · filter_upwards [ae_restrict_mem hS_meas] with p hp
    exact (hJ p (hS_sub hp)).le

/-- Positive non-degenerate benchmark witness: uniform isotropic dilation
`α(x, y) = x`, `β(x, y) = y`, `τ = 1/2` on `[0, 1] × [0, 1]` is bilinear, injective, has constant
positive Jacobian determinant `9/4`, positive corner areas `9/8`, and deformed area `9/4`. -/
theorem exists_positive_bilinearDeformMap_witness :
    ∃ (α β : ℝ × ℝ → ℝ) (τ : ℝ),
      IsBilinearFunction α ∧ IsBilinearFunction β ∧
      Set.InjOn (bilinearDeformMap α β τ) (rectSet 0 1 0 1) ∧
      (∀ p ∈ rectSet 0 1 0 1, bilinearJacobianDet α β τ p = 9 / 4) ∧
      volume.real (bilinearDeformMap α β τ '' rectSet 0 1 0 1) = 9 / 4 := by
  have hinj : Set.InjOn (bilinearDeformMap Prod.fst Prod.snd (1 / 2)) (rectSet 0 1 0 1) := by
    intro p _ q _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [bilinearDeformMap_fst, bilinearDeformMap_snd] at h1 h2
    ext <;> linarith
  have hJval : ∀ p : ℝ × ℝ, bilinearJacobianDet Prod.fst Prod.snd (1 / 2) p = 9 / 4 := fun p ↦ by
    rw [bilinearJacobianDet_def]
    simp only [deriv_id'', deriv_const]
    norm_num
  refine ⟨Prod.fst, Prod.snd, 1 / 2, isBilinearFunction_fst, isBilinearFunction_snd,
    hinj, fun p _ ↦ hJval p, ?_⟩
  obtain ⟨_, hvol⟩ := volume_real_image_bilinearDeformMap_eq_integral
    (fun _ _ ↦ isBilinearFunction_fst.differentiableAt)
    (fun _ _ ↦ isBilinearFunction_snd.differentiableAt)
    (measurableSet_rectSet 0 1 0 1) Subset.rfl hinj
    (fun p _ ↦ by rw [hJval p]; norm_num)
  rw [hvol, setIntegral_congr_fun (measurableSet_rectSet 0 1 0 1) (fun p _ ↦ hJval p),
    setIntegral_const, smul_eq_mul, volume_real_rectSet zero_le_one zero_le_one]
  norm_num

/-- Sharpness witness for the four-corner positivity criterion: on `[0, 1] × [0, 1]` with
`α(x, y) = -x * y`, `β(x, y) = -x * y`, `τ = 2 / 3`, three of the four corner signed areas
(`LB = 1/2`, `RB = 1/6`, `LT = 1/6`) are strictly positive, yet the fourth corner signed area
(`RT = -1/6`) is strictly negative and the Jacobian determinant becomes negative near `(1, 1)`. -/
theorem exists_three_corners_pos_fourth_neg_witness :
    ∃ (α β : ℝ × ℝ → ℝ) (τ : ℝ),
      IsBilinearFunction α ∧ IsBilinearFunction β ∧
      0 < quadCornerAreaLB 0 1 0 1 (bilinearDeformMap α β τ) ∧
      0 < quadCornerAreaRB 0 1 0 1 (bilinearDeformMap α β τ) ∧
      0 < quadCornerAreaLT 0 1 0 1 (bilinearDeformMap α β τ) ∧
      quadCornerAreaRT 0 1 0 1 (bilinearDeformMap α β τ) < 0 := by
  refine ⟨fun p ↦ -(p.1 * p.2), fun p ↦ -(p.1 * p.2), 2 / 3,
    isBilinearFunction_mul_coords.neg, isBilinearFunction_mul_coords.neg, ?_, ?_, ?_, ?_⟩
  · simp only [quadCornerAreaLB_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
      bilinearDeformMap_fst, bilinearDeformMap_snd]; norm_num
  · simp only [quadCornerAreaRB_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
      bilinearDeformMap_fst, bilinearDeformMap_snd]; norm_num
  · simp only [quadCornerAreaLT_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
      bilinearDeformMap_fst, bilinearDeformMap_snd]; norm_num
  · simp only [quadCornerAreaRT_def, planarCross_def, Prod.fst_sub, Prod.snd_sub,
      bilinearDeformMap_fst, bilinearDeformMap_snd]; norm_num

/-- Sharpness witness for `volume_real_image_bilinearDeformMap_pos`: without injectivity and
positive Jacobian (`α(x, y) = -x`, `β = 0`, `τ = 1`), `bilinearDeformMap` collapses
`rectSet 0 1 0 1` onto a vertical segment of zero planar Lebesgue measure. -/
theorem exists_folding_zero_volume_bilinearDeformMap_witness :
    ∃ (α β : ℝ × ℝ → ℝ) (τ : ℝ),
      IsBilinearFunction α ∧ IsBilinearFunction β ∧
      0 < volume.real (rectSet 0 1 0 1) ∧
      volume.real (bilinearDeformMap α β τ '' rectSet 0 1 0 1) = 0 := by
  refine ⟨fun p ↦ -p.1, 0, 1, isBilinearFunction_fst.neg, isBilinearFunction_zero,
    volume_real_rectSet_pos zero_lt_one zero_lt_one, ?_⟩
  have hsub : bilinearDeformMap (fun p : ℝ × ℝ ↦ -p.1) 0 1 '' rectSet 0 1 0 1 ⊆
      ({0} : Set ℝ) ×ˢ Set.Icc 0 1 := by
    rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    rw [mem_rectSet_iff] at hp
    exact Set.mem_prod.mpr
      ⟨by simp [bilinearDeformMap_fst], by simpa [bilinearDeformMap_snd] using hp.2⟩
  have hzero_box : volume (({0} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hzero_img : volume (bilinearDeformMap (fun p : ℝ × ℝ ↦ -p.1) 0 1 '' rectSet 0 1 0 1) = 0 :=
    measure_mono_null hsub hzero_box
  simp [Measure.real, hzero_img]

end BilinearDeform

end NumericalAnalysis
