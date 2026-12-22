module

public import PaperLib.Analysis.Matrix.JordanBlock
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.Residue
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Topology.JordanCurve.Interval

/-!
# Domain Contour Cycles, Normalized Contour Integrals, and Jordan Resolvent Annihilation

This module develops normalized contour integration along `TauCeti.Contour.Cycle`s, open
axis-aligned rectangles and counterclockwise rectangular boundary cycles in `ℂ`, the positively
oriented domain contour predicate `Complex.IsDomainContour` (unifying circular, rectangular,
polygonal, and absolutely continuous Jordan contours), matrix-valued normalized contour integrals,
and general-contour annihilation of Keldysh Jordan resolvents.

## Main declarations

- **Open rectangles and rectangular boundary cycles**:
  `Complex.openRectangle`, `Complex.isOpen_openRectangle`, `Complex.convex_openRectangle`,
  `Complex.isPreconnected_openRectangle`, `Complex.closure_openRectangle`,
  `Complex.isCompact_closure_openRectangle`, `Complex.frontier_openRectangle`,
  `Complex.rectCycle`, `Complex.trace_rectCycle`, `Complex.windingNumber_rectCycle_eq_one`,
  `Complex.windingNumber_rectCycle_eq_zero`, `Complex.integral_rectCycle`.
- **Cycle arc length and normalized contour integrals**:
  `TauCeti.Contour.Cycle.traceLength`, `TauCeti.Contour.Cycle.traceLength_nonneg`,
  `TauCeti.Contour.Cycle.norm_integral_le_traceLength_mul`,
  `TauCeti.Contour.Cycle.normalizedIntegral`, `TauCeti.Contour.Cycle.norm_normalizedIntegral_le`,
  `TauCeti.Contour.Cycle.normalizedIntegral_circleCycle`,
  `TauCeti.Contour.Cycle.normalizedIntegral_eq_zero_of_differentiableOn`,
  `TauCeti.Contour.Cycle.normalizedIntegral_sub_inv_smul_eq`,
  `TauCeti.Contour.Cycle.normalizedIntegral_sub_inv_eq`,
  `Matrix.normalizedIntegral_apply`, `Matrix.normalizedIntegral_const_mul`,
  `Matrix.normalizedIntegral_mul_const`, `Matrix.normalizedIntegral_mulVec`.
- **Positively oriented domain boundary cycles and Jordan bridge**:
  `Complex.IsDomainContour`, `Complex.isDomainContour_iff`,
  `Complex.IsDomainContour.trace_subset_closure`,
  `Complex.IsDomainContour.not_mem_trace_of_mem`,
  `Complex.IsDomainContour.not_mem_trace_of_not_mem_closure`,
  `Complex.IsDomainContour.isIn_of_closure_subset`,
  `Complex.IsDomainContour.isNullHomologous_of_closure_subset`,
  `Complex.IsDomainContour.normalizedIntegral_eq_zero_of_differentiableOn`,
  `Complex.IsDomainContour.normalizedIntegral_sub_inv_smul_eq_of_mem`,
  `Complex.IsDomainContour.normalizedIntegral_sub_inv_smul_eq_zero_of_not_mem_closure`,
  `Complex.IsDomainContour.normalizedIntegral_sub_inv_eq_one_of_mem`,
  `Complex.IsDomainContour.normalizedIntegral_sub_inv_eq_zero_of_not_mem_closure`,
  `Complex.IsDomainContour.exists_pos_dist_le_of_compact_subset`,
  `Complex.isDomainContour_circleCycle`, `Complex.isDomainContour_rectCycle`,
  `Complex.isDomainContour_of_jordanCurve`,
  `Complex.isDomainContour_of_frontier_jordanCurve`.
- **General-contour Jordan resolvent annihilation and rectangular witnesses**:
  `Matrix.integral_inv_sub_smul_jordanMatrix_resolvent_eq_zero`,
  `Matrix.normalizedIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero`,
  `Matrix.normalizedIntegral_rectCycle_sub_inv_witness`,
  `Matrix.normalizedIntegral_rectCycle_jordanBlock_annihilation_witness`.

## References

* Daniel Kressner, Yuqi Liu, Jose E. Roman, Meiyue Shao, Nian Shao, *Linear convergence of
  iterative contour integral-based eigensolvers for nonlinear eigenvalue problems*,
  arXiv:2606.13357 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval Real

/-! ### Open axis-aligned rectangles and counterclockwise rectangular boundary cycles -/

namespace Complex

/-- The open axis-aligned rectangle `(z.re, w.re) ×ℂ (z.im, w.im)` in `ℂ`. -/
def openRectangle (z w : ℂ) : Set ℂ :=
  Ioo z.re w.re ×ℂ Ioo z.im w.im

/-- Definitional unfolding of `Complex.openRectangle`. -/
theorem openRectangle_def (z w : ℂ) :
    openRectangle z w = Ioo z.re w.re ×ℂ Ioo z.im w.im := rfl

@[simp, grind =] theorem mem_openRectangle_iff {z w p : ℂ} :
    p ∈ openRectangle z w ↔ (z.re < p.re ∧ p.re < w.re) ∧ z.im < p.im ∧ p.im < w.im := by
  simp [openRectangle_def, mem_reProdIm]

/-- Every open axis-aligned rectangle `openRectangle z w` is an open subset of `ℂ`. -/
theorem isOpen_openRectangle (z w : ℂ) : IsOpen (openRectangle z w) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- Every open axis-aligned rectangle `openRectangle z w` is convex over `ℝ`. -/
theorem convex_openRectangle (z w : ℂ) : Convex ℝ (openRectangle z w) := by
  intro p hp q hq a b ha hb hab
  rw [mem_openRectangle_iff] at hp hq ⊢
  have hre : (a • p + b • q).re = a * p.re + b * q.re := by simp
  have him : (a • p + b • q).im = a * p.im + b * q.im := by simp
  rw [hre, him]
  exact ⟨convex_Ioo z.re w.re hp.1 hq.1 ha hb hab, convex_Ioo z.im w.im hp.2 hq.2 ha hb hab⟩

/-- Every open axis-aligned rectangle `openRectangle z w` is preconnected. -/
theorem isPreconnected_openRectangle (z w : ℂ) : IsPreconnected (openRectangle z w) :=
  (convex_openRectangle z w).isPreconnected

/-- When `z.re < w.re` and `z.im < w.im`, the midpoint `(z + w) / 2` lies in `openRectangle z w`. -/
theorem midpoint_mem_openRectangle {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im) :
    (z + w) / 2 ∈ openRectangle z w := by
  rw [mem_openRectangle_iff]
  simp only [div_ofNat_re, add_re, div_ofNat_im, add_im]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- When `z.re < w.re` and `z.im < w.im`, `openRectangle z w` is nonempty. -/
theorem nonempty_openRectangle {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im) :
    (openRectangle z w).Nonempty :=
  ⟨(z + w) / 2, midpoint_mem_openRectangle hre him⟩

/-- When `z.re < w.re` and `z.im < w.im`, the closure of `openRectangle z w` is the closed
rectangle `Rectangle z w`. -/
theorem closure_openRectangle {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im) :
    closure (openRectangle z w) = Rectangle z w := by
  rw [openRectangle_def, closure_reProdIm, closure_Ioo hre.ne, closure_Ioo him.ne,
    Rectangle, uIcc_of_le hre.le, uIcc_of_le him.le]

/-- For every `z w : ℂ`, `closure (openRectangle z w)` is compact. -/
theorem isCompact_closure_openRectangle (z w : ℂ) : IsCompact (closure (openRectangle z w)) := by
  refine ((isCompact_Icc (a := z.re) (b := w.re)).reProdIm
    (isCompact_Icc (a := z.im) (b := w.im))).of_isClosed_subset isClosed_closure ?_
  rw [openRectangle_def, closure_reProdIm]
  exact reProdIm_subset_iff.mpr <| prod_mono
    (closure_minimal Ioo_subset_Icc_self isClosed_Icc)
    (closure_minimal Ioo_subset_Icc_self isClosed_Icc)

/-- When `z.re < w.re` and `z.im < w.im`, the frontier of `openRectangle z w` coincides with the
frontier of the closed rectangle `Rectangle z w`. -/
theorem frontier_openRectangle {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im) :
    frontier (openRectangle z w) = frontier (Rectangle z w) := by
  rw [frontier, closure_openRectangle hre him, (isOpen_openRectangle z w).interior_eq,
    openRectangle_def, ← interior_rectangle hre.le him.le, frontier,
    (isClosed_rectangle z w).closure_eq]

/-- The four-edge boundary of `Rectangle z w` packaged as a one-generator `Contour.Cycle`, oriented
counterclockwise when `z.re < w.re` and `z.im < w.im`. -/
def rectCycle (z w : ℂ) : TauCeti.Contour.Cycle :=
  (rectPolygon z w).contourCycle

/-- Definitional unfolding of `Complex.rectCycle`. -/
theorem rectCycle_def (z w : ℂ) : rectCycle z w = (rectPolygon z w).contourCycle := rfl

/-- The geometric trace of `rectCycle z w` is `frontier (Rectangle z w)`. -/
@[simp, grind =] theorem trace_rectCycle (z w : ℂ) :
    Cycle.trace (rectCycle z w) = frontier (Rectangle z w) := by
  rw [rectCycle_def, Polygon.trace_contourCycle, boundary_rectPolygon]

/-- `rectCycle z w` has winding number `1` at every point of `openRectangle z w`. -/
theorem windingNumber_rectCycle_eq_one {z w p : ℂ} (hp : p ∈ openRectangle z w) :
    Cycle.windingNumber p (rectCycle z w) = 1 := by
  rw [rectCycle_def, Polygon.contourCycle_def, Polygon.contourCurve_def,
    Cycle.windingNumber_of_raw, Nat.cast_ofNat, ← rectBoundary_def]
  exact windingNumber_rectBoundary_eq_one hp

/-- `rectCycle z w` has winding number `0` at every point outside `Rectangle z w`. -/
theorem windingNumber_rectCycle_eq_zero {z w p : ℂ} (hp : p ∉ Rectangle z w) :
    Cycle.windingNumber p (rectCycle z w) = 0 := by
  rw [rectCycle_def, Polygon.contourCycle_def, Polygon.contourCurve_def,
    Cycle.windingNumber_of_raw, Nat.cast_ofNat, ← rectBoundary_def]
  exact windingNumber_rectBoundary_eq_zero hp

/-- Integrating a boundary-continuous function over `rectCycle z w` gives the signed sum of the
four edge integrals along `Rectangle z w`. -/
theorem integral_rectCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z w : ℂ} {f : ℂ → E} (hf : ContinuousOn f (frontier (Rectangle z w))) :
    Cycle.integral f (rectCycle z w) =
      (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
          I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) := by
  rw [rectCycle_def, Polygon.contourCycle_def, Polygon.contourCurve_def,
    Cycle.integral_of_raw, Nat.cast_ofNat, ← rectBoundary_def]
  exact integral_rectBoundary hf

end Complex

/-! ### Cycle arc length and `(2πi)⁻¹`-normalized contour integrals -/

namespace TauCeti.Contour.Cycle

private theorem two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Total coefficient-weighted arc length
`∑ γ ∈ support C, |coeff γ C| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖` of a contour cycle `C`. -/
def traceLength (C : Cycle) : ℝ :=
  ∑ γ ∈ FreeAddCommGroup.support C,
    |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

/-- Definitional unfolding of `traceLength`. -/
theorem traceLength_def (C : Cycle) :
    C.traceLength = ∑ γ ∈ FreeAddCommGroup.support C,
      |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖ := rfl

@[simp, grind =] theorem traceLength_zero : (0 : Cycle).traceLength = 0 := by
  simp [traceLength_def]

@[simp, grind =] theorem traceLength_neg (C : Cycle) : (-C).traceLength = C.traceLength := by
  simp [traceLength_def]

/-- The total arc length `C.traceLength` of any contour cycle is nonnegative. -/
theorem traceLength_nonneg (C : Cycle) : 0 ≤ C.traceLength :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Arc-length norm bound: if `‖f z‖ ≤ M` on `C.trace`, then
`‖C.integral f‖ ≤ C.traceLength * M`. -/
theorem norm_integral_le_traceLength_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C : Cycle} {M : ℝ} (hM : ∀ z ∈ C.trace, ‖f z‖ ≤ M) :
    ‖integral f C‖ ≤ C.traceLength * M := by
  simpa only [traceLength_def] using norm_integral_le_of_norm_le_const hM

/-- The Cauchy-normalized contour integral `(2πi)⁻¹ • ∮_C f(z) dz` of `f : ℂ → E` over a cycle
`C`. -/
def normalizedIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (C : Cycle) : E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • integral f C

/-- Definitional unfolding of `normalizedIntegral`. -/
theorem normalizedIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (C : Cycle) :
    normalizedIntegral f C = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • integral f C := rfl

@[simp, grind =] theorem normalizedIntegral_zero_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) :
    normalizedIntegral f (0 : Cycle) = 0 := by
  simp [normalizedIntegral_def]

@[simp, grind =] theorem normalizedIntegral_zero_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (C : Cycle) :
    normalizedIntegral (fun _ : ℂ ↦ (0 : E)) C = 0 := by
  rw [normalizedIntegral_def, integral_eq_sum_support, Finset.sum_eq_zero, smul_zero]
  intro γ _; simp

/-- Pointwise equality on `C.trace` preserves `normalizedIntegral`. -/
theorem normalizedIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {C : Cycle} (h : EqOn f g C.trace) :
    normalizedIntegral f C = normalizedIntegral g C := by
  rw [normalizedIntegral_def, normalizedIntegral_def, integral_congr h]

/-- Additivity of `normalizedIntegral` for integrands continuous on `C.trace`. -/
theorem normalizedIntegral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {C : Cycle} (hf : ContinuousOn f C.trace) (hg : ContinuousOn g C.trace) :
    normalizedIntegral (fun z ↦ f z + g z) C =
      normalizedIntegral f C + normalizedIntegral g C := by
  rw [normalizedIntegral_def, integral_add hf hg, smul_add, ← normalizedIntegral_def,
    ← normalizedIntegral_def]

/-- Subtraction of `normalizedIntegral` for integrands continuous on `C.trace`. -/
theorem normalizedIntegral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {C : Cycle} (hf : ContinuousOn f C.trace) (hg : ContinuousOn g C.trace) :
    normalizedIntegral (fun z ↦ f z - g z) C =
      normalizedIntegral f C - normalizedIntegral g C := by
  rw [normalizedIntegral_def, integral_sub hf hg, smul_sub, ← normalizedIntegral_def,
    ← normalizedIntegral_def]

/-- Commutativity of scalar multiplication `c • f z` with `normalizedIntegral`. -/
theorem normalizedIntegral_smul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace 𝕜 E]
    [SMulCommClass 𝕜 ℂ E] [SMulCommClass ℂ 𝕜 E]
    (c : 𝕜) (f : ℂ → E) (C : Cycle) :
    normalizedIntegral (fun z ↦ c • f z) C = c • normalizedIntegral f C := by
  rw [normalizedIntegral_def, integral_smul, smul_comm, ← normalizedIntegral_def]

/-- Factoring a constant vector `v` out of `normalizedIntegral (fun z ↦ f z • v) C`. -/
theorem normalizedIntegral_smul_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → ℂ) (v : E) (C : Cycle) :
    normalizedIntegral (fun z ↦ f z • v) C = normalizedIntegral f C • v := by
  rw [normalizedIntegral_def, integral_smul_const, ← smul_assoc, smul_eq_mul,
    ← smul_eq_mul, ← normalizedIntegral_def]

/-- Continuous linear maps between complex Banach spaces commute with `normalizedIntegral`. -/
theorem normalizedIntegral_comp_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → E} {C : Cycle} (hf : ContinuousOn f C.trace) (L : E →L[ℂ] F) :
    normalizedIntegral (fun z ↦ L (f z)) C = L (normalizedIntegral f C) := by
  rw [normalizedIntegral_def, integral_comp_comm
    (fun _ hγ ↦ intervalIntegrable_of_mem_support hf hγ), ← L.map_smul, normalizedIntegral_def]

/-- Norm bound for `normalizedIntegral`: if `‖f z‖ ≤ M` on `C.trace`, then
`‖normalizedIntegral f C‖ ≤ (2π)⁻¹ * C.traceLength * M`. -/
theorem norm_normalizedIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C : Cycle} {M : ℝ} (hM : ∀ z ∈ C.trace, ‖f z‖ ≤ M) :
    ‖normalizedIntegral f C‖ ≤ (2 * Real.pi)⁻¹ * C.traceLength * M := by
  have hnorm_const : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [normalizedIntegral_def, norm_smul, hnorm_const, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_traceLength_mul hM)
    (inv_nonneg.mpr (by positivity))

/-- On `circleCycle c R`, `normalizedIntegral` reduces to `(2πi)⁻¹ • ∮ z in C(c, R), f z`. -/
@[simp, grind =] theorem normalizedIntegral_circleCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) (c : ℂ) (R : ℝ) :
    normalizedIntegral f (circleCycle c R) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), f z := by
  rw [normalizedIntegral_def, integral_circleCycle]

/-- Homology Cauchy theorem for `normalizedIntegral`. -/
theorem normalizedIntegral_eq_zero_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {C : Cycle} {U : Set ℂ}
    (hU : IsOpen U) (hCU : IsIn C U) (hf : DifferentiableOn ℂ f U)
    (hnull : IsNullHomologous C U) :
    normalizedIntegral f C = 0 := by
  rw [normalizedIntegral_def, homologyCauchyTheorem hU hCU hf hnull, smul_zero]

/-- Homology invariance for `normalizedIntegral`. -/
theorem normalizedIntegral_eq_of_windingNumber_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {U K : Set ℂ} (hU : IsOpen U) (hK : IsClosed K)
    (hf : DifferentiableOn ℂ f (U \ K)) {C D : Cycle} (hC : IsIn C (U \ K))
    (hD : IsIn D (U \ K)) (hCU : IsNullHomologous C U) (hDU : IsNullHomologous D U)
    (hCD : ∀ z ∈ K, windingNumber z C = windingNumber z D) :
    normalizedIntegral f C = normalizedIntegral f D := by
  rw [normalizedIntegral_def, normalizedIntegral_def,
    integral_eq_of_windingNumber_eq hU hK hf hC hD hCU hDU hCD]

/-- Banach-valued Cauchy integral formula for `normalizedIntegral`:
`(2πi)⁻¹ • ∮_C (w - z)⁻¹ • f w dw = windingNumber z C • f z`. -/
theorem normalizedIntegral_sub_inv_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {z : ℂ} {U : Set ℂ} {C : Cycle}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hCU : IsIn C U)
    (hnull : IsNullHomologous C U) (hoff : z ∉ C.trace) :
    normalizedIntegral (fun w ↦ (w - z)⁻¹ • f w) C = windingNumber z C • f z := by
  rw [normalizedIntegral_def, cauchyIntegralFormula_smul_nullHomologous hU hf hCU hnull hoff,
    ← mul_smul, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- Off-trace Cauchy kernel identity: `(2πi)⁻¹ ∮_C (w - z)⁻¹ dw = windingNumber z C`. -/
theorem normalizedIntegral_sub_inv_eq (C : Cycle) {z : ℂ} (hz : z ∉ C.trace) :
    normalizedIntegral (fun w : ℂ ↦ (w - z)⁻¹) C = windingNumber z C := by
  rw [normalizedIntegral_def, smul_eq_mul, ← windingNumber_eq_integral_of_not_mem_trace C hz]

end TauCeti.Contour.Cycle

/-! ### Positively oriented domain boundary cycles -/

namespace Complex

/-- `IsDomainContour Γ D` states that `D ⊆ ℂ` is a bounded open set (with compact closure) whose
topological frontier `frontier D` is traced by the contour `1`-cycle `Γ` with winding number `1` at
every interior point `p ∈ D` and winding number `0` at every exterior point `p ∉ closure D`.

This encompasses circles (`isDomainContour_circleCycle`), rectangles (`isDomainContour_rectCycle`),
polygons, absolutely continuous Jordan curves (`isDomainContour_of_jordanCurve`), and finite unions
of disjoint domains with multi-component positively oriented boundaries. -/
@[ext]
structure IsDomainContour (Γ : Cycle) (D : Set ℂ) : Prop where
  /-- The enclosed domain `D` is open. -/
  isOpen : IsOpen D
  /-- The closure `closure D` is compact (equivalently, `D` is bounded in `ℂ`). -/
  isCompact_closure : IsCompact (closure D)
  /-- The geometric trace of `Γ` equals the topological frontier `frontier D`. -/
  trace_eq_frontier : Γ.trace = frontier D
  /-- `Γ` winds once counterclockwise around every point of `D`. -/
  windingNumber_eq_one : ∀ p ∈ D, Γ.windingNumber p = 1
  /-- `Γ` has zero winding number outside `closure D`. -/
  windingNumber_eq_zero : ∀ p ∉ closure D, Γ.windingNumber p = 0

/-- Explicit characterization of `IsDomainContour`. -/
theorem isDomainContour_iff {Γ : Cycle} {D : Set ℂ} :
    IsDomainContour Γ D ↔
      IsOpen D ∧ IsCompact (closure D) ∧ Γ.trace = frontier D ∧
        (∀ p ∈ D, Γ.windingNumber p = 1) ∧ (∀ p ∉ closure D, Γ.windingNumber p = 0) :=
  ⟨fun h ↦ ⟨h.isOpen, h.isCompact_closure, h.trace_eq_frontier, h.windingNumber_eq_one,
      h.windingNumber_eq_zero⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsDomainContour

/-- The trace of a domain contour `Γ` is contained in `closure D`. -/
theorem trace_subset_closure {Γ : Cycle} {D : Set ℂ} (h : IsDomainContour Γ D) :
    Γ.trace ⊆ closure D :=
  h.trace_eq_frontier.subset.trans frontier_subset_closure

/-- Every point `p ∈ D` lies outside `Γ.trace`. -/
theorem not_mem_trace_of_mem {Γ : Cycle} {D : Set ℂ} (h : IsDomainContour Γ D)
    {p : ℂ} (hp : p ∈ D) : p ∉ Γ.trace := by
  rw [h.trace_eq_frontier]
  exact disjoint_left.mp disjoint_interior_frontier (h.isOpen.interior_eq.symm ▸ hp)

/-- Every point `p ∉ closure D` lies outside `Γ.trace`. -/
theorem not_mem_trace_of_not_mem_closure {Γ : Cycle} {D : Set ℂ} (h : IsDomainContour Γ D)
    {p : ℂ} (hp : p ∉ closure D) : p ∉ Γ.trace :=
  fun htr ↦ hp (h.trace_subset_closure htr)

/-- If `closure D ⊆ U`, then `Γ` lies in `U` (`Cycle.IsIn Γ U`). -/
theorem isIn_of_closure_subset {Γ : Cycle} {D U : Set ℂ} (h : IsDomainContour Γ D)
    (hU : closure D ⊆ U) : Cycle.IsIn Γ U :=
  Cycle.isIn_iff.mpr (h.trace_subset_closure.trans hU)

/-- If `closure D ⊆ U`, then `Γ` is null-homologous in `U`. -/
theorem isNullHomologous_of_closure_subset {Γ : Cycle} {D U : Set ℂ}
    (h : IsDomainContour Γ D) (hU : closure D ⊆ U) : Cycle.IsNullHomologous Γ U :=
  Cycle.isNullHomologous_iff.mpr fun p hp ↦ h.windingNumber_eq_zero p fun hcl ↦ hp (hU hcl)

/-- If `f` is holomorphic on an open neighborhood `U` of `closure D`, then the normalized contour
integral of `f` along `Γ` vanishes. -/
theorem normalizedIntegral_eq_zero_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Γ : Cycle} {D U : Set ℂ} (h : IsDomainContour Γ D)
    (hU : IsOpen U) (hcl : closure D ⊆ U) {f : ℂ → E} (hf : DifferentiableOn ℂ f U) :
    Γ.normalizedIntegral f = 0 :=
  Cycle.normalizedIntegral_eq_zero_of_differentiableOn hU (h.isIn_of_closure_subset hcl) hf
    (h.isNullHomologous_of_closure_subset hcl)

/-- For `z ∈ D` and `f` holomorphic on an open neighborhood `U` of `closure D`, the normalized
Cauchy integral `(2πi)⁻¹ • ∮_Γ (w - z)⁻¹ • f w dw` equals `f z`. -/
theorem normalizedIntegral_sub_inv_smul_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Γ : Cycle} {D U : Set ℂ}
    (h : IsDomainContour Γ D) (hU : IsOpen U) (hcl : closure D ⊆ U)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ D) :
    Γ.normalizedIntegral (fun w ↦ (w - z)⁻¹ • f w) = f z := by
  rw [Cycle.normalizedIntegral_sub_inv_smul_eq hU hf (h.isIn_of_closure_subset hcl)
    (h.isNullHomologous_of_closure_subset hcl) (h.not_mem_trace_of_mem hz),
    h.windingNumber_eq_one z hz, one_smul]

/-- For `z ∉ closure D` and `f` holomorphic on an open neighborhood `U` of `closure D`, the
normalized Cauchy integral `(2πi)⁻¹ • ∮_Γ (w - z)⁻¹ • f w dw` vanishes. -/
theorem normalizedIntegral_sub_inv_smul_eq_zero_of_not_mem_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Γ : Cycle} {D U : Set ℂ}
    (h : IsDomainContour Γ D) (hU : IsOpen U) (hcl : closure D ⊆ U)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∉ closure D) :
    Γ.normalizedIntegral (fun w ↦ (w - z)⁻¹ • f w) = 0 := by
  rw [Cycle.normalizedIntegral_sub_inv_smul_eq hU hf (h.isIn_of_closure_subset hcl)
    (h.isNullHomologous_of_closure_subset hcl) (h.not_mem_trace_of_not_mem_closure hz),
    h.windingNumber_eq_zero z hz, zero_smul]

/-- Scalar indicator contour integral inside `D`: `(2πi)⁻¹ ∮_Γ (w - z)⁻¹ dw = 1` for `z ∈ D`. -/
theorem normalizedIntegral_sub_inv_eq_one_of_mem {Γ : Cycle} {D : Set ℂ}
    (h : IsDomainContour Γ D) {z : ℂ} (hz : z ∈ D) :
    Γ.normalizedIntegral (fun w : ℂ ↦ (w - z)⁻¹) = 1 := by
  rw [Cycle.normalizedIntegral_sub_inv_eq Γ (h.not_mem_trace_of_mem hz),
    h.windingNumber_eq_one z hz]

/-- Scalar indicator contour integral outside `closure D`: `(2πi)⁻¹ ∮_Γ (w - z)⁻¹ dw = 0` for
`z ∉ closure D`. -/
theorem normalizedIntegral_sub_inv_eq_zero_of_not_mem_closure {Γ : Cycle} {D : Set ℂ}
    (h : IsDomainContour Γ D) {z : ℂ} (hz : z ∉ closure D) :
    Γ.normalizedIntegral (fun w : ℂ ↦ (w - z)⁻¹) = 0 := by
  rw [Cycle.normalizedIntegral_sub_inv_eq Γ (h.not_mem_trace_of_not_mem_closure hz),
    h.windingNumber_eq_zero z hz]

/-- Every compact subset `K ⊆ D` is uniformly separated from `Γ.trace`: there exists `δ > 0` such
that `δ ≤ ‖z - w‖` for all `z ∈ Γ.trace` and `w ∈ K`. -/
theorem exists_pos_dist_le_of_compact_subset {Γ : Cycle} {D K : Set ℂ}
    (h : IsDomainContour Γ D) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ δ > 0, ∀ z ∈ Γ.trace, ∀ w ∈ K, δ ≤ ‖z - w‖ := by
  by_cases htr : Γ.trace.Nonempty
  · by_cases hKne : K.Nonempty
    · obtain ⟨⟨z₀, w₀⟩, hmem₀, hmin⟩ :=
        (Γ.isCompact_trace.prod hK).exists_isMinOn (htr.prod hKne)
          (continuous_fst.sub continuous_snd).norm.continuousOn
      have hpos : 0 < ‖z₀ - w₀‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦ by
        subst heq
        exact h.not_mem_trace_of_mem (hKD hmem₀.2) hmem₀.1
      exact ⟨‖z₀ - w₀‖, hpos, fun z hz w hw ↦
        by simpa using hmin (show (z, w) ∈ Γ.trace ×ˢ K from ⟨hz, hw⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, one_pos, fun _ _ _ hw ↦ hw.elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at htr
    exact ⟨1, one_pos, fun _ hz ↦ (htr ▸ hz).elim⟩

end IsDomainContour

/-- For `0 < R`, the counterclockwise circle cycle `circleCycle c R` is a domain contour for the
open disk `Metric.ball c R`. -/
theorem isDomainContour_circleCycle (c : ℂ) {R : ℝ} (hR : 0 < R) :
    IsDomainContour (circleCycle c R) (ball c R) where
  isOpen := isOpen_ball
  isCompact_closure := by
    rw [closure_ball c hR.ne']
    exact isCompact_closedBall c R
  trace_eq_frontier := by
    rw [Cycle.trace_circleCycle, abs_of_pos hR, frontier_ball c hR.ne']
  windingNumber_eq_one _ hp :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (mem_ball.mp hp)
  windingNumber_eq_zero _ hp := by
    rw [closure_ball c hR.ne', mem_closedBall, not_le] at hp
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le hp

/-- For `z.re < w.re` and `z.im < w.im`, the counterclockwise rectangular cycle
`Complex.rectCycle z w` is a domain contour for `Complex.openRectangle z w`. -/
theorem isDomainContour_rectCycle {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im) :
    IsDomainContour (rectCycle z w) (openRectangle z w) where
  isOpen := isOpen_openRectangle z w
  isCompact_closure := isCompact_closure_openRectangle z w
  trace_eq_frontier := by
    rw [trace_rectCycle, frontier_openRectangle hre him]
  windingNumber_eq_one _ hp := windingNumber_rectCycle_eq_one hp
  windingNumber_eq_zero _ hp := by
    rw [closure_openRectangle hre him] at hp
    exact windingNumber_rectCycle_eq_zero hp

/-- **Positively oriented absolutely continuous Jordan curve domain contour theorem.** Every simple
closed absolutely continuous curve `γ` (`γ.a < γ.b`, `InjOn γ (Ico γ.a γ.b)`) with positive
orientation sign `jordanSign γ γ.a γ.b = 1` forms a positively oriented domain contour
`FreeAddCommGroup.of γ` for its bounded Jordan interior `TauCeti.filledHull C \ C`
(`C = γ '' uIcc γ.a γ.b`), which is moreover connected. -/
theorem isDomainContour_of_jordanCurve (γ : AbsolutelyContinuousClosedCurve)
    (hab : γ.a < γ.b) (hinj : InjOn γ (Ico γ.a γ.b)) (hsign : jordanSign γ γ.a γ.b = 1) :
    IsDomainContour (FreeAddCommGroup.of γ)
      (TauCeti.filledHull (γ '' uIcc γ.a γ.b) \ (γ '' uIcc γ.a γ.b)) ∧
      IsConnected (TauCeti.filledHull (γ '' uIcc γ.a γ.b) \ (γ '' uIcc γ.a γ.b)) := by
  set C : Set ℂ := γ '' uIcc γ.a γ.b
  have hAC : AbsolutelyContinuousOnInterval γ γ.a γ.b :=
    γ.absolutelyContinuousOnInterval
  have hC : TauCeti.IsJordanCurve C := by
    rw [show C = (γ : ℝ → ℂ) '' Icc γ.a γ.b from
      congrArg ((γ : ℝ → ℂ) '' ·) (uIcc_of_le hab.le)]
    exact TauCeti.isJordanCurve_image_Icc hab (γ.continuousOn.mono Icc_subset_uIcc)
      γ.source_eq_target hinj
  refine ⟨{
    isOpen := hC.isClosed.isOpen_filledHull_sdiff
    isCompact_closure := by
      rw [hC.closure_filledHull_sdiff]
      exact Metric.isCompact_of_isClosed_isBounded hC.isClosed.isClosed_filledHull
        (TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded)
    trace_eq_frontier := by
      rw [Cycle.trace_of, hC.frontier_filledHull_sdiff]
    windingNumber_eq_one := fun p hp ↦ by
      rw [Cycle.windingNumber_of,
        hAC.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab γ.source_eq_target hinj hp,
        hsign, Int.cast_one]
    windingNumber_eq_zero := fun p hp ↦ by
      rw [hC.closure_filledHull_sdiff] at hp
      rw [Cycle.windingNumber_of]
      exact hAC.windingNumber_eq_zero_of_notMem_filledHull γ.source_eq_target hp
  }, hC.isConnected_filledHull_sdiff⟩

/-- If `D ⊆ ℂ` is a bounded open domain whose topological frontier `frontier D` is traced by a
positively oriented simple closed absolutely continuous curve `γ`, then `FreeAddCommGroup.of γ` is
a domain contour for `D` and `D` is connected. -/
theorem isDomainContour_of_frontier_jordanCurve {D : Set ℂ} (γ : AbsolutelyContinuousClosedCurve)
    (hD_open : IsOpen D) (hD_bdd : IsBounded D) (hab : γ.a < γ.b)
    (hinj : InjOn γ (Ico γ.a γ.b)) (hsign : jordanSign γ γ.a γ.b = 1)
    (hfr : γ '' uIcc γ.a γ.b = frontier D) :
    IsDomainContour (FreeAddCommGroup.of γ) D ∧ IsConnected D := by
  obtain ⟨hdom, hconn⟩ := isDomainContour_of_jordanCurve γ hab hinj hsign
  have hC : TauCeti.IsJordanCurve (frontier D) := by
    rw [← hfr, congrArg ((γ : ℝ → ℂ) '' ·) (uIcc_of_le hab.le)]
    exact TauCeti.isJordanCurve_image_Icc hab (γ.continuousOn.mono Icc_subset_uIcc)
      γ.source_eq_target hinj
  have hD_eq : D = TauCeti.filledHull (γ '' uIcc γ.a γ.b) \ (γ '' uIcc γ.a γ.b) := by
    rw [hfr]
    exact hC.eq_filledHull_sdiff_of_isOpen_of_isBounded hD_open hD_bdd
  exact ⟨hD_eq ▸ hdom, hD_eq ▸ hconn⟩

end Complex

/-! ### Matrix-valued normalized contour integrals, Jordan resolvent annihilation, and witnesses -/

namespace Matrix

section NormalizedIntegralHelpers

open scoped Matrix.Norms.L2Operator

/-- Entrywise evaluation of `Cycle.normalizedIntegral` for a matrix-valued function continuous on
`C.trace`. -/
theorem normalizedIntegral_apply {m n : ℕ} {f : ℂ → Matrix (Fin m) (Fin n) ℂ}
    {C : Cycle} (hf : ∀ i j, ContinuousOn (fun ξ ↦ f ξ i j) C.trace) (i : Fin m) (j : Fin n) :
    C.normalizedIntegral f i j = C.normalizedIntegral (fun ξ ↦ f ξ i j) := by
  let evalIJ : Matrix (Fin m) (Fin n) ℂ →L[ℂ] ℂ :=
    ⟨⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (continuous_apply j).comp (continuous_apply i)⟩
  have hcont : ContinuousOn f C.trace :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ hf a b
  exact (Cycle.normalizedIntegral_comp_comm hcont evalIJ).symm

/-- Left multiplication by a constant matrix commutes with `Cycle.normalizedIntegral`. -/
theorem normalizedIntegral_const_mul {p m n : ℕ} (A : Matrix (Fin p) (Fin m) ℂ)
    {f : ℂ → Matrix (Fin m) (Fin n) ℂ} {C : Cycle}
    (hf : ∀ i j, ContinuousOn (fun ξ ↦ f ξ i j) C.trace) :
    C.normalizedIntegral (fun ξ ↦ A * f ξ) = A * C.normalizedIntegral f := by
  let L : Matrix (Fin m) (Fin n) ℂ →L[ℂ] Matrix (Fin p) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ A * M, map_add' := Matrix.mul_add A, map_smul' := Matrix.mul_smul A }
  have hcont : ContinuousOn f C.trace :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ hf a b
  exact Cycle.normalizedIntegral_comp_comm hcont L

/-- Right multiplication by a constant matrix commutes with `Cycle.normalizedIntegral`. -/
theorem normalizedIntegral_mul_const {m n p : ℕ} {f : ℂ → Matrix (Fin m) (Fin n) ℂ}
    (B : Matrix (Fin n) (Fin p) ℂ) {C : Cycle}
    (hf : ∀ i j, ContinuousOn (fun ξ ↦ f ξ i j) C.trace) :
    C.normalizedIntegral (fun ξ ↦ f ξ * B) = C.normalizedIntegral f * B := by
  let R : Matrix (Fin m) (Fin n) ℂ →L[ℂ] Matrix (Fin m) (Fin p) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * B, map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ B,
        map_smul' := fun a M ↦ Matrix.smul_mul a M B }
  have hcont : ContinuousOn f C.trace :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ hf a b
  exact Cycle.normalizedIntegral_comp_comm hcont R

/-- Right multiplication by a constant vector commutes with `Cycle.normalizedIntegral`. -/
theorem normalizedIntegral_mulVec {m n : ℕ} {f : ℂ → Matrix (Fin m) (Fin n) ℂ}
    {C : Cycle} (hf : ∀ i j, ContinuousOn (fun ξ ↦ f ξ i j) C.trace) (u : Fin n → ℂ) :
    C.normalizedIntegral f *ᵥ u = C.normalizedIntegral (fun ξ ↦ f ξ *ᵥ u) := by
  let L : Matrix (Fin m) (Fin n) ℂ →L[ℂ] (Fin m → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ u, map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ u,
        map_smul' := fun a M ↦ Matrix.smul_mulVec a M u }
  have hcont : ContinuousOn f C.trace :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ hf a b
  exact (Cycle.normalizedIntegral_comp_comm hcont L).symm

end NormalizedIntegralHelpers

open scoped Matrix.Norms.L2Operator in
/-- **General-contour Jordan resolvent annihilation.** Let `Γ` be a positively oriented domain
contour for `D ⊆ ℂ` (`IsDomainContour Γ D`). If `ρ ∈ D`, every block eigenvalue `μ b` lies in `D`,
and `ρ ∉ Set.range μ`, then
`∮_Γ (ξ - ρ)⁻¹ • (ξ • 1 - jordanMatrix μ s e)⁻¹ dξ = 0`. -/
theorem integral_inv_sub_smul_jordanMatrix_resolvent_eq_zero {r m : ℕ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    {Γ : Cycle} {D : Set ℂ} (hΓ : IsDomainContour Γ D) {ρ : ℂ} (hρ : ρ ∈ D)
    (hμ : ∀ b, μ b ∈ D) (hρ_notMem : ρ ∉ Set.range μ) :
    Γ.integral (fun ξ ↦ (ξ - ρ)⁻¹ • (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹) =
      0 := by
  let K : Set ℂ := Set.range μ ∪ {ρ}
  have hK_closed : IsClosed K :=
    ((Set.finite_range μ).union (Set.finite_singleton ρ)).isClosed
  have hKD : K ⊆ D := by
    rintro z (⟨b, rfl⟩ | rfl)
    · exact hμ b
    · exact hρ
  let R : ℝ := 1 + ‖ρ‖ + ∑ b : Fin r, ‖μ b‖
  have hsum_nonneg : 0 ≤ ∑ b : Fin r, ‖μ b‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : 0 < R := by
    have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg ρ
    linarith
  have hρ_ball : ρ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hμ_ball (b : Fin r) : μ b ∈ ball (0 : ℂ) R := by
    have hb_le : ‖μ b‖ ≤ ∑ b' : Fin r, ‖μ b'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
    rw [mem_ball, dist_zero_right]
    linarith [norm_nonneg ρ]
  have hKB : K ⊆ ball (0 : ℂ) R := by
    rintro z (⟨b, rfl⟩ | rfl)
    · exact hμ_ball b
    · exact hρ_ball
  let f : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun ξ ↦ (ξ - ρ)⁻¹ • (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ K) := by
    refine DifferentiableOn.congr (f := fun ξ ↦ (ξ - ρ)⁻¹ • jordanMatrixResolvent μ s e ξ) ?_ ?_
    · refine differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, jordanMatrixResolvent_apply]
      split_ifs
      · simp only [jordanBlockResolvent_apply]
        split_ifs
        · intro ξ hξ
          have hξρ : ξ - ρ ≠ 0 := sub_ne_zero.mpr fun h ↦ hξ.2 (Or.inr (h ▸ mem_singleton ρ))
          have hξμ : ξ - μ (e.symm i).1 ≠ 0 :=
            sub_ne_zero.mpr fun h ↦ hξ.2 (Or.inl ⟨(e.symm i).1, h.symm⟩)
          exact (((differentiableAt_id.sub (differentiableAt_const ρ)).inv hξρ).mul
            (((differentiableAt_id.sub (differentiableAt_const _)).pow _).inv
              (pow_ne_zero _ hξμ))).differentiableWithinAt
        · simpa only [mul_zero] using differentiableOn_const (0 : ℂ)
      · simpa only [mul_zero] using differentiableOn_const (0 : ℂ)
    · intro ξ hξ
      dsimp only [f]
      rw [inv_sub_jordanMatrix μ s e fun hmem ↦ hξ.2 (Or.inl hmem)]
  have hΓ_in : Cycle.IsIn Γ (Set.univ \ K) :=
    Cycle.isIn_iff.mpr fun z hz ↦ ⟨trivial, fun hzK ↦ hΓ.not_mem_trace_of_mem (hKD hzK) hz⟩
  have hC_in : Cycle.IsIn (circleCycle 0 R) (Set.univ \ K) :=
    Cycle.isIn_iff.mpr fun z hz ↦
      ⟨trivial, fun hzK ↦ (isDomainContour_circleCycle 0 hR).not_mem_trace_of_mem (hKB hzK) hz⟩
  have hwind : ∀ z ∈ K, Γ.windingNumber z = (circleCycle 0 R).windingNumber z := fun z hzK ↦ by
    rw [hΓ.windingNumber_eq_one z (hKD hzK),
      (isDomainContour_circleCycle 0 hR).windingNumber_eq_one z (hKB hzK)]
  rw [Cycle.integral_eq_of_windingNumber_eq isOpen_univ hK_closed hf_diff hΓ_in hC_in
      (Cycle.isNullHomologous_univ Γ) (Cycle.isNullHomologous_univ _) hwind,
    Cycle.integral_circleCycle]
  exact circleIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero μ s e hR hρ_ball hμ_ball
    hρ_notMem

open scoped Matrix.Norms.L2Operator in
/-- Normalized-integral form of `Matrix.integral_inv_sub_smul_jordanMatrix_resolvent_eq_zero`:
`(2πi)⁻¹ • ∮_Γ (ξ - ρ)⁻¹ • (ξ • 1 - jordanMatrix μ s e)⁻¹ dξ = 0`. -/
theorem normalizedIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero {r m : ℕ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    {Γ : Cycle} {D : Set ℂ} (hΓ : IsDomainContour Γ D) {ρ : ℂ} (hρ : ρ ∈ D)
    (hμ : ∀ b, μ b ∈ D) (hρ_notMem : ρ ∉ Set.range μ) :
    Γ.normalizedIntegral
      (fun ξ ↦ (ξ - ρ)⁻¹ • (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹) = 0 := by
  rw [Cycle.normalizedIntegral_def,
    integral_inv_sub_smul_jordanMatrix_resolvent_eq_zero μ s e hΓ hρ hμ hρ_notMem, smul_zero]

/-- Explicit rectangular-contour indicator separation witness on `(-1, 2) ×ℂ (-1, 1)`:
`(2πi)⁻¹ ∮_Γ (ξ - z)⁻¹ dξ` evaluates to `1` at the interior point `z = 1` and to `0` at the
exterior point `z = 3`. -/
theorem normalizedIntegral_rectCycle_sub_inv_witness :
    let z₀ : ℂ := -1 - Complex.I
    let w₀ : ℂ := 2 + Complex.I
    let Γ : Cycle := Complex.rectCycle z₀ w₀
    Γ.normalizedIntegral (fun ξ : ℂ ↦ (ξ - 1)⁻¹) = 1 ∧
      Γ.normalizedIntegral (fun ξ : ℂ ↦ (ξ - 3)⁻¹) = 0 := by
  intro z₀ w₀ Γ
  have hre : z₀.re < w₀.re := by norm_num [z₀, w₀]
  have him : z₀.im < w₀.im := by norm_num [z₀, w₀]
  have hΓ := isDomainContour_rectCycle hre him
  refine ⟨hΓ.normalizedIntegral_sub_inv_eq_one_of_mem ?_,
    hΓ.normalizedIntegral_sub_inv_eq_zero_of_not_mem_closure ?_⟩
  · norm_num [Complex.mem_openRectangle_iff, z₀, w₀]
  · rw [Complex.closure_openRectangle hre him, Complex.Rectangle, Complex.mem_reProdIm,
      uIcc_of_le hre.le]
    rintro ⟨⟨_, h3⟩, _⟩
    norm_num [w₀] at h3

open scoped Matrix.Norms.L2Operator in
/-- Explicit `2 × 2` Jordan-block rectangular-contour witness on `(-1, 2) ×ℂ (-1, 1)`:
for `J = J_2(0)` and `ρ = 1 ≠ 0` inside the open rectangle, the normalized contour integral of
`(ξ - 1)⁻¹ • (ξ I_2 - J_2(0))⁻¹` along `Complex.rectCycle (-1 - i) (2 + i)` vanishes, whereas
for `ρ = 3` outside the closed rectangle the same contour integral evaluates to the nonzero
upper-triangular matrix `-(3 I_2 - J_2(0))⁻¹` with `(0, 1)`-entry `-1 / 9 ≠ 0`. -/
theorem normalizedIntegral_rectCycle_jordanBlock_annihilation_witness :
    let z₀ : ℂ := -1 - Complex.I
    let w₀ : ℂ := 2 + Complex.I
    let Γ : Cycle := Complex.rectCycle z₀ w₀
    let J : Matrix (Fin 2) (Fin 2) ℂ := jordanBlock 0 2
    Γ.normalizedIntegral (fun ξ ↦ (ξ - 1)⁻¹ • (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J)⁻¹) = 0 ∧
      Γ.normalizedIntegral (fun ξ ↦ (ξ - 3)⁻¹ • (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J)⁻¹) 0 1 =
        -(1 / 9 : ℂ) := by
  intro z₀ w₀ Γ J
  have hre : z₀.re < w₀.re := by norm_num [z₀, w₀]
  have him : z₀.im < w₀.im := by norm_num [z₀, w₀]
  have hΓ := isDomainContour_rectCycle hre him
  have h0_mem : (0 : ℂ) ∈ Complex.openRectangle z₀ w₀ := by
    norm_num [Complex.mem_openRectangle_iff, z₀, w₀]
  have h1_mem : (1 : ℂ) ∈ Complex.openRectangle z₀ w₀ := by
    norm_num [Complex.mem_openRectangle_iff, z₀, w₀]
  have h3_not_mem : (3 : ℂ) ∉ closure (Complex.openRectangle z₀ w₀) := by
    rw [Complex.closure_openRectangle hre him, Complex.Rectangle, Complex.mem_reProdIm,
      uIcc_of_le hre.le]
    rintro ⟨⟨_, h3⟩, _⟩
    norm_num [w₀] at h3
  let e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 :=
    ⟨fun x ↦ x.2, fun i ↦ ⟨0, i⟩, fun ⟨b, i⟩ ↦ by fin_cases b; rfl, fun _ ↦ rfl⟩
  have hJ_eq : jordanMatrix (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ 2) e = J := by
    ext i j
    simp [jordanMatrix_apply, e, J]
  refine ⟨?_, ?_⟩
  · rw [← hJ_eq]
    exact normalizedIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero
      (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ 2) e hΓ h1_mem (fun _ ↦ h0_mem)
      (by rintro ⟨_, h⟩; exact zero_ne_one h)
  · have htr0 : ∀ ξ ∈ Γ.trace, ξ ≠ 0 := fun ξ hξ h0 ↦ hΓ.not_mem_trace_of_mem h0_mem (h0 ▸ hξ)
    have htr3 : ∀ ξ ∈ Γ.trace, ξ - 3 ≠ 0 := fun ξ hξ h3 ↦
      hΓ.not_mem_trace_of_not_mem_closure h3_not_mem (sub_eq_zero.mp h3 ▸ hξ)
    let eval01 : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
      ⟨⟨⟨fun M ↦ M 0 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))⟩
    have hcont_mat : ContinuousOn
        (fun ξ : ℂ ↦ (ξ - 3)⁻¹ • jordanBlockResolvent 0 ξ 2) Γ.trace :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, jordanBlockResolvent_apply, sub_zero]
        split_ifs
        · exact ((continuousOn_id.sub continuousOn_const).inv₀ htr3).mul
            ((continuousOn_id.pow _).inv₀ fun ξ hξ ↦ pow_ne_zero _ (htr0 ξ hξ))
        · simpa only [mul_zero] using continuousOn_const
    have hcongr_mat : EqOn
        (fun ξ : ℂ ↦ (ξ - 3)⁻¹ • (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J)⁻¹)
        (fun ξ : ℂ ↦ (ξ - 3)⁻¹ • jordanBlockResolvent 0 ξ 2) Γ.trace := fun ξ hξ ↦ by
      dsimp only [J]
      rw [inv_sub_jordanBlock (htr0 ξ hξ) 2]
    change eval01 (Γ.normalizedIntegral
      (fun ξ ↦ (ξ - 3)⁻¹ • (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J)⁻¹)) = -(1 / 9 : ℂ)
    rw [Cycle.normalizedIntegral_congr hcongr_mat,
      ← Cycle.normalizedIntegral_comp_comm hcont_mat eval01]
    have hpart : EqOn
        (fun ξ : ℂ ↦ eval01 ((ξ - 3)⁻¹ • jordanBlockResolvent 0 ξ 2))
        (fun ξ : ℂ ↦ (1 / 9 : ℂ) • (ξ - 3)⁻¹ - (1 / 9 : ℂ) • (ξ - 0)⁻¹ -
          (1 / 3 : ℂ) • ((ξ - 0) ^ 2)⁻¹) Γ.trace := fun ξ hξ ↦ by
      change (ξ - 3)⁻¹ * jordanBlockResolvent 0 ξ 2 0 1 = _
      simp only [jordanBlockResolvent_apply, Fin.val_zero, Fin.val_one, zero_le_one, ↓reduceIte,
        Nat.sub_zero, Nat.reduceAdd, sub_zero, smul_eq_mul]
      have hξ0 := htr0 ξ hξ
      have hξ3 := htr3 ξ hξ
      field_simp [hξ0, hξ3]
      ring
    have hc3 : ContinuousOn (fun ξ : ℂ ↦ (1 / 9 : ℂ) • (ξ - 3)⁻¹) Γ.trace :=
      (continuousOn_const (c := (1 / 9 : ℂ))).smul
        ((continuousOn_id.sub (continuousOn_const (c := (3 : ℂ)))).inv₀ htr3)
    have hc0 : ContinuousOn (fun ξ : ℂ ↦ (1 / 9 : ℂ) • (ξ - 0)⁻¹) Γ.trace :=
      (continuousOn_const (c := (1 / 9 : ℂ))).smul
        ((continuousOn_id.sub (continuousOn_const (c := (0 : ℂ)))).inv₀
          fun ξ hξ ↦ sub_ne_zero.mpr (htr0 ξ hξ))
    have hcsq : ContinuousOn (fun ξ : ℂ ↦ (1 / 3 : ℂ) • ((ξ - 0) ^ 2)⁻¹) Γ.trace :=
      (continuousOn_const (c := (1 / 3 : ℂ))).smul
        (((continuousOn_id.sub (continuousOn_const (c := (0 : ℂ)))).pow 2).inv₀
          fun ξ hξ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (htr0 ξ hξ)))
    have hsq_zero : Γ.normalizedIntegral (fun ξ : ℂ ↦ ((ξ - 0) ^ 2)⁻¹) = 0 := by
      rw [Cycle.normalizedIntegral_def,
        show (fun ξ : ℂ ↦ ((ξ - 0) ^ 2)⁻¹) = fun ξ : ℂ ↦ (1 : ℂ) / (ξ - 0) ^ (1 + 1) from
          funext fun ξ ↦ by simp [one_div],
        Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous isOpen_univ
          (differentiableOn_const (1 : ℂ)) (Cycle.isIn_iff.mpr (subset_univ _))
          (Cycle.isNullHomologous_univ Γ) (hΓ.not_mem_trace_of_mem h0_mem) 1,
        iteratedDeriv_one, deriv_const]
      simp
    have hc30 : ContinuousOn
        (fun ξ : ℂ ↦ (1 / 9 : ℂ) • (ξ - 3)⁻¹ - (1 / 9 : ℂ) • (ξ - 0)⁻¹) Γ.trace := hc3.sub hc0
    rw [Cycle.normalizedIntegral_congr hpart,
      Cycle.normalizedIntegral_sub hc30 hcsq,
      Cycle.normalizedIntegral_sub hc3 hc0,
      Cycle.normalizedIntegral_smul, Cycle.normalizedIntegral_smul, Cycle.normalizedIntegral_smul,
      hΓ.normalizedIntegral_sub_inv_eq_zero_of_not_mem_closure h3_not_mem,
      hΓ.normalizedIntegral_sub_inv_eq_one_of_mem h0_mem, hsq_zero]
    norm_num

end Matrix
