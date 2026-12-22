module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Laplace Boundary Integral Kernels and Parametrized Curves

Layer 3 infrastructure for two-dimensional Laplace boundary integral equations on
`EuclideanSpace ℝ (Fin 2)` and parametrized closed or open planar boundary curves.

The planar single-layer, double-layer, and adjoint double-layer kernels are explicitly bridged to
`TauCeti.planarNewtonianKernel` and `TauCeti.fderiv_planarNewtonianKernel_sub_apply` via the real
isometric identification `BoundaryElement.toComplex : EuclideanSpace ℝ (Fin 2) → ℂ`. Alongside
the kernel algebra, this file develops parametrized closed and open planar curves, non-cusp
one-sided derivative conditions, canonical curve bijections, arclength and outer unit normal
calculus, the $C^2$ chord-normal quadratic bound controlling the double-layer kernel on smooth
curves, and non-vacuity witnesses on the unit segment and unit circle.

## Main declarations

* **Planar isometric bridge and 2D Laplace kernels**: `BoundaryElement.toComplex`,
  `BoundaryElement.real_inner_toComplex`, `BoundaryElement.norm_toComplex`,
  `BoundaryElement.singleLayerKernel`, `BoundaryElement.singleLayerKernel_eq_planarNewtonianKernel`,
  `BoundaryElement.singleLayerKernel_ge_of_dist_le`,
  `BoundaryElement.singleLayerKernel_pos_of_norm_sub_lt_one`,
  `BoundaryElement.singleLayerKernel_smul_eq`, `BoundaryElement.doubleLayerKernel`,
  `BoundaryElement.doubleLayerKernel_eq_fderiv_planarNewtonianKernel`,
  `BoundaryElement.adjointDoubleLayerKernel`,
  `BoundaryElement.adjointDoubleLayerKernel_eq_doubleLayerKernel_swap`.
* **Parametrized 1D closed and open curves**: `BoundaryElement.IsClosedCurve`,
  `BoundaryElement.IsClosedCurve.injOn_Ioc`,
  `BoundaryElement.IsClosedCurve.image_Ico_eq_image_Icc`,
  `BoundaryElement.IsClosedCurve.image_Ioc_eq_image_Icc`, `BoundaryElement.IsOpenCurve`,
  `BoundaryElement.HasNonCuspOneSidedDerivs`, `BoundaryElement.hasNonCuspOneSidedDerivs_of_eq`,
  `BoundaryElement.closedCurveIcoEquiv`, `BoundaryElement.closedCurveIocEquiv`,
  `BoundaryElement.openCurveEquiv`, `BoundaryElement.openCurveIcoEquiv`.
* **Curve speed, arclength, outer unit normal, and chord-normal estimate**:
  `BoundaryElement.curveSpeed`, `BoundaryElement.curveArclengthOn`,
  `BoundaryElement.curveArclength`, `BoundaryElement.arclengthDerivParam`,
  `BoundaryElement.deriv_comp_curve_eq_arclengthDerivParam_mul_speed`,
  `BoundaryElement.clockwiseRot2D`, `BoundaryElement.outerUnitNormalParam`,
  `BoundaryElement.abs_inner_sub_outerUnitNormalParam_le`,
  `BoundaryElement.abs_doubleLayerKernel_le_of_lipschitz_deriv`.
* **Non-vacuity and negative witnesses**: `BoundaryElement.unitSegmentCurve`,
  `BoundaryElement.isOpenCurve_unitSegmentCurve`,
  `BoundaryElement.not_isClosedCurve_unitSegmentCurve`, `BoundaryElement.unitCircleCurve`,
  `BoundaryElement.isClosedCurve_unitCircleCurve`,
  `BoundaryElement.not_isOpenCurve_unitCircleCurve`,
  `BoundaryElement.hasNonCuspOneSidedDerivs_const_unit`,
  `BoundaryElement.not_hasNonCuspOneSidedDerivs_cusp`.
-/

@[expose] public section

open MeasureTheory

namespace BoundaryElement

/-! ### Section 1: Planar Euclidean–Complex Isometric Bridge and 2D Laplace Kernels -/

section PlanarKernels

/-- Canonical real-linear isometric identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ`
mapping `(x₀, x₁)` to `x₀ + i x₁`. -/
def toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

/-- Definitional expansion of `BoundaryElement.toComplex`. -/
theorem toComplex_def (x : EuclideanSpace ℝ (Fin 2)) : toComplex x = ⟨x 0, x 1⟩ := rfl

@[simp, grind =]
theorem toComplex_re (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).re = x 0 := rfl

@[simp, grind =]
theorem toComplex_im (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).im = x 1 := rfl

@[simp, grind =]
theorem toComplex_zero : toComplex 0 = 0 := by apply Complex.ext <;> simp

theorem toComplex_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x + y) = toComplex x + toComplex y := by apply Complex.ext <;> simp

theorem toComplex_neg (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (-x) = -toComplex x := by apply Complex.ext <;> simp

theorem toComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x - y) = toComplex x - toComplex y := by apply Complex.ext <;> simp

theorem toComplex_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (c • x) = c • toComplex x := by apply Complex.ext <;> simp

/-- `BoundaryElement.toComplex` is injective. -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- `BoundaryElement.toComplex` preserves the real Euclidean inner product. -/
theorem real_inner_toComplex (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (toComplex x) (toComplex y) = inner ℝ x y := by
  rw [Complex.inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- `BoundaryElement.toComplex` preserves the Euclidean norm. -/
theorem norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = ‖x‖ := by
  have hsq : ‖toComplex x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_toComplex]
  have h1 : 0 ≤ ‖toComplex x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

theorem norm_toComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplex x - toComplex y‖ = ‖x - y‖ := by
  rw [← toComplex_sub, norm_toComplex]

/-- The 2D Laplace single-layer fundamental kernel
$G(x, y) = -\frac{1}{2\pi}\log\|x - y\|$ on `EuclideanSpace ℝ (Fin 2)`.
On the diagonal `x = y`, Lean's convention `Real.log 0 = 0` assigns the value `0`. -/
noncomputable def singleLayerKernel (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.log ‖x - y‖

/-- Definitional expansion of `BoundaryElement.singleLayerKernel`. -/
theorem singleLayerKernel_def (x y : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x y = -(1 / (2 * Real.pi)) * Real.log ‖x - y‖ := rfl

@[simp, grind =]
theorem singleLayerKernel_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x y = -(1 / (2 * Real.pi)) * Real.log ‖x - y‖ := rfl

/-- Symmetry of the 2D Laplace single-layer kernel: $G(x, y) = G(y, x)$. -/
theorem singleLayerKernel_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x y = singleLayerKernel y x := by
  rw [singleLayerKernel_def, singleLayerKernel_def, norm_sub_rev]

/-- On the diagonal, `singleLayerKernel x x = 0` (by Lean's totalization `Real.log 0 = 0`). -/
theorem singleLayerKernel_self (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x x = 0 := by simp

/-- Bridge identifying `BoundaryElement.singleLayerKernel` with `TauCeti.planarNewtonianKernel`
under `BoundaryElement.toComplex`. -/
theorem singleLayerKernel_eq_planarNewtonianKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x y = TauCeti.planarNewtonianKernel (toComplex x - toComplex y) := by
  rw [singleLayerKernel_def, TauCeti.planarNewtonianKernel_def, norm_toComplex_sub, one_div]

/-- Lower bound on the single-layer kernel when $0 < \mathrm{dist}(x, y) \le R$. -/
theorem singleLayerKernel_ge_of_dist_le {x y : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hpos : 0 < dist x y) (hR : dist x y ≤ R) :
    -(1 / (2 * Real.pi)) * Real.log R ≤ singleLayerKernel x y := by
  rw [singleLayerKernel_def, ← dist_eq_norm]
  have hlog : Real.log (dist x y) ≤ Real.log R := Real.log_le_log hpos hR
  have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
  nlinarith

/-- The single-layer kernel is strictly positive whenever $0 < \|x - y\| < 1$. -/
theorem singleLayerKernel_pos_of_norm_sub_lt_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hne : x ≠ y) (hlt : ‖x - y‖ < 1) :
    0 < singleLayerKernel x y := by
  rw [singleLayerKernel_def]
  have hlog : Real.log ‖x - y‖ < 0 := Real.log_neg (norm_sub_pos_iff.mpr hne) hlt
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  nlinarith

/-- Logarithmic scaling identity for the 2D Laplace single-layer kernel under positive dilation. -/
theorem singleLayerKernel_smul_eq {c : ℝ} (hc : 0 < c) {x y : EuclideanSpace ℝ (Fin 2)}
    (hne : x ≠ y) :
    singleLayerKernel (c • x) (c • y) =
      singleLayerKernel x y - (1 / (2 * Real.pi)) * Real.log c := by
  rw [singleLayerKernel_def, singleLayerKernel_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_sub_pos_iff.mpr hne).ne']
  ring

/-- The 2D Laplace double-layer kernel
$K(x, y, \nu_y) = \frac{1}{2\pi}\frac{\langle x - y, \nu_y \rangle}{\|x - y\|^2}$.
On the diagonal `x = y`, Lean's division-by-zero convention assigns the value `0`. -/
noncomputable def doubleLayerKernel (x y νy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * Real.pi)) * (inner ℝ (x - y) νy / ‖x - y‖ ^ 2)

/-- Definitional expansion of `BoundaryElement.doubleLayerKernel`. -/
theorem doubleLayerKernel_def (x y νy : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y νy =
      (1 / (2 * Real.pi)) * (inner ℝ (x - y) νy / ‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem doubleLayerKernel_apply (x y νy : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y νy =
      (1 / (2 * Real.pi)) * (inner ℝ (x - y) νy / ‖x - y‖ ^ 2) := rfl

/-- On the diagonal, `doubleLayerKernel x x νy = 0`. -/
theorem doubleLayerKernel_self (x νy : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x x νy = 0 := by simp

/-- Fréchet derivative bridge: the 2D Laplace double-layer kernel equals the directional Fréchet
derivative of $w \mapsto G(x - w)$ at $y$ in the direction $\nu_y$, via
`TauCeti.fderiv_planarNewtonianKernel_sub_apply`. -/
theorem doubleLayerKernel_eq_fderiv_planarNewtonianKernel
    (x y νy : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y νy =
      fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (toComplex x - w))
        (toComplex y) (toComplex νy) := by
  have hfun :
      (fun w ↦ TauCeti.planarNewtonianKernel (toComplex x - w)) =
        (fun w ↦ TauCeti.planarNewtonianKernel (w - toComplex x)) := by
    funext w
    exact TauCeti.planarNewtonianKernel_sub_comm (toComplex x) w
  rw [hfun, TauCeti.fderiv_planarNewtonianKernel_sub_apply, norm_sub_rev, norm_toComplex_sub,
    ← toComplex_sub, real_inner_toComplex, ← neg_sub x y, inner_neg_left, doubleLayerKernel_def]
  ring

/-- The 2D Laplace adjoint double-layer kernel
$K'(x, y, \nu_x) = -\frac{1}{2\pi}\frac{\langle x - y, \nu_x \rangle}{\|x - y\|^2}$.
On the diagonal `x = y`, Lean's division-by-zero convention assigns the value `0`. -/
noncomputable def adjointDoubleLayerKernel (x y νx : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / (2 * Real.pi)) * (inner ℝ (x - y) νx / ‖x - y‖ ^ 2)

/-- Definitional expansion of `BoundaryElement.adjointDoubleLayerKernel`. -/
theorem adjointDoubleLayerKernel_def (x y νx : EuclideanSpace ℝ (Fin 2)) :
    adjointDoubleLayerKernel x y νx =
      -(1 / (2 * Real.pi)) * (inner ℝ (x - y) νx / ‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem adjointDoubleLayerKernel_apply (x y νx : EuclideanSpace ℝ (Fin 2)) :
    adjointDoubleLayerKernel x y νx =
      -(1 / (2 * Real.pi)) * (inner ℝ (x - y) νx / ‖x - y‖ ^ 2) := rfl

/-- On the diagonal, `adjointDoubleLayerKernel x x νx = 0`. -/
theorem adjointDoubleLayerKernel_self (x νx : EuclideanSpace ℝ (Fin 2)) :
    adjointDoubleLayerKernel x x νx = 0 := by simp

/-- Adjoint duality between `adjointDoubleLayerKernel` and `doubleLayerKernel`:
$K'(x, y, \nu_x) = K(y, x, \nu_x)$. -/
theorem adjointDoubleLayerKernel_eq_doubleLayerKernel_swap
    (x y νx : EuclideanSpace ℝ (Fin 2)) :
    adjointDoubleLayerKernel x y νx = doubleLayerKernel y x νx := by
  rw [adjointDoubleLayerKernel_def, doubleLayerKernel_def, norm_sub_rev, ← neg_sub y x,
    inner_neg_left]
  ring

end PlanarKernels

/-! ### Section 2: Parametrized 1D Closed and Open Boundary Curves -/

section ParametrizedCurves

/-- A parametrized Jordan (simple closed) planar curve on $[a, b]$: $a < b$, continuous on
$[a, b]$, matching endpoints $\gamma(a) = \gamma(b)$, and injective on $[a, b)$. -/
def IsClosedCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧ Set.InjOn γ (Set.Ico a b)

/-- Definitional expansion of `BoundaryElement.IsClosedCurve`. -/
theorem isClosedCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsClosedCurve γ a b ↔
      a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧ Set.InjOn γ (Set.Ico a b) :=
  Iff.rfl

@[simp, grind =]
theorem isClosedCurve_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsClosedCurve γ a b ↔
      a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧ Set.InjOn γ (Set.Ico a b) :=
  Iff.rfl

namespace IsClosedCurve

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}

theorem lt (h : IsClosedCurve γ a b) : a < b := h.1

theorem continuousOn (h : IsClosedCurve γ a b) : ContinuousOn γ (Set.Icc a b) := h.2.1

theorem endpoints_eq (h : IsClosedCurve γ a b) : γ a = γ b := h.2.2.1

theorem injOn_Ico (h : IsClosedCurve γ a b) : Set.InjOn γ (Set.Ico a b) := h.2.2.2

/-- A closed curve injective on $[a, b)$ with $\gamma(a) = \gamma(b)$ is also injective on
$(a, b]$. -/
theorem injOn_Ioc (h : IsClosedCurve γ a b) : Set.InjOn γ (Set.Ioc a b) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
  · rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · exact hs_eq.trans ht_eq.symm
    · have ha : a ∈ Set.Ico a b := ⟨le_rfl, h.lt⟩
      have hta : a = t :=
        h.injOn_Ico ha ⟨ht.1.le, ht_lt⟩ (h.endpoints_eq.trans (hs_eq ▸ hst))
      linarith [ht.1]
  · rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · have ha : a ∈ Set.Ico a b := ⟨le_rfl, h.lt⟩
      have hsa : s = a :=
        h.injOn_Ico ⟨hs.1.le, hs_lt⟩ ha ((ht_eq ▸ hst).trans h.endpoints_eq.symm)
      linarith [hs.1]
    · exact h.injOn_Ico ⟨hs.1.le, hs_lt⟩ ⟨ht.1.le, ht_lt⟩ hst

/-- The half-open image $\gamma([a, b))$ equals the full trace $\gamma([a, b])$ for a closed
curve. -/
theorem image_Ico_eq_image_Icc (h : IsClosedCurve γ a b) :
    γ '' Set.Ico a b = γ '' Set.Icc a b := by
  apply Set.Subset.antisymm (Set.image_mono Set.Ico_subset_Icc_self)
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · exact ⟨a, ⟨le_rfl, h.lt⟩, ht_eq ▸ h.endpoints_eq⟩
  · exact ⟨t, ⟨ht.1, ht_lt⟩, rfl⟩

/-- The half-open image $\gamma((a, b])$ equals the full trace $\gamma([a, b])$ for a closed
curve. -/
theorem image_Ioc_eq_image_Icc (h : IsClosedCurve γ a b) :
    γ '' Set.Ioc a b = γ '' Set.Icc a b := by
  apply Set.Subset.antisymm (Set.image_mono Set.Ioc_subset_Icc_self)
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.1 with ht_eq | ht_gt
  · exact ⟨b, ⟨h.lt, le_rfl⟩, ht_eq ▸ h.endpoints_eq.symm⟩
  · exact ⟨t, ⟨ht_gt, ht.2⟩, rfl⟩

end IsClosedCurve

/-- A parametrized simple open planar arc on $[a, b]$: $a < b$, continuous on $[a, b]$, and
injective on all of $[a, b]$. -/
def IsOpenCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.InjOn γ (Set.Icc a b)

/-- Definitional expansion of `BoundaryElement.IsOpenCurve`. -/
theorem isOpenCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsOpenCurve γ a b ↔ a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.InjOn γ (Set.Icc a b) :=
  Iff.rfl

@[simp, grind =]
theorem isOpenCurve_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsOpenCurve γ a b ↔ a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.InjOn γ (Set.Icc a b) :=
  Iff.rfl

namespace IsOpenCurve

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}

theorem lt (h : IsOpenCurve γ a b) : a < b := h.1

theorem continuousOn (h : IsOpenCurve γ a b) : ContinuousOn γ (Set.Icc a b) := h.2.1

theorem injOn_Icc (h : IsOpenCurve γ a b) : Set.InjOn γ (Set.Icc a b) := h.2.2

theorem injOn_Ico (h : IsOpenCurve γ a b) : Set.InjOn γ (Set.Ico a b) :=
  h.injOn_Icc.mono Set.Ico_subset_Icc_self

/-- Distinct endpoints of a simple open curve map to distinct points in the plane. -/
theorem endpoints_ne (h : IsOpenCurve γ a b) : γ a ≠ γ b :=
  fun heq ↦ h.lt.ne (h.injOn_Icc ⟨le_rfl, h.lt.le⟩ ⟨h.lt.le, le_rfl⟩ heq)

end IsOpenCurve

/-- Non-cusp regularity condition on one-sided tangent derivatives
`(γLeftDeriv, γRightDeriv)` over $[a, b]$: left derivatives are nonzero on $(a, b]$, right
derivatives are nonzero on $[a, b)$, and at every active point ($[a, b]$ for a closed curve,
$(a, b)$ for an open curve) the left and right tangents do not point in opposite directions. -/
def HasNonCuspOneSidedDerivs
    (γLeftDeriv γRightDeriv : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (isClosed : Bool) : Prop :=
  (∀ t ∈ Set.Ioc a b, γLeftDeriv t ≠ 0) ∧
  (∀ t ∈ Set.Ico a b, γRightDeriv t ≠ 0) ∧
  (∀ t, (if isClosed then t ∈ Set.Icc a b else t ∈ Set.Ioo a b) →
    ∀ c : ℝ, 0 < c → γLeftDeriv t + c • γRightDeriv t ≠ 0)

/-- Definitional expansion of `BoundaryElement.HasNonCuspOneSidedDerivs`. -/
theorem hasNonCuspOneSidedDerivs_def
    (γLeftDeriv γRightDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (isClosed : Bool) :
    HasNonCuspOneSidedDerivs γLeftDeriv γRightDeriv a b isClosed ↔
      (∀ t ∈ Set.Ioc a b, γLeftDeriv t ≠ 0) ∧
      (∀ t ∈ Set.Ico a b, γRightDeriv t ≠ 0) ∧
      (∀ t, (if isClosed then t ∈ Set.Icc a b else t ∈ Set.Ioo a b) →
        ∀ c : ℝ, 0 < c → γLeftDeriv t + c • γRightDeriv t ≠ 0) := Iff.rfl

@[simp, grind =]
theorem hasNonCuspOneSidedDerivs_iff
    (γLeftDeriv γRightDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (isClosed : Bool) :
    HasNonCuspOneSidedDerivs γLeftDeriv γRightDeriv a b isClosed ↔
      (∀ t ∈ Set.Ioc a b, γLeftDeriv t ≠ 0) ∧
      (∀ t ∈ Set.Ico a b, γRightDeriv t ≠ 0) ∧
      (∀ t, (if isClosed then t ∈ Set.Icc a b else t ∈ Set.Ioo a b) →
        ∀ c : ℝ, 0 < c → γLeftDeriv t + c • γRightDeriv t ≠ 0) := Iff.rfl

/-- A single nowhere-vanishing tangent field on $[a, b]$ automatically satisfies the non-cusp
condition for both closed and open curves. -/
theorem hasNonCuspOneSidedDerivs_of_eq
    {γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {isClosed : Bool}
    (h : ∀ t ∈ Set.Icc a b, γDeriv t ≠ 0) :
    HasNonCuspOneSidedDerivs γDeriv γDeriv a b isClosed := by
  refine ⟨fun t ht ↦ h t (Set.Ioc_subset_Icc_self ht),
    fun t ht ↦ h t (Set.Ico_subset_Icc_self ht), fun t ht c hc ↦ ?_⟩
  have htIcc : t ∈ Set.Icc a b := by
    cases isClosed
    · exact Set.Ioo_subset_Icc_self (by simpa using ht)
    · simpa using ht
  rw [show γDeriv t + c • γDeriv t = (1 + c) • γDeriv t by rw [add_smul, one_smul]]
  exact smul_ne_zero (by linarith) (h t htIcc)

section CurveEquivs

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}

/-- Canonical bijection from $[a, b)$ to the image $\gamma([a, b])$ of a closed curve. -/
noncomputable def closedCurveIcoEquiv (hγ : IsClosedCurve γ a b) :
    Set.Ico a b ≃ γ '' Set.Icc a b :=
  (Equiv.Set.imageOfInjOn γ (Set.Ico a b) hγ.injOn_Ico).trans
    ⟨fun x ↦ ⟨x.val, hγ.image_Ico_eq_image_Icc ▸ x.property⟩,
      fun x ↦ ⟨x.val, hγ.image_Ico_eq_image_Icc.symm ▸ x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem closedCurveIcoEquiv_apply (hγ : IsClosedCurve γ a b) (t : Set.Ico a b) :
    (closedCurveIcoEquiv hγ t : EuclideanSpace ℝ (Fin 2)) = γ t.val := rfl

theorem closedCurveIcoEquiv_symm_apply_val (hγ : IsClosedCurve γ a b) (p : γ '' Set.Icc a b) :
    γ ((closedCurveIcoEquiv hγ).symm p).val = p.val := by
  have h := congrArg Subtype.val ((closedCurveIcoEquiv hγ).apply_symm_apply p)
  simpa only [closedCurveIcoEquiv_apply] using h

/-- Canonical bijection from $(a, b]$ to the image $\gamma([a, b])$ of a closed curve. -/
noncomputable def closedCurveIocEquiv (hγ : IsClosedCurve γ a b) :
    Set.Ioc a b ≃ γ '' Set.Icc a b :=
  (Equiv.Set.imageOfInjOn γ (Set.Ioc a b) hγ.injOn_Ioc).trans
    ⟨fun x ↦ ⟨x.val, hγ.image_Ioc_eq_image_Icc ▸ x.property⟩,
      fun x ↦ ⟨x.val, hγ.image_Ioc_eq_image_Icc.symm ▸ x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem closedCurveIocEquiv_apply (hγ : IsClosedCurve γ a b) (t : Set.Ioc a b) :
    (closedCurveIocEquiv hγ t : EuclideanSpace ℝ (Fin 2)) = γ t.val := rfl

theorem closedCurveIocEquiv_symm_apply_val (hγ : IsClosedCurve γ a b) (p : γ '' Set.Icc a b) :
    γ ((closedCurveIocEquiv hγ).symm p).val = p.val := by
  have h := congrArg Subtype.val ((closedCurveIocEquiv hγ).apply_symm_apply p)
  simpa only [closedCurveIocEquiv_apply] using h

/-- Canonical bijection from $[a, b]$ to the image $\gamma([a, b])$ of an open curve. -/
noncomputable def openCurveEquiv (hγ : IsOpenCurve γ a b) :
    Set.Icc a b ≃ γ '' Set.Icc a b :=
  Equiv.Set.imageOfInjOn γ (Set.Icc a b) hγ.injOn_Icc

@[simp, grind =]
theorem openCurveEquiv_apply (hγ : IsOpenCurve γ a b) (t : Set.Icc a b) :
    (openCurveEquiv hγ t : EuclideanSpace ℝ (Fin 2)) = γ t.val := rfl

theorem openCurveEquiv_symm_apply_val (hγ : IsOpenCurve γ a b) (p : γ '' Set.Icc a b) :
    γ ((openCurveEquiv hγ).symm p).val = p.val := by
  have h := congrArg Subtype.val ((openCurveEquiv hγ).apply_symm_apply p)
  simpa only [openCurveEquiv_apply] using h

/-- Canonical bijection from $[a, b)$ to the half-open image $\gamma([a, b))$ of an open curve. -/
noncomputable def openCurveIcoEquiv (hγ : IsOpenCurve γ a b) :
    Set.Ico a b ≃ γ '' Set.Ico a b :=
  Equiv.Set.imageOfInjOn γ (Set.Ico a b) hγ.injOn_Ico

@[simp, grind =]
theorem openCurveIcoEquiv_apply (hγ : IsOpenCurve γ a b) (t : Set.Ico a b) :
    (openCurveIcoEquiv hγ t : EuclideanSpace ℝ (Fin 2)) = γ t.val := rfl

theorem openCurveIcoEquiv_symm_apply_val (hγ : IsOpenCurve γ a b) (p : γ '' Set.Ico a b) :
    γ ((openCurveIcoEquiv hγ).symm p).val = p.val := by
  have h := congrArg Subtype.val ((openCurveIcoEquiv hγ).apply_symm_apply p)
  simpa only [openCurveIcoEquiv_apply] using h

end CurveEquivs

end ParametrizedCurves

/-! ### Section 3: Curve Speed, Arclength, Outer Unit Normal, and $C^2$ Chord-Normal Bound -/

section ArclengthAndNormal

/-- Instantaneous speed $\|\gamma'(t)\|$ of a parametrized planar curve with velocity `γDeriv`. -/
noncomputable def curveSpeed (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ‖γDeriv t‖

/-- Definitional expansion of `BoundaryElement.curveSpeed`. -/
theorem curveSpeed_def (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveSpeed γDeriv t = ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem curveSpeed_apply (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveSpeed γDeriv t = ‖γDeriv t‖ := rfl

/-- Curve speed is everywhere nonnegative. -/
theorem curveSpeed_nonneg (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ curveSpeed γDeriv t := norm_nonneg _

theorem curveSpeed_pos_iff (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 < curveSpeed γDeriv t ↔ γDeriv t ≠ 0 := norm_pos_iff

/-- Arclength $\int_\omega \|\gamma'(t)\|\,dt$ over a measurable parameter subset $\omega \subseteq
\mathbb{R}$. -/
noncomputable def curveArclengthOn
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (ω : Set ℝ) : ℝ :=
  ∫ t in ω, ‖γDeriv t‖

/-- Definitional expansion of `BoundaryElement.curveArclengthOn`. -/
theorem curveArclengthOn_def (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (ω : Set ℝ) :
    curveArclengthOn γDeriv ω = ∫ t in ω, ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem curveArclengthOn_apply (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (ω : Set ℝ) :
    curveArclengthOn γDeriv ω = ∫ t in ω, ‖γDeriv t‖ := rfl

/-- Arclength over any parameter set is nonnegative. -/
theorem curveArclengthOn_nonneg (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (ω : Set ℝ) :
    0 ≤ curveArclengthOn γDeriv ω :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Finite additivity of `curveArclengthOn` over disjoint integrable parameter subsets. -/
theorem curveArclengthOn_union
    {γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {ω₁ ω₂ : Set ℝ}
    (hdisj : Disjoint ω₁ ω₂) (hω₂ : MeasurableSet ω₂)
    (h₁ : IntegrableOn (fun t ↦ ‖γDeriv t‖) ω₁ volume)
    (h₂ : IntegrableOn (fun t ↦ ‖γDeriv t‖) ω₂ volume) :
    curveArclengthOn γDeriv (ω₁ ∪ ω₂) =
      curveArclengthOn γDeriv ω₁ + curveArclengthOn γDeriv ω₂ :=
  setIntegral_union hdisj hω₂ h₁ h₂

/-- Oriented arclength $\int_a^b \|\gamma'(t)\|\,dt$ on a parameter interval $[a, b]$. -/
noncomputable def curveArclength (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖γDeriv t‖

/-- Definitional expansion of `BoundaryElement.curveArclength`. -/
theorem curveArclength_def (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    curveArclength γDeriv a b = ∫ t in a..b, ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem curveArclength_apply (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    curveArclength γDeriv a b = ∫ t in a..b, ‖γDeriv t‖ := rfl

/-- Arclength over an interval $[a, b]$ with $a \le b$ is nonnegative. -/
theorem curveArclength_nonneg (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2))
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ curveArclength γDeriv a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _

/-- For $a \le b$, `curveArclength γDeriv a b` equals `curveArclengthOn γDeriv (Set.Ioc a b)`. -/
theorem curveArclength_eq_curveArclengthOn_Ioc (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2))
    {a b : ℝ} (hab : a ≤ b) :
    curveArclength γDeriv a b = curveArclengthOn γDeriv (Set.Ioc a b) :=
  intervalIntegral.integral_of_le hab

/-- Parametrized arclength derivative $\partial_s u(\gamma(t)) = (u \circ \gamma)'(t) /
\|\gamma'(t)\|$. When $\gamma'(t) = 0$, Lean's division-by-zero convention assigns `0`. -/
noncomputable def arclengthDerivParam
    (uCompγDeriv : ℝ → ℝ) (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  uCompγDeriv t / ‖γDeriv t‖

/-- Definitional expansion of `BoundaryElement.arclengthDerivParam`. -/
theorem arclengthDerivParam_def
    (uCompγDeriv : ℝ → ℝ) (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    arclengthDerivParam uCompγDeriv γDeriv t = uCompγDeriv t / ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem arclengthDerivParam_apply
    (uCompγDeriv : ℝ → ℝ) (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    arclengthDerivParam uCompγDeriv γDeriv t = uCompγDeriv t / ‖γDeriv t‖ := rfl

/-- Chain-rule factorization $(u \circ \gamma)'(t) = \partial_s u(\gamma(t)) \, \|\gamma'(t)\|$ at
every regular parameter point $\gamma'(t) \ne 0$. -/
theorem deriv_comp_curve_eq_arclengthDerivParam_mul_speed
    (uCompγDeriv : ℝ → ℝ) (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hγ : γDeriv t ≠ 0) :
    uCompγDeriv t = arclengthDerivParam uCompγDeriv γDeriv t * curveSpeed γDeriv t := by
  rw [arclengthDerivParam_def, curveSpeed_def, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hγ)]

/-- Clockwise $90^\circ$ rotation $(v_0, v_1) \mapsto (v_1, -v_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def clockwiseRot2D (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[v 1, -v 0]

/-- Definitional expansion of `BoundaryElement.clockwiseRot2D`. -/
theorem clockwiseRot2D_def (v : EuclideanSpace ℝ (Fin 2)) :
    clockwiseRot2D v = !₂[v 1, -v 0] := rfl

@[simp, grind =]
theorem clockwiseRot2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : clockwiseRot2D v 0 = v 1 := rfl

@[simp, grind =]
theorem clockwiseRot2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) : clockwiseRot2D v 1 = -v 0 := rfl

/-- Clockwise $90^\circ$ rotation is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_clockwiseRot2D (v : EuclideanSpace ℝ (Fin 2)) :
    ‖clockwiseRot2D v‖ = ‖v‖ := by
  have hsq : ‖clockwiseRot2D v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]
  have h1 : 0 ≤ ‖clockwiseRot2D v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

/-- Every planar vector is orthogonal to its clockwise $90^\circ$ rotation. -/
theorem inner_clockwiseRot2D_self (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (clockwiseRot2D v) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Applying clockwise $90^\circ$ rotation twice negates the vector. -/
theorem clockwiseRot2D_clockwiseRot2D (v : EuclideanSpace ℝ (Fin 2)) :
    clockwiseRot2D (clockwiseRot2D v) = -v := by
  ext i
  fin_cases i <;> simp

/-- Parametrized outer unit normal $\nu(\gamma(t)) = \|\gamma'(t)\|^{-1} (\gamma'_1(t),
-\gamma'_0(t))$ for a counterclockwise-oriented planar curve. When $\gamma'(t) = 0$, Lean's
`0⁻¹ = 0` convention yields `0`. -/
noncomputable def outerUnitNormalParam
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ‖γDeriv t‖⁻¹ • clockwiseRot2D (γDeriv t)

/-- Definitional expansion of `BoundaryElement.outerUnitNormalParam`. -/
theorem outerUnitNormalParam_def
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    outerUnitNormalParam γDeriv t = ‖γDeriv t‖⁻¹ • clockwiseRot2D (γDeriv t) := rfl

@[simp, grind =]
theorem outerUnitNormalParam_apply
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    outerUnitNormalParam γDeriv t = ‖γDeriv t‖⁻¹ • clockwiseRot2D (γDeriv t) := rfl

theorem outerUnitNormalParam_apply_zero
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    outerUnitNormalParam γDeriv t 0 = ‖γDeriv t‖⁻¹ * γDeriv t 1 := by simp

theorem outerUnitNormalParam_apply_one
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    outerUnitNormalParam γDeriv t 1 = -(‖γDeriv t‖⁻¹ * γDeriv t 0) := by simp

/-- At any regular point $\gamma'(t) \ne 0$, the outer normal has unit Euclidean norm. -/
theorem norm_outerUnitNormalParam {γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : γDeriv t ≠ 0) :
    ‖outerUnitNormalParam γDeriv t‖ = 1 := by
  rw [outerUnitNormalParam_def, norm_smul, norm_clockwiseRot2D, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hγ)]

/-- The outer normal is everywhere orthogonal to the tangent vector $\gamma'(t)$. -/
theorem inner_outerUnitNormalParam_self (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inner ℝ (γDeriv t) (outerUnitNormalParam γDeriv t) = 0 := by
  rw [outerUnitNormalParam_def, inner_smul_right, inner_clockwiseRot2D_self, mul_zero]

private theorem hasDerivAt_inner_const {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ν : EuclideanSpace ℝ (Fin 2)} {τ : ℝ} (hγ : HasDerivAt γ (γ' τ) τ) :
    HasDerivAt (fun r ↦ inner ℝ (γ r) ν) (inner ℝ (γ' τ) ν) τ := by
  have h := (innerSL ℝ ν).hasFDerivAt.comp_hasDerivAt τ hγ
  simpa [Function.comp_def, real_inner_comm] using h

private theorem intervalIntegral_mul_linear_eq (M t s : ℝ) :
    ∫ τ in t..s, M * (τ - t) = (M / 2) * (s - t) ^ 2 := by
  have hd : ∀ τ ∈ Set.uIcc t s,
      HasDerivAt (fun r ↦ (M / 2) * (r - t) ^ 2) (M * (τ - t)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun r ↦ (r - t) ^ 2) (2 * (τ - t) ^ (2 - 1) * 1) τ :=
      ((hasDerivAt_id τ).sub_const t).pow 2
    convert h1.const_mul (M / 2) using 1
    ring
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t s)
  simpa using hres

/-- $C^2$ chord-normal quadratic estimate: if $\gamma$ has derivative $\gamma'$ on the closed
interval between $t$ and $s$, with $\gamma'$ interval-integrable and locally Lipschitz at $t$ with
constant $M$ (`‖γ' τ - γ' t‖ ≤ M * |τ - t|`), and $\gamma'(t) \ne 0$, then
$|\langle \gamma(s) - \gamma(t), \nu(t) \rangle| \le \frac{M}{2}(s - t)^2$. -/
theorem abs_inner_sub_outerUnitNormalParam_le
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} {t s M : ℝ}
    (hderiv : ∀ τ ∈ Set.uIcc t s, HasDerivAt γ (γ' τ) τ)
    (hint : IntervalIntegrable γ' volume t s)
    (hlip : ∀ τ ∈ Set.uIcc t s, ‖γ' τ - γ' t‖ ≤ M * |τ - t|)
    (hγ't : γ' t ≠ 0) :
    |inner ℝ (γ s - γ t) (outerUnitNormalParam γ' t)| ≤ (M / 2) * (s - t) ^ 2 := by
  set ν := outerUnitNormalParam γ' t
  have hν_norm : ‖ν‖ = 1 := norm_outerUnitNormalParam hγ't
  have hν_orth : inner ℝ (γ' t) ν = 0 := inner_outerUnitNormalParam_self γ' t
  have hg_int : IntervalIntegrable (fun τ ↦ inner ℝ (γ' τ) ν) volume t s := by
    have hcomp : IntervalIntegrable (fun τ ↦ innerSL ℝ ν (γ' τ)) volume t s :=
      ⟨(innerSL ℝ ν).integrable_comp hint.1, (innerSL ℝ ν).integrable_comp hint.2⟩
    simpa [innerSL_apply_apply, real_inner_comm] using hcomp
  have hftc : ∫ τ in t..s, inner ℝ (γ' τ) ν = inner ℝ (γ s - γ t) ν := by
    rw [inner_sub_left]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hasDerivAt_inner_const (hderiv τ hτ)) hg_int
  have hpt : ∀ τ ∈ Set.uIcc t s, |inner ℝ (γ' τ) ν| ≤ M * |τ - t| := by
    intro τ hτ
    have hsub : inner ℝ (γ' τ) ν = inner ℝ (γ' τ - γ' t) ν := by
      rw [inner_sub_left, hν_orth, sub_zero]
    rw [hsub]
    calc |inner ℝ (γ' τ - γ' t) ν|
        ≤ ‖γ' τ - γ' t‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      _ = ‖γ' τ - γ' t‖ := by rw [hν_norm, mul_one]
      _ ≤ M * |τ - t| := hlip τ hτ
  rw [← hftc]
  rcases le_total t s with hts | hst
  · have hbound : ∫ τ in t..s, |inner ℝ (γ' τ) ν| ≤ ∫ τ in t..s, M * (τ - t) := by
      refine intervalIntegral.integral_mono_on hts hg_int.abs ?_ fun τ hτ ↦ ?_
      · exact (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t s
      · have hτ' : τ ∈ Set.uIcc t s := by rwa [Set.uIcc_of_le hts]
        simpa [abs_of_nonneg (sub_nonneg.mpr hτ.1)] using hpt τ hτ'
    calc |∫ τ in t..s, inner ℝ (γ' τ) ν|
        ≤ ∫ τ in t..s, |inner ℝ (γ' τ) ν| :=
          intervalIntegral.abs_integral_le_integral_abs hts
      _ ≤ ∫ τ in t..s, M * (τ - t) := hbound
      _ = (M / 2) * (s - t) ^ 2 := intervalIntegral_mul_linear_eq M t s
  · rw [intervalIntegral.integral_symm s t, abs_neg]
    have hbound : ∫ τ in s..t, |inner ℝ (γ' τ) ν| ≤ ∫ τ in s..t, -(M * (τ - t)) := by
      refine intervalIntegral.integral_mono_on hst hg_int.symm.abs ?_ fun τ hτ ↦ ?_
      · exact (continuous_const.mul
          (continuous_id.sub continuous_const)).neg.intervalIntegrable s t
      · have hτ' : τ ∈ Set.uIcc t s := by rwa [Set.uIcc_of_ge hst]
        have habs : |τ - t| = -(τ - t) := abs_of_nonpos (sub_nonpos.mpr hτ.2)
        have hle := hpt τ hτ'
        rw [habs] at hle
        linarith
    have heval : ∫ τ in s..t, -(M * (τ - t)) = (M / 2) * (s - t) ^ 2 := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm t s, neg_neg,
        intervalIntegral_mul_linear_eq M t s]
    calc |∫ τ in s..t, inner ℝ (γ' τ) ν|
        ≤ ∫ τ in s..t, |inner ℝ (γ' τ) ν| :=
          intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ τ in s..t, -(M * (τ - t)) := hbound
      _ = (M / 2) * (s - t) ^ 2 := heval

/-- Uniform pointwise bound on the 2D Laplace double-layer kernel along a smooth curve with
Lipschitz tangent $\gamma'$ (constant $M \ge 0$) and lower chord-length bound
$c_{\mathrm{low}}|s - t| \le \|\gamma(s) - \gamma(t)\|$ ($c_{\mathrm{low}} > 0$):
$|K(\gamma(s), \gamma(t), \nu(t))| \le \frac{M}{4\pi c_{\mathrm{low}}^2}$. -/
theorem abs_doubleLayerKernel_le_of_lipschitz_deriv
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} {t s M c_low : ℝ}
    (hderiv : ∀ τ ∈ Set.uIcc t s, HasDerivAt γ (γ' τ) τ)
    (hint : IntervalIntegrable γ' volume t s)
    (hM : 0 ≤ M)
    (hlip : ∀ τ ∈ Set.uIcc t s, ‖γ' τ - γ' t‖ ≤ M * |τ - t|)
    (hγ't : γ' t ≠ 0)
    (hclow : 0 < c_low)
    (hchord : c_low * |s - t| ≤ ‖γ s - γ t‖) :
    |doubleLayerKernel (γ s) (γ t) (outerUnitNormalParam γ' t)| ≤
      M / (4 * Real.pi * c_low ^ 2) := by
  rcases eq_or_ne s t with rfl | hne
  · rw [doubleLayerKernel_self, abs_zero]
    positivity
  · have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hnorm_pos : 0 < ‖γ s - γ t‖ := lt_of_lt_of_le (mul_pos hclow hst_pos) hchord
    have hsq_pos : 0 < (c_low * |s - t|) ^ 2 := pow_pos (mul_pos hclow hst_pos) 2
    have hsq_le : (c_low * |s - t|) ^ 2 ≤ ‖γ s - γ t‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hchord 2
    have hnum : |inner ℝ (γ s - γ t) (outerUnitNormalParam γ' t)| ≤ (M / 2) * (s - t) ^ 2 :=
      abs_inner_sub_outerUnitNormalParam_le hderiv hint hlip hγ't
    rw [doubleLayerKernel_def, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)), abs_div,
      abs_of_pos (pow_pos hnorm_pos 2)]
    have hdiv :
        |inner ℝ (γ s - γ t) (outerUnitNormalParam γ' t)| / ‖γ s - γ t‖ ^ 2 ≤
          ((M / 2) * (s - t) ^ 2) / (c_low * |s - t|) ^ 2 :=
      div_le_div₀ (by positivity) hnum hsq_pos hsq_le
    have hsimp :
        (1 / (2 * Real.pi)) * (((M / 2) * (s - t) ^ 2) / (c_low * |s - t|) ^ 2) =
          M / (4 * Real.pi * c_low ^ 2) := by
      have hsq_abs : (c_low * |s - t|) ^ 2 = c_low ^ 2 * (s - t) ^ 2 := by rw [mul_pow, sq_abs]
      have hst_sq_ne : (s - t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
      rw [hsq_abs]
      field_simp
      ring
    calc (1 / (2 * Real.pi)) *
            (|inner ℝ (γ s - γ t) (outerUnitNormalParam γ' t)| / ‖γ s - γ t‖ ^ 2)
        ≤ (1 / (2 * Real.pi)) * (((M / 2) * (s - t) ^ 2) / (c_low * |s - t|) ^ 2) := by gcongr
      _ = M / (4 * Real.pi * c_low ^ 2) := hsimp

end ArclengthAndNormal

/-! ### Section 4: Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Canonical unit horizontal segment $t \mapsto (t, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSegmentCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]

/-- Definitional expansion of `BoundaryElement.unitSegmentCurve`. -/
theorem unitSegmentCurve_def (t : ℝ) : unitSegmentCurve t = !₂[t, 0] := rfl

@[simp, grind =]
theorem unitSegmentCurve_apply_zero (t : ℝ) : unitSegmentCurve t 0 = t := rfl

@[simp, grind =]
theorem unitSegmentCurve_apply_one (t : ℝ) : unitSegmentCurve t 1 = 0 := rfl

/-- Positive witness: `unitSegmentCurve` on $[0, 1]$ is a simple open curve. -/
theorem isOpenCurve_unitSegmentCurve : IsOpenCurve unitSegmentCurve 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · have hcont : Continuous unitSegmentCurve :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)
    exact hcont.continuousOn
  · intro s _ t _ hst
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst

/-- Negative witness: `unitSegmentCurve` on $[0, 1]$ is not a closed curve. -/
theorem not_isClosedCurve_unitSegmentCurve : ¬ IsClosedCurve unitSegmentCurve 0 1 := by
  intro h
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h.endpoints_eq
  norm_num at h01

/-- Canonical unit circle parametrization $t \mapsto (\cos(2\pi t), \sin(2\pi t))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

/-- Definitional expansion of `BoundaryElement.unitCircleCurve`. -/
theorem unitCircleCurve_def (t : ℝ) :
    unitCircleCurve t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := rfl

@[simp, grind =]
theorem unitCircleCurve_apply_zero (t : ℝ) :
    unitCircleCurve t 0 = Real.cos (2 * Real.pi * t) := rfl

@[simp, grind =]
theorem unitCircleCurve_apply_one (t : ℝ) :
    unitCircleCurve t 1 = Real.sin (2 * Real.pi * t) := rfl

/-- Positive witness: `unitCircleCurve` on $[0, 1]$ is a simple closed curve. -/
theorem isClosedCurve_unitCircleCurve : IsClosedCurve unitCircleCurve 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_, ?_⟩
  · have hcont : Continuous unitCircleCurve :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
        · exact Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact hcont.continuousOn
  · ext i
    fin_cases i <;> simp
  · intro s hs t ht hst
    have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
    have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
    have hexp :
        Complex.exp (Complex.ofReal (2 * Real.pi * s) * Complex.I) =
          Complex.exp (Complex.ofReal (2 * Real.pi * t) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hcos]
      · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have hk_im := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at hk_im
    have hst_k : s = t + (k : ℝ) := by
      have hmul : 2 * Real.pi * s = 2 * Real.pi * (t + k) := by linarith
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul
    have hk_int_lt : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.2, ht.1])
    have hk_int_gt : -1 < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hs.1, ht.2])
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using hst_k

/-- Negative witness: `unitCircleCurve` on $[0, 1]$ is not an open curve because its endpoints
coincide. -/
theorem not_isOpenCurve_unitCircleCurve : ¬ IsOpenCurve unitCircleCurve 0 1 :=
  fun h ↦ h.endpoints_ne isClosedCurve_unitCircleCurve.endpoints_eq

/-- Positive witness for `HasNonCuspOneSidedDerivs`: the constant unit tangent field
$t \mapsto (1, 0)$ satisfies the non-cusp condition on $[0, 1]$ for both closed and open
curves. -/
theorem hasNonCuspOneSidedDerivs_const_unit (isClosed : Bool) :
    HasNonCuspOneSidedDerivs
      (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(1 : ℝ), 0]) 0 1 isClosed := by
  refine hasNonCuspOneSidedDerivs_of_eq fun _ _ h0 ↦ ?_
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num at h1

/-- Negative witness for `HasNonCuspOneSidedDerivs`: opposite one-sided unit tangents
$((1, 0), (-1, 0))$ form a cusp on $[0, 1]$ for both closed and open curves. -/
theorem not_hasNonCuspOneSidedDerivs_cusp (isClosed : Bool) :
    ¬ HasNonCuspOneSidedDerivs
      (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(-1 : ℝ), 0]) 0 1 isClosed := by
  intro h
  have hmid :
      (if isClosed then (1 / 2 : ℝ) ∈ Set.Icc 0 1 else (1 / 2 : ℝ) ∈ Set.Ioo 0 1) := by
    cases isClosed <;> simp <;> norm_num
  have hne := h.2.2 (1 / 2) hmid 1 one_pos
  apply hne
  ext i
  fin_cases i <;> simp

end Witnesses

end BoundaryElement
