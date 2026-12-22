module

public import PaperLib.Analysis.PrimitiveEquations.SlabGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Average.InnerProduct

/-!
# Periodic Vertical Mean–Oscillation Decomposition and Wirtinger–Poincaré Inequality

This module develops the periodic vertical average and oscillation decomposition
$f = \langle f \rangle + \widetilde{\widetilde{f}}$ on the additive circle
$\mathbb{T}^1_T = \mathbb{R} / T \mathbb{Z}$ for any period $T > 0$ (`[Fact (0 < T)]`),
together with fiberwise and three-dimensional slab lifts, Hilbert $L^2(\mathbb{T}^1_T; E)$
orthogonality, the sharp periodic Wirtinger–Poincaré inequality (including the $T = 2$
normalization), the canonical zero-mean periodic antiderivative, and sharp cosine-mode
witnesses.

## Main declarations

* `VerticalOscillation.vertMean`, `VerticalOscillation.vertOsc`,
  `VerticalOscillation.IsZeroVertMean`: periodic vertical mean, oscillation, and zero-mean
  predicate on `AddCircle T`.
* `VerticalOscillation.fiberVertMean`, `VerticalOscillation.fiberVertOsc`,
  `VerticalOscillation.slabPeriodicMean`, `VerticalOscillation.slabPeriodicOsc`: fiberwise
  projections and three-dimensional slab vertical averages.
* `VerticalOscillation.integral_norm_sq_eq_vertMean_add_vertOsc`,
  `VerticalOscillation.integral_inner_eq_vertMean_add_vertOsc`: Hilbert orthogonality and
  Pythagorean energy splitting on $L^2(\mathbb{T}^1_T; E)$.
* `VerticalOscillation.circleDeriv`, `VerticalOscillation.integral_norm_vertOsc_sq_le_wirtinger`,
  `VerticalOscillation.integral_norm_vertOsc_two_sq_le`: periodic circle derivative and sharp
  $L^2$ Wirtinger–Poincaré inequality on `AddCircle T` and `AddCircle 2`.
* `VerticalOscillation.rawVertPrimitive`, `VerticalOscillation.vertAntideriv`,
  `VerticalOscillation.circleDeriv_vertAntideriv_of_continuous`,
  `VerticalOscillation.integral_norm_vertAntideriv_sq_le`: canonical zero-mean periodic
  antiderivative.
* `VerticalOscillation.firstPeriodicCosineMode`, `VerticalOscillation.firstPeriodicSineMode`:
  sharpness and non-vacuity witnesses.
-/

public section

noncomputable section

namespace VerticalOscillation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Real

private lemma volume_addCircle_ne_top (T : ℝ) [Fact (0 < T)] :
    (volume : Measure (AddCircle T)) Set.univ ≠ ⊤ :=
  measure_ne_top volume Set.univ

scoped instance instFactPosTwo : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

/-! ### 1. Periodic vertical mean, oscillation, and projection algebra -/

section NormedSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Periodic vertical mean $\langle f \rangle = \fint_{\mathbb{T}^1_T} f(z)\,dz$ of a profile
$f : \mathrm{AddCircle}\; T \to E$ with respect to the canonical Haar measure of total mass $T$. -/
def vertMean (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) : E :=
  ⨍ z : AddCircle T, f z

/-- Definitional unfolding of `vertMean`. -/
theorem vertMean_def (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertMean T f = ⨍ z : AddCircle T, f z := by rfl

/-- Expression for `vertMean` as $T^{-1}$ times the Bochner integral over `AddCircle T`. -/
theorem vertMean_eq_inv_smul_integral (T : ℝ) [hT : Fact (0 < T)] (f : AddCircle T → E) :
    vertMean T f = T⁻¹ • ∫ z : AddCircle T, f z := by
  rw [vertMean_def, MeasureTheory.average_eq, measureReal_def, AddCircle.measure_univ,
    ENNReal.toReal_ofReal hT.out.le]

/-- Scaling `vertMean T f` by the period $T$ recovers the Bochner integral over `AddCircle T`. -/
theorem smul_vertMean_eq_integral (T : ℝ) [hT : Fact (0 < T)] (f : AddCircle T → E) :
    T • vertMean T f = ∫ z : AddCircle T, f z := by
  rw [vertMean_eq_inv_smul_integral, smul_inv_smul₀ hT.out.ne']

/-- `vertMean` equals the integral against the probability Haar measure
`AddCircle.haarAddCircle`. -/
theorem vertMean_eq_integral_haarAddCircle (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertMean T f = ∫ z : AddCircle T, f z ∂AddCircle.haarAddCircle := by
  rw [vertMean_eq_inv_smul_integral, AddCircle.integral_haarAddCircle]

/-- `vertMean` equals $T^{-1}$ times the interval integral over $[t, t + T]$ for any
$t \in \mathbb{R}$. -/
theorem vertMean_eq_inv_smul_intervalIntegral (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E)
    (t : ℝ) :
    vertMean T f = T⁻¹ • ∫ s in t..t + T, f (s : AddCircle T) := by
  rw [vertMean_eq_inv_smul_integral, AddCircle.intervalIntegral_preimage T t f]

/-- The periodic vertical mean of the zero function vanishes. -/
@[simp]
theorem vertMean_zero (T : ℝ) [Fact (0 < T)] :
    vertMean T (0 : AddCircle T → E) = 0 := by
  simp [vertMean_def]

/-- Negation commutes with the periodic vertical mean. -/
@[simp]
theorem vertMean_neg (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertMean T (-f) = -vertMean T f := by
  rw [vertMean_def, vertMean_def]
  exact average_neg volume f

/-- Real scalar homogeneity of the periodic vertical mean. -/
theorem vertMean_smul (T : ℝ) [Fact (0 < T)] (r : ℝ) (f : AddCircle T → E) :
    vertMean T (r • f) = r • vertMean T f := by
  simpa [vertMean_def, Pi.smul_apply] using average_const_smul volume r f

/-- On a Banach space $E$, the periodic vertical mean of a constant function equals that
constant. -/
@[simp]
theorem vertMean_const [CompleteSpace E] (T : ℝ) [Fact (0 < T)] (c : E) :
    vertMean T (fun _ ↦ c) = c := by
  rw [vertMean_def]
  exact average_const volume c

/-- Additivity of the periodic vertical mean for integrable functions. -/
theorem vertMean_add {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → E}
    (hf : Integrable f) (hg : Integrable g) :
    vertMean T (f + g) = vertMean T f + vertMean T g := by
  simpa [vertMean_def] using average_add hf hg

/-- Subtractivity of the periodic vertical mean for integrable functions. -/
theorem vertMean_sub {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → E}
    (hf : Integrable f) (hg : Integrable g) :
    vertMean T (f - g) = vertMean T f - vertMean T g := by
  simpa [vertMean_def] using average_sub hf hg

/-- Continuous linear maps between real Banach spaces commute with the periodic vertical mean
for integrable functions. -/
theorem vertMean_comp_clm {T : ℝ} [Fact (0 < T)] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : AddCircle T → E} (hf : Integrable f) :
    vertMean T (fun z ↦ L (f z)) = L (vertMean T f) := by
  rw [vertMean_eq_inv_smul_integral, vertMean_eq_inv_smul_integral, L.map_smul,
    L.integral_comp_comm hf]

/-- Periodic vertical oscillation $\widetilde{\widetilde{f}}(z) = f(z) - \langle f \rangle$ of
a profile $f : \mathrm{AddCircle}\; T \to E$. -/
def vertOsc (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (z : AddCircle T) : E :=
  f z - vertMean T f

/-- Definitional unfolding of `vertOsc`. -/
theorem vertOsc_def (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertOsc T f = fun z ↦ f z - vertMean T f := by rfl

/-- Pointwise evaluation formula for `vertOsc`. -/
@[simp, grind =]
theorem vertOsc_apply (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (z : AddCircle T) :
    vertOsc T f z = f z - vertMean T f := by rfl

/-- Pointwise mean–oscillation decomposition
$\langle f \rangle + \widetilde{\widetilde{f}}(z) = f(z)$. -/
theorem vertMean_add_vertOsc (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (z : AddCircle T) :
    vertMean T f + vertOsc T f z = f z :=
  add_sub_cancel _ _

/-- The Bochner integral of `vertOsc T f` over `AddCircle T` vanishes unconditionally. -/
theorem integral_vertOsc_eq_zero (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    ∫ z : AddCircle T, vertOsc T f z = 0 := by
  by_cases hE : CompleteSpace E
  · simpa [vertOsc_def, vertMean_def] using integral_sub_average volume f
  · exact integral_of_not_completeSpace hE

/-- The periodic vertical mean of `vertOsc T f` vanishes unconditionally. -/
@[simp]
theorem vertMean_vertOsc (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertMean T (vertOsc T f) = 0 := by
  rw [vertMean_eq_inv_smul_integral, integral_vertOsc_eq_zero, smul_zero]

/-- Idempotence of the periodic vertical oscillation projection. -/
@[simp]
theorem vertOsc_idem (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertOsc T (vertOsc T f) = vertOsc T f := by
  ext z
  rw [vertOsc_apply, vertMean_vertOsc, sub_zero]

/-- On a Banach space $E$, the periodic vertical oscillation of a constant function vanishes. -/
@[simp]
theorem vertOsc_const [CompleteSpace E] (T : ℝ) [Fact (0 < T)] (c : E) :
    vertOsc T (fun _ ↦ c) = 0 := by
  ext z
  simp [vertOsc_apply]

/-- The periodic vertical oscillation of the zero function vanishes. -/
@[simp]
theorem vertOsc_zero (T : ℝ) [Fact (0 < T)] :
    vertOsc T (0 : AddCircle T → E) = 0 := by
  ext z
  simp [vertOsc_apply]

/-- Negation commutes with the periodic vertical oscillation operator. -/
@[simp]
theorem vertOsc_neg (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertOsc T (-f) = -vertOsc T f := by
  ext z
  simp [vertOsc_apply, sub_eq_add_neg, add_comm]

/-- Real scalar homogeneity of the periodic vertical oscillation operator. -/
theorem vertOsc_smul (T : ℝ) [Fact (0 < T)] (r : ℝ) (f : AddCircle T → E) :
    vertOsc T (r • f) = r • vertOsc T f := by
  ext z
  simp [vertOsc_apply, vertMean_smul, smul_sub]

/-- Additivity of `vertOsc` for integrable functions. -/
theorem vertOsc_add {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → E}
    (hf : Integrable f) (hg : Integrable g) :
    vertOsc T (f + g) = vertOsc T f + vertOsc T g := by
  ext z
  simp only [vertOsc_apply, Pi.add_apply, vertMean_add hf hg]
  abel

/-- Subtractivity of `vertOsc` for integrable functions. -/
theorem vertOsc_sub {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → E}
    (hf : Integrable f) (hg : Integrable g) :
    vertOsc T (f - g) = vertOsc T f - vertOsc T g := by
  ext z
  simp only [vertOsc_apply, Pi.sub_apply, vertMean_sub hf hg]
  abel

/-- Continuous linear maps between real Banach spaces commute pointwise with `vertOsc` for
integrable functions. -/
theorem vertOsc_comp_clm {T : ℝ} [Fact (0 < T)] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : AddCircle T → E} (hf : Integrable f) (z : AddCircle T) :
    vertOsc T (fun ζ ↦ L (f ζ)) z = L (vertOsc T f z) := by
  rw [vertOsc_apply, vertOsc_apply, L.map_sub, vertMean_comp_clm L hf]

/-- Integrability is preserved by `vertOsc`. -/
theorem Integrable.vertOsc {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E} (hf : Integrable f) :
    Integrable (vertOsc T f) := by
  rw [vertOsc_def]
  exact hf.sub (integrable_const _)

/-- Predicate expressing that $f : \mathrm{AddCircle}\; T \to E$ has zero periodic vertical
mean. -/
def IsZeroVertMean (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) : Prop :=
  vertMean T f = 0

/-- Definitional unfolding of `IsZeroVertMean`. -/
theorem isZeroVertMean_def (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    IsZeroVertMean T f = (vertMean T f = 0) := by rfl

/-- Characterization of `IsZeroVertMean` by vanishing of `vertMean T f`. -/
@[simp, grind =]
theorem isZeroVertMean_iff {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E} :
    IsZeroVertMean T f ↔ vertMean T f = 0 := by rw [isZeroVertMean_def]

/-- `IsZeroVertMean T f` holds if and only if the Bochner integral of `f` vanishes. -/
theorem isZeroVertMean_iff_integral_eq_zero {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → E} :
    IsZeroVertMean T f ↔ ∫ z : AddCircle T, f z = 0 := by
  have hTinv : T⁻¹ ≠ 0 := inv_ne_zero hT.out.ne'
  rw [isZeroVertMean_iff, vertMean_eq_inv_smul_integral, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hTinv, Or.inr⟩

/-- Every periodic oscillation `vertOsc T f` has zero vertical mean. -/
theorem isZeroVertMean_vertOsc (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    IsZeroVertMean T (vertOsc T f) := by
  rw [isZeroVertMean_iff]
  exact vertMean_vertOsc T f

/-- If `f` has zero vertical mean, then `vertOsc T f = f`. -/
theorem IsZeroVertMean.vertOsc_eq {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : IsZeroVertMean T f) :
    vertOsc T f = f := by
  ext z
  rw [vertOsc_apply, isZeroVertMean_iff.mp hf, sub_zero]

/-- `f` has zero vertical mean if and only if `vertOsc T f = f`. -/
theorem isZeroVertMean_iff_vertOsc_eq_self {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E} :
    IsZeroVertMean T f ↔ vertOsc T f = f := by
  refine ⟨IsZeroVertMean.vertOsc_eq, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  rw [vertOsc_apply, sub_eq_self] at h0
  exact isZeroVertMean_iff.mpr h0

end NormedSpace

/-! ### 2. Fiberwise projections and three-dimensional slab lifts -/

section FiberAndSlab

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fiberwise periodic vertical mean of a field $X : M \to \mathrm{AddCircle}\; T \to E$. -/
def fiberVertMean (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) (x : M) : E :=
  vertMean T (X x)

/-- Definitional unfolding of `fiberVertMean`. -/
theorem fiberVertMean_def (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) :
    fiberVertMean T X = fun x ↦ vertMean T (X x) := by rfl

/-- Pointwise evaluation formula for `fiberVertMean`. -/
@[simp, grind =]
theorem fiberVertMean_apply (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) (x : M) :
    fiberVertMean T X x = vertMean T (X x) := by rfl

/-- Fiberwise periodic vertical oscillation of a field $X : M \to \mathrm{AddCircle}\; T \to E$. -/
def fiberVertOsc (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) (x : M)
    (z : AddCircle T) : E :=
  vertOsc T (X x) z

/-- Definitional unfolding of `fiberVertOsc`. -/
theorem fiberVertOsc_def (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) :
    fiberVertOsc T X = fun x z ↦ vertOsc T (X x) z := by rfl

/-- Pointwise evaluation formula for `fiberVertOsc`. -/
@[simp, grind =]
theorem fiberVertOsc_apply (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) (x : M)
    (z : AddCircle T) :
    fiberVertOsc T X x z = vertOsc T (X x) z := by rfl

/-- Fiberwise mean–oscillation decomposition
$\langle X \rangle(x) + \widetilde{\widetilde{X}}(x, z) = X(x, z)$. -/
theorem fiberVertMean_add_fiberVertOsc (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E)
    (x : M) (z : AddCircle T) :
    fiberVertMean T X x + fiberVertOsc T X x z = X x z :=
  vertMean_add_vertOsc T (X x) z

/-- The fiberwise mean of the fiberwise oscillation vanishes identically. -/
@[simp]
theorem fiberVertMean_fiberVertOsc (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) :
    fiberVertMean T (fiberVertOsc T X) = 0 := by
  ext x
  exact vertMean_vertOsc T (X x)

/-- Idempotence of the fiberwise periodic vertical oscillation operator. -/
@[simp]
theorem fiberVertOsc_idem (T : ℝ) [Fact (0 < T)] (X : M → AddCircle T → E) :
    fiberVertOsc T (fiberVertOsc T X) = fiberVertOsc T X := by
  ext x z
  exact congr_fun (vertOsc_idem T (X x)) z

/-- Periodic vertical mean on $\mathbb{R}^3$ over a vertical period $T$,
$x_h \mapsto T^{-1} \int_0^T X(x_h, z)\,dz$. -/
def slabPeriodicMean (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E)
    (xh : EuclideanSpace ℝ (Fin 2)) : E :=
  T⁻¹ • ∫ z in (0 : ℝ)..T, X (TauCeti.PDE.slabJoin xh z)

/-- Definitional unfolding of `slabPeriodicMean`. -/
theorem slabPeriodicMean_def (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E) :
    slabPeriodicMean T X = fun xh ↦ T⁻¹ • ∫ z in (0 : ℝ)..T, X (TauCeti.PDE.slabJoin xh z) := by
  rfl

/-- Pointwise evaluation formula for `slabPeriodicMean`. -/
@[simp, grind =]
theorem slabPeriodicMean_apply (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E)
    (xh : EuclideanSpace ℝ (Fin 2)) :
    slabPeriodicMean T X xh = T⁻¹ • ∫ z in (0 : ℝ)..T, X (TauCeti.PDE.slabJoin xh z) := by rfl

/-- Periodic vertical oscillation on $\mathbb{R}^3$,
$x \mapsto X(x) - \langle X \rangle_T(x_h)$. -/
def slabPeriodicOsc (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E)
    (x : EuclideanSpace ℝ (Fin 3)) : E :=
  X x - slabPeriodicMean T X (TauCeti.PDE.slabHoriz x)

/-- Definitional unfolding of `slabPeriodicOsc`. -/
theorem slabPeriodicOsc_def (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E) :
    slabPeriodicOsc T X = fun x ↦ X x - slabPeriodicMean T X (TauCeti.PDE.slabHoriz x) := by rfl

/-- Pointwise evaluation formula for `slabPeriodicOsc`. -/
@[simp, grind =]
theorem slabPeriodicOsc_apply (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E)
    (x : EuclideanSpace ℝ (Fin 3)) :
    slabPeriodicOsc T X x = X x - slabPeriodicMean T X (TauCeti.PDE.slabHoriz x) := by rfl

/-- Pointwise mean–oscillation splitting on $\mathbb{R}^3$. -/
theorem slabPeriodicMean_add_slabPeriodicOsc (T : ℝ) (X : EuclideanSpace ℝ (Fin 3) → E)
    (x : EuclideanSpace ℝ (Fin 3)) :
    slabPeriodicMean T X (TauCeti.PDE.slabHoriz x) + slabPeriodicOsc T X x = X x :=
  add_sub_cancel _ _

/-- When the vertical fiber $z \mapsto X(x_h, z)$ is $T$-periodic and $0 < T$, `slabPeriodicMean`
coincides with `vertMean T` of its canonical quotient lift to `AddCircle T`. -/
theorem slabPeriodicMean_eq_vertMean_lift {T : ℝ} [Fact (0 < T)]
    (X : EuclideanSpace ℝ (Fin 3) → E) (xh : EuclideanSpace ℝ (Fin 2))
    (hper : Function.Periodic (fun z : ℝ ↦ X (TauCeti.PDE.slabJoin xh z)) T) :
    slabPeriodicMean T X xh = vertMean T hper.lift := by
  rw [slabPeriodicMean_apply, vertMean_eq_inv_smul_intervalIntegral T hper.lift 0, zero_add]
  congr 1

/-- Equivalence of `slabPeriodicOsc` at `slabJoin xh z` with `vertOsc` of the lifted vertical
fiber when $z \mapsto X(x_h, z)$ is $T$-periodic. -/
theorem slabPeriodicOsc_slabJoin_eq_vertOsc_lift {T : ℝ} [Fact (0 < T)]
    (X : EuclideanSpace ℝ (Fin 3) → E) (xh : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (hper : Function.Periodic (fun ζ : ℝ ↦ X (TauCeti.PDE.slabJoin xh ζ)) T) :
    slabPeriodicOsc T X (TauCeti.PDE.slabJoin xh z) = vertOsc T hper.lift (z : AddCircle T) := by
  rw [slabPeriodicOsc_apply, TauCeti.PDE.slabHoriz_slabJoin,
    slabPeriodicMean_eq_vertMean_lift X xh hper, vertOsc_apply, hper.lift_coe]

/-- Equivalence of `slabPeriodicOsc` at any $x \in \mathbb{R}^3$ with `vertOsc` of the lifted
vertical fiber when $z \mapsto X(x_h, z)$ is $T$-periodic. -/
theorem slabPeriodicOsc_eq_vertOsc_lift {T : ℝ} [Fact (0 < T)]
    (X : EuclideanSpace ℝ (Fin 3) → E) (x : EuclideanSpace ℝ (Fin 3))
    (hper : Function.Periodic
      (fun ζ : ℝ ↦ X (TauCeti.PDE.slabJoin (TauCeti.PDE.slabHoriz x) ζ)) T) :
    slabPeriodicOsc T X x = vertOsc T hper.lift (TauCeti.PDE.slabVert x : AddCircle T) := by
  conv_lhs => rw [← TauCeti.PDE.slabJoin_slabHoriz_slabVert x]
  exact slabPeriodicOsc_slabJoin_eq_vertOsc_lift X (TauCeti.PDE.slabHoriz x)
    (TauCeti.PDE.slabVert x) hper

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Any box-periodic field `TauCeti.PDE.IsBoxPeriodic L₁ L₂ h X` has $(2h)$-periodic vertical
fibers $z \mapsto X(\mathrm{slabJoin}(x_h, z))$. -/
theorem isBoxPeriodic_vert_periodic {L₁ L₂ h : ℝ} {X : EuclideanSpace ℝ (Fin 3) → E}
    (hper : TauCeti.PDE.IsBoxPeriodic L₁ L₂ h X) (xh : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun z : ℝ ↦ X (TauCeti.PDE.slabJoin xh z)) (2 * h) := by
  intro z
  have hs : TauCeti.PDE.slabJoin xh (z + 2 * h) =
      TauCeti.PDE.slabJoin xh z + EuclideanSpace.single 2 (2 * h) := by
    ext i
    fin_cases i <;> simp
  change X (TauCeti.PDE.slabJoin xh (z + 2 * h)) = X (TauCeti.PDE.slabJoin xh z)
  rw [hs]
  exact hper.2.2 (TauCeti.PDE.slabJoin xh z)

/-- For a box-periodic field `TauCeti.PDE.IsBoxPeriodic L₁ L₂ h X`, `slabPeriodicMean (2 * h)`
equals the symmetric interval average $(2h)^{-1} \int_{-h}^{h} X(x_h, z)\,dz$. -/
theorem slabPeriodicMean_symm_of_isBoxPeriodic {L₁ L₂ h : ℝ}
    {X : EuclideanSpace ℝ (Fin 3) → E} (hper : TauCeti.PDE.IsBoxPeriodic L₁ L₂ h X)
    (xh : EuclideanSpace ℝ (Fin 2)) :
    slabPeriodicMean (2 * h) X xh =
      (2 * h)⁻¹ • ∫ z in (-h)..h, X (TauCeti.PDE.slabJoin xh z) := by
  have hp := isBoxPeriodic_vert_periodic hper xh
  have hadd : -h + 2 * h = h := by ring
  rw [slabPeriodicMean_apply, ← zero_add (2 * h), hp.intervalIntegral_add_eq 0 (-h), hadd]

end FiberAndSlab

/-! ### 3. Hilbert $L^2(\mathbb{T}^1_T; E)$ orthogonality and Pythagorean theorem -/

section Hilbert

variable {T : ℝ} [hT : Fact (0 < T)] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If $f \in L^2(\mathbb{T}^1_T; E)$, then its oscillation `vertOsc T f` also lies in
$L^2(\mathbb{T}^1_T; E)$. -/
theorem MemLp.vertOsc {f : AddCircle T → E} (hf : MemLp f 2) :
    MemLp (vertOsc T f) 2 := by
  rw [vertOsc_def]
  exact hf.sub (memLp_const _)

variable [CompleteSpace E]

/-- In a real Hilbert space $E$, `vertOsc T f` is $L^2(\mathbb{T}^1_T; E)$-orthogonal to every
constant vector $c \in E$ on the left. -/
theorem integral_inner_const_vertOsc_eq_zero {f : AddCircle T → E} (hf : Integrable f) (c : E) :
    ∫ z : AddCircle T, ⟪c, vertOsc T f z⟫_ℝ = 0 := by
  rw [integral_inner (𝕜 := ℝ) (Integrable.vertOsc hf) c, integral_vertOsc_eq_zero,
    inner_zero_right]

/-- In a real Hilbert space $E$, `vertOsc T f` is $L^2(\mathbb{T}^1_T; E)$-orthogonal to every
constant vector $c \in E$ on the right. -/
theorem integral_inner_vertOsc_const_eq_zero {f : AddCircle T → E} (hf : Integrable f) (c : E) :
    ∫ z : AddCircle T, ⟪vertOsc T f z, c⟫_ℝ = 0 := by
  rw [integral_inner_left (𝕜 := ℝ) (Integrable.vertOsc hf) c, integral_vertOsc_eq_zero,
    inner_zero_left]

/-- In a real Hilbert space $E$, the vertical mean $\langle f \rangle$ and vertical oscillation
$\widetilde{\widetilde{f}}$ are $L^2(\mathbb{T}^1_T; E)$-orthogonal. -/
theorem integral_inner_vertMean_vertOsc_eq_zero {f : AddCircle T → E} (hf : Integrable f) :
    ∫ z : AddCircle T, ⟪vertMean T f, vertOsc T f z⟫_ℝ = 0 :=
  integral_inner_const_vertOsc_eq_zero hf (vertMean T f)

/-- Pythagorean $L^2(\mathbb{T}^1_T; E)$ energy splitting:
$\int_{\mathbb{T}^1_T} \|f(z)\|^2\,dz = T \|\langle f \rangle\|^2 +
\int_{\mathbb{T}^1_T} \|\widetilde{\widetilde{f}}(z)\|^2\,dz$. -/
theorem integral_norm_sq_eq_vertMean_add_vertOsc {f : AddCircle T → E} (hf : MemLp f 2) :
    ∫ z : AddCircle T, ‖f z‖ ^ 2 =
      T * ‖vertMean T f‖ ^ 2 + ∫ z : AddCircle T, ‖vertOsc T f z‖ ^ 2 := by
  have hfi : Integrable f := hf.integrable one_le_two
  have hf2 : Integrable (fun z ↦ ‖f z - 0‖ ^ 2) :=
    (hf.integrable_norm_pow two_ne_zero).congr (Filter.Eventually.of_forall fun z ↦ by simp)
  have horth := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
    (s := (Set.univ : Set (AddCircle T))) (volume_addCircle_ne_top T)
    (integrableOn_univ.mpr hfi) (integrableOn_univ.mpr hf2)
  simp only [Measure.restrict_univ, sub_zero, measureReal_def, AddCircle.measure_univ,
    ENNReal.toReal_ofReal hT.out.le] at horth
  simp_rw [vertOsc_apply, vertMean_def]
  rw [horth, add_comm]

/-- Periodic mean $L^2$ contractivity: $T \|\langle f \rangle\|^2 \le \int \|f\|^2$. -/
theorem mul_norm_vertMean_sq_le_integral {f : AddCircle T → E} (hf : MemLp f 2) :
    T * ‖vertMean T f‖ ^ 2 ≤ ∫ z : AddCircle T, ‖f z‖ ^ 2 := by
  rw [integral_norm_sq_eq_vertMean_add_vertOsc hf]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Periodic oscillation $L^2$ contractivity:
$\int \|\widetilde{\widetilde{f}}\|^2 \le \int \|f\|^2$. -/
theorem integral_norm_vertOsc_sq_le {f : AddCircle T → E} (hf : MemLp f 2) :
    ∫ z : AddCircle T, ‖vertOsc T f z‖ ^ 2 ≤ ∫ z : AddCircle T, ‖f z‖ ^ 2 := by
  rw [integral_norm_sq_eq_vertMean_add_vertOsc hf]
  exact le_add_of_nonneg_left (mul_nonneg hT.out.le (sq_nonneg _))

/-- Polarized $L^2(\mathbb{T}^1_T; E)$ inner-product splitting:
$\int_{\mathbb{T}^1_T} \langle f(z), g(z) \rangle\,dz = T\langle \langle f \rangle,
\langle g \rangle \rangle + \int_{\mathbb{T}^1_T} \langle \widetilde{\widetilde{f}}(z),
\widetilde{\widetilde{g}}(z) \rangle\,dz$. -/
theorem integral_inner_eq_vertMean_add_vertOsc {f g : AddCircle T → E}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ z : AddCircle T, ⟪f z, g z⟫_ℝ =
      T * ⟪vertMean T f, vertMean T g⟫_ℝ +
        ∫ z : AddCircle T, ⟪vertOsc T f z, vertOsc T g z⟫_ℝ := by
  have hfi : Integrable f := hf.integrable one_le_two
  have hgi : Integrable g := hg.integrable one_le_two
  have hf_osc : MemLp (vertOsc T f) 2 := MemLp.vertOsc hf
  have hg_osc : MemLp (vertOsc T g) 2 := MemLp.vertOsc hg
  have hpt : ∀ z, ⟪f z, g z⟫_ℝ =
      (⟪vertMean T f, vertMean T g⟫_ℝ + ⟪vertMean T f, vertOsc T g z⟫_ℝ) +
      (⟪vertOsc T f z, vertMean T g⟫_ℝ + ⟪vertOsc T f z, vertOsc T g z⟫_ℝ) := fun z ↦ by
    rw [← vertMean_add_vertOsc T f z, ← vertMean_add_vertOsc T g z,
      inner_add_left, inner_add_right, inner_add_right]
  have hi1 : Integrable (fun _ : AddCircle T ↦ ⟪vertMean T f, vertMean T g⟫_ℝ) :=
    integrable_const _
  have hi2 : Integrable (fun z ↦ ⟪vertMean T f, vertOsc T g z⟫_ℝ) :=
    MeasureTheory.MemLp.integrable_inner (memLp_const (vertMean T f)) hg_osc
  have hi3 : Integrable (fun z ↦ ⟪vertOsc T f z, vertMean T g⟫_ℝ) :=
    MeasureTheory.MemLp.integrable_inner hf_osc (memLp_const (vertMean T g))
  have hi4 : Integrable (fun z ↦ ⟪vertOsc T f z, vertOsc T g z⟫_ℝ) :=
    MeasureTheory.MemLp.integrable_inner hf_osc hg_osc
  have h12 := integral_add hi1 hi2
  have h34 := integral_add hi3 hi4
  have h1234 := integral_add (hi1.add hi2) (hi3.add hi4)
  dsimp only [Pi.add_apply] at h12 h34 h1234
  simp_rw [hpt]
  rw [h1234, h12, h34, integral_const, measureReal_def, AddCircle.measure_univ,
    ENNReal.toReal_ofReal hT.out.le, smul_eq_mul, integral_inner_const_vertOsc_eq_zero hgi,
    integral_inner_vertOsc_const_eq_zero hfi, add_zero, zero_add]

end Hilbert

/-! ### 4. Periodic derivative and Wirtinger–Poincaré inequality on `AddCircle T` -/

section Wirtinger

/-- A map out of `AddCircle T` is continuous whenever its periodic lift to $\mathbb{R}$ is
continuous. -/
theorem continuous_of_continuous_lift {T : ℝ} {X : Type*} [TopologicalSpace X]
    {f : AddCircle T → X} (hf : Continuous (fun s : ℝ ↦ f (s : AddCircle T))) :
    Continuous f :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.mpr hf

private lemma integrable_of_continuous_circle {T : ℝ} [Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma memLp_of_continuous_circle {T : ℝ} [Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p :=
  hf.memLp_of_hasCompactSupport (.of_compactSpace _)

private lemma intervalIntegrable_coe_of_integrable {T : ℝ} [hT : Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {g : AddCircle T → E} (hg : Integrable g) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ g (s : AddCircle T)) volume a b := by
  have hmp := AddCircle.measurePreserving_mk T 0
  have hint0 : Integrable (fun s : ℝ ↦ g (s : AddCircle T))
      (volume.restrict (Ioc 0 (0 + T))) :=
    MeasurePreserving.integrable_comp_of_integrable hmp hg
  rw [zero_add] at hint0
  have hii : IntervalIntegrable (fun s : ℝ ↦ g (s : AddCircle T)) volume 0 (0 + T) := by
    rw [zero_add]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.out.le).mpr hint0
  have hper : Function.Periodic (fun s : ℝ ↦ g (s : AddCircle T)) T := fun s ↦ by
    dsimp only
    rw [AddCircle.coe_add_period]
  exact hper.intervalIntegrable hT.out.ne' hii a b

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodic circle derivative
$(\partial_z f)(z) = \left.\frac{d}{ds}\right|_{s=0} f(z + [s]_T)$ of a profile
$f : \mathrm{AddCircle}\; T \to E$. -/
def circleDeriv (T : ℝ) (f : AddCircle T → E) (z : AddCircle T) : E :=
  deriv (fun s : ℝ ↦ f (z + (s : AddCircle T))) 0

/-- Definitional unfolding of `circleDeriv`. -/
theorem circleDeriv_def (T : ℝ) (f : AddCircle T → E) :
    circleDeriv T f = fun z ↦ deriv (fun s : ℝ ↦ f (z + (s : AddCircle T))) 0 := by rfl

/-- Pointwise evaluation formula for `circleDeriv`. -/
@[simp, grind =]
theorem circleDeriv_apply (T : ℝ) (f : AddCircle T → E) (z : AddCircle T) :
    circleDeriv T f z = deriv (fun s : ℝ ↦ f (z + (s : AddCircle T))) 0 := by rfl

/-- Evaluation of `circleDeriv T f` at a real representative $t \in \mathbb{R}$ as the
ordinary derivative of the lift $s \mapsto f([s]_T)$ at $t$. -/
theorem circleDeriv_coe (T : ℝ) (f : AddCircle T → E) (t : ℝ) :
    circleDeriv T f (t : AddCircle T) = deriv (fun s : ℝ ↦ f (s : AddCircle T)) t := by
  rw [circleDeriv_apply]
  have heq : (fun s : ℝ ↦ f ((t : AddCircle T) + (s : AddCircle T))) =
      fun s : ℝ ↦ f ((t + s : ℝ) : AddCircle T) :=
    funext fun s ↦ by rw [AddCircle.coe_add]
  rw [heq]
  simpa only [add_zero] using
    deriv_comp_const_add (fun s : ℝ ↦ f (s : AddCircle T)) t 0

/-- For a $C^1$ lifted profile, the lift has derivative `circleDeriv T f (t : AddCircle T)` at
every $t \in \mathbb{R}$. -/
theorem hasDerivAt_lift_eq_circleDeriv {T : ℝ} {f : AddCircle T → E}
    (hf : ContDiff ℝ 1 (fun s : ℝ ↦ f (s : AddCircle T))) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (s : AddCircle T)) (circleDeriv T f (t : AddCircle T)) t := by
  rw [circleDeriv_coe]
  exact (hf.differentiable one_ne_zero t).hasDerivAt

/-- Along any translated circle fiber $s \mapsto f(z + [s]_T)$, a $C^1$ lifted profile has
derivative `circleDeriv T f (z + [t]_T)` at $t$. -/
theorem hasDerivAt_circle_add {T : ℝ} {f : AddCircle T → E}
    (hf : ContDiff ℝ 1 (fun s : ℝ ↦ f (s : AddCircle T))) (z : AddCircle T) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (z + (s : AddCircle T)))
      (circleDeriv T f (z + (t : AddCircle T))) t := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have heq : (fun s : ℝ ↦ f ((r : AddCircle T) + (s : AddCircle T))) =
      fun s : ℝ ↦ f ((r + s : ℝ) : AddCircle T) :=
    funext fun s ↦ by rw [AddCircle.coe_add]
  rw [heq, ← AddCircle.coe_add]
  exact (hasDerivAt_lift_eq_circleDeriv hf (r + t)).comp_const_add r t

/-- Continuity of `circleDeriv T f` whenever the periodic lift of $f$ is $C^1$. -/
theorem continuous_circleDeriv {T : ℝ} {f : AddCircle T → E}
    (hf : ContDiff ℝ 1 (fun s : ℝ ↦ f (s : AddCircle T))) :
    Continuous (circleDeriv T f) := by
  refine continuous_of_continuous_lift ?_
  have heq : (fun s : ℝ ↦ circleDeriv T f (s : AddCircle T)) =
      deriv (fun s : ℝ ↦ f (s : AddCircle T)) :=
    funext (circleDeriv_coe T f)
  rw [heq]
  exact hf.continuous_deriv le_rfl

/-- The Bochner integral of `circleDeriv T f` over `AddCircle T` vanishes for any $C^1$
periodic profile. -/
theorem integral_circleDeriv_eq_zero {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : ContDiff ℝ 1 (fun s : ℝ ↦ f (s : AddCircle T))) :
    ∫ z : AddCircle T, circleDeriv T f z = 0 := by
  by_cases hE : CompleteSpace E
  · rw [← AddCircle.intervalIntegral_preimage T 0 (circleDeriv T f), zero_add]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ f (s : AddCircle T))
          (circleDeriv T f (t : AddCircle T)) t :=
      fun t _ ↦ hasDerivAt_lift_eq_circleDeriv hf t
    have hcont : Continuous fun t : ℝ ↦ circleDeriv T f (t : AddCircle T) :=
      (continuous_circleDeriv hf).comp (QuotientAddGroup.continuous_mk)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T),
      AddCircle.coe_period, QuotientAddGroup.mk_zero, sub_self]
  · exact integral_of_not_completeSpace hE

end Derivative

section WirtingerProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Infinite-dimensional Hilbert-space extension of `TauCeti.integral_norm_sub_average_sq_le`
via finite-dimensional orthogonal projection onto $\varepsilon$-nets of the compact image
$F([a, b])$. -/
private lemma integral_norm_sub_average_sq_le_hilbert {a b : ℝ} (hab : a < b)
    {F F' : ℝ → E} (hF : AbsolutelyContinuousOnInterval F a b)
    (hFF' : ∀ᵐ t : ℝ, t ∈ Set.uIoc a b → HasDerivAt F (F' t) t)
    (hFab : F a = F b) (hF' : MemLp F' 2 (volume.restrict (Ioc a b))) :
    ∫ x in a..b, ‖F x - ⨍ y in a..b, F y‖ ^ 2 ≤
      ((b - a) / (2 * Real.pi)) ^ 2 * ∫ x in a..b, ‖F' x‖ ^ 2 := by
  set m : E := ⨍ y in a..b, F y
  have hFcont : ContinuousOn F (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hF.continuousOn
  have hFii : IntervalIntegrable F volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hab.le]
  have hF'2_on : IntegrableOn (fun x ↦ ‖F' x‖ ^ 2) (Ioc a b) volume :=
    hF'.integrable_norm_pow two_ne_zero
  have hF'2_ii : IntervalIntegrable (fun x ↦ ‖F' x‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hF'2_on
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set ε : ℝ := Real.sqrt (δ / (b - a))
  have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ hba_pos)
  have hcomp : IsCompact (F '' Icc a b) := isCompact_Icc.image_of_continuousOn hFcont
  obtain ⟨t, htfin, htcov⟩ := (Metric.totallyBounded_iff.mp hcomp.totallyBounded) ε hε
  let s : Set E := insert m t
  have hsfin : s.Finite := htfin.insert m
  let W : Submodule ℝ E := Submodule.span ℝ s
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hsfin
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_completeSpace.mpr inferInstance
  let P : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hPF_ac : AbsolutelyContinuousOnInterval (P ∘ F) a b :=
    P.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  have hPF_deriv : ∀ᵐ t : ℝ, t ∈ Set.uIoc a b → HasDerivAt (P ∘ F) (P (F' t)) t :=
    hFF'.mono fun x hx hxmem ↦ P.hasFDerivAt.comp_hasDerivAt x (hx hxmem)
  have hPF_ab : (P ∘ F) a = (P ∘ F) b := congrArg P hFab
  have hPF'_L2 : MemLp (P ∘ F') 2 (volume.restrict (Ioc a b)) :=
    hF'.mono (P.continuous.comp_aestronglyMeasurable hF'.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ Submodule.norm_orthogonalProjectionOnto_apply_le W (F' x))
  have hw := TauCeti.integral_norm_sub_average_sq_le hab hPF_ac hPF_deriv hPF_ab hPF'_L2
  have hmP : ⨍ y in a..b, P (F y) = P m := by
    dsimp only [m]
    rw [interval_average_eq, interval_average_eq, P.map_smul, P.intervalIntegral_comp_comm hFii]
  have hPF_sub : ∀ x : ℝ, P (F x) - ⨍ y in a..b, P (F y) = P (F x - m) := fun x ↦ by
    rw [hmP, P.map_sub]
  have hpt_lhs : ∀ x ∈ Icc a b, ‖F x - m‖ ^ 2 ≤ ‖P (F x - m)‖ ^ 2 + ε ^ 2 := by
    intro x hx
    have hfx_cov : F x ∈ ⋃ y ∈ t, Metric.ball y ε := htcov ⟨x, hx, rfl⟩
    simp only [mem_iUnion, Metric.mem_ball, exists_prop] at hfx_cov
    obtain ⟨c, hct, hdist⟩ := hfx_cov
    have hcW : c ∈ W := Submodule.subset_span (Set.mem_insert_of_mem m hct)
    have hmW : m ∈ W := Submodule.subset_span (Set.mem_insert m t)
    have hcmW : c - m ∈ W := W.sub_mem hcW hmW
    have hmin := Submodule.starProjection_minimal (U := W) (F x - m)
    have hbdd : BddBelow (Set.range fun w : W ↦ ‖(F x - m) - (w : E)‖) :=
      ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ norm_nonneg _⟩
    have hproj_le : ‖(F x - m) - W.starProjection (F x - m)‖ ≤ ε := by
      calc ‖(F x - m) - W.starProjection (F x - m)‖
          = ⨅ w : W, ‖(F x - m) - (w : E)‖ := hmin
        _ ≤ ‖(F x - m) - ((⟨c - m, hcmW⟩ : W) : E)‖ := ciInf_le hbdd ⟨c - m, hcmW⟩
        _ = ‖F x - c‖ := by
            rw [show ((⟨c - m, hcmW⟩ : W) : E) = c - m from rfl, sub_sub_sub_cancel_right]
        _ ≤ ε := (dist_eq_norm (F x) c ▸ hdist).le
    have horth := Submodule.norm_sq_eq_add_norm_sq_starProjection (F x - m) W
    have hstar_coe : ‖W.starProjection (F x - m)‖ = ‖P (F x - m)‖ := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply W (F x - m)]
      rfl
    have hstar_orth : Wᗮ.starProjection (F x - m) = (F x - m) - W.starProjection (F x - m) := by
      rw [Submodule.starProjection_orthogonal]
      rfl
    rw [horth, hstar_coe, hstar_orth]
    exact add_le_add (le_refl _) (pow_le_pow_left₀ (norm_nonneg _) hproj_le 2)
  have hcont_lhs : ContinuousOn (fun x ↦ ‖F x - m‖ ^ 2) (Icc a b) :=
    ((hFcont.sub continuousOn_const).norm).pow 2
  have hcont_P : ContinuousOn (fun x ↦ ‖P (F x - m)‖ ^ 2 + ε ^ 2) (Icc a b) :=
    (((P.continuous.comp_continuousOn (hFcont.sub continuousOn_const)).norm).pow 2).add
      continuousOn_const
  have hii_lhs : IntervalIntegrable (fun x ↦ ‖F x - m‖ ^ 2) volume a b := by
    refine hcont_lhs.intervalIntegrable_of_Icc hab.le
  have hii_P : IntervalIntegrable (fun x ↦ ‖P (F x - m)‖ ^ 2) volume a b :=
    (((P.continuous.comp_continuousOn (hFcont.sub continuousOn_const)).norm).pow 2
      |>.intervalIntegrable_of_Icc hab.le)
  have hlhs_le : ∫ x in a..b, ‖F x - m‖ ^ 2 ≤
      (∫ x in a..b, ‖P (F x - m)‖ ^ 2) + (b - a) * ε ^ 2 := by
    have hm1 := intervalIntegral.integral_mono_on hab.le hii_lhs
      (hii_P.add intervalIntegrable_const) hpt_lhs
    rw [intervalIntegral.integral_add hii_P intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hm1
    exact hm1
  have hrhs_le : ∫ x in a..b, ‖P (F' x)‖ ^ 2 ≤ ∫ x in a..b, ‖F' x‖ ^ 2 := by
    have hPF'2_ii : IntervalIntegrable (fun x ↦ ‖P (F' x)‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
        (hPF'_L2.integrable_norm_pow two_ne_zero)
    exact intervalIntegral.integral_mono hab.le hPF'2_ii hF'2_ii fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_orthogonalProjectionOnto_apply_le W (F' x)) 2
  have hPF_eq : (∫ x in a..b, ‖P (F x - m)‖ ^ 2) =
      ∫ x in a..b, ‖P (F x) - ⨍ y in a..b, P (F y)‖ ^ 2 := by
    simp_rw [hPF_sub]
  have hδ_eq : (b - a) * ε ^ 2 = δ := by
    rw [Real.sq_sqrt (div_nonneg hδ.le hba_pos.le), mul_div_cancel₀ _ hba_pos.ne']
  calc ∫ x in a..b, ‖F x - m‖ ^ 2
      ≤ (∫ x in a..b, ‖P (F x - m)‖ ^ 2) + (b - a) * ε ^ 2 := hlhs_le
    _ ≤ (((b - a) / (2 * Real.pi)) ^ 2 * ∫ x in a..b, ‖P (F' x)‖ ^ 2) + δ := by
        rw [hPF_eq, hδ_eq]
        exact add_le_add hw (le_refl δ)
    _ ≤ (((b - a) / (2 * Real.pi)) ^ 2 * ∫ x in a..b, ‖F' x‖ ^ 2) + δ :=
        add_le_add (mul_le_mul_of_nonneg_left hrhs_le (sq_nonneg _)) (le_refl δ)

/-- Sharp $L^2(\mathbb{T}^1_T; E)$ Wirtinger–Poincaré inequality for absolutely continuous
periodic profiles $f : \mathrm{AddCircle}\; T \to E$ with $L^2$ weak/a.e. derivative $f'$. -/
theorem integral_norm_vertOsc_sq_le_wirtinger_of_ac {T : ℝ} [hT : Fact (0 < T)]
    {f f' : AddCircle T → E}
    (hf_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ f (s : AddCircle T)) 0 T)
    (hff' : ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 T →
      HasDerivAt (fun s : ℝ ↦ f (s : AddCircle T)) (f' (t : AddCircle T)) t)
    (hf' : MemLp f' 2) :
    ∫ z : AddCircle T, ‖vertOsc T f z‖ ^ 2 ≤
      (T / (2 * Real.pi)) ^ 2 * ∫ z : AddCircle T, ‖f' z‖ ^ 2 := by
  let F : ℝ → E := fun s ↦ f (s : AddCircle T)
  let F' : ℝ → E := fun s ↦ f' (s : AddCircle T)
  have hFab : F 0 = F T := by
    simp only [F, QuotientAddGroup.mk_zero, AddCircle.coe_period]
  have hF'_L2 : MemLp F' 2 (volume.restrict (Ioc 0 T)) := by
    have h0 := hf'.comp_measurePreserving (AddCircle.measurePreserving_mk T 0)
    simpa only [F', Function.comp_def, zero_add] using h0
  have hw := integral_norm_sub_average_sq_le_hilbert hT.out hf_ac hff' hFab hF'_L2
  have havg : ⨍ y in (0 : ℝ)..T, F y = vertMean T f := by
    rw [interval_average_eq, sub_zero, vertMean_eq_inv_smul_intervalIntegral T f 0, zero_add]
  have hlhs : ∫ x in (0 : ℝ)..T, ‖F x - ⨍ y in (0 : ℝ)..T, F y‖ ^ 2 =
      ∫ z : AddCircle T, ‖vertOsc T f z‖ ^ 2 := by
    rw [havg]
    simp_rw [F, ← vertOsc_apply]
    have h1 := AddCircle.intervalIntegral_preimage T 0 (fun z : AddCircle T ↦ ‖vertOsc T f z‖ ^ 2)
    rw [zero_add] at h1
    exact h1
  have hrhs : ∫ x in (0 : ℝ)..T, ‖F' x‖ ^ 2 = ∫ z : AddCircle T, ‖f' z‖ ^ 2 := by
    have h1 := AddCircle.intervalIntegral_preimage T 0 (fun z : AddCircle T ↦ ‖f' z‖ ^ 2)
    rw [zero_add] at h1
    exact h1
  rw [hlhs, hrhs] at hw
  simpa only [sub_zero] using hw

/-- Sharp $L^2(\mathbb{T}^1_T; E)$ Wirtinger–Poincaré inequality for any $C^1$ lifted profile
$f : \mathrm{AddCircle}\; T \to E$:
$\int_{\mathbb{T}^1_T} \|\widetilde{\widetilde{f}}(z)\|^2\,dz \le
\left(\frac{T}{2\pi}\right)^2 \int_{\mathbb{T}^1_T} \|\partial_z f(z)\|^2\,dz$. -/
theorem integral_norm_vertOsc_sq_le_wirtinger {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → E}
    (hf : ContDiff ℝ 1 (fun s : ℝ ↦ f (s : AddCircle T))) :
    ∫ z : AddCircle T, ‖vertOsc T f z‖ ^ 2 ≤
      (T / (2 * Real.pi)) ^ 2 * ∫ z : AddCircle T, ‖circleDeriv T f z‖ ^ 2 := by
  have hf_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ f (s : AddCircle T)) 0 T :=
    hf.contDiffOn.absolutelyContinuousOnInterval
  have hff' : ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 T →
      HasDerivAt (fun s : ℝ ↦ f (s : AddCircle T)) (circleDeriv T f (t : AddCircle T)) t :=
    Eventually.of_forall fun t _ ↦ hasDerivAt_lift_eq_circleDeriv hf t
  have hf' : MemLp (circleDeriv T f) 2 :=
    memLp_of_continuous_circle (continuous_circleDeriv hf) 2
  exact integral_norm_vertOsc_sq_le_wirtinger_of_ac hf_ac hff' hf'

/-- Specialization of the periodic Wirtinger–Poincaré inequality to period $T = 2$
(corresponding to $[-1, 1] / {\sim}$), with sharp constant $1 / \pi^2$. -/
theorem integral_norm_vertOsc_two_sq_le {f : AddCircle (2 : ℝ) → E}
    (hf : ContDiff ℝ 1 (fun s : ℝ ↦ f (s : AddCircle (2 : ℝ)))) :
    ∫ z : AddCircle (2 : ℝ), ‖vertOsc (2 : ℝ) f z‖ ^ 2 ≤
      (1 / Real.pi ^ 2) * ∫ z : AddCircle (2 : ℝ), ‖circleDeriv (2 : ℝ) f z‖ ^ 2 := by
  have hw := integral_norm_vertOsc_sq_le_wirtinger hf
  have hc : ((2 : ℝ) / (2 * Real.pi)) ^ 2 = 1 / Real.pi ^ 2 := by
    field_simp
  rwa [hc] at hw

end WirtingerProof

end Wirtinger

/-! ### 5. Canonical zero-mean periodic antiderivative -/

section Antideriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Raw periodic primitive $t \mapsto \int_0^t \widetilde{\widetilde{f}}([s]_T)\,ds$ on
$\mathbb{R}$. -/
def rawVertPrimitive (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, vertOsc T f (s : AddCircle T)

/-- Definitional unfolding of `rawVertPrimitive`. -/
theorem rawVertPrimitive_def (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    rawVertPrimitive T f = fun t ↦ ∫ s in (0 : ℝ)..t, vertOsc T f (s : AddCircle T) := by rfl

/-- Pointwise evaluation formula for `rawVertPrimitive`. -/
@[simp, grind =]
theorem rawVertPrimitive_apply (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (t : ℝ) :
    rawVertPrimitive T f t = ∫ s in (0 : ℝ)..t, vertOsc T f (s : AddCircle T) := by rfl

/-- The raw periodic primitive vanishes at $0$. -/
theorem rawVertPrimitive_zero (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    rawVertPrimitive T f 0 = 0 := by
  simp [rawVertPrimitive_apply]

/-- For any integrable $f : \mathrm{AddCircle}\; T \to E$, `rawVertPrimitive T f` is
$T$-periodic on $\mathbb{R}$. -/
theorem periodic_rawVertPrimitive {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : Integrable f) :
    Function.Periodic (rawVertPrimitive T f) T := by
  intro t
  rw [rawVertPrimitive_apply, rawVertPrimitive_apply]
  have h1 := intervalIntegrable_coe_of_integrable (Integrable.vertOsc hf) 0 t
  have h2 := intervalIntegrable_coe_of_integrable (Integrable.vertOsc hf) t (t + T)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    AddCircle.intervalIntegral_preimage T t (vertOsc T f), integral_vertOsc_eq_zero, add_zero]

private lemma liftIco_coe_eq_of_periodic {T : ℝ} [Fact (0 < T)] {B : Type*} {g : ℝ → B}
    (hg : Function.Periodic g T) (t : ℝ) :
    AddCircle.liftIco T 0 g (t : AddCircle T) = g t := by
  let x := AddCircle.equivIco T 0 (t : AddCircle T)
  have hcoe : ((x : ℝ) : AddCircle T) = (t : AddCircle T) := AddCircle.coe_equivIco
  have hsub : (x : ℝ) - t ∈ AddSubgroup.zmultiples T :=
    (QuotientAddGroup.eq_iff_sub_mem).mp hcoe
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
  have ht : t = (x : ℝ) - k • T := by linarith
  rw [← hcoe, AddCircle.liftIco_coe_apply x.property, ht, hg.sub_zsmul_eq]

/-- Canonical zero-mean periodic antiderivative $\widetilde{\widetilde{Z}}$ of
$f : \mathrm{AddCircle}\; T \to E$, obtained by lifting `rawVertPrimitive T f` via
`AddCircle.liftIco T 0` and subtracting its vertical mean. -/
def vertAntideriv (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (z : AddCircle T) : E :=
  vertOsc T (AddCircle.liftIco T 0 (rawVertPrimitive T f)) z

/-- Definitional unfolding of `vertAntideriv`. -/
theorem vertAntideriv_def (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertAntideriv T f = vertOsc T (AddCircle.liftIco T 0 (rawVertPrimitive T f)) := by rfl

/-- Pointwise evaluation formula for `vertAntideriv`. -/
@[simp, grind =]
theorem vertAntideriv_apply (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) (z : AddCircle T) :
    vertAntideriv T f z = vertOsc T (AddCircle.liftIco T 0 (rawVertPrimitive T f)) z := by rfl

/-- On real representatives, for integrable $f$, `vertAntideriv T f` equals `rawVertPrimitive T f`
minus the mean of its circle lift. -/
theorem vertAntideriv_coe_of_integrable {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : Integrable f) (t : ℝ) :
    vertAntideriv T f (t : AddCircle T) =
      rawVertPrimitive T f t - vertMean T (AddCircle.liftIco T 0 (rawVertPrimitive T f)) := by
  rw [vertAntideriv_apply, vertOsc_apply,
    liftIco_coe_eq_of_periodic (periodic_rawVertPrimitive hf) t]

/-- `vertAntideriv T f` has zero periodic vertical mean unconditionally. -/
@[simp]
theorem vertMean_vertAntideriv (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    vertMean T (vertAntideriv T f) = 0 := by
  rw [vertAntideriv_def]
  exact vertMean_vertOsc T _

/-- `vertAntideriv T f` satisfies `IsZeroVertMean T` unconditionally. -/
theorem isZeroVertMean_vertAntideriv (T : ℝ) [Fact (0 < T)] (f : AddCircle T → E) :
    IsZeroVertMean T (vertAntideriv T f) :=
  vertMean_vertAntideriv T f

variable [CompleteSpace E]

/-- When $f : \mathrm{AddCircle}\; T \to E$ is continuous, the lift
$s \mapsto \widetilde{\widetilde{Z}}([s]_T)$ has derivative $\widetilde{\widetilde{f}}([t]_T)$
at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_lift_vertAntideriv_of_continuous {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ vertAntideriv T f (s : AddCircle T))
      (vertOsc T f (t : AddCircle T)) t := by
  have hfi : Integrable f := integrable_of_continuous_circle hf
  have hcont_osc : Continuous fun s : ℝ ↦ vertOsc T f (s : AddCircle T) := by
    rw [vertOsc_def]
    exact (hf.comp QuotientAddGroup.continuous_mk).sub continuous_const
  have hii : IntervalIntegrable (fun s : ℝ ↦ vertOsc T f (s : AddCircle T)) volume 0 t :=
    hcont_osc.intervalIntegrable 0 t
  have hraw : HasDerivAt (rawVertPrimitive T f) (vertOsc T f (t : AddCircle T)) t := by
    simpa only [rawVertPrimitive_def] using intervalIntegral.integral_hasDerivAt_right hii
      (hcont_osc.stronglyMeasurableAtFilter volume (nhds t)) hcont_osc.continuousAt
  have heq : (fun s : ℝ ↦ vertAntideriv T f (s : AddCircle T)) =
      fun s ↦ rawVertPrimitive T f s -
        vertMean T (AddCircle.liftIco T 0 (rawVertPrimitive T f)) :=
    funext (vertAntideriv_coe_of_integrable hfi)
  rw [heq]
  exact hraw.sub_const _

/-- When $f : \mathrm{AddCircle}\; T \to E$ is continuous, `vertAntideriv T f` has circle
derivative $\widetilde{\widetilde{f}}(z)$ at $z$. -/
theorem hasDerivAt_vertAntideriv_of_continuous {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : Continuous f) (z : AddCircle T) :
    HasDerivAt (fun s : ℝ ↦ vertAntideriv T f (z + (s : AddCircle T))) (vertOsc T f z) 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have heq : (fun s : ℝ ↦ vertAntideriv T f ((r : AddCircle T) + (s : AddCircle T))) =
      fun s : ℝ ↦ vertAntideriv T f ((r + s : ℝ) : AddCircle T) :=
    funext fun s ↦ by rw [AddCircle.coe_add]
  rw [heq]
  simpa using (hasDerivAt_lift_vertAntideriv_of_continuous hf (r + 0)).comp_const_add r 0

/-- Circle derivative of the canonical periodic antiderivative:
$\partial_z \widetilde{\widetilde{Z}} = \widetilde{\widetilde{f}}$ whenever $f$ is continuous. -/
theorem circleDeriv_vertAntideriv_of_continuous {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : Continuous f) (z : AddCircle T) :
    circleDeriv T (vertAntideriv T f) z = vertOsc T f z := by
  rw [circleDeriv_apply]
  exact (hasDerivAt_vertAntideriv_of_continuous hf z).deriv

/-- When $f$ is continuous, the lift $t \mapsto \widetilde{\widetilde{Z}}([t]_T)$ is $C^1$. -/
theorem contDiff_one_lift_vertAntideriv_of_continuous {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → E} (hf : Continuous f) :
    ContDiff ℝ 1 (fun t : ℝ ↦ vertAntideriv T f (t : AddCircle T)) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_lift_vertAntideriv_of_continuous hf t).differentiableAt,
    by simp, ?_⟩
  have hderiv : (deriv fun t : ℝ ↦ vertAntideriv T f (t : AddCircle T)) =
      fun t : ℝ ↦ vertOsc T f (t : AddCircle T) :=
    funext fun t ↦ (hasDerivAt_lift_vertAntideriv_of_continuous hf t).deriv
  rw [hderiv, contDiff_zero]
  rw [vertOsc_def]
  exact (hf.comp QuotientAddGroup.continuous_mk).sub continuous_const

/-- Regularity gain of the canonical periodic antiderivative: if the lift of $f$ is $C^k$
($k \in \mathbb{N} \cup \{\infty\}$), then the lift of `vertAntideriv T f` is $C^{k+1}$. -/
theorem contDiff_lift_vertAntideriv {T : ℝ} [Fact (0 < T)] (k : ℕ∞) {f : AddCircle T → E}
    (hf : ContDiff ℝ k (fun s : ℝ ↦ f (s : AddCircle T))) :
    ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ ↦ vertAntideriv T f (t : AddCircle T)) := by
  have hf_cont : Continuous f := continuous_of_continuous_lift hf.continuous
  have hadd : ((k + 1 : ℕ∞) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
    cases k <;> rfl
  rw [hadd, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_lift_vertAntideriv_of_continuous hf_cont t).differentiableAt,
    fun hk ↦ absurd hk WithTop.coe_ne_top, ?_⟩
  have hderiv : (deriv fun t : ℝ ↦ vertAntideriv T f (t : AddCircle T)) =
      fun t : ℝ ↦ vertOsc T f (t : AddCircle T) :=
    funext fun t ↦ (hasDerivAt_lift_vertAntideriv_of_continuous hf_cont t).deriv
  rw [hderiv]
  simpa [vertOsc_def] using hf.sub contDiff_const

end Antideriv

section AntiderivHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- $L^2(\mathbb{T}^1_T; E)$ Wirtinger–Poincaré bound for the canonical zero-mean periodic
antiderivative of any continuous profile $f : \mathrm{AddCircle}\; T \to E$:
$\int_{\mathbb{T}^1_T} \|\widetilde{\widetilde{Z}}(z)\|^2\,dz \le
\left(\frac{T}{2\pi}\right)^2 \int_{\mathbb{T}^1_T} \|\widetilde{\widetilde{f}}(z)\|^2\,dz$. -/
theorem integral_norm_vertAntideriv_sq_le {T : ℝ} [Fact (0 < T)] {f : AddCircle T → E}
    (hf : Continuous f) :
    ∫ z : AddCircle T, ‖vertAntideriv T f z‖ ^ 2 ≤
      (T / (2 * Real.pi)) ^ 2 * ∫ z : AddCircle T, ‖vertOsc T f z‖ ^ 2 := by
  have hosc : vertOsc T (vertAntideriv T f) = vertAntideriv T f :=
    (isZeroVertMean_vertAntideriv T f).vertOsc_eq
  have hderiv : circleDeriv T (vertAntideriv T f) = vertOsc T f :=
    funext (circleDeriv_vertAntideriv_of_continuous hf)
  have hcd := contDiff_one_lift_vertAntideriv_of_continuous hf
  simpa only [hosc, hderiv] using integral_norm_vertOsc_sq_le_wirtinger hcd

/-- Specialization of `integral_norm_vertAntideriv_sq_le` to period $T = 2$. -/
theorem integral_norm_vertAntideriv_two_sq_le
    {f : AddCircle (2 : ℝ) → E} (hf : Continuous f) :
    ∫ z : AddCircle (2 : ℝ), ‖vertAntideriv (2 : ℝ) f z‖ ^ 2 ≤
      (1 / Real.pi ^ 2) * ∫ z : AddCircle (2 : ℝ), ‖vertOsc (2 : ℝ) f z‖ ^ 2 := by
  have h := integral_norm_vertAntideriv_sq_le hf
  have hc : ((2 : ℝ) / (2 * Real.pi)) ^ 2 = 1 / Real.pi ^ 2 := by field_simp
  rwa [hc] at h

end AntiderivHilbert

/-! ### 6. Sharpness and non-vacuity witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First periodic cosine mode $z \mapsto \cos(2\pi z / T)\, e_0$ on `AddCircle T`. -/
def firstPeriodicCosineMode (T : ℝ) (e₀ : E) (z : AddCircle T) : E :=
  (AddCircle.toCircle z : ℂ).re • e₀

/-- Definitional unfolding of `firstPeriodicCosineMode`. -/
theorem firstPeriodicCosineMode_def (T : ℝ) (e₀ : E) :
    firstPeriodicCosineMode T e₀ = fun z ↦ (AddCircle.toCircle z : ℂ).re • e₀ := by rfl

/-- Pointwise evaluation formula for `firstPeriodicCosineMode`. -/
@[simp, grind =]
theorem firstPeriodicCosineMode_apply (T : ℝ) (e₀ : E) (z : AddCircle T) :
    firstPeriodicCosineMode T e₀ z = (AddCircle.toCircle z : ℂ).re • e₀ := by rfl

/-- Evaluation of `firstPeriodicCosineMode` at a real representative $t \in \mathbb{R}$. -/
theorem firstPeriodicCosineMode_coe (T : ℝ) (e₀ : E) (t : ℝ) :
    firstPeriodicCosineMode T e₀ (t : AddCircle T) = Real.cos (2 * Real.pi * t / T) • e₀ := by
  rw [firstPeriodicCosineMode_apply]
  have h := AddCircle.fourier_coe_apply (T := T) (n := (1 : ℤ)) (x := t)
  rw [AddCircle.fourier_one] at h
  rw [show (AddCircle.toCircle (t : AddCircle T) : ℂ) =
      Complex.exp (((2 * Real.pi * t / T : ℝ) : ℂ) * Complex.I) by
    rw [h]; congr 1; push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- First periodic sine mode $z \mapsto \sin(2\pi z / T)\, e_0$ on `AddCircle T`. -/
def firstPeriodicSineMode (T : ℝ) (e₀ : E) (z : AddCircle T) : E :=
  (AddCircle.toCircle z : ℂ).im • e₀

/-- Definitional unfolding of `firstPeriodicSineMode`. -/
theorem firstPeriodicSineMode_def (T : ℝ) (e₀ : E) :
    firstPeriodicSineMode T e₀ = fun z ↦ (AddCircle.toCircle z : ℂ).im • e₀ := by rfl

/-- Pointwise evaluation formula for `firstPeriodicSineMode`. -/
@[simp, grind =]
theorem firstPeriodicSineMode_apply (T : ℝ) (e₀ : E) (z : AddCircle T) :
    firstPeriodicSineMode T e₀ z = (AddCircle.toCircle z : ℂ).im • e₀ := by rfl

/-- Evaluation of `firstPeriodicSineMode` at a real representative $t \in \mathbb{R}$. -/
theorem firstPeriodicSineMode_coe (T : ℝ) (e₀ : E) (t : ℝ) :
    firstPeriodicSineMode T e₀ (t : AddCircle T) = Real.sin (2 * Real.pi * t / T) • e₀ := by
  rw [firstPeriodicSineMode_apply]
  have h := AddCircle.fourier_coe_apply (T := T) (n := (1 : ℤ)) (x := t)
  rw [AddCircle.fourier_one] at h
  rw [show (AddCircle.toCircle (t : AddCircle T) : ℂ) =
      Complex.exp (((2 * Real.pi * t / T : ℝ) : ℂ) * Complex.I) by
    rw [h]; congr 1; push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- Smoothness of the periodic lift of `firstPeriodicCosineMode`. -/
theorem contDiff_lift_firstPeriodicCosineMode (T : ℝ) (e₀ : E) :
    ContDiff ℝ 1 (fun s : ℝ ↦ firstPeriodicCosineMode T e₀ (s : AddCircle T)) := by
  rw [show (fun s : ℝ ↦ firstPeriodicCosineMode T e₀ (s : AddCircle T)) =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * s / T) • e₀ from
    funext (firstPeriodicCosineMode_coe T e₀)]
  exact (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const T)).smul
    contDiff_const

/-- Smoothness of the periodic lift of `firstPeriodicSineMode`. -/
theorem contDiff_lift_firstPeriodicSineMode (T : ℝ) (e₀ : E) :
    ContDiff ℝ 1 (fun s : ℝ ↦ firstPeriodicSineMode T e₀ (s : AddCircle T)) := by
  rw [show (fun s : ℝ ↦ firstPeriodicSineMode T e₀ (s : AddCircle T)) =
      fun s : ℝ ↦ Real.sin (2 * Real.pi * s / T) • e₀ from
    funext (firstPeriodicSineMode_coe T e₀)]
  exact (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const T)).smul
    contDiff_const

private lemma integral_cos_scaled_eq_zero (T : ℝ) (hT0 : T ≠ 0) (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.cos (2 * (n : ℝ) * Real.pi * s / T) =
      (T / (2 * (n : ℝ) * Real.pi)) * Real.sin (2 * (n : ℝ) * Real.pi * t / T) := by
  have hc : (2 * (n : ℝ) * Real.pi / T) ≠ 0 := by positivity
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ (T / (2 * (n : ℝ) * Real.pi)) *
          Real.sin (2 * (n : ℝ) * Real.pi * r / T))
        (Real.cos (2 * (n : ℝ) * Real.pi * s / T)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * (n : ℝ) * Real.pi * r / T)
        (2 * (n : ℝ) * Real.pi / T) s := by
      simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul (2 * (n : ℝ) * Real.pi)).div_const T
    have h2 := ((Real.hasDerivAt_sin (2 * (n : ℝ) * Real.pi * s / T)).comp s h1).const_mul
      (T / (2 * (n : ℝ) * Real.pi))
    refine h2.congr_deriv ?_
    field_simp [hT0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const T)).intervalIntegrable 0 t)]
  simp

private lemma integral_sin_scaled_eq (T : ℝ) (hT0 : T ≠ 0) :
    ∫ s in (0 : ℝ)..T, Real.sin (2 * Real.pi * s / T) = 0 := by
  have hc : (2 * Real.pi / T) ≠ 0 := by positivity
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ -(T / (2 * Real.pi)) * Real.cos (2 * Real.pi * r / T))
        (Real.sin (2 * Real.pi * s / T)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r / T) (2 * Real.pi / T) s := by
      simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul (2 * Real.pi)).div_const T
    have h2 := ((Real.hasDerivAt_cos (2 * Real.pi * s / T)).comp s h1).const_mul
      (-(T / (2 * Real.pi)))
    refine h2.congr_deriv ?_
    field_simp [hT0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const T)).intervalIntegrable 0 T)]
  rw [mul_div_cancel_right₀ _ hT0, Real.cos_two_pi, mul_zero, zero_div, Real.cos_zero, sub_self]

/-- `firstPeriodicCosineMode` has zero periodic vertical mean. -/
@[simp]
theorem vertMean_firstPeriodicCosineMode [CompleteSpace E] (T : ℝ) [hT : Fact (0 < T)] (e₀ : E) :
    vertMean T (firstPeriodicCosineMode T e₀) = 0 := by
  rw [vertMean_eq_inv_smul_intervalIntegral T _ 0, zero_add]
  have heq : (fun s : ℝ ↦ firstPeriodicCosineMode T e₀ (s : AddCircle T)) =
      fun s ↦ Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi * s / T) • e₀ := funext fun s ↦ by
    simpa using firstPeriodicCosineMode_coe T e₀ s
  rw [heq, intervalIntegral.integral_smul_const,
    integral_cos_scaled_eq_zero T hT.out.ne' 1 one_ne_zero T]
  have hsin : Real.sin (2 * ((1 : ℕ) : ℝ) * Real.pi * T / T) = 0 := by
    rw [Nat.cast_one, mul_one, mul_div_cancel_right₀ _ hT.out.ne', Real.sin_two_pi]
  rw [hsin, mul_zero, zero_smul, smul_zero]

/-- `firstPeriodicSineMode` has zero periodic vertical mean. -/
@[simp]
theorem vertMean_firstPeriodicSineMode [CompleteSpace E] (T : ℝ) [hT : Fact (0 < T)] (e₀ : E) :
    vertMean T (firstPeriodicSineMode T e₀) = 0 := by
  rw [vertMean_eq_inv_smul_intervalIntegral T _ 0, zero_add]
  have heq : (fun s : ℝ ↦ firstPeriodicSineMode T e₀ (s : AddCircle T)) =
      fun s ↦ Real.sin (2 * Real.pi * s / T) • e₀ := funext (firstPeriodicSineMode_coe T e₀)
  rw [heq, intervalIntegral.integral_smul_const, integral_sin_scaled_eq T hT.out.ne',
    zero_smul, smul_zero]

/-- Exact circle derivative of `firstPeriodicCosineMode`:
$\partial_z (\cos(2\pi z / T)\, e_0) = -\frac{2\pi}{T} \sin(2\pi z / T)\, e_0$. -/
theorem circleDeriv_firstPeriodicCosineMode (T : ℝ) (e₀ : E)
    (z : AddCircle T) :
    circleDeriv T (firstPeriodicCosineMode T e₀) z =
      -(2 * Real.pi / T) • firstPeriodicSineMode T e₀ z := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [circleDeriv_coe, firstPeriodicSineMode_coe]
  have heq : (fun s : ℝ ↦ firstPeriodicCosineMode T e₀ (s : AddCircle T)) =
      fun s ↦ Real.cos (2 * Real.pi * s / T) • e₀ := funext (firstPeriodicCosineMode_coe T e₀)
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s / T) (2 * Real.pi / T) t := by
    simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const T
  have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s / T) • e₀)
      ((-(2 * Real.pi / T) * Real.sin (2 * Real.pi * t / T)) • e₀) t := by
    simpa [mul_comm, neg_mul] using
      ((Real.hasDerivAt_cos (2 * Real.pi * t / T)).comp t h1).smul_const e₀
  rw [hd.deriv, smul_smul]

/-- Explicit evaluation of `vertAntideriv T` on `firstPeriodicCosineMode`:
$\widetilde{\widetilde{Z}} = \frac{T}{2\pi} \sin(2\pi z / T)\, e_0$. -/
theorem vertAntideriv_firstPeriodicCosineMode [CompleteSpace E] (T : ℝ) [hT : Fact (0 < T)]
    (e₀ : E) (z : AddCircle T) :
    vertAntideriv T (firstPeriodicCosineMode T e₀) z =
      (T / (2 * Real.pi)) • firstPeriodicSineMode T e₀ z := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hf_cont : Continuous (firstPeriodicCosineMode T e₀) :=
    continuous_of_continuous_lift (contDiff_lift_firstPeriodicCosineMode T e₀).continuous
  have hf_int : Integrable (firstPeriodicCosineMode T e₀) :=
    integrable_of_continuous_circle hf_cont
  have hraw : ∀ r : ℝ, rawVertPrimitive T (firstPeriodicCosineMode T e₀) r =
      (T / (2 * Real.pi)) • firstPeriodicSineMode T e₀ (r : AddCircle T) := fun r ↦ by
    rw [rawVertPrimitive_apply, firstPeriodicSineMode_coe]
    have hosc : vertOsc T (firstPeriodicCosineMode T e₀) = firstPeriodicCosineMode T e₀ := by
      ext ζ
      rw [vertOsc_apply, vertMean_firstPeriodicCosineMode, sub_zero]
    rw [hosc]
    have heq : (fun s : ℝ ↦ firstPeriodicCosineMode T e₀ (s : AddCircle T)) =
        fun s ↦ Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi * s / T) • e₀ := funext fun s ↦ by
      simpa using firstPeriodicCosineMode_coe T e₀ s
    rw [heq, intervalIntegral.integral_smul_const,
      integral_cos_scaled_eq_zero T hT.out.ne' 1 one_ne_zero r, smul_smul]
    simp only [Nat.cast_one, mul_one]
  have hlift : AddCircle.liftIco T 0 (rawVertPrimitive T (firstPeriodicCosineMode T e₀)) =
      fun ζ ↦ (T / (2 * Real.pi)) • firstPeriodicSineMode T e₀ ζ := by
    ext ζ
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    rw [liftIco_coe_eq_of_periodic (periodic_rawVertPrimitive hf_int) r, hraw r]
  rw [vertAntideriv_apply, hlift, vertOsc_apply,
    show (fun ζ ↦ (T / (2 * Real.pi)) • firstPeriodicSineMode T e₀ ζ) =
      (T / (2 * Real.pi)) • firstPeriodicSineMode T e₀ from rfl,
    vertMean_smul, vertMean_firstPeriodicSineMode, smul_zero, sub_zero]

end Witnesses

/-- **Sharpness and non-vacuity of the periodic Wirtinger–Poincaré inequality**:
for any $e_0 \in E$, `firstPeriodicCosineMode T e₀` attains exact equality with constant
$(T / (2\pi))^2$, and when $e_0 \ne 0$, the oscillation $L^2$ norm squared equals
$(T / 2) \|e_0\|^2 > 0$. -/
theorem integral_norm_vertOsc_firstPeriodicCosineMode_sq_eq_wirtinger
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℝ) [hT : Fact (0 < T)] {e₀ : E} (he₀ : e₀ ≠ 0) :
    ∫ z : AddCircle T, ‖vertOsc T (firstPeriodicCosineMode T e₀) z‖ ^ 2 =
      (T / (2 * Real.pi)) ^ 2 *
        ∫ z : AddCircle T, ‖circleDeriv T (firstPeriodicCosineMode T e₀) z‖ ^ 2 ∧
    0 < ∫ z : AddCircle T, ‖vertOsc T (firstPeriodicCosineMode T e₀) z‖ ^ 2 := by
  have hosc : ∀ z : AddCircle T,
      vertOsc T (firstPeriodicCosineMode T e₀) z = firstPeriodicCosineMode T e₀ z := fun z ↦ by
    rw [vertOsc_apply, vertMean_firstPeriodicCosineMode, sub_zero]
  have hcos4 : ∫ s in (0 : ℝ)..T, Real.cos (4 * Real.pi * s / T) = 0 := by
    have heq : (fun s : ℝ ↦ Real.cos (4 * Real.pi * s / T)) =
        fun s ↦ Real.cos (2 * ((2 : ℕ) : ℝ) * Real.pi * s / T) := funext fun s ↦ by
      congr 1; push_cast; ring
    rw [heq, integral_cos_scaled_eq_zero T hT.out.ne' 2 (by norm_num) T]
    have hsin : Real.sin (2 * ((2 : ℕ) : ℝ) * Real.pi * T / T) = 0 := by
      rw [show (2 * ((2 : ℕ) : ℝ) * Real.pi * T / T : ℝ) = ((4 : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp [hT.out.ne']; norm_num]
      exact Real.sin_int_mul_pi 4
    rw [hsin, mul_zero]
  have hlhs : ∫ z : AddCircle T, ‖vertOsc T (firstPeriodicCosineMode T e₀) z‖ ^ 2 =
      (T / 2) * ‖e₀‖ ^ 2 := by
    simp_rw [hosc]
    rw [← AddCircle.intervalIntegral_preimage T 0, zero_add]
    have heq : (fun s : ℝ ↦ ‖firstPeriodicCosineMode T e₀ (s : AddCircle T)‖ ^ 2) =
        fun s ↦ ((1 / 2 : ℝ) + Real.cos (4 * Real.pi * s / T) / 2) * ‖e₀‖ ^ 2 := funext fun s ↦ by
      rw [firstPeriodicCosineMode_coe, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq := Real.cos_sq (2 * Real.pi * s / T)
      rw [show 2 * (2 * Real.pi * s / T) = 4 * Real.pi * s / T by ring] at hsq
      rw [hsq]
    have hcos_ii : IntervalIntegrable
        (fun s : ℝ ↦ Real.cos (4 * Real.pi * s / T) / 2) volume 0 T :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.cos (4 * Real.pi * s / T) / 2).intervalIntegrable
        0 T
    rw [heq, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const hcos_ii,
      intervalIntegral.integral_div 2 (fun s ↦ Real.cos (4 * Real.pi * s / T)), hcos4, zero_div,
      add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hrhs : ∫ z : AddCircle T, ‖circleDeriv T (firstPeriodicCosineMode T e₀) z‖ ^ 2 =
      (2 * Real.pi / T) ^ 2 * ((T / 2) * ‖e₀‖ ^ 2) := by
    rw [← AddCircle.intervalIntegral_preimage T 0, zero_add]
    have heq : (fun s : ℝ ↦ ‖circleDeriv T (firstPeriodicCosineMode T e₀) (s : AddCircle T)‖ ^ 2) =
        fun s ↦ (2 * Real.pi / T) ^ 2 *
          (((1 / 2 : ℝ) - Real.cos (4 * Real.pi * s / T) / 2) * ‖e₀‖ ^ 2) := funext fun s ↦ by
      rw [circleDeriv_firstPeriodicCosineMode, firstPeriodicSineMode_coe, smul_smul, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, neg_sq]
      have hsin_sq : Real.sin (2 * Real.pi * s / T) ^ 2 =
          1 / 2 - Real.cos (4 * Real.pi * s / T) / 2 := by
        have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * s / T)
        have hcs := Real.cos_sq (2 * Real.pi * s / T)
        rw [show 2 * (2 * Real.pi * s / T) = 4 * Real.pi * s / T by ring] at hcs
        linarith
      rw [hsin_sq]
      ring
    have hcos_ii : IntervalIntegrable
        (fun s : ℝ ↦ Real.cos (4 * Real.pi * s / T) / 2) volume 0 T :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.cos (4 * Real.pi * s / T) / 2).intervalIntegrable
        0 T
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hcos_ii,
      intervalIntegral.integral_div 2 (fun s ↦ Real.cos (4 * Real.pi * s / T)), hcos4, zero_div,
      sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hlhs, hrhs]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hTne : T ≠ 0 := hT.out.ne'
  have hnorm : 0 < ‖e₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr he₀) 2
  exact ⟨by field_simp, mul_pos (half_pos hT.out) hnorm⟩

end VerticalOscillation

end
