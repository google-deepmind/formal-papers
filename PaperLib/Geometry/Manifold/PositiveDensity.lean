module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff

/-!
# Spaces of Positive and Probability Densities on Oriented Smooth Manifolds

Infinite-dimensional differential-geometric carriers of smooth positive densities
$\mathrm{Dens}_+(M)$ and smooth probability densities $\mathrm{Prob}(M)$ on an oriented smooth
manifold $(M, o)$, built on `TauCeti.SmoothForm` and `TauCeti.integralTopForm`:

1. **Smooth nonlinear operations on positive functions**: real powers `Manifold.smoothRpow`,
   logarithms `Manifold.smoothLog`, and exponentials `Manifold.smoothExp` on `C^∞⟮I, M; ℝ⟯`,
   together with pointwise evaluation and algebraic/inversion laws.
2. **Positive densities, probability densities, and probability tangent spaces**: positivity
   `Manifold.IsPositiveTopForm` of smooth top forms, the cone `Manifold.PositiveDensity`, the
   unit-integral slice `Manifold.ProbabilityDensity`, normalization
   `Manifold.PositiveDensity.normalize`, and the zero-integral tangent subspace
   `Manifold.IsProbTangent` / `Manifold.probTangentSubmodule`.
3. **Top-form integral calculus and smooth bump families**: linearity, positivity, uniform
   supremum bounds `Manifold.abs_integralTopForm_funSMulₗ_le`, parametric Leibniz differentiation
   under the integral sign `Manifold.hasDerivAt_integralTopForm_funSMulₗ`, and arbitrarily large
   families of pairwise disjoint positive smooth bump functions
   `Manifold.exists_disjoint_pos_smoothBumps`.
4. **Radon–Nikodym calculus and linear/set-level identifications**: the smooth Radon–Nikodym ratio
   `Manifold.smoothTopFormRatio` (`a / μ ∈ C^∞(M, ℝ)`), uniqueness, linearity, positivity, chain
   and quotient rules, `Manifold.smoothTopFormRatioLinearEquiv`,
   `Manifold.PositiveDensity.equivPosSmoothFun`, and
   `Manifold.ProbabilityDensity.equivPosProbFun`.
5. **Circle density witnesses**: canonical positive density `Manifold.addCirclePosDensity` on
   `AddCircle p` (`p > 0`) and canonical probability density `Manifold.addCircleProbDensity` on
   `AddCircle 1`.

## Main declarations

- `Manifold.smoothRpow`, `Manifold.smoothLog`, `Manifold.smoothExp`.
- `Manifold.IsPositiveTopForm`, `Manifold.PositiveDensity`, `Manifold.ProbabilityDensity`,
  `Manifold.PositiveDensity.normalize`, `Manifold.IsProbTangent`, `Manifold.probTangentSubmodule`.
- `Manifold.integralTopForm_funSMulₗ_add`, `Manifold.integralTopForm_funSMulₗ_smul`,
  `Manifold.integralTopForm_funSMulₗ_sub`, `Manifold.integralTopForm_funSMulₗ_nonneg`,
  `Manifold.integralTopForm_funSMulₗ_pos`, `Manifold.abs_integralTopForm_funSMulₗ_le`,
  `Manifold.hasDerivAt_integralTopForm_funSMulₗ`,
  `Manifold.exists_pos_smoothBump_tsupport_subset`, `Manifold.exists_disjoint_pos_smoothBumps`.
- `Manifold.existsUnique_topForm_scalar`, `Manifold.contMDiff_of_topForm_eq_fun_smul`,
  `Manifold.smoothTopFormRatio`, `Manifold.smoothTopFormRatioLinearEquiv`,
  `Manifold.PositiveDensity.equivPosSmoothFun`, `Manifold.ProbabilityDensity.equivPosProbFun`.
- `Manifold.addCirclePosDensity`, `Manifold.addCircleProbDensity`.

## References

* Martin Bauer, Alice Le Brigant, Cy Maor, *A Riemannian viewpoint on the Amari-Cencov
  $α$-connections and Proudman-Johnson equations*, arXiv:2508.00371 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace Manifold

open TauCeti

/-! ### Smooth nonlinear operations on positive functions -/

section SmoothPositiveFunctions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The real power function `t ↦ t ^ r` is `C^∞` at every strictly positive real `y`. -/
theorem contDiffAt_rpow_const_infty {y : ℝ} (hy : 0 < y) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ r) y :=
  (Real.contDiff_exp.contDiffAt.comp y ((Real.contDiffAt_log.mpr hy.ne').mul
    contDiffAt_const)).congr_of_eventuallyEq <| by
      filter_upwards [lt_mem_nhds hy] with t ht using Real.rpow_def_of_pos ht r

/-- Smooth real power `x ↦ (f x) ^ r` of a strictly positive smooth real-valued function. -/
def smoothRpow (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (f x) ^ r, fun x ↦ (contDiffAt_rpow_const_infty (hf x) r).comp_contMDiffAt
    (f.contMDiff x)⟩

/-- Definitional formula for `smoothRpow`. -/
theorem smoothRpow_def (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r : ℝ) :
    smoothRpow f hf r = ⟨fun x ↦ (f x) ^ r,
      fun x ↦ (contDiffAt_rpow_const_infty (hf x) r).comp_contMDiffAt (f.contMDiff x)⟩ := (rfl)

@[simp, grind =]
theorem smoothRpow_apply (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r : ℝ) (x : M) :
    smoothRpow f hf r x = (f x) ^ r := (rfl)

/-- `smoothRpow` of a positive function is strictly positive everywhere. -/
theorem smoothRpow_pos (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r : ℝ) (x : M) :
    0 < smoothRpow f hf r x := Real.rpow_pos_of_pos (hf x) r

/-- Zeroth smooth power of any positive smooth function equals `1`. -/
@[simp, grind =]
theorem smoothRpow_zero (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    smoothRpow f hf 0 = 1 := by
  ext x; simp

/-- First smooth power of any positive smooth function equals the original function. -/
@[simp, grind =]
theorem smoothRpow_one (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    smoothRpow f hf 1 = f := by
  ext x; simp

/-- Addition of exponents in `smoothRpow` corresponds to pointwise multiplication. -/
theorem smoothRpow_add (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r s : ℝ) :
    smoothRpow f hf (r + s) = smoothRpow f hf r * smoothRpow f hf s := by
  ext x; exact Real.rpow_add (hf x) r s

/-- Iterated `smoothRpow` multiplies the exponents. -/
@[simp, grind =]
theorem smoothRpow_rpow (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r s : ℝ) :
    smoothRpow (smoothRpow f hf r) (smoothRpow_pos f hf r) s = smoothRpow f hf (r * s) := by
  ext x; simp [← Real.rpow_mul (hf x).le]

/-- `smoothRpow` distributes over products of strictly positive smooth functions. -/
theorem smoothRpow_mul (f g : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hfg : ∀ x, 0 < (f * g) x) (r : ℝ) :
    smoothRpow (f * g) hfg r = smoothRpow f hf r * smoothRpow g hg r := by
  ext x; exact Real.mul_rpow (hf x).le (hg x).le

/-- Smooth logarithm `x ↦ Real.log (f x)` of a strictly positive smooth real-valued function. -/
def smoothLog (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.log (f x), fun x ↦
    (Real.contDiffAt_log.mpr (hf x).ne').comp_contMDiffAt (f.contMDiff x)⟩

/-- Definitional formula for `smoothLog`. -/
theorem smoothLog_def (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    smoothLog f hf = ⟨fun x ↦ Real.log (f x), fun x ↦
      (Real.contDiffAt_log.mpr (hf x).ne').comp_contMDiffAt (f.contMDiff x)⟩ := (rfl)

@[simp, grind =]
theorem smoothLog_apply (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (x : M) :
    smoothLog f hf x = Real.log (f x) := (rfl)

/-- Smooth logarithm converts products of positive smooth functions into sums. -/
theorem smoothLog_mul (f g : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hfg : ∀ x, 0 < (f * g) x) :
    smoothLog (f * g) hfg = smoothLog f hf + smoothLog g hg := by
  ext x; exact Real.log_mul (hf x).ne' (hg x).ne'

/-- Smooth logarithm of `smoothRpow` pulls the exponent out as scalar multiplication. -/
@[simp, grind =]
theorem smoothLog_smoothRpow (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r : ℝ) :
    smoothLog (smoothRpow f hf r) (smoothRpow_pos f hf r) = r • smoothLog f hf := by
  ext x; simp [Real.log_rpow (hf x)]

/-- Smooth exponential `x ↦ Real.exp (f x)` of a smooth real-valued function. -/
def smoothExp (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (f x), fun x ↦ Real.contDiff_exp.comp_contMDiffAt (f.contMDiff x)⟩

/-- Definitional formula for `smoothExp`. -/
theorem smoothExp_def (f : C^∞⟮I, M; ℝ⟯) :
    smoothExp f = ⟨fun x ↦ Real.exp (f x),
      fun x ↦ Real.contDiff_exp.comp_contMDiffAt (f.contMDiff x)⟩ := (rfl)

@[simp, grind =]
theorem smoothExp_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    smoothExp f x = Real.exp (f x) := (rfl)

/-- `smoothExp` is strictly positive everywhere. -/
theorem smoothExp_pos (f : C^∞⟮I, M; ℝ⟯) (x : M) : 0 < smoothExp f x := Real.exp_pos (f x)

/-- Smooth exponential of `0` equals `1`. -/
@[simp, grind =]
theorem smoothExp_zero : smoothExp (0 : C^∞⟮I, M; ℝ⟯) = 1 := by
  ext x; simp

/-- Smooth exponential converts sums into products. -/
theorem smoothExp_add (f g : C^∞⟮I, M; ℝ⟯) :
    smoothExp (f + g) = smoothExp f * smoothExp g := by
  ext x; exact Real.exp_add (f x) (g x)

/-- `smoothExp` is left-inverse to `smoothLog` on strictly positive smooth functions. -/
@[simp, grind =]
theorem smoothExp_smoothLog (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    smoothExp (smoothLog f hf) = f := by
  ext x; exact Real.exp_log (hf x)

/-- `smoothLog` is left-inverse to `smoothExp` on all smooth real-valued functions. -/
@[simp, grind =]
theorem smoothLog_smoothExp (f : C^∞⟮I, M; ℝ⟯) :
    smoothLog (smoothExp f) (smoothExp_pos f) = f := by
  ext x; exact Real.log_exp (f x)

/-- Representation of `smoothRpow` via `smoothExp` and `smoothLog`. -/
theorem smoothRpow_eq_smoothExp (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) (r : ℝ) :
    smoothRpow f hf r = smoothExp (r • smoothLog f hf) := by
  ext x; simp [Real.rpow_def_of_pos (hf x), mul_comm]

end SmoothPositiveFunctions

/-! ### Internal function-scalar helpers and unit vectors -/

section FunSMulHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).val x v = f x * μ.val x v := by
  rw [SmoothForm.coe_funSMulₗ, smul_apply, smul_eq_mul]

private lemma funSMulₗ_add_left (f g : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (f + g) μ = SmoothForm.funSMulₗ f μ + SmoothForm.funSMulₗ g μ := by
  ext x v
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, add_apply,
    funSMulₗ_apply, funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_add, Pi.add_apply, add_mul]

private lemma funSMulₗ_smul_left (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (c • f) μ = c • SmoothForm.funSMulₗ f μ := by
  ext x v
  change (SmoothForm.funSMulₗ (c • f) μ).val x v = c * (SmoothForm.funSMulₗ f μ).val x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

end FunSMulHelpers

section UnitVectorHelper

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

private lemma exists_unit_vector [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) :
    ∃ v : E, ‖v‖ = 1 := by
  have hcard : Module.finrank ℝ E = k := by simpa [Fintype.card_fin] using o.card_eq.symm
  let B := Module.finBasisOfFinrankEq ℝ E hcard
  refine ⟨(‖B 0‖)⁻¹ • B 0, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (B.ne_zero 0))]

end UnitVectorHelper

/-! ### Positive densities, probability densities, and tangent spaces -/

section PositiveAndProbabilityDensities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- A smooth top-degree differential form is positive with respect to an orientation `o` if it
evaluates strictly positively on every positively oriented tangent basis at every point of `M`. -/
def IsPositiveTopForm (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : SmoothForm I M ℝ k) : Prop :=
  ∀ (x : M) (b : Module.Basis (Fin k) ℝ (TangentSpace I x)),
    b.orientation = o.orientationAt x → 0 < μ.val x b

/-- Definitional characterization of `IsPositiveTopForm`. -/
theorem isPositiveTopForm_def (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : SmoothForm I M ℝ k) :
    IsPositiveTopForm o μ =
      ∀ (x : M) (b : Module.Basis (Fin k) ℝ (TangentSpace I x)),
        b.orientation = o.orientationAt x → 0 < μ.val x b := (rfl)

@[simp, grind =]
theorem isPositiveTopForm_iff (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : SmoothForm I M ℝ k) :
    IsPositiveTopForm o μ ↔ ∀ (x : M) (b : Module.Basis (Fin k) ℝ (TangentSpace I x)),
      b.orientation = o.orientationAt x → 0 < μ.val x b := Iff.rfl

/-- A positive smooth top form vanishes nowhere on `M` (in positive dimension). -/
theorem IsPositiveTopForm.ne_zero [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) (x : M) : μ.val x ≠ 0 := by
  have hcard : Module.finrank ℝ (TangentSpace I x) = k := by
    simpa [Fintype.card_fin] using o.card_eq.symm
  let b₀ := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hcard
  let b := b₀.adjustToOrientation (o.orientationAt x)
  have hpos : 0 < μ.val x b := hμ x b (b₀.orientation_adjustToOrientation _)
  exact fun hz ↦ lt_irrefl 0 (hz ▸ hpos)

/-- The sum of two positive smooth top forms is positive. -/
theorem IsPositiveTopForm.add {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ ν : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) (hν : IsPositiveTopForm o ν) :
    IsPositiveTopForm o (μ + ν) := fun x b hb ↦ by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, add_apply]
  exact add_pos (hμ x b hb) (hν x b hb)

/-- Scaling a positive smooth top form by a positive real constant preserves positivity. -/
theorem IsPositiveTopForm.smul {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) {c : ℝ} (hc : 0 < c) :
    IsPositiveTopForm o (c • μ) := fun x b hb ↦ by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, smul_apply,
    smul_eq_mul]
  exact mul_pos hc (hμ x b hb)

/-- Multiplying a positive smooth top form by a strictly positive smooth function yields a
positive smooth top form. -/
theorem IsPositiveTopForm.funSMulₗ {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) {f : C^∞⟮I, M; ℝ⟯}
    (hf : ∀ x, 0 < f x) :
    IsPositiveTopForm o (SmoothForm.funSMulₗ f μ) := fun x b hb ↦ by
  rw [funSMulₗ_apply]; exact mul_pos (hf x) (hμ x b hb)

/-- Integrating a nonnegative smooth function against a positive top form yields a nonnegative
real number. -/
theorem integralTopForm_funSMulₗ_nonneg [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) {f : C^∞⟮I, M; ℝ⟯}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ integralTopForm o (SmoothForm.funSMulₗ f μ).val :=
  integralTopForm_nonneg o fun x b hb ↦ by
    rw [funSMulₗ_apply]; exact mul_nonneg (hf x) (hμ x b hb).le

/-- On a compact oriented manifold of positive dimension, integrating a nonnegative smooth
function that is strictly positive at a point against a positive top form yields a strictly
positive integral. -/
theorem integralTopForm_funSMulₗ_pos [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {μ : SmoothForm I M ℝ k}
    (hμ : IsPositiveTopForm o μ) {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x, 0 ≤ f x) {x₀ : M}
    (hx₀ : 0 < f x₀) :
    0 < integralTopForm o (SmoothForm.funSMulₗ f μ).val := by
  have hcard : Module.finrank ℝ (TangentSpace I x₀) = k := by
    simpa [Fintype.card_fin] using o.card_eq.symm
  let b₀ := Module.finBasisOfFinrankEq ℝ (TangentSpace I x₀) hcard
  let b := b₀.adjustToOrientation (o.orientationAt x₀)
  refine TauCeti.integralTopForm_pos o ((SmoothForm.funSMulₗ f μ).isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact (fun x c hc ↦ ?_)
    ⟨x₀, b, b₀.orientation_adjustToOrientation _, ?_⟩
  · rw [funSMulₗ_apply]; exact mul_nonneg (hf x) (hμ x c hc).le
  · rw [funSMulₗ_apply]; exact mul_pos hx₀ (hμ x₀ b (b₀.orientation_adjustToOrientation _))

/-- On a compact nonempty oriented manifold of positive dimension, every positive smooth top form
has strictly positive integral. -/
theorem IsPositiveTopForm.integralTopForm_pos [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {μ : SmoothForm I M ℝ k}
    (hμ : IsPositiveTopForm o μ) : 0 < integralTopForm o μ.val := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have h : SmoothForm.funSMulₗ 1 μ = μ := by
    ext x v; rw [funSMulₗ_apply, ContMDiffMap.coe_one, Pi.one_apply, one_mul]
  rw [← h]; exact integralTopForm_funSMulₗ_pos hμ (fun _ ↦ zero_le_one) (x₀ := x₀) zero_lt_one

/-- A smooth positive density on an oriented manifold `(M, o)`, i.e., an element of
$\mathrm{Dens}_+(M) = \{\mu \in \Omega^k(M) : \mu > 0\}$. -/
@[ext]
structure PositiveDensity (o : TauCeti.Manifold.Orientation I M (Fin k)) where
  /-- The underlying smooth top-degree differential form. -/
  toSmoothForm : SmoothForm I M ℝ k
  /-- Strict positivity on every positively oriented tangent basis. -/
  isPositive : IsPositiveTopForm o toSmoothForm

/-- A smooth probability density on an oriented manifold `(M, o)`, i.e., an element of
$\mathrm{Prob}(M) = \{\mu \in \mathrm{Dens}_+(M) : \int_M \mu = 1\}$. -/
@[ext]
structure ProbabilityDensity (o : TauCeti.Manifold.Orientation I M (Fin k))
    extends PositiveDensity o where
  /-- Normalization to unit total integral. -/
  integral_eq_one : integralTopForm o toSmoothForm.val = 1

/-- Normalizing any smooth positive density on a nonempty compact oriented manifold of positive
dimension by its total integral produces a smooth probability density. -/
def PositiveDensity.normalize [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : PositiveDensity o) :
    ProbabilityDensity o where
  toSmoothForm := (integralTopForm o μ.toSmoothForm.val)⁻¹ • μ.toSmoothForm
  isPositive := μ.isPositive.smul (inv_pos.mpr μ.isPositive.integralTopForm_pos)
  integral_eq_one := by
    rw [SmoothForm.smul_toRoughForm, integralTopForm_smul,
      inv_mul_cancel₀ μ.isPositive.integralTopForm_pos.ne']

/-- Underlying smooth top form of `PositiveDensity.normalize`. -/
@[simp, grind =]
theorem PositiveDensity.toSmoothForm_normalize [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : PositiveDensity o) :
    μ.normalize.toSmoothForm = (integralTopForm o μ.toSmoothForm.val)⁻¹ • μ.toSmoothForm := (rfl)

/-- Normalizing a probability density viewed as a positive density returns it unchanged. -/
@[simp, grind =]
theorem ProbabilityDensity.normalize_toPositiveDensity [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) :
    μ.toPositiveDensity.normalize = μ := by
  ext1
  ext1
  simp [μ.integral_eq_one]

/-- Tangent vector predicate for $\mathrm{Prob}(M)$: smooth top forms with zero total integral. -/
def IsProbTangent (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) : Prop :=
  integralTopForm o a.val = 0

/-- Definitional characterization of `IsProbTangent`. -/
theorem isProbTangent_def (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) :
    IsProbTangent o a = (integralTopForm o a.val = 0) := (rfl)

@[simp, grind =]
theorem isProbTangent_iff (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) :
    IsProbTangent o a ↔ integralTopForm o a.val = 0 := Iff.rfl

/-- The linear subspace $T_\mu\mathrm{Prob}(M) = \{a \in \Omega^k(M) : \int_M a = 0\}$ on a
compact oriented smooth manifold. -/
def probTangentSubmodule [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k)) :
    Submodule ℝ (SmoothForm I M ℝ k) where
  carrier := {a | IsProbTangent o a}
  zero_mem' := integralTopForm_zero o
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq, isProbTangent_iff, SmoothForm.add_toRoughForm,
      integralTopForm_add_of_compactSpace o (a.isSmoothForm.of_le (by simp))
        (b.isSmoothForm.of_le (by simp)), ha, hb, add_zero]
  smul_mem' c {a} ha := by
    rw [mem_ofPred_eq, isProbTangent_iff]
    change integralTopForm o (c • a.val) = 0
    rw [integralTopForm_smul, ha, mul_zero]

@[simp, grind =]
theorem mem_probTangentSubmodule [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (a : SmoothForm I M ℝ k) :
    a ∈ probTangentSubmodule o ↔ IsProbTangent o a := Iff.rfl

/-! ### Integral linearity, bounds, parametric differentiation, and disjoint smooth bumps -/

/-- Pointwise congruence for top-form integrals of `SmoothForm.funSMulₗ f μ`. -/
theorem integralTopForm_funSMulₗ_congr (o : TauCeti.Manifold.Orientation I M (Fin k))
    {f g : C^∞⟮I, M; ℝ⟯} (μ : SmoothForm I M ℝ k) (h : ∀ x, f x = g x) :
    integralTopForm o (SmoothForm.funSMulₗ f μ).val =
      integralTopForm o (SmoothForm.funSMulₗ g μ).val := by
  rw [ContMDiffMap.ext h]

/-- Additivity of `f ↦ ∫_M f • μ` on a compact oriented manifold. -/
theorem integralTopForm_funSMulₗ_add [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (f g : C^∞⟮I, M; ℝ⟯)
    (μ : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ (f + g) μ).val =
      integralTopForm o (SmoothForm.funSMulₗ f μ).val +
        integralTopForm o (SmoothForm.funSMulₗ g μ).val := by
  rw [funSMulₗ_add_left, SmoothForm.add_toRoughForm]
  exact integralTopForm_add_of_compactSpace o
    ((SmoothForm.funSMulₗ f μ).isSmoothForm.of_le (by simp))
    ((SmoothForm.funSMulₗ g μ).isSmoothForm.of_le (by simp))

/-- Scalar homogeneity of `f ↦ ∫_M f • μ`. -/
theorem integralTopForm_funSMulₗ_smul (o : TauCeti.Manifold.Orientation I M (Fin k))
    (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ (c • f) μ).val =
      c * integralTopForm o (SmoothForm.funSMulₗ f μ).val := by
  rw [funSMulₗ_smul_left]; exact integralTopForm_smul o c _

/-- Linearity of `f ↦ ∫_M f • μ` under subtraction on a compact oriented manifold. -/
theorem integralTopForm_funSMulₗ_sub [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (f g : C^∞⟮I, M; ℝ⟯)
    (μ : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ (f - g) μ).val =
      integralTopForm o (SmoothForm.funSMulₗ f μ).val -
        integralTopForm o (SmoothForm.funSMulₗ g μ).val := by
  rw [sub_eq_add_neg, integralTopForm_funSMulₗ_add, ← neg_one_smul ℝ g,
    integralTopForm_funSMulₗ_smul]
  ring

/-- Uniform supremum bound for top-form integration against a positive density on a compact
oriented manifold: if `|f x| ≤ C` everywhere on `M`, then `|∫_M f • μ| ≤ C * ∫_M μ`. -/
theorem abs_integralTopForm_funSMulₗ_le [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |integralTopForm o (SmoothForm.funSMulₗ f μ.toSmoothForm).val| ≤
      C * integralTopForm o μ.toSmoothForm.val := by
  let cMap : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const C
  have hcInt : integralTopForm o (SmoothForm.funSMulₗ cMap μ.toSmoothForm).val =
      C * integralTopForm o μ.toSmoothForm.val := by
    have h1 : SmoothForm.funSMulₗ cMap μ.toSmoothForm = C • μ.toSmoothForm := by
      ext x v; rw [funSMulₗ_apply]; rfl
    rw [h1]; exact integralTopForm_smul o C μ.toSmoothForm.val
  have h1 := integralTopForm_funSMulₗ_nonneg μ.isPositive (f := cMap + f) fun x ↦ by
    have hfx := (abs_le.mp (hf x)).1; change 0 ≤ C + f x; linarith
  have h2 := integralTopForm_funSMulₗ_nonneg μ.isPositive (f := cMap - f) fun x ↦ by
    have hfx := (abs_le.mp (hf x)).2; change 0 ≤ C - f x; linarith
  rw [integralTopForm_funSMulₗ_add, hcInt] at h1
  rw [integralTopForm_funSMulₗ_sub, hcInt] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Parametric Leibniz differentiation under the top-form integral on a compact oriented manifold:
if `t ↦ F t x` has derivative `F' t x` on a neighborhood `U` of `t₀` and `(t, x) ↦ F' t x` is
jointly continuous on `U × M`, then `t ↦ ∫_M (F t) • μ` has derivative `∫_M (F' t₀) • μ` at
`t₀`. -/
theorem hasDerivAt_integralTopForm_funSMulₗ [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    {F F' : ℝ → C^∞⟮I, M; ℝ⟯} {U : Set ℝ} {t₀ : ℝ} (hU : U ∈ 𝓝 t₀)
    (hderiv : ∀ t ∈ U, ∀ x, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hcont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t) μ.toSmoothForm).val)
      (integralTopForm o (SmoothForm.funSMulₗ (F' t₀) μ.toSmoothForm).val) t₀ := by
  set V := integralTopForm o μ.toSmoothForm.val
  have hV : 0 ≤ V := integralTopForm_nonneg o fun x c hc ↦ (μ.isPositive x c hc).le
  refine HasDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  set η : ℝ := c / (V + 1)
  have hη : 0 < η := div_pos hc (by linarith)
  have hunif : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set M), |F' t x - F' t₀ x| ≤ η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have hcat : ContinuousAt (fun p : ℝ × M ↦ F' p.1 p.2 - F' t₀ p.2) (t₀, x) :=
      (hcont.continuousAt (prod_mem_nhds hU univ_mem)).sub
        ((map_continuous (F' t₀)).comp continuous_snd).continuousAt
    have hnhds : closedBall (0 : ℝ) η ∈ 𝓝 ((fun p : ℝ × M ↦ F' p.1 p.2 - F' t₀ p.2) (t₀, x)) := by
      simpa using closedBall_mem_nhds (0 : ℝ) hη
    exact (hcat.eventually hnhds).mono fun z hz ↦ by simpa [dist_zero_right] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and hU hunif)
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  have hrem_le (x : M) : |F t x - F t₀ x - (t - t₀) * F' t₀ x| ≤ η * ‖t - t₀‖ := by
    have hd (s : ℝ) (hs : s ∈ ball t₀ δ) :
        HasDerivWithinAt (fun u ↦ F u x - u * F' t₀ x) (F' s x - F' t₀ x) (ball t₀ δ) s := by
      have h1 := (hderiv s (hball (mem_ball.mp hs)).1 x).fun_sub
        ((hasDerivAt_id s).mul_const (F' t₀ x))
      simpa only [id_eq, one_mul] using h1.hasDerivWithinAt
    have hmvt := (convex_ball t₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using (hball (mem_ball.mp hs)).2 x (mem_univ x))
      (mem_ball_self hδ) ht
    have halg : (F t x - t * F' t₀ x) - (F t₀ x - t₀ * F' t₀ x) =
        F t x - F t₀ x - (t - t₀) * F' t₀ x := by ring
    rwa [halg, Real.norm_eq_abs] at hmvt
  let Δ : C^∞⟮I, M; ℝ⟯ := F t - F t₀ - (t - t₀) • F' t₀
  have hlin : integralTopForm o (SmoothForm.funSMulₗ (F t) μ.toSmoothForm).val -
      integralTopForm o (SmoothForm.funSMulₗ (F t₀) μ.toSmoothForm).val -
      (t - t₀) • integralTopForm o (SmoothForm.funSMulₗ (F' t₀) μ.toSmoothForm).val =
      integralTopForm o (SmoothForm.funSMulₗ Δ μ.toSmoothForm).val := by
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_sub,
      integralTopForm_funSMulₗ_smul, smul_eq_mul]
  rw [hlin, Real.norm_eq_abs]
  calc |integralTopForm o (SmoothForm.funSMulₗ Δ μ.toSmoothForm).val|
    _ ≤ (η * ‖t - t₀‖) * V := abs_integralTopForm_funSMulₗ_le o μ Δ hrem_le
    _ = (c * (V / (V + 1))) * ‖t - t₀‖ := by dsimp only [η]; ring
    _ ≤ (c * 1) * ‖t - t₀‖ := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
    _ = c * ‖t - t₀‖ := by ring

/-- Given any open neighborhood `U` of `p` on a Hausdorff boundaryless smooth manifold, there
exists a nonnegative smooth bump function `η` strictly positive at `p` with topological support
contained in `U`. -/
theorem exists_pos_smoothBump_tsupport_subset [BoundarylessManifold I M] [T2Space M]
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ η : C^∞⟮I, M; ℝ⟯, (∀ x, 0 ≤ η x) ∧ 0 < η p ∧ _root_.tsupport (η : M → ℝ) ⊆ U := by
  obtain ⟨b, hb_t, hb_U⟩ := exists_contDiffBump_extChartAt_subset
    (I := I) BoundarylessManifold.isInteriorPoint (hU.mem_nhds hp)
  have hbt : _root_.tsupport (b : E → ℝ) ⊆ (extChartAt I p).target :=
    b.tsupport_eq.trans_subset hb_t
  obtain ⟨u, hu_smooth, _, hu_supp, hu_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (n := ∞) b.contDiff
      b.hasCompactSupport hbt
  refine ⟨⟨u, hu_smooth⟩, fun x ↦ ?_, ?_, hu_supp.trans (by rwa [b.tsupport_eq])⟩
  · by_cases hx : x ∈ _root_.tsupport u
    · obtain ⟨y, hy, rfl⟩ := hu_supp hx
      change 0 ≤ u ((extChartAt I p).symm y); rw [hu_eq y (hbt hy)]; exact b.nonneg
    · change 0 ≤ u x; rw [image_eq_zero_of_notMem_tsupport hx]
  · change 0 < u p
    rw [← (extChartAt I p).left_inv (mem_extChartAt_source p), hu_eq _ (mem_extChartAt_target p),
      b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    exact zero_lt_one

/-- On any nonempty Hausdorff boundaryless oriented manifold of positive dimension, for every
`n : ℕ` there exist `n` nonnegative smooth functions with pairwise disjoint supports that are each
strictly positive somewhere on `M`. -/
theorem exists_disjoint_pos_smoothBumps [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (n : ℕ) :
    ∃ η : Fin n → C^∞⟮I, M; ℝ⟯,
      (∀ i x, 0 ≤ η i x) ∧ (∀ i, ∃ x, 0 < η i x) ∧
        Pairwise (fun i j ↦ ∀ x, η i x * η j x = 0) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  set e := extChartAt I x₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.1
      ((I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint) :
      e.target ∈ 𝓝 (e x₀))
  obtain ⟨v, hv_norm⟩ := exists_unit_vector o
  let δ : ℝ := r / (4 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have h3δ : 0 < 3 * δ := by positivity
  let c : Fin n → E := fun i ↦ e x₀ + ((i : ℕ) : ℝ) • (3 * δ) • v
  have hc_ball (i : Fin n) : ball (c i) δ ⊆ e.target := by
    refine Subset.trans (fun y hy ↦ ?_) hr_sub
    rw [mem_ball] at hy ⊢
    have hi_mul : ((i : ℕ) : ℝ) * (3 * δ) ≤ (n : ℝ) * (3 * δ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) h3δ.le
    have hci : dist (c i) (e x₀) = ((i : ℕ) : ℝ) * (3 * δ) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h3δ.le, hv_norm, mul_one]
    have h4 : 4 * ((n : ℝ) + 1) * δ = r := by dsimp only [δ]; field_simp
    exact (dist_triangle y (c i) (e x₀)).trans_lt (by linarith)
  let U : Fin n → Set M := fun i ↦ e.source ∩ e ⁻¹' ball (c i) δ
  have hp_mem (i : Fin n) : e.symm (c i) ∈ U i := by
    have hct : c i ∈ e.target := hc_ball i (mem_ball_self hδ)
    exact ⟨e.map_target hct, by rw [mem_preimage, e.right_inv hct]; exact mem_ball_self hδ⟩
  choose η hη_nn hη_pos hη_supp using fun i ↦ exists_pos_smoothBump_tsupport_subset (I := I)
    (isOpen_extChartAt_preimage' x₀ isOpen_ball) (hp_mem i)
  refine ⟨η, hη_nn, fun i ↦ ⟨e.symm (c i), hη_pos i⟩, fun i j hij x ↦ ?_⟩
  by_contra hmul
  rcases mul_ne_zero_iff.mp hmul with ⟨hxi, hxj⟩
  have hUi : x ∈ U i := hη_supp i (subset_tsupport _ hxi)
  have hUj : x ∈ U j := hη_supp j (subset_tsupport _ hxj)
  have hd_lt : dist (c i) (c j) < 2 * δ := by
    have htri := dist_triangle (c i) (e x) (c j)
    rw [dist_comm (c i) (e x)] at htri
    linarith [mem_ball.mp hUi.2, mem_ball.mp hUj.2]
  have hij_abs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (hlt : (i : ℕ) + 1 ≤ j)
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (hgt : (j : ℕ) + 1 ≤ i)
      rw [abs_of_pos (by linarith)]; linarith
  have hd_ge : 3 * δ ≤ dist (c i) (c j) := by
    have hsub : c i - c j = (((i : ℝ) - (j : ℝ)) * (3 * δ)) • v := by
      dsimp only [c]; rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h3δ, hv_norm,
      mul_one]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hij_abs h3δ.le
  linarith

/-! ### Radon–Nikodym ratio of smooth top forms -/

/-- At each point of an oriented `k`-dimensional manifold, any top form `a` is a unique scalar
multiple of a positive top form `μ`. -/
theorem existsUnique_topForm_scalar [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) (x : M) :
    ∃! c : ℝ, a.val x = c • μ.toSmoothForm.val x := by
  have hcard : Module.finrank ℝ (TangentSpace I x) = k := by
    simpa [Fintype.card_fin] using o.card_eq.symm
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hcard
  have hbne : μ.toSmoothForm.val x b ≠ 0 :=
    ((μ.toSmoothForm.val x).map_basis_ne_zero_iff b).mpr (μ.isPositive.ne_zero x)
  refine ⟨a.val x b / μ.toSmoothForm.val x b, ?_, fun c hc ↦ ?_⟩
  · ext v
    have ha := ContinuousAlternatingMap.apply_eq_det_mul (a.val x) b v
    have hμ := ContinuousAlternatingMap.apply_eq_det_mul (μ.toSmoothForm.val x) b v
    simp only [smul_apply, smul_eq_mul, ha, hμ]; field_simp [hbne]
  · have hev := DFunLike.congr_fun hc (b : Fin k → _)
    simp only [smul_apply, smul_eq_mul] at hev
    exact eq_div_of_mul_eq hbne hev.symm

/-- A pointwise scalar ratio of two smooth top forms with positive denominator is smooth. -/
theorem contMDiff_of_topForm_eq_fun_smul [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    {a μ : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) {f : M → ℝ}
    (hf : ∀ x, a.val x = f x • μ.val x) : ContMDiff I 𝓘(ℝ) ∞ f := by
  intro x
  have hcard : Module.finrank ℝ E = k := by simpa [Fintype.card_fin] using o.card_eq.symm
  let B := Module.finBasisOfFinrankEq ℝ E hcard
  let e := trivializationAt E (TangentSpace I) x
  have heval (γ : SmoothForm I M ℝ k) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ γ.val y (e.symmL ℝ y ∘ B)) x :=
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp γ.isSmoothForm) x B
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hne : μ.val x (e.symmL ℝ x ∘ B) ≠ 0 := by
    have hframe : e.symmL ℝ x ∘ B = (e.basisAt B hx : Fin k → TangentSpace I x) := by
      ext i; simp [Trivialization.basisAt, e.symmL_apply hx]
    rw [hframe]; exact ((μ.val x).map_basis_ne_zero_iff (e.basisAt B hx)).mpr (hμ.ne_zero x)
  refine ((heval a).div₀ (heval μ) hne).congr_of_eventuallyEq ?_
  filter_upwards [(heval μ).continuousAt.eventually_ne hne] with y hy
  simp only [Pi.div_apply, hf y, smul_apply, smul_eq_mul]
  exact (mul_div_cancel_right₀ (f y) hy).symm

/-- The smooth Radon–Nikodym derivative `a / μ ∈ C^∞(M, ℝ)` of a smooth top form `a` with respect
to a positive smooth density `μ`, characterized uniquely by `(a / μ) • μ = a`. -/
def smoothTopFormRatio [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (existsUnique_topForm_scalar o a μ x).exists.choose,
    contMDiff_of_topForm_eq_fun_smul o μ.isPositive
      (fun x ↦ (existsUnique_topForm_scalar o a μ x).exists.choose_spec)⟩

@[simp, grind =]
theorem funSMulₗ_smoothTopFormRatio [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    SmoothForm.funSMulₗ (smoothTopFormRatio o a μ) μ.toSmoothForm = a := by
  ext x v; rw [funSMulₗ_apply]
  have hv := DFunLike.congr_fun (existsUnique_topForm_scalar o a μ x).exists.choose_spec v
  simpa [smoothTopFormRatio, smul_apply, smul_eq_mul] using hv.symm

/-- Pointwise evaluation of `a` in terms of `smoothTopFormRatio o a μ`. -/
theorem smoothTopFormRatio_smul_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) (x : M) :
    smoothTopFormRatio o a μ x • μ.toSmoothForm.val x = a.val x := by
  ext v
  have h := congrArg (fun γ : SmoothForm I M ℝ k ↦ γ.val x v) (funSMulₗ_smoothTopFormRatio o a μ)
  rw [funSMulₗ_apply] at h
  simpa [smul_apply, smul_eq_mul] using h

/-- Uniqueness characterization of `smoothTopFormRatio`: if `f • μ = a`, then `a / μ = f`. -/
theorem smoothTopFormRatio_eq_of_funSMulₗ [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {a : SmoothForm I M ℝ k} {μ : PositiveDensity o} {f : C^∞⟮I, M; ℝ⟯}
    (hf : SmoothForm.funSMulₗ f μ.toSmoothForm = a) :
    smoothTopFormRatio o a μ = f := by
  ext x
  have h1 : a.val x = smoothTopFormRatio o a μ x • μ.toSmoothForm.val x :=
    (smoothTopFormRatio_smul_apply o a μ x).symm
  have h2 : a.val x = f x • μ.toSmoothForm.val x := by
    ext v
    have hv := congrArg (fun γ : SmoothForm I M ℝ k ↦ γ.val x v) hf
    rw [funSMulₗ_apply] at hv
    simpa [smul_apply, smul_eq_mul] using hv.symm
  exact smul_left_injective ℝ (μ.isPositive.ne_zero x) (h1.symm.trans h2)

@[simp, grind =]
theorem smoothTopFormRatio_funSMulₗ [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (f : C^∞⟮I, M; ℝ⟯) (μ : PositiveDensity o) :
    smoothTopFormRatio o (SmoothForm.funSMulₗ f μ.toSmoothForm) μ = f :=
  smoothTopFormRatio_eq_of_funSMulₗ o rfl

/-- Smooth-function linearity of `smoothTopFormRatio`: `(f • a) / μ = f * (a / μ)`. -/
theorem smoothTopFormRatio_funSMulₗ_left [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (f : C^∞⟮I, M; ℝ⟯)
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    smoothTopFormRatio o (SmoothForm.funSMulₗ f a) μ = f * smoothTopFormRatio o a μ := by
  refine smoothTopFormRatio_eq_of_funSMulₗ o ?_
  ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
  have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o a μ x) v
  simp only [smul_apply, smul_eq_mul] at ha
  rw [ha]

@[simp, grind =]
theorem smoothTopFormRatio_self [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) : smoothTopFormRatio o μ.toSmoothForm μ = 1 := by
  refine smoothTopFormRatio_eq_of_funSMulₗ o ?_
  ext x v; rw [funSMulₗ_apply, ContMDiffMap.coe_one, Pi.one_apply, one_mul]

@[simp, grind =]
theorem smoothTopFormRatio_zero [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) : smoothTopFormRatio o 0 μ = 0 := by
  refine smoothTopFormRatio_eq_of_funSMulₗ o ?_
  ext x v; rw [funSMulₗ_apply, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul]; rfl

@[simp, grind =]
theorem smoothTopFormRatio_add [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    smoothTopFormRatio o (a + b) μ = smoothTopFormRatio o a μ + smoothTopFormRatio o b μ := by
  refine smoothTopFormRatio_eq_of_funSMulₗ o ?_
  rw [funSMulₗ_add_left, funSMulₗ_smoothTopFormRatio, funSMulₗ_smoothTopFormRatio]

@[simp, grind =]
theorem smoothTopFormRatio_smul [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (c : ℝ) (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    smoothTopFormRatio o (c • a) μ = c • smoothTopFormRatio o a μ := by
  refine smoothTopFormRatio_eq_of_funSMulₗ o ?_
  rw [funSMulₗ_smul_left, funSMulₗ_smoothTopFormRatio]

@[simp, grind =]
theorem smoothTopFormRatio_neg [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    smoothTopFormRatio o (-a) μ = -smoothTopFormRatio o a μ := by
  rw [← neg_one_smul ℝ a, smoothTopFormRatio_smul, neg_one_smul]

@[simp, grind =]
theorem smoothTopFormRatio_sub [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    smoothTopFormRatio o (a - b) μ = smoothTopFormRatio o a μ - smoothTopFormRatio o b μ := by
  rw [sub_eq_add_neg, smoothTopFormRatio_add, smoothTopFormRatio_neg, ← sub_eq_add_neg]

/-- The Radon–Nikodym ratio of two positive densities is strictly positive everywhere. -/
theorem smoothTopFormRatio_pos [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (ν μ : PositiveDensity o) (x : M) : 0 < smoothTopFormRatio o ν.toSmoothForm μ x := by
  have hcard : Module.finrank ℝ (TangentSpace I x) = k := by
    simpa [Fintype.card_fin] using o.card_eq.symm
  let b₀ := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hcard
  let b := b₀.adjustToOrientation (o.orientationAt x)
  have hb : b.orientation = o.orientationAt x := b₀.orientation_adjustToOrientation _
  have hν : 0 < ν.toSmoothForm.val x b := ν.isPositive x b hb
  have heq :=
    DFunLike.congr_fun (smoothTopFormRatio_smul_apply o ν.toSmoothForm μ x) (b : Fin k → _)
  simp only [smul_apply, smul_eq_mul] at heq
  rw [← heq] at hν
  exact (mul_pos_iff_of_pos_right (μ.isPositive x b hb)).mp hν

/-- A smooth top form `a` is positive if and only if its Radon–Nikodym ratio with respect to a
positive density `μ` is everywhere strictly positive. -/
theorem isPositiveTopForm_iff_smoothTopFormRatio_pos [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (a : SmoothForm I M ℝ k)
    (μ : PositiveDensity o) :
    IsPositiveTopForm o a ↔ ∀ x, 0 < smoothTopFormRatio o a μ x := by
  refine ⟨fun ha ↦ smoothTopFormRatio_pos o ⟨a, ha⟩ μ, fun hpos ↦ ?_⟩
  rw [← funSMulₗ_smoothTopFormRatio o a μ]
  exact μ.isPositive.funSMulₗ hpos

/-- Chain rule for Radon–Nikodym ratios: `(a / μ) * (μ / ν) = a / ν`. -/
theorem smoothTopFormRatio_mul_ratio [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ ν : PositiveDensity o) :
    smoothTopFormRatio o a μ * smoothTopFormRatio o μ.toSmoothForm ν =
      smoothTopFormRatio o a ν := by
  refine (smoothTopFormRatio_eq_of_funSMulₗ o ?_).symm
  ext x v
  rw [funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
  have hμν := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o μ.toSmoothForm ν x) v
  have haμ := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o a μ x) v
  simp only [smul_apply, smul_eq_mul] at hμν haμ
  rw [hμν, haμ]

/-- Inversion law for Radon–Nikodym ratios of positive densities: `(ν / μ)(x)⁻¹ = (μ / ν)(x)`. -/
theorem smoothTopFormRatio_inv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ ν : PositiveDensity o) (x : M) :
    (smoothTopFormRatio o ν.toSmoothForm μ x)⁻¹ = smoothTopFormRatio o μ.toSmoothForm ν x := by
  have h := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x)
    (smoothTopFormRatio_mul_ratio o ν.toSmoothForm μ ν)
  rw [smoothTopFormRatio_self, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_one,
    Pi.one_apply] at h
  exact inv_eq_of_mul_eq_one_right h

/-- Pointwise quotient rule: `(a / μ)(x) = (a / λ)(x) / (μ / λ)(x)`. -/
theorem smoothTopFormRatio_eq_div [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ lam : PositiveDensity o) (x : M) :
    smoothTopFormRatio o a μ x =
      smoothTopFormRatio o a lam x / smoothTopFormRatio o μ.toSmoothForm lam x :=
  eq_div_of_mul_eq (smoothTopFormRatio_pos o μ lam x).ne'
    (congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) (smoothTopFormRatio_mul_ratio o a μ lam))

@[simp, grind =]
theorem smoothTopFormRatio_eq_zero_iff [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    smoothTopFormRatio o a μ = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ smoothTopFormRatio_zero o μ⟩
  rw [← funSMulₗ_smoothTopFormRatio o a μ, h]
  ext x v; rw [funSMulₗ_apply, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul]; rfl

/-- Pointwise vanishing of `smoothTopFormRatio o a μ` is equivalent to `a.1 x = 0`. -/
theorem smoothTopFormRatio_apply_eq_zero_iff [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (a : SmoothForm I M ℝ k)
    (μ : PositiveDensity o) (x : M) :
    smoothTopFormRatio o a μ x = 0 ↔ a.val x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← smoothTopFormRatio_smul_apply o a μ x, h, zero_smul]
  · have h1 := smoothTopFormRatio_smul_apply o a μ x
    rw [h] at h1; exact (smul_eq_zero.mp h1).resolve_right (μ.isPositive.ne_zero x)

/-- Real-linear isomorphism $\Omega^k(M) \simeq_{\mathbb{R}} C^\infty(M, \mathbb{R})$ induced by
a background positive density `lam`, sending `a ↦ a / lam` with inverse `f ↦ f • lam`. -/
def smoothTopFormRatioLinearEquiv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) : SmoothForm I M ℝ k ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun a := smoothTopFormRatio o a lam
  map_add' a b := smoothTopFormRatio_add o a b lam
  map_smul' c a := smoothTopFormRatio_smul o c a lam
  invFun f := SmoothForm.funSMulₗ f lam.toSmoothForm
  left_inv a := funSMulₗ_smoothTopFormRatio o a lam
  right_inv f := smoothTopFormRatio_funSMulₗ o f lam

@[simp, grind =]
theorem smoothTopFormRatioLinearEquiv_apply [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    smoothTopFormRatioLinearEquiv o lam a = smoothTopFormRatio o a lam := (rfl)

@[simp, grind =]
theorem smoothTopFormRatioLinearEquiv_symm_apply [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (f : C^∞⟮I, M; ℝ⟯) :
    (smoothTopFormRatioLinearEquiv o lam).symm f = SmoothForm.funSMulₗ f lam.toSmoothForm := (rfl)

/-- Identification of `PositiveDensity o` with strictly positive smooth functions via a background
density `lam`, sending `μ ↦ μ / lam` and `f ↦ f • lam`. -/
def PositiveDensity.equivPosSmoothFun [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (lam : PositiveDensity o) : PositiveDensity o ≃ {f : C^∞⟮I, M; ℝ⟯ // ∀ x, 0 < f x} where
  toFun μ := ⟨smoothTopFormRatio o μ.toSmoothForm lam, smoothTopFormRatio_pos o μ lam⟩
  invFun f := ⟨SmoothForm.funSMulₗ f.val lam.toSmoothForm, lam.isPositive.funSMulₗ f.property⟩
  left_inv μ := PositiveDensity.ext (funSMulₗ_smoothTopFormRatio o μ.toSmoothForm lam)
  right_inv f := Subtype.ext (smoothTopFormRatio_funSMulₗ o f.val lam)

@[simp, grind =]
theorem PositiveDensity.coe_equivPosSmoothFun_apply [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (lam μ : PositiveDensity o) :
    (PositiveDensity.equivPosSmoothFun lam μ : C^∞⟮I, M; ℝ⟯) =
      smoothTopFormRatio o μ.toSmoothForm lam := (rfl)

@[simp, grind =]
theorem PositiveDensity.toSmoothForm_equivPosSmoothFun_symm_apply [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (lam : PositiveDensity o)
    (f : {f : C^∞⟮I, M; ℝ⟯ // ∀ x, 0 < f x}) :
    ((PositiveDensity.equivPosSmoothFun lam).symm f).toSmoothForm =
      SmoothForm.funSMulₗ f.val lam.toSmoothForm := (rfl)

/-- Identification of `ProbabilityDensity o` with strictly positive smooth functions whose
product with `lam` integrates to `1`. -/
def ProbabilityDensity.equivPosProbFun [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (lam : PositiveDensity o) :
    ProbabilityDensity o ≃
      {f : C^∞⟮I, M; ℝ⟯ //
        (∀ x, 0 < f x) ∧ integralTopForm o (SmoothForm.funSMulₗ f lam.toSmoothForm).val = 1} where
  toFun μ := ⟨smoothTopFormRatio o μ.toSmoothForm lam,
    ⟨smoothTopFormRatio_pos o μ.toPositiveDensity lam, by
      rw [funSMulₗ_smoothTopFormRatio]; exact μ.integral_eq_one⟩⟩
  invFun f := ⟨⟨SmoothForm.funSMulₗ f.val lam.toSmoothForm, lam.isPositive.funSMulₗ f.property.1⟩,
    f.property.2⟩
  left_inv μ := ProbabilityDensity.ext (funSMulₗ_smoothTopFormRatio o μ.toSmoothForm lam)
  right_inv f := Subtype.ext (smoothTopFormRatio_funSMulₗ o f.val lam)

@[simp, grind =]
theorem ProbabilityDensity.coe_equivPosProbFun_apply [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (lam : PositiveDensity o)
    (μ : ProbabilityDensity o) :
    (ProbabilityDensity.equivPosProbFun lam μ : C^∞⟮I, M; ℝ⟯) =
      smoothTopFormRatio o μ.toSmoothForm lam := (rfl)

@[simp, grind =]
theorem ProbabilityDensity.toSmoothForm_equivPosProbFun_symm_apply [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (lam : PositiveDensity o)
    (f : {f : C^∞⟮I, M; ℝ⟯ //
      (∀ x, 0 < f x) ∧ integralTopForm o (SmoothForm.funSMulₗ f lam.toSmoothForm).val = 1}) :
    ((ProbabilityDensity.equivPosProbFun lam).symm f).toSmoothForm =
      SmoothForm.funSMulₗ f.val lam.toSmoothForm := (rfl)

end PositiveAndProbabilityDensities

/-! ### Canonical positive and probability densities on the circle -/

section AddCircle

/-- The canonical time one-form `AddCircle.timeForm p` on `AddCircle p` (`p > 0`) is positive
with respect to `AddCircle.orientation p`. -/
theorem isPositiveTopForm_addCircle_timeForm (p : ℝ) [Fact (0 < p)] :
    IsPositiveTopForm (AddCircle.orientation p) (AddCircle.timeForm p) :=
  fun _ b hb ↦ (AddCircle.orientation_eq_orientationAt_orientation_iff p b).mp hb

/-- The canonical positive density on the circle `AddCircle p` (`p > 0`) given by the time
one-form `AddCircle.timeForm p`. -/
def addCirclePosDensity (p : ℝ) [Fact (0 < p)] : PositiveDensity (AddCircle.orientation p) where
  toSmoothForm := AddCircle.timeForm p
  isPositive := isPositiveTopForm_addCircle_timeForm p

/-- Definitional formula for `addCirclePosDensity`. -/
theorem addCirclePosDensity_def (p : ℝ) [Fact (0 < p)] :
    addCirclePosDensity p =
      ⟨AddCircle.timeForm p, isPositiveTopForm_addCircle_timeForm p⟩ := (rfl)

@[simp, grind =]
theorem toSmoothForm_addCirclePosDensity (p : ℝ) [Fact (0 < p)] :
    (addCirclePosDensity p).toSmoothForm = AddCircle.timeForm p := (rfl)

/-- The canonical positive density `addCirclePosDensity p` on `AddCircle p` integrates to the
period `p`. -/
@[grind =]
theorem integralTopForm_addCirclePosDensity (p : ℝ) [Fact (0 < p)] :
    integralTopForm (AddCircle.orientation p) (addCirclePosDensity p).toSmoothForm.val = p := by
  rw [toSmoothForm_addCirclePosDensity]
  exact AddCircle.integralTopForm_timeForm p

/-- The canonical uniform probability density on the unit-period circle `AddCircle (1 : ℝ)`. -/
def addCircleProbDensity : ProbabilityDensity (AddCircle.orientation (1 : ℝ)) where
  toPositiveDensity := addCirclePosDensity (1 : ℝ)
  integral_eq_one := integralTopForm_addCirclePosDensity (1 : ℝ)

/-- Definitional formula for `addCircleProbDensity`. -/
theorem addCircleProbDensity_def :
    addCircleProbDensity =
      ⟨addCirclePosDensity (1 : ℝ), integralTopForm_addCirclePosDensity (1 : ℝ)⟩ := (rfl)

@[simp, grind =]
theorem toPositiveDensity_addCircleProbDensity :
    addCircleProbDensity.toPositiveDensity = addCirclePosDensity (1 : ℝ) := (rfl)

/-- Underlying smooth top form of `addCircleProbDensity`. -/
@[grind =]
theorem toSmoothForm_addCircleProbDensity :
    addCircleProbDensity.toSmoothForm = AddCircle.timeForm (1 : ℝ) := by
  rw [toPositiveDensity_addCircleProbDensity, toSmoothForm_addCirclePosDensity]

end AddCircle

end Manifold
