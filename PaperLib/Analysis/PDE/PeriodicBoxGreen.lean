module

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Periodic Box Vector Calculus and Green's Identities

This module develops coordinatewise box periodicity on `EuclideanSpace ℝ (Fin d)` relative to a
closed axis-aligned rectangular box `euclideanBox a b`, proves the periodic box divergence theorem
via coordinatewise cancellation of opposite face integrals, and derives periodic Green's first and
second identities, zero-mean mass conservation and negative semidefiniteness of the Laplacian `Δ`,
coercivity of the biharmonic operator `biharmonic` (`Δ²`), the discrete three-point Dirichlet
polarization identity, parametric Leibniz differentiation of box integrals and the Dirichlet energy,
and concrete two-dimensional smooth periodic and non-periodic witnesses on `[0, 2π]²`.

## Main declarations

- `PeriodicBoxGreen.IsBoxPeriodic`, `PeriodicBoxGreen.isBoxPeriodic_def`,
  `PeriodicBoxGreen.isBoxPeriodic_iff`: coordinatewise periodicity
  `u (x + (b i - a i) • EuclideanSpace.single i 1) = u x` on `EuclideanSpace ℝ (Fin d)`.
- `PeriodicBoxGreen.IsBoxPeriodic.const`, `PeriodicBoxGreen.IsBoxPeriodic.zero`,
  `PeriodicBoxGreen.IsBoxPeriodic.add`, `PeriodicBoxGreen.IsBoxPeriodic.neg`,
  `PeriodicBoxGreen.IsBoxPeriodic.sub`, `PeriodicBoxGreen.IsBoxPeriodic.smul`,
  `PeriodicBoxGreen.IsBoxPeriodic.smul_field`, `PeriodicBoxGreen.IsBoxPeriodic.mul`,
  `PeriodicBoxGreen.IsBoxPeriodic.inv`, `PeriodicBoxGreen.IsBoxPeriodic.div`,
  `PeriodicBoxGreen.IsBoxPeriodic.inner`, `PeriodicBoxGreen.IsBoxPeriodic.norm`,
  `PeriodicBoxGreen.IsBoxPeriodic.comp`, `PeriodicBoxGreen.IsBoxPeriodic.comp₂`,
  `PeriodicBoxGreen.IsBoxPeriodic.add_single`, `PeriodicBoxGreen.IsBoxPeriodic.add_zsmul_single`,
  `PeriodicBoxGreen.IsBoxPeriodic.add_sum_zsmul_single`,
  `PeriodicBoxGreen.IsBoxPeriodic.exists_mem_euclideanBox_eq`,
  `PeriodicBoxGreen.IsBoxPeriodic.fderiv`,
  `PeriodicBoxGreen.IsBoxPeriodic.partialDeriv`, `PeriodicBoxGreen.IsBoxPeriodic.spatialGrad`,
  `PeriodicBoxGreen.IsBoxPeriodic.spatialDiv`, `PeriodicBoxGreen.IsBoxPeriodic.laplacian`,
  `PeriodicBoxGreen.IsBoxPeriodic.biharmonic`, `PeriodicBoxGreen.isBoxPeriodic_deriv_time`:
  algebraic, compositional, spatial-differential, and temporal-differential closure of
  `IsBoxPeriodic`.
- `PeriodicBoxGreen.twoPiVec`, `PeriodicBoxGreen.volume_real_euclideanBox_zero_twoPiVec_pos`,
  `PeriodicBoxGreen.isBoxPeriodic_sin_mode`, `PeriodicBoxGreen.isBoxPeriodic_cos_mode`,
  `PeriodicBoxGreen.isBoxPeriodic_zero_twoPiVec_sin`,
  `PeriodicBoxGreen.isBoxPeriodic_zero_twoPiVec_cos`: canonical `[0, 2π]ᵈ` corner vector and
  box-periodic trigonometric modes.
- `PeriodicBoxGreen.integral_spatialDiv_euclideanBox_eq_zero_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_spatialDiv_euclideanBox_eq_zero_of_contDiff_isBoxPeriodic`: periodic
  box divergence theorem under minimal interior differentiability and for global `C¹` fields.
- `PeriodicBoxGreen.green_first_identity_euclideanBox_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic`,
  `PeriodicBoxGreen.green_second_identity_euclideanBox_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_laplacian_euclideanBox_eq_zero_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_mul_laplacian_self_euclideanBox_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_mul_laplacian_self_nonpos_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_mul_biharmonic_self_euclideanBox_of_isBoxPeriodic`,
  `PeriodicBoxGreen.integral_mul_biharmonic_self_nonneg_of_isBoxPeriodic`: periodic Green's
  identities, zero-mean Laplacian, Laplacian dissipativity, and biharmonic coercivity.
- `PeriodicBoxGreen.integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic`,
  `PeriodicBoxGreen.hasDerivAt_integral_comp_euclideanBox`,
  `PeriodicBoxGreen.hasDerivAt_integral_mul_euclideanBox`,
  `PeriodicBoxGreen.hasDerivAt_half_integral_norm_spatialGrad_sq_euclideanBox`: three-point
  Dirichlet polarization and parametric Leibniz differentiation of box integrals and Dirichlet
  energy.
- `PeriodicBoxGreen.sinCosMode2D`, `PeriodicBoxGreen.contDiff_sinCosMode2D`,
  `PeriodicBoxGreen.isBoxPeriodic_sinCosMode2D`, `PeriodicBoxGreen.laplacian_sinCosMode2D`,
  `PeriodicBoxGreen.integral_norm_spatialGrad_sinCosMode2D_sq_pos`,
  `PeriodicBoxGreen.exists_contDiff_not_integral_laplacian_euclideanBox_eq_zero`: planar smooth
  mode witness on `[0, 2π]²` and non-periodic polynomial sharpness counterexample.

## References

* Yukun Yue, *Two novel numerical methods for gradient flows: generalizations of the Invariant
  Energy Quadratization method*, arXiv:2306.06586 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBoxGreen

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE Set
  TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### Coordinatewise Box Periodicity and Trigonometric Modes -/

section BoxPeriodic

/-- Coordinatewise periodicity of `u : EuclideanSpace ℝ (Fin d) → F` relative to the rectangular
box `euclideanBox a b`: shifting the `i`-th coordinate by `b i - a i` leaves `u` invariant at every
point `x`. -/
@[expose]
def IsBoxPeriodic {d : ℕ} {F : Type*} (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    u (x + (b i - a i) • EuclideanSpace.single i 1) = u x

theorem isBoxPeriodic_def {d : ℕ} {F : Type*} (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → F) :
    IsBoxPeriodic a b u = ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      u (x + (b i - a i) • EuclideanSpace.single i 1) = u x := rfl

@[simp, grind =]
theorem isBoxPeriodic_iff {d : ℕ} {F : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} :
    IsBoxPeriodic a b u ↔ ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      u (x + (b i - a i) • EuclideanSpace.single i 1) = u x := Iff.rfl

/-- Translation invariance along one rectangular coordinate period `(b i - a i) e_i`. -/
theorem IsBoxPeriodic.add_single {d : ℕ} {F : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    u (x + (b i - a i) • EuclideanSpace.single i 1) = u x :=
  hu i x

/-- Translation invariance along an integer multiple of one coordinate period. -/
theorem IsBoxPeriodic.add_zsmul_single {d : ℕ} {F : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (i : Fin d) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u (x + k • ((b i - a i) • EuclideanSpace.single i 1)) = u x :=
  Function.Periodic.zsmul (hu i) k x

/-- Translation invariance along a rectangular coordinate integer lattice shift. -/
theorem IsBoxPeriodic.add_sum_zsmul_single {d : ℕ} {F : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u (x + ∑ i : Fin d, k i • ((b i - a i) • EuclideanSpace.single i 1)) = u x := by
  have hS : ∀ s : Finset (Fin d),
      u (x + ∑ i ∈ s, k i • ((b i - a i) • EuclideanSpace.single i 1)) = u x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.sum_insert hc, ← add_assoc, add_right_comm, hu.add_zsmul_single, ih]
  exact hS Finset.univ

/-- Every point of `EuclideanSpace ℝ (Fin d)` has a box-periodic representative inside
`euclideanBox a b` whenever `∀ i, a i < b i`. -/
theorem IsBoxPeriodic.exists_mem_euclideanBox_eq {d : ℕ} {F : Type*}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ euclideanBox a b, u y = u x := by
  let k : Fin d → ℤ := fun i ↦ ⌊(x i - a i) / (b i - a i)⌋
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ x i - (k i : ℝ) * (b i - a i)
  refine ⟨y, ?_, ?_⟩
  · rw [mem_euclideanBox_iff]
    intro i
    have hi : 0 < b i - a i := sub_pos.mpr (hab i)
    have hfl : (k i : ℝ) ≤ (x i - a i) / (b i - a i) := Int.floor_le _
    have hlt : (x i - a i) / (b i - a i) < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k i : ℝ) * (b i - a i) ≤ x i - a i := (le_div_iff₀ hi).mp hfl
    have h2 : x i - a i < ((k i : ℝ) + 1) * (b i - a i) := (div_lt_iff₀ hi).mp hlt
    exact ⟨by linarith, by linarith⟩
  · have hx : x = y + ∑ i : Fin d, k i • ((b i - a i) • EuclideanSpace.single i 1) := by
      ext j
      simp only [y, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        zsmul_eq_mul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    conv_rhs => rw [hx]
    exact (hu.add_sum_zsmul_single k y).symm

/-- Every constant function on `EuclideanSpace ℝ (Fin d)` is box-periodic relative to `(a, b)`. -/
theorem IsBoxPeriodic.const {d : ℕ} {F : Type*} (a b : EuclideanSpace ℝ (Fin d)) (c : F) :
    IsBoxPeriodic a b (fun _ ↦ c) := fun _ _ ↦ rfl

/-- The zero function on `EuclideanSpace ℝ (Fin d)` is box-periodic relative to `(a, b)`. -/
theorem IsBoxPeriodic.zero {d : ℕ} {F : Type*} [Zero F] (a b : EuclideanSpace ℝ (Fin d)) :
    IsBoxPeriodic a b (0 : EuclideanSpace ℝ (Fin d) → F) := fun _ _ ↦ rfl

/-- Pointwise sum of two box-periodic functions is box-periodic. -/
theorem IsBoxPeriodic.add {d : ℕ} {F : Type*} [Add F] {a b : EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (hv : IsBoxPeriodic a b v) :
    IsBoxPeriodic a b (fun x ↦ u x + v x) :=
  fun i x ↦ congrArg₂ (· + ·) (hu i x) (hv i x)

/-- Pointwise negation of a box-periodic function is box-periodic. -/
theorem IsBoxPeriodic.neg {d : ℕ} {F : Type*} [Neg F] {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) :
    IsBoxPeriodic a b (fun x ↦ -u x) :=
  fun i x ↦ congrArg Neg.neg (hu i x)

/-- Pointwise difference of two box-periodic functions is box-periodic. -/
theorem IsBoxPeriodic.sub {d : ℕ} {F : Type*} [Sub F] {a b : EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (hv : IsBoxPeriodic a b v) :
    IsBoxPeriodic a b (fun x ↦ u x - v x) :=
  fun i x ↦ congrArg₂ (· - ·) (hu i x) (hv i x)

/-- Scalar multiple of a box-periodic function by a constant scalar is box-periodic. -/
theorem IsBoxPeriodic.smul {d : ℕ} {R F : Type*} [SMul R F] {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (c : R) (hu : IsBoxPeriodic a b u) :
    IsBoxPeriodic a b (fun x ↦ c • u x) :=
  fun i x ↦ congrArg (c • ·) (hu i x)

/-- Pointwise scalar multiplication of a box-periodic vector field by a box-periodic scalar field is
box-periodic. -/
theorem IsBoxPeriodic.smul_field {d : ℕ} {R F : Type*} [SMul R F]
    {a b : EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → R}
    {u : EuclideanSpace ℝ (Fin d) → F} (hc : IsBoxPeriodic a b c) (hu : IsBoxPeriodic a b u) :
    IsBoxPeriodic a b (fun x ↦ c x • u x) :=
  fun i x ↦ congrArg₂ (· • ·) (hc i x) (hu i x)

/-- Pointwise product of two box-periodic functions is box-periodic. -/
theorem IsBoxPeriodic.mul {d : ℕ} {F : Type*} [Mul F] {a b : EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (hv : IsBoxPeriodic a b v) :
    IsBoxPeriodic a b (fun x ↦ u x * v x) :=
  fun i x ↦ congrArg₂ (· * ·) (hu i x) (hv i x)

/-- Pointwise inversion of a box-periodic function is box-periodic. -/
theorem IsBoxPeriodic.inv {d : ℕ} {F : Type*} [Inv F] {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) :
    IsBoxPeriodic a b (fun x ↦ (u x)⁻¹) :=
  fun i x ↦ congrArg Inv.inv (hu i x)

/-- Pointwise division of two box-periodic functions is box-periodic. -/
theorem IsBoxPeriodic.div {d : ℕ} {F : Type*} [Div F] {a b : EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (hv : IsBoxPeriodic a b v) :
    IsBoxPeriodic a b (fun x ↦ u x / v x) :=
  fun i x ↦ congrArg₂ (· / ·) (hu i x) (hv i x)

/-- Post-composition of a box-periodic function with an arbitrary map is box-periodic. -/
theorem IsBoxPeriodic.comp {d : ℕ} {F G : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (g : F → G) :
    IsBoxPeriodic a b (g ∘ u) :=
  fun i x ↦ congrArg g (hu i x)

/-- Binary pointwise composition of two box-periodic functions is box-periodic. -/
theorem IsBoxPeriodic.comp₂ {d : ℕ} {F G H : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} {v : EuclideanSpace ℝ (Fin d) → G}
    (hu : IsBoxPeriodic a b u) (hv : IsBoxPeriodic a b v) (op : F → G → H) :
    IsBoxPeriodic a b (fun x ↦ op (u x) (v x)) :=
  fun i x ↦ congrArg₂ op (hu i x) (hv i x)

/-- Pointwise real inner product of two box-periodic functions is box-periodic. -/
theorem IsBoxPeriodic.inner {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b : EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoxPeriodic a b u) (hv : IsBoxPeriodic a b v) :
    IsBoxPeriodic a b (fun x ↦ ⟪u x, v x⟫_ℝ) :=
  hu.comp₂ hv (fun p q ↦ ⟪p, q⟫_ℝ)

/-- Pointwise norm of a box-periodic function is box-periodic. -/
theorem IsBoxPeriodic.norm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {a b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoxPeriodic a b u) :
    IsBoxPeriodic a b (fun x ↦ ‖u x‖) :=
  hu.comp (fun v ↦ ‖v‖)

/-- The Fréchet derivative `fderiv ℝ u` of a box-periodic function is box-periodic. -/
theorem IsBoxPeriodic.fderiv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoxPeriodic a b u) : IsBoxPeriodic a b (_root_.fderiv ℝ u) := by
  intro i x; rw [← fderiv_comp_add_right]
  exact congrArg (fun g ↦ _root_.fderiv ℝ g x) (funext (hu i))

/-- Every coordinate partial derivative `partialDeriv j u` of a box-periodic function is
box-periodic. -/
theorem IsBoxPeriodic.partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoxPeriodic a b u) (j : Fin d) : IsBoxPeriodic a b (partialDeriv j u) := by
  rw [partialDeriv_def]; intro i x
  exact congrArg (fun L ↦ L (EuclideanSpace.single j 1)) (hu.fderiv i x)

/-- The spatial gradient `spatialGrad u` of a box-periodic scalar function is box-periodic. -/
theorem IsBoxPeriodic.spatialGrad {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoxPeriodic a b u) :
    IsBoxPeriodic a b (spatialGrad u) := by
  intro i x; ext j; rw [spatialGrad_apply, spatialGrad_apply]; exact hu.partialDeriv j i x

/-- The spatial divergence `spatialDiv φ` of a box-periodic vector field is box-periodic. -/
theorem IsBoxPeriodic.spatialDiv {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : IsBoxPeriodic a b φ) :
    IsBoxPeriodic a b (spatialDiv φ) := by
  intro i x; rw [spatialDiv_apply, spatialDiv_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hφ.comp (fun v ↦ v j)).partialDeriv j i x

/-- The Euclidean Laplacian `Δ u` of a box-periodic function is box-periodic. -/
theorem IsBoxPeriodic.laplacian {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoxPeriodic a b u) : IsBoxPeriodic a b (Δ u) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]; intro i x
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hu.fderiv.fderiv i x]

/-- The biharmonic operator `biharmonic u = Δ (Δ u)` preserves box periodicity. -/
theorem IsBoxPeriodic.biharmonic {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoxPeriodic a b u) : IsBoxPeriodic a b (biharmonic u) := by
  rw [biharmonic_def]; exact hu.laplacian.laplacian

/-- Pointwise temporal differentiation preserves spatial box periodicity: if `φ t` is box-periodic
for every `t : ℝ`, then `x ↦ deriv (fun t ↦ φ t x) t₀` is box-periodic at any `t₀ : ℝ`. -/
theorem isBoxPeriodic_deriv_time {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : EuclideanSpace ℝ (Fin d)} {φ : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hper : ∀ t, IsBoxPeriodic a b (φ t)) (t₀ : ℝ) :
    IsBoxPeriodic a b (fun x ↦ deriv (fun t ↦ φ t x) t₀) :=
  fun i x ↦ congrArg (fun g ↦ deriv g t₀) (funext fun t ↦ hper t i x)

private lemma coord_add_period_single {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (x + (b j - a j) • EuclideanSpace.single j (1 : ℝ)) i =
      if j = i then x i + (b i - a i) else x i := by
  classical
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp
  · simp [Ne.symm hji, hji]

/-- For `a i < b i` and any integer wavenumber `k : ℤ`, the scaled sine mode
`x ↦ sin (2 * π * k * (x i - a i) / (b i - a i))` is box-periodic relative to `(a, b)`. -/
theorem isBoxPeriodic_sin_mode {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hi : a i < b i) (k : ℤ) :
    IsBoxPeriodic a b
      (fun x ↦ Real.sin (2 * Real.pi * (k : ℝ) * (x i - a i) / (b i - a i))) := by
  have hlen : b i - a i ≠ 0 := (sub_pos.mpr hi).ne'
  intro j x; dsimp only; rw [coord_add_period_single]
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    have harg : 2 * Real.pi * (k : ℝ) * (x i + (b i - a i) - a i) / (b i - a i) =
        2 * Real.pi * (k : ℝ) * (x i - a i) / (b i - a i) + (k : ℝ) * (2 * Real.pi) := by
      field_simp [hlen]; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  · simp only [hji, ↓reduceIte]

/-- For `a i < b i` and any integer wavenumber `k : ℤ`, the scaled cosine mode
`x ↦ cos (2 * π * k * (x i - a i) / (b i - a i))` is box-periodic relative to `(a, b)`. -/
theorem isBoxPeriodic_cos_mode {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hi : a i < b i) (k : ℤ) :
    IsBoxPeriodic a b
      (fun x ↦ Real.cos (2 * Real.pi * (k : ℝ) * (x i - a i) / (b i - a i))) := by
  have hlen : b i - a i ≠ 0 := (sub_pos.mpr hi).ne'
  intro j x; dsimp only; rw [coord_add_period_single]
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    have harg : 2 * Real.pi * (k : ℝ) * (x i + (b i - a i) - a i) / (b i - a i) =
        2 * Real.pi * (k : ℝ) * (x i - a i) / (b i - a i) + (k : ℝ) * (2 * Real.pi) := by
      field_simp [hlen]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  · simp only [hji, ↓reduceIte]

/-- The upper corner vector `(2π, …, 2π)` of the canonical periodic cube `[0, 2π]ᵈ` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def twoPiVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 2 * Real.pi)

theorem twoPiVec_def (d : ℕ) : twoPiVec d = WithLp.toLp 2 (fun _ ↦ 2 * Real.pi) := rfl

@[simp, grind =]
theorem twoPiVec_apply (d : ℕ) (i : Fin d) : twoPiVec d i = 2 * Real.pi := rfl

/-- The canonical periodic cube `[0, 2π]ᵈ = euclideanBox 0 (twoPiVec d)` has strictly positive
real Lebesgue measure `(2π)ᵈ > 0` in every dimension `d`. -/
theorem volume_real_euclideanBox_zero_twoPiVec_pos (d : ℕ) :
    0 < volume.real (euclideanBox 0 (twoPiVec d)) :=
  volume_real_euclideanBox_pos fun _ ↦ by simp [Real.pi_pos]

/-- On `[0, 2π]ᵈ`, each coordinate sine mode `x ↦ sin (x i)` is box-periodic relative to
`(0, twoPiVec d)`. -/
theorem isBoxPeriodic_zero_twoPiVec_sin {d : ℕ} (i : Fin d) :
    IsBoxPeriodic 0 (twoPiVec d) (fun x ↦ Real.sin (x i)) := by
  intro j x; dsimp only; rw [coord_add_period_single]
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte, twoPiVec_apply, PiLp.zero_apply, sub_zero, Real.sin_add_two_pi]
  · simp only [hji, ↓reduceIte]

/-- On `[0, 2π]ᵈ`, each coordinate cosine mode `x ↦ cos (x i)` is box-periodic relative to
`(0, twoPiVec d)`. -/
theorem isBoxPeriodic_zero_twoPiVec_cos {d : ℕ} (i : Fin d) :
    IsBoxPeriodic 0 (twoPiVec d) (fun x ↦ Real.cos (x i)) := by
  intro j x; dsimp only; rw [coord_add_period_single]
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte, twoPiVec_apply, PiLp.zero_apply, sub_zero, Real.cos_add_two_pi]
  · simp only [hji, ↓reduceIte]

end BoxPeriodic

/-! ### Periodic Box Divergence Theorem -/

section PeriodicDivergence

variable {d : ℕ}

private lemma euclideanBox_eq_preimage_Icc' (a b : EuclideanSpace ℝ (Fin d)) :
    euclideanBox a b = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      Set.Icc (EuclideanSpace.equiv (Fin d) ℝ a) (EuclideanSpace.equiv (Fin d) ℝ b) := by
  ext x; simp only [mem_euclideanBox_iff, mem_preimage, mem_Icc, Pi.le_def, forall_and]; rfl

private lemma insertNth_upper_eq_lower_add_period {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) (y : Fin n → ℝ) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (α := fun _ ↦ ℝ) (b i) y) =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (α := fun _ ↦ ℝ) (a i) y) +
        (b i - a i) • EuclideanSpace.single i 1 := by
  ext j; rw [coord_add_period_single]
  by_cases hji : i = j
  · subst hji
    have h1 : ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (i.insertNth (α := fun _ ↦ ℝ) (b i) y)) i = b i :=
      Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (b i) y
    have h2 : ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (i.insertNth (α := fun _ ↦ ℝ) (a i) y)) i = a i :=
      Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (a i) y
    simp only [↓reduceIte]; rw [h1, h2]; ring
  · simp only [hji, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
    have h1 : ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (i.insertNth (α := fun _ ↦ ℝ) (b i) y)) (i.succAbove k) = y k :=
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i (b i) y k
    have h2 : ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (i.insertNth (α := fun _ ↦ ℝ) (a i) y)) (i.succAbove k) = y k :=
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i (a i) y k
    rw [h1, h2]

/-- **Periodic box divergence theorem** on `euclideanBox a b` (`∀ i, a i ≤ b i`): if `φ` is
continuous on `euclideanBox a b`, differentiable on `interior (euclideanBox a b)`, `spatialDiv φ`
is integrable on `euclideanBox a b`, and `φ` satisfies `IsBoxPeriodic a b φ`, then
`∫ x in euclideanBox a b, spatialDiv φ x = 0`. -/
theorem integral_spatialDiv_euclideanBox_eq_zero_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContinuousOn φ (euclideanBox a b))
    (hφ_diff : DifferentiableOn ℝ φ (interior (euclideanBox a b)))
    (hdiv_int : IntegrableOn (spatialDiv φ) (euclideanBox a b) volume)
    (hper : IsBoxPeriodic a b φ) :
    ∫ x in euclideanBox a b, spatialDiv φ x = 0 := by
  cases d with
  | zero => simp [spatialDiv_apply]
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = euclideanBox a b :=
      (euclideanBox_eq_preimage_Icc' a b).symm
    have hbox_eq' : Set.Icc (eL a) (eL b) = eL.symm ⁻¹' euclideanBox a b := by
      rw [← hbox_eq, eL.symm_preimage_preimage]
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ φ (eL.symm y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ fderiv ℝ (fun z ↦ φ z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have hvol_eq : ∫ x in euclideanBox a b, spatialDiv φ x =
        ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hvol_eq]
    have hdiv_eq : ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) =
        ∑ i : Fin (n + 1),
          ((∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL b i) y)) -
            ∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL a i) y)) := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b) hab f f' ∅
        countable_empty ?_ ?_ ?_
      · exact fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hφ_cont).comp
            eL.symm.continuousOn hbox_eq'.subset
      · intro y hy i
        have hy_int : eL.symm y ∈ interior (euclideanBox a b) := by
          rw [interior_euclideanBox]; intro j; simpa [eL] using hy.1 j (mem_univ j)
        have hdφ : DifferentiableAt ℝ φ (eL.symm y) :=
          (hφ_diff (eL.symm y) hy_int).differentiableAt (isOpen_interior.mem_nhds hy_int)
        have hdi : DifferentiableAt ℝ (fun z ↦ φ z i) (eL.symm y) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (eL.symm y) hdφ
        exact hdi.hasFDerivAt.comp y eL.symm.hasFDerivAt
      · rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        refine hdiv_int.congr_fun (fun x _ ↦ ?_) (isClosed_euclideanBox a b).measurableSet
        rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hdiv_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface : (fun y : Fin n → ℝ ↦ f i (i.insertNth (eL b i) y)) =
        fun y : Fin n → ℝ ↦ f i (i.insertNth (eL a i) y) := by
      funext y
      change (φ (eL.symm (i.insertNth (b i) y))) i = (φ (eL.symm (i.insertNth (a i) y))) i
      rw [insertNth_upper_eq_lower_add_period a b i y, hper i]
    rw [hface, sub_self]

/-- Global `C¹` corollary of the periodic box divergence theorem: for any `C¹` box-periodic vector
field `φ` on `EuclideanSpace ℝ (Fin d)` with `∀ i, a i ≤ b i`,
`∫ x in euclideanBox a b, spatialDiv φ x = 0`. -/
theorem integral_spatialDiv_euclideanBox_eq_zero_of_contDiff_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hper : IsBoxPeriodic a b φ) :
    ∫ x in euclideanBox a b, spatialDiv φ x = 0 := by
  have hdiv_cd : ContDiff ℝ 0 (spatialDiv φ) := by
    have hEq : spatialDiv φ = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ φ y i) x :=
      funext (spatialDiv_def φ)
    rw [hEq]
    exact ContDiff.sum fun i _ ↦
      ContDiff.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ)
        (m := 0) (by norm_num) i
  exact integral_spatialDiv_euclideanBox_eq_zero_of_isBoxPeriodic hab hφ.continuous.continuousOn
    (hφ.differentiable one_ne_zero).differentiableOn
    (hdiv_cd.continuous.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)) hper

end PeriodicDivergence

/-! ### Periodic Green's Identities, Laplacian Dissipativity, and Biharmonic Coercivity -/

section PeriodicGreenIdentities

variable {d : ℕ}

private lemma contDiff_spatialGrad {n m : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ n u) (hm : m + 1 ≤ n) : ContDiff ℝ m (spatialGrad u) := by
  have hEq : spatialGrad u =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ u := funext (spatialGrad_eq_gradient u)
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).comp (hu.fderiv_right hm)

/-- **Periodic Green's first identity** on `euclideanBox a b` (`∀ i, a i ≤ b i`): for `C¹`
box-periodic `u` and `C²` box-periodic `v`,
`(∫ x in euclideanBox a b, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) +
  (∫ x in euclideanBox a b, u x * Δ v x) = 0`. -/
theorem green_first_identity_euclideanBox_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hu_per : IsBoxPeriodic a b u) (hv_per : IsBoxPeriodic a b v) :
    (∫ x in euclideanBox a b, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) +
        (∫ x in euclideanBox a b, u x * Δ v x) = 0 := by
  have hgradu_cd : ContDiff ℝ 0 (spatialGrad u) := contDiff_spatialGrad hu le_rfl
  have hgradv_cd : ContDiff ℝ 1 (spatialGrad v) := contDiff_spatialGrad hv (by norm_num)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ u x • spatialGrad v x
  have hdiv_zero : ∫ x in euclideanBox a b, spatialDiv φ x = 0 :=
    integral_spatialDiv_euclideanBox_eq_zero_of_contDiff_isBoxPeriodic
      hab (hu.smul hgradv_cd) (hu_per.smul_field hv_per.spatialGrad)
  have hint1 : IntegrableOn (fun x ↦ ⟪spatialGrad u x, spatialGrad v x⟫_ℝ)
      (euclideanBox a b) volume :=
    (hgradu_cd.continuous.inner hgradv_cd.continuous).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have hint2 : IntegrableOn (fun x ↦ u x * Δ v x) (euclideanBox a b) volume :=
    (hu.continuous.mul (hv.laplacian (m := 0) (by norm_num)).continuous
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hpw : ∀ x, spatialDiv φ x = ⟪spatialGrad u x, spatialGrad v x⟫_ℝ + u x * Δ v x := fun x ↦ by
    rw [spatialDiv_smul (hu.differentiable one_ne_zero x) (hgradv_cd.differentiable one_ne_zero x),
      spatialDiv_spatialGrad hv.contDiffAt]
  simp_rw [hpw] at hdiv_zero
  rwa [integral_add hint1 hint2] at hdiv_zero

/-- Positive-form periodic Green's first identity: for `C¹` box-periodic `u` and `C²` box-periodic
`v` on `euclideanBox a b` (`∀ i, a i ≤ b i`),
`∫ x in euclideanBox a b, u x * (-Δ v x) =
  ∫ x in euclideanBox a b, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ`. -/
theorem integral_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hu_per : IsBoxPeriodic a b u) (hv_per : IsBoxPeriodic a b v) :
    ∫ x in euclideanBox a b, u x * (-Δ v x) =
      ∫ x in euclideanBox a b, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ := by
  have hgreen := green_first_identity_euclideanBox_of_isBoxPeriodic hab hu hv hu_per hv_per
  have hneg : (∫ x in euclideanBox a b, u x * (-Δ v x)) =
      -(∫ x in euclideanBox a b, u x * Δ v x) := by simp_rw [mul_neg]; exact integral_neg _
  linarith

/-- **Periodic Green's second identity** on `euclideanBox a b` (`∀ i, a i ≤ b i`): the Laplacian is
formally symmetric on `C²` box-periodic functions, i.e.,
`∫ x in euclideanBox a b, u x * Δ v x = ∫ x in euclideanBox a b, v x * Δ u x`. -/
theorem green_second_identity_euclideanBox_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_per : IsBoxPeriodic a b u) (hv_per : IsBoxPeriodic a b v) :
    ∫ x in euclideanBox a b, u x * Δ v x = ∫ x in euclideanBox a b, v x * Δ u x := by
  have h1 := green_first_identity_euclideanBox_of_isBoxPeriodic hab
    (hu.of_le (by norm_num)) hv hu_per hv_per
  have h2 := green_first_identity_euclideanBox_of_isBoxPeriodic hab
    (hv.of_le (by norm_num)) hu hv_per hu_per
  have hsymm : (∫ x in euclideanBox a b, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) =
      ∫ x in euclideanBox a b, ⟪spatialGrad v x, spatialGrad u x⟫_ℝ := by
    simp_rw [real_inner_comm (spatialGrad u _)]
  linarith

/-- Zero-mean property (mass conservation) of the periodic Laplacian: for any `C²` box-periodic
scalar function `v` on `euclideanBox a b` (`∀ i, a i ≤ b i`),
`∫ x in euclideanBox a b, Δ v x = 0`. -/
theorem integral_laplacian_euclideanBox_eq_zero_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v) (hv_per : IsBoxPeriodic a b v) :
    ∫ x in euclideanBox a b, Δ v x = 0 := by
  rw [show Δ v = spatialDiv (spatialGrad v) from
    funext fun x ↦ (spatialDiv_spatialGrad hv.contDiffAt).symm]
  exact integral_spatialDiv_euclideanBox_eq_zero_of_contDiff_isBoxPeriodic hab
    (contDiff_spatialGrad hv (by norm_num)) hv_per.spatialGrad

/-- Self-pairing identity for the periodic Laplacian: for any `C²` box-periodic `u` on
`euclideanBox a b` (`∀ i, a i ≤ b i`),
`∫ x in euclideanBox a b, u x * Δ u x = -∫ x in euclideanBox a b, ‖spatialGrad u x‖ ^ 2`. -/
theorem integral_mul_laplacian_self_euclideanBox_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hu_per : IsBoxPeriodic a b u) :
    ∫ x in euclideanBox a b, u x * Δ u x = -∫ x in euclideanBox a b, ‖spatialGrad u x‖ ^ 2 := by
  have h := green_first_identity_euclideanBox_of_isBoxPeriodic hab
    (hu.of_le (by norm_num)) hu hu_per hu_per
  simp_rw [real_inner_self_eq_norm_sq] at h
  linarith

/-- Negative semidefiniteness (dissipativity) of the periodic Laplacian: for any `C²` box-periodic
`u` on `euclideanBox a b` (`∀ i, a i ≤ b i`), `∫ x in euclideanBox a b, u x * Δ u x ≤ 0`. -/
theorem integral_mul_laplacian_self_nonpos_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hu_per : IsBoxPeriodic a b u) :
    ∫ x in euclideanBox a b, u x * Δ u x ≤ 0 := by
  rw [integral_mul_laplacian_self_euclideanBox_of_isBoxPeriodic hab hu hu_per]
  exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Self-pairing identity for the periodic biharmonic operator: for any `C⁴` box-periodic `u` on
`euclideanBox a b` (`∀ i, a i ≤ b i`),
`∫ x in euclideanBox a b, u x * biharmonic u x = ∫ x in euclideanBox a b, (Δ u x) ^ 2`. -/
theorem integral_mul_biharmonic_self_euclideanBox_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 4 u) (hu_per : IsBoxPeriodic a b u) :
    ∫ x in euclideanBox a b, u x * biharmonic u x = ∫ x in euclideanBox a b, (Δ u x) ^ 2 := by
  simp_rw [biharmonic_apply]
  rw [green_second_identity_euclideanBox_of_isBoxPeriodic hab
    (hu.of_le (by norm_num)) (hu.laplacian (by norm_num)) hu_per hu_per.laplacian]
  simp_rw [sq]

/-- Positive semidefiniteness (coercivity) of the periodic biharmonic operator: for any `C⁴`
box-periodic `u` on `euclideanBox a b` (`∀ i, a i ≤ b i`),
`0 ≤ ∫ x in euclideanBox a b, u x * biharmonic u x`. -/
theorem integral_mul_biharmonic_self_nonneg_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 4 u) (hu_per : IsBoxPeriodic a b u) :
    0 ≤ ∫ x in euclideanBox a b, u x * biharmonic u x := by
  rw [integral_mul_biharmonic_self_euclideanBox_of_isBoxPeriodic hab hu hu_per]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end PeriodicGreenIdentities

/-! ### Three-Point Polarization and Parametric Leibniz Box Differentiation -/

section PolarizationAndLeibniz

variable {d : ℕ}

private lemma spatialGrad_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialGrad (fun y ↦ u y - v y) x = spatialGrad u x - spatialGrad v x := by
  ext i
  rw [spatialGrad_apply, PiLp.sub_apply, spatialGrad_apply, spatialGrad_apply,
    partialDeriv_sub i hu hv]

/-- **Discrete three-point Dirichlet polarization identity** on `euclideanBox a b`
(`∀ i, a i ≤ b i`): for `C²` box-periodic `u` and `v`,
`∫ x in euclideanBox a b, (u x - v x) * (-Δ u x) =
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad u x‖ ^ 2) -
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad v x‖ ^ 2) +
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad u x - spatialGrad v x‖ ^ 2)`. -/
theorem integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_per : IsBoxPeriodic a b u) (hv_per : IsBoxPeriodic a b v) :
    ∫ x in euclideanBox a b, (u x - v x) * (-Δ u x) =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad u x‖ ^ 2) -
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad v x‖ ^ 2) +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad u x - spatialGrad v x‖ ^ 2) := by
  rw [integral_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic hab
    ((hu.sub hv).of_le (by norm_num)) hu (hu_per.sub hv_per) hu_per]
  have hgu : Continuous (spatialGrad u) :=
    (contDiff_spatialGrad hu (m := 0) (by norm_num)).continuous
  have hgv : Continuous (spatialGrad v) :=
    (contDiff_spatialGrad hv (m := 0) (by norm_num)).continuous
  have hint_u : IntegrableOn (fun x ↦ ‖spatialGrad u x‖ ^ 2) (euclideanBox a b) volume :=
    (hgu.norm.pow 2).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint_v : IntegrableOn (fun x ↦ ‖spatialGrad v x‖ ^ 2) (euclideanBox a b) volume :=
    (hgv.norm.pow 2).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint_uv : IntegrableOn (fun x ↦ ‖spatialGrad u x - spatialGrad v x‖ ^ 2)
      (euclideanBox a b) volume :=
    ((hgu.sub hgv).norm.pow 2).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hpw : ∀ x, ⟪spatialGrad (fun y ↦ u y - v y) x, spatialGrad u x⟫_ℝ =
      (1 / 2 : ℝ) * ‖spatialGrad u x‖ ^ 2 - (1 / 2 : ℝ) * ‖spatialGrad v x‖ ^ 2 +
        (1 / 2 : ℝ) * ‖spatialGrad u x - spatialGrad v x‖ ^ 2 := fun x ↦ by
    rw [spatialGrad_sub ((hu.of_le (by norm_num)).differentiable one_ne_zero x)
      ((hv.of_le (by norm_num)).differentiable one_ne_zero x), inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (spatialGrad u x) (spatialGrad v x),
      norm_sub_sq_real]
    ring
  simp_rw [hpw]
  have hsplit1 := integral_add
    ((hint_u.const_mul (1 / 2 : ℝ)).sub (hint_v.const_mul (1 / 2 : ℝ)))
    (hint_uv.const_mul (1 / 2 : ℝ))
  have hsplit2 := integral_sub (hint_u.const_mul (1 / 2 : ℝ)) (hint_v.const_mul (1 / 2 : ℝ))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsplit1 hsplit2
  rw [hsplit1, hsplit2, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma hasDerivAt_uncurry_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → EuclideanSpace ℝ (Fin d) → E} (hF : ContDiff ℝ 1 (Function.uncurry F))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ F s x) (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) t := by
  have hd : DifferentiableAt ℝ (Function.uncurry F) (t, x) := hF.differentiable one_ne_zero (t, x)
  have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
    (hd.hasFDerivAt.comp t hinl).hasDerivAt

private lemma hasDerivAt_integral_euclideanBox {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in euclideanBox a b, F t x)
      (∫ x in euclideanBox a b, deriv (fun t ↦ F t x) t₀) t₀ := by
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ fderiv ℝ (Function.uncurry F) (t, x) (1, 0)
  have hF'_cont : Continuous (Function.uncurry F') :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
      (hF.fderiv_right (m := 0) le_rfl).continuous
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := closedBall t₀ 1 ×ˢ euclideanBox a b
  have hK_cpt : IsCompact K := (isCompact_closedBall t₀ 1).prod (isCompact_euclideanBox a b)
  have hK_ne : K.Nonempty := ⟨(t₀, a), mem_closedBall_self zero_le_one, fun i ↦ ⟨le_rfl, hab i⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_cpt.exists_isMaxOn hK_ne hF'_cont.norm.continuousOn
  simp_rw [show ∀ x, deriv (fun t ↦ F t x) t₀ = F' t₀ x from
    fun x ↦ (hasDerivAt_uncurry_time hF t₀ x).deriv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := closedBall t₀ 1)
    (bound := fun _ ↦ ‖Function.uncurry F' p₀‖) (closedBall_mem_nhds t₀ zero_lt_one)
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun _ ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (ae_restrict_mem (isClosed_euclideanBox a b).measurableSet).mono fun x hx t ht ↦
      isMaxOn_iff.mp hp₀ (t, x) ⟨ht, hx⟩
  · exact integrableOn_const (isCompact_euclideanBox a b).measure_lt_top.ne
  · exact Eventually.of_forall fun x t _ ↦ hasDerivAt_uncurry_time hF t x

/-- **Parametric Leibniz chain rule on `euclideanBox a b`** (`∀ i, a i ≤ b i`): for `c : ℝ → ℝ`
of class `C¹` and `r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` with `Function.uncurry r` of class `C¹`,
`t ↦ ∫ x in euclideanBox a b, c (r t x)` has derivative
`∫ x in euclideanBox a b, deriv c (r t₀ x) * deriv (fun t ↦ r t x) t₀` at any `t₀ : ℝ`. -/
theorem hasDerivAt_integral_comp_euclideanBox
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    {r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hr : ContDiff ℝ 1 (Function.uncurry r)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in euclideanBox a b, c (r t x))
      (∫ x in euclideanBox a b, deriv c (r t₀ x) * deriv (fun t ↦ r t x) t₀) t₀ := by
  have hcd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ c (r t x)) :=
    (show (Function.uncurry fun t x ↦ c (r t x)) = c ∘ Function.uncurry r from
      funext fun ⟨_, _⟩ ↦ rfl) ▸ hc.comp hr
  have hmain := hasDerivAt_integral_euclideanBox hab hcd t₀
  have hchain : ∀ x, deriv (fun t ↦ c (r t x)) t₀ =
      deriv c (r t₀ x) * deriv (fun t ↦ r t x) t₀ := fun x ↦
    deriv_comp t₀ (hc.differentiable one_ne_zero (r t₀ x))
      (hasDerivAt_uncurry_time hr t₀ x).differentiableAt
  simpa only [hchain] using hmain

/-- **Parametric Leibniz product rule on `euclideanBox a b`** (`∀ i, a i ≤ b i`): for
`r, g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` with `Function.uncurry r` and `Function.uncurry g` of
class `C¹`, `t ↦ ∫ x in euclideanBox a b, r t x * g t x` has derivative
`∫ x in euclideanBox a b, (deriv (fun t ↦ r t x) t₀ * g t₀ x +
  r t₀ x * deriv (fun t ↦ g t x) t₀)` at any `t₀ : ℝ`. -/
theorem hasDerivAt_integral_mul_euclideanBox
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {r g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hr : ContDiff ℝ 1 (Function.uncurry r)) (hg : ContDiff ℝ 1 (Function.uncurry g)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in euclideanBox a b, r t x * g t x)
      (∫ x in euclideanBox a b,
        (deriv (fun t ↦ r t x) t₀ * g t₀ x + r t₀ x * deriv (fun t ↦ g t x) t₀)) t₀ := by
  have hcd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ r t x * g t x) :=
    (show (Function.uncurry fun t x ↦ r t x * g t x) =
        fun p ↦ Function.uncurry r p * Function.uncurry g p from
      funext fun ⟨_, _⟩ ↦ rfl) ▸ hr.mul hg
  have hmain := hasDerivAt_integral_euclideanBox hab hcd t₀
  have hprod : ∀ x, deriv (fun t ↦ r t x * g t x) t₀ =
      deriv (fun t ↦ r t x) t₀ * g t₀ x + r t₀ x * deriv (fun t ↦ g t x) t₀ := fun x ↦
    deriv_mul (hasDerivAt_uncurry_time hr t₀ x).differentiableAt
      (hasDerivAt_uncurry_time hg t₀ x).differentiableAt
  simpa only [hprod] using hmain

private lemma partialDeriv_eq_fderiv_uncurry {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (φ t) x =
      fderiv ℝ (Function.uncurry φ) (t, x) (0, EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (Function.uncurry φ) (t, x) := hφ.differentiable one_ne_zero (t, x)
  have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (φ t)
      (fderiv ℝ (Function.uncurry φ) (t, x) ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (show (Function.uncurry φ ∘ fun y ↦ (t, y)) = φ t from funext fun _ ↦ rfl) ▸
      hd.hasFDerivAt.comp x hinr
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

private lemma deriv_partialDeriv_comm {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (i : Fin d) (t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun t ↦ partialDeriv i (φ t) x) t₀ =
      partialDeriv i (fun y ↦ deriv (fun t ↦ φ t y) t₀) x := by
  let DΦ := fderiv ℝ (Function.uncurry φ)
  have hDΦ_diff : DifferentiableAt ℝ DΦ (t₀, x) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t₀, x)
  let et : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
  let ev_i : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ei
  let ev_t : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ et
  have hlhs_fun : (fun t ↦ partialDeriv i (φ t) x) = fun t ↦ ev_i (DΦ (t, x)) :=
    funext fun t ↦ partialDeriv_eq_fderiv_uncurry (hφ.of_le (by norm_num)) i t x
  have hlhs : HasDerivAt (fun t ↦ ev_i (DΦ (t, x))) (fderiv ℝ DΦ (t₀, x) et ei) t₀ := by
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, ev_i,
      ContinuousLinearMap.apply_apply, et] using
      ((ev_i.hasFDerivAt.comp (t₀, x) hDΦ_diff.hasFDerivAt).comp t₀ hinl).hasDerivAt
  have hrhs_fun : (fun y ↦ deriv (fun t ↦ φ t y) t₀) = fun y ↦ ev_t (DΦ (t₀, y)) :=
    funext fun y ↦ (hasDerivAt_uncurry_time (hφ.of_le (by norm_num)) t₀ y).deriv
  have hrhs : partialDeriv i (fun y ↦ ev_t (DΦ (t₀, y))) x = fderiv ℝ DΦ (t₀, x) ei et := by
    have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t₀, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t₀ x).prodMk (hasFDerivAt_id x)
    have h2 : HasFDerivAt (fun y ↦ ev_t (DΦ (t₀, y)))
        ((ev_t.comp (fderiv ℝ DΦ (t₀, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      (ev_t.hasFDerivAt.comp (t₀, x) hDΦ_diff.hasFDerivAt).comp x hinr
    rw [partialDeriv_apply, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ev_t,
      ContinuousLinearMap.apply_apply, ei]
  rw [hlhs_fun, hlhs.deriv, hrhs_fun, hrhs,
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq et ei]

/-- **Leibniz differentiation of the periodic Dirichlet energy** on `euclideanBox a b`
(`∀ i, a i ≤ b i`): for `φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` with `Function.uncurry φ` of class
`C²` and `∀ t, IsBoxPeriodic a b (φ t)`, the half-Dirichlet energy
`t ↦ (1 / 2) * ∫ x in euclideanBox a b, ‖spatialGrad (φ t) x‖ ^ 2` has derivative
`∫ x in euclideanBox a b, deriv (fun t ↦ φ t x) t₀ * (-Δ (φ t₀) x)` at any `t₀ : ℝ`. -/
theorem hasDerivAt_half_integral_norm_spatialGrad_sq_euclideanBox
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hper : ∀ t, IsBoxPeriodic a b (φ t)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ (1 / 2) * ∫ x in euclideanBox a b, ‖spatialGrad (φ t) x‖ ^ 2)
      (∫ x in euclideanBox a b, deriv (fun t ↦ φ t x) t₀ * (-Δ (φ t₀) x)) t₀ := by
  have hpd_cd : ∀ i : Fin d, ContDiff ℝ 1
      (Function.uncurry fun t x ↦ partialDeriv i (φ t) x) := fun i ↦ by
    rw [show (Function.uncurry fun t x ↦ partialDeriv i (φ t) x) =
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) ∘
          fderiv ℝ (Function.uncurry φ) from
      funext fun p ↦ partialDeriv_eq_fderiv_uncurry (hφ.of_le (by norm_num)) i p.1 p.2]
    exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hnorm_eq : ∀ t x, ‖spatialGrad (φ t) x‖ ^ 2 =
      ∑ i : Fin d, (partialDeriv i (φ t) x) ^ 2 := fun t x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [spatialGrad_apply, Real.norm_eq_abs, sq_abs]
  have hsq_cd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ ‖spatialGrad (φ t) x‖ ^ 2) := by
    rw [show (Function.uncurry fun t x ↦ ‖spatialGrad (φ t) x‖ ^ 2) =
        fun p ↦ ∑ i : Fin d, (partialDeriv i (φ p.1) p.2) ^ 2 from
      funext fun p ↦ hnorm_eq p.1 p.2]
    exact ContDiff.sum fun i _ ↦ (hpd_cd i).pow 2
  have hraw := (hasDerivAt_integral_euclideanBox hab hsq_cd t₀).const_mul (1 / 2 : ℝ)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ deriv (fun t ↦ φ t x) t₀
  have hw_cd : ContDiff ℝ 1 w := by
    rw [show w = fun x ↦
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
          (fderiv ℝ (Function.uncurry φ) (t₀, x)) from
      funext fun x ↦ (hasDerivAt_uncurry_time (hφ.of_le (by norm_num)) t₀ x).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp
      ((hφ.fderiv_right (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
  have hφt₀_cd : ContDiff ℝ 2 (φ t₀) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hderiv_val : (1 / 2 : ℝ) *
      (∫ x in euclideanBox a b, deriv (fun t ↦ ‖spatialGrad (φ t) x‖ ^ 2) t₀) =
      ∫ x in euclideanBox a b, w x * (-Δ (φ t₀) x) := by
    rw [← integral_const_mul]
    have hpw : ∀ x, (1 / 2 : ℝ) * deriv (fun t ↦ ‖spatialGrad (φ t) x‖ ^ 2) t₀ =
        ⟪spatialGrad w x, spatialGrad (φ t₀) x⟫_ℝ := fun x ↦ by
      have hd_i : ∀ i : Fin d, HasDerivAt (fun t ↦ (partialDeriv i (φ t) x) ^ 2)
          (2 * partialDeriv i (φ t₀) x * deriv (fun t ↦ partialDeriv i (φ t) x) t₀) t₀ := fun i ↦ by
        have hdi := (hasDerivAt_uncurry_time (hpd_cd i) t₀ x).differentiableAt.hasDerivAt
        have hmul := hdi.mul hdi
        simp only [← sq] at hmul; convert hmul using 1; ring
      have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_i i
      rw [show (fun t ↦ ‖spatialGrad (φ t) x‖ ^ 2) =
          fun t ↦ ∑ i : Fin d, (partialDeriv i (φ t) x) ^ 2 from funext fun t ↦ hnorm_eq t x,
        hd_sum.deriv, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, spatialGrad_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [deriv_partialDeriv_comm hφ i t₀ x]; ring
    simp_rw [hpw]
    exact (integral_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic hab
      hw_cd hφt₀_cd (isBoxPeriodic_deriv_time hper t₀) (hper t₀)).symm
  rwa [hderiv_val] at hraw

end PolarizationAndLeibniz

/-! ### Two-Dimensional `[0, 2π]²` Benchmark and Non-Periodic Sharpness Witness -/

section PlanarWitnesses

/-- The smooth planar trigonometric mode `sinCosMode2D x = sin (x 0) * cos (x 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def sinCosMode2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (x 0) * Real.cos (x 1)

theorem sinCosMode2D_def :
    sinCosMode2D = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 0) * Real.cos (x 1) := rfl

@[simp, grind =]
theorem sinCosMode2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sinCosMode2D x = Real.sin (x 0) * Real.cos (x 1) := rfl

/-- `sinCosMode2D` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_sinCosMode2D : ContDiff ℝ (⊤ : ℕ∞) sinCosMode2D :=
  (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- `sinCosMode2D` is box-periodic on `[0, 2π]² = euclideanBox 0 (twoPiVec 2)`. -/
theorem isBoxPeriodic_sinCosMode2D : IsBoxPeriodic 0 (twoPiVec 2) sinCosMode2D :=
  (isBoxPeriodic_zero_twoPiVec_sin (0 : Fin 2)).mul
    (isBoxPeriodic_zero_twoPiVec_cos (1 : Fin 2))

private lemma hasFDerivAt_comp_coord {d : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (j : Fin d) (hg : HasDerivAt g g' (x j)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y j))
      (g' • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)) x :=
  hg.comp_hasFDerivAt x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap).hasFDerivAt

private lemma partialDeriv_comp_coord {d : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i j : Fin d) (hg : HasDerivAt g g' (x j)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y j)) x =
      if j = i then g' else 0 := by
  classical
  have hcomp := hasFDerivAt_comp_coord j hg
  rw [partialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul]
  change g' * (EuclideanSpace.single i (1 : ℝ)) j = _
  rw [PiLp.single_apply]
  by_cases hji : j = i <;> simp [hji]

private lemma partialDeriv_zero_sinCosMode2D (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 sinCosMode2D x = Real.cos (x 0) * Real.cos (x 1) := by
  have hd0 := (hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_sin (x 0))).differentiableAt
  have hd1 := (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_cos (x 1))).differentiableAt
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [sinCosMode2D_def, partialDeriv_fun_mul 0 hd0 hd1,
    partialDeriv_comp_coord 0 0 (Real.hasDerivAt_sin (x 0)),
    partialDeriv_comp_coord 0 1 (Real.hasDerivAt_cos (x 1))]
  simp only [h10, ↓reduceIte]; ring

private lemma partialDeriv_one_sinCosMode2D (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 1 sinCosMode2D x = -Real.sin (x 0) * Real.sin (x 1) := by
  have hd0 := (hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_sin (x 0))).differentiableAt
  have hd1 := (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_cos (x 1))).differentiableAt
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [sinCosMode2D_def, partialDeriv_fun_mul 1 hd0 hd1,
    partialDeriv_comp_coord 1 0 (Real.hasDerivAt_sin (x 0)),
    partialDeriv_comp_coord 1 1 (Real.hasDerivAt_cos (x 1))]
  simp only [h01, ↓reduceIte]; ring

/-- `sinCosMode2D` is a Laplacian eigenfunction with eigenvalue `-2`:
`Δ sinCosMode2D x = -2 * sinCosMode2D x` for every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_sinCosMode2D (x : EuclideanSpace ℝ (Fin 2)) :
    Δ sinCosMode2D x = -2 * sinCosMode2D x := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt
    (contDiff_sinCosMode2D.contDiffAt.of_le (by simp)), Fin.sum_univ_two]
  have hp0 : partialDeriv 0 sinCosMode2D =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0) * Real.cos (y 1) :=
    funext partialDeriv_zero_sinCosMode2D
  have hp1 : partialDeriv 1 sinCosMode2D =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (y 0) * Real.sin (y 1) :=
    funext partialDeriv_one_sinCosMode2D
  have hdc0 := (hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_cos (x 0))).differentiableAt
  have hdc1 := (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_cos (x 1))).differentiableAt
  have hdns0 := (hasFDerivAt_comp_coord (0 : Fin 2)
    (Real.hasDerivAt_sin (x 0)).fun_neg).differentiableAt
  have hds1 := (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_sin (x 1))).differentiableAt
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h00 : partialDeriv 0 (partialDeriv 0 sinCosMode2D) x =
      -Real.sin (x 0) * Real.cos (x 1) := by
    rw [hp0, partialDeriv_fun_mul 0 hdc0 hdc1,
      partialDeriv_comp_coord 0 0 (Real.hasDerivAt_cos (x 0)),
      partialDeriv_comp_coord 0 1 (Real.hasDerivAt_cos (x 1))]
    simp only [h10, ↓reduceIte]; ring
  have h11 : partialDeriv 1 (partialDeriv 1 sinCosMode2D) x =
      -Real.sin (x 0) * Real.cos (x 1) := by
    rw [hp1, partialDeriv_fun_mul 1 hdns0 hds1,
      partialDeriv_comp_coord 1 0 (Real.hasDerivAt_sin (x 0)).fun_neg,
      partialDeriv_comp_coord 1 1 (Real.hasDerivAt_sin (x 1))]
    simp only [h01, ↓reduceIte]; ring
  rw [h00, h11, sinCosMode2D_apply]; ring

/-- `sinCosMode2D` has strictly positive Dirichlet energy on `[0, 2π]²`:
`0 < ∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad sinCosMode2D x‖ ^ 2`. -/
theorem integral_norm_spatialGrad_sinCosMode2D_sq_pos :
    0 < ∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad sinCosMode2D x‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖spatialGrad sinCosMode2D x‖ ^ 2
  have hg_cont : Continuous g :=
    ((contDiff_spatialGrad contDiff_sinCosMode2D (m := 0) (by simp)).continuous.norm).pow 2
  have hg_int : IntegrableOn g (euclideanBox 0 (twoPiVec 2)) volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_euclideanBox 0 (twoPiVec 2))
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ Real.pi)
  have hp_int : p ∈ interior (euclideanBox 0 (twoPiVec 2)) := by
    rw [interior_euclideanBox, Set.mem_ofPred_eq]; intro _
    change (0 : ℝ) < Real.pi ∧ Real.pi < 2 * Real.pi
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hgp : 0 < g p := by
    have hp0 : spatialGrad sinCosMode2D p 0 = 1 := by
      rw [spatialGrad_apply, partialDeriv_zero_sinCosMode2D]
      change Real.cos Real.pi * Real.cos Real.pi = 1; simp
    exact sq_pos_of_pos <| norm_pos_iff.mpr fun hzero ↦ by
      have h0 : spatialGrad sinCosMode2D p 0 = 0 := by rw [hzero]; rfl
      linarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_int]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgp)) (isOpen_interior.mem_nhds hp_int)
  exact (measure_ball_pos volume p hr).trans_le <|
    measure_mono fun y hy ↦ ⟨(hball hy).1.ne', interior_subset (hball hy).2⟩

/-- Sharpness of box periodicity: there exists a `C^∞` scalar function `u` on
`EuclideanSpace ℝ (Fin 2)` — namely `u x = (x 0) ^ 2` — that is not box-periodic on `[0, 2π]²`
and satisfies `∫ x in euclideanBox 0 (twoPiVec 2), Δ u x ≠ 0`. -/
theorem exists_contDiff_not_integral_laplacian_euclideanBox_eq_zero :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      ¬ IsBoxPeriodic 0 (twoPiVec 2) u ∧
      ∫ x in euclideanBox 0 (twoPiVec 2), Δ u x ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
  refine ⟨u, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2, ?_, ?_⟩
  · intro hper
    have h0 := hper 0 0
    dsimp only [u] at h0
    rw [coord_add_period_single (0 : EuclideanSpace ℝ (Fin 2)) (twoPiVec 2)
      (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) (0 : Fin 2)] at h0
    simp only [↓reduceIte, PiLp.zero_apply, twoPiVec_apply, sub_zero, zero_add] at h0
    linarith [sq_pos_of_pos Real.two_pi_pos]
  · have hp0 : ∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
        partialDeriv i u x = if (0 : Fin 2) = i then 2 * x 0 else 0 := fun i x ↦ by
      have hsq_d : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
        simpa only [id_eq, ← sq] using ((hasDerivAt_id (x 0)).fun_mul
          (hasDerivAt_id (x 0))).congr_deriv (by dsimp only [id_eq]; ring)
      exact partialDeriv_comp_coord i 0 hsq_d
    have hΔ : ∀ x : EuclideanSpace ℝ (Fin 2), Δ u x = 2 := fun x ↦ by
      have hu_cd : ContDiff ℝ 2 u := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
      rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hu_cd.contDiffAt, Fin.sum_univ_two]
      have hf0 : partialDeriv 0 u = fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 := by
        funext y; simp [hp0 0 y]
      have hf1 : partialDeriv 1 u = 0 := by
        funext y; have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp [hp0 1 y, h01]
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (x 0) := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id (x 0)).const_mul (2 : ℝ)
      rw [hf0, hf1, partialDeriv_zero, add_zero, partialDeriv_comp_coord 0 0 hlin]; simp
    simp_rw [hΔ]; rw [setIntegral_const, smul_eq_mul]
    exact (mul_pos (volume_real_euclideanBox_zero_twoPiVec_pos 2) two_pos).ne'

end PlanarWitnesses

end PeriodicBoxGreen
