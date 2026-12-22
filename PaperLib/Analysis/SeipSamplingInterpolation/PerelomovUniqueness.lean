module
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds

/-!
# Bargmann–Fock Product Algebra, Generalized Sigma Functions, and Perelomov Uniqueness

Monotonicity and pointwise product algebra of Bargmann–Fock spaces, sets of uniqueness and their
phase-space symmetries, the generalized Weierstrass–Jacobi sigma function for arbitrary `τ` with
`0 < τ.im`, and Perelomov's critical-density characterization of planar lattice uniqueness sets:

1. **Monotonicity & product algebra (`BargmannFockSpace.mono`, `BargmannFockSpace.mul`)**:
   inclusion `BargmannFockSpace α →L[ℂ] BargmannFockSpace β` (`0 < α ≤ β`) and pointwise product
   into `BargmannFockSpace (α + β)` with `‖F · G‖² ≤ ((α + β) / β) * ‖F‖² * ‖G‖²`.
2. **Uniqueness sets & symmetries (`IsFockUniquenessSet`)**: monotonicity, weight anti-monotonicity,
   sampling/density sufficiency, and translation, dilation, and conjugation invariance.
3. **Generalized sigma function (`modularLatticeSigma`)**: entire function for `0 < τ.im` with
   simple zeros on `ℤ + ℤ τ` and `(ℤ + ℤ τ)`-periodic Gaussian-weighted modulus.
4. **Perelomov's theorem**: `IsFockUniquenessSet α Λ ↔ α / π ≤ D⁻(Λ)` for two-generator spans,
   full `ℤ`-lattices, and nonsingular `2 × 2` real matrix / `GL₂(ℝ)` lattices and translates.

## Main declarations

- `Complex.instFactAddPos`, `Complex.BargmannFockSpace.mono`, `Complex.BargmannFockSpace.mul`,
  `Complex.BargmannFockSpace.norm_mono_sq_le`, `Complex.BargmannFockSpace.norm_mul_sq_le`
- `Complex.IsFockUniquenessSet`, `Complex.isFockUniquenessSet_of_isSamplingSet`,
  `Complex.IsFockUniquenessSet.anti_weight`, `Complex.isFockUniquenessSet_image_add_left_iff`,
  `Complex.isFockUniquenessSet_image_mul_left_iff`, `Complex.isFockUniquenessSet_image_conj_iff`,
  `Complex.lowerBeurlingDensity_image_conj`
- `Complex.modularLatticeSigma`, `Complex.differentiable_modularLatticeSigma`,
  `Complex.modularLatticeSigma_eq_zero_iff`, `Complex.analyticOrderAt_modularLatticeSigma_lattice`,
  `Complex.norm_modularLatticeSigma_mul_exp_add_lattice`
- `Complex.isFockUniquenessSet_span_int_pair_iff`, `Complex.isFockUniquenessSet_zLattice_iff`,
  `Complex.isFockUniquenessSet_zLattice_iff_covolume`, `Complex.realMatrixLattice`,
  `Complex.lowerBeurlingDensity_realMatrixLattice`,
  `Complex.isFockUniquenessSet_realMatrixLattice_iff`,
  `Complex.isFockUniquenessSet_shifted_realMatrixLattice_iff`,
  `Complex.isFockUniquenessSet_pi_gaussianIntegers`,
  `Complex.not_isFockUniquenessSet_pi_two_mul_gaussianIntegers`

## References

* Philipp Grohs, Lukas Liehr, Martin Rathmair, *Multi-window STFT phase retrieval: lattice
  uniqueness*, arXiv:2207.10620 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory Filter Metric Set Module TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Monotonicity and Product Algebra of Bargmann–Fock Spaces -/

/-- Positivity of the summed Gaussian scale parameter `α + β` when `0 < α` and `0 < β`. -/
scoped instance instFactAddPos (α β : ℝ) [hα : Fact (0 < α)] [hβ : Fact (0 < β)] :
    Fact (0 < α + β) := ⟨add_pos hα.out hβ.out⟩

/-- Positivity of the critical Bargmann–Fock weight `π > 0`. -/
scoped instance instFactPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

namespace BargmannFockSpace

private lemma mono_integrand_le {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hαβ : α ≤ β) (f : BargmannFockSpace α) (z : ℂ) :
    ((β / π) * Real.exp (-β * ‖z‖ ^ 2)) • ‖f z‖ ^ 2 ≤
      (β / α) * (((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • ‖f z‖ ^ 2) := by
  have hα_pos : 0 < α := hα.out; have hba_nn : 0 ≤ β / α := div_nonneg hβ.out.le hα_pos.le
  have hexp : Real.exp (-β * ‖z‖ ^ 2) ≤ Real.exp (-α * ‖z‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖])
  rw [smul_eq_mul, smul_eq_mul]
  calc ((β / π) * Real.exp (-β * ‖z‖ ^ 2)) * ‖f z‖ ^ 2
      = (β / α) * (((α / π) * Real.exp (-β * ‖z‖ ^ 2)) * ‖f z‖ ^ 2) := by field_simp [hα_pos.ne']
    _ ≤ (β / α) * (((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2) := by gcongr

private lemma memLp_of_le {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hαβ : α ≤ β) (f : BargmannFockSpace α) :
    MemLp (f : ℂ → ℂ) 2 (gaussianPlanarMeasure β) := by
  have := hβ.out; have := f.continuous
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    integrable_gaussianPlanarMeasure_iff hβ.out.le]
  refine (((integrable_gaussianPlanarMeasure_iff hα.out.le).mp f.integrable_norm_sq).const_mul
    (β / α)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity)]; exact mono_integrand_le hαβ f z

private def monoLinear (α β : ℝ) [Fact (0 < α)] [Fact (0 < β)] (hαβ : α ≤ β) :
    BargmannFockSpace α →ₗ[ℂ] BargmannFockSpace β where
  toFun f := ofEntire f.differentiable (memLp_of_le hαβ f)
  map_add' f g := RKHS.ext fun z ↦ by simp
  map_smul' c f := RKHS.ext fun z ↦ by simp

private lemma norm_monoLinear_sq_le {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hαβ : α ≤ β) (f : BargmannFockSpace α) :
    ‖monoLinear α β hαβ f‖ ^ 2 ≤ (β / α) * ‖f‖ ^ 2 := by
  have hint_l : Integrable (fun z : ℂ ↦ ((β / π) * Real.exp (-β * ‖z‖ ^ 2)) • ‖f z‖ ^ 2) volume :=
    (integrable_gaussianPlanarMeasure_iff hβ.out.le).mp
      ((memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (memLp_of_le hαβ f))
  have hint_r :=
    ((integrable_gaussianPlanarMeasure_iff hα.out.le).mp f.integrable_norm_sq).const_mul (β / α)
  rw [norm_sq_eq_integral (monoLinear α β hαβ f), norm_sq_eq_integral f,
    integral_gaussianPlanarMeasure hβ.out.le, integral_gaussianPlanarMeasure hα.out.le,
    ← integral_const_mul (β / α)]
  exact (integral_congr_ae (ae_of_all _ fun z ↦ by simp [monoLinear])).trans_le
    (integral_mono hint_l hint_r (mono_integrand_le hαβ f))

/-- Continuous inclusion `BargmannFockSpace α →L[ℂ] BargmannFockSpace β` for `0 < α ≤ β`. -/
def mono (α β : ℝ) [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (hαβ : α ≤ β) :
    BargmannFockSpace α →L[ℂ] BargmannFockSpace β :=
  (monoLinear α β hαβ).mkContinuous (Real.sqrt (β / α)) fun f ↦ by
    rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (div_nonneg hβ.out.le hα.out.le)]
    exact Real.le_sqrt_of_sq_le (norm_monoLinear_sq_le hαβ f)

section MonotonicityAPI

variable {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]

/-- Function-level characterization of `BargmannFockSpace.mono`. -/
theorem mono_def (hαβ : α ≤ β) (f : BargmannFockSpace α) :
    (mono α β hαβ f : ℂ → ℂ) = (f : ℂ → ℂ) := by ext z; simp [mono, monoLinear]

/-- Pointwise evaluation of `BargmannFockSpace.mono`. -/
@[simp, grind =] theorem mono_apply (hαβ : α ≤ β) (f : BargmannFockSpace α) (z : ℂ) :
    mono α β hαβ f z = f z := by simp [mono, monoLinear]

/-- Sharp squared-norm estimate `‖BargmannFockSpace.mono α β hαβ f‖ ^ 2 ≤ (β / α) * ‖f‖ ^ 2`. -/
theorem norm_mono_sq_le (hαβ : α ≤ β) (f : BargmannFockSpace α) :
    ‖mono α β hαβ f‖ ^ 2 ≤ (β / α) * ‖f‖ ^ 2 := by simpa [mono] using norm_monoLinear_sq_le hαβ f

end MonotonicityAPI

section ProductAlgebra

variable {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]

private lemma mul_integrand_le (F : BargmannFockSpace α) (G : BargmannFockSpace β) (z : ℂ) :
    (((α + β) / π) * Real.exp (-(α + β) * ‖z‖ ^ 2)) • ‖F z * G z‖ ^ 2 ≤
      (((α + β) / β) * ‖F‖ ^ 2) * (((β / π) * Real.exp (-β * ‖z‖ ^ 2)) • ‖G z‖ ^ 2) := by
  have hβ_pos : 0 < β := hβ.out
  have hq_nn : 0 ≤ (α + β) / β := div_nonneg (add_pos hα.out hβ_pos).le hβ_pos.le
  have hF_sq : ‖F z‖ ^ 2 ≤ Real.exp (α * ‖z‖ ^ 2) * ‖F‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (F.norm_apply_le z) 2
    rwa [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      show 2 * (α / 2 * ‖z‖ ^ 2) = α * ‖z‖ ^ 2 by ring] at h1
  have hexp : Real.exp (-(α + β) * ‖z‖ ^ 2) =
      Real.exp (-α * ‖z‖ ^ 2) * Real.exp (-β * ‖z‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hF_exp : Real.exp (-α * ‖z‖ ^ 2) * ‖F z‖ ^ 2 ≤ ‖F‖ ^ 2 :=
    calc Real.exp (-α * ‖z‖ ^ 2) * ‖F z‖ ^ 2
        ≤ Real.exp (-α * ‖z‖ ^ 2) * (Real.exp (α * ‖z‖ ^ 2) * ‖F‖ ^ 2) := by gcongr
      _ = (Real.exp (-α * ‖z‖ ^ 2) * Real.exp (α * ‖z‖ ^ 2)) * ‖F‖ ^ 2 := by ring
      _ = ‖F‖ ^ 2 := by rw [← Real.exp_add]; simp
  rw [smul_eq_mul, smul_eq_mul, norm_mul, mul_pow, hexp]
  calc (((α + β) / π) * (Real.exp (-α * ‖z‖ ^ 2) * Real.exp (-β * ‖z‖ ^ 2))) *
          (‖F z‖ ^ 2 * ‖G z‖ ^ 2)
      = ((α + β) / β) * (Real.exp (-α * ‖z‖ ^ 2) * ‖F z‖ ^ 2) *
          (((β / π) * Real.exp (-β * ‖z‖ ^ 2)) * ‖G z‖ ^ 2) := by
        field_simp [hβ_pos.ne', Real.pi_pos.ne']
    _ ≤ ((α + β) / β) * ‖F‖ ^ 2 * (((β / π) * Real.exp (-β * ‖z‖ ^ 2)) * ‖G z‖ ^ 2) := by gcongr

private lemma memLp_mul (F : BargmannFockSpace α) (G : BargmannFockSpace β) :
    MemLp (fun z : ℂ ↦ F z * G z) 2 (gaussianPlanarMeasure (α + β)) := by
  have hsum_pos : 0 < α + β := add_pos hα.out hβ.out
  have := F.continuous; have := G.continuous
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    integrable_gaussianPlanarMeasure_iff hsum_pos.le]
  refine (((integrable_gaussianPlanarMeasure_iff hβ.out.le).mp G.integrable_norm_sq).const_mul
    (((α + β) / β) * ‖F‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity)]; exact mul_integrand_le F G z

/-- Pointwise multiplication `F · G ∈ BargmannFockSpace (α + β)`. -/
def mul (F : BargmannFockSpace α) (G : BargmannFockSpace β) : BargmannFockSpace (α + β) :=
  ofEntire (F.differentiable.mul G.differentiable) (memLp_mul F G)

/-- Function-level characterization of `BargmannFockSpace.mul`. -/
theorem mul_def (F : BargmannFockSpace α) (G : BargmannFockSpace β) :
    (mul F G : ℂ → ℂ) = fun z ↦ F z * G z := by ext z; simp [mul]

/-- Pointwise evaluation of `BargmannFockSpace.mul`. -/
@[simp, grind =] theorem mul_apply (F : BargmannFockSpace α) (G : BargmannFockSpace β) (z : ℂ) :
    mul F G z = F z * G z := by simp [mul]

/-- Right additivity of `BargmannFockSpace.mul`. -/
theorem mul_add (F : BargmannFockSpace α) (G₁ G₂ : BargmannFockSpace β) :
    mul F (G₁ + G₂) = mul F G₁ + mul F G₂ := by ext z; simp [_root_.mul_add]

/-- Left additivity of `BargmannFockSpace.mul`. -/
theorem add_mul (F₁ F₂ : BargmannFockSpace α) (G : BargmannFockSpace β) :
    mul (F₁ + F₂) G = mul F₁ G + mul F₂ G := by ext z; simp [_root_.add_mul]

/-- Left scalar linearity of `BargmannFockSpace.mul`. -/
theorem smul_mul (c : ℂ) (F : BargmannFockSpace α) (G : BargmannFockSpace β) :
    mul (c • F) G = c • mul F G := by ext z; simp [mul_assoc]

/-- Right scalar linearity of `BargmannFockSpace.mul`. -/
theorem mul_smul (c : ℂ) (F : BargmannFockSpace α) (G : BargmannFockSpace β) :
    mul F (c • G) = c • mul F G := by ext z; simp; ring

/-- Right zero annihilation of `BargmannFockSpace.mul`. -/
@[simp] theorem mul_zero (F : BargmannFockSpace α) : mul F (0 : BargmannFockSpace β) = 0 := by
  ext z; simp

/-- Left zero annihilation of `BargmannFockSpace.mul`. -/
@[simp] theorem zero_mul (G : BargmannFockSpace β) : mul (0 : BargmannFockSpace α) G = 0 := by
  ext z; simp

/-- Sharp norm estimate `‖mul F G‖ ^ 2 ≤ ((α + β) / β) * ‖F‖ ^ 2 * ‖G‖ ^ 2`. -/
theorem norm_mul_sq_le (F : BargmannFockSpace α) (G : BargmannFockSpace β) :
    ‖mul F G‖ ^ 2 ≤ ((α + β) / β) * ‖F‖ ^ 2 * ‖G‖ ^ 2 := by
  have hsum_pos : 0 < α + β := add_pos hα.out hβ.out
  have hint_l := (integrable_gaussianPlanarMeasure_iff hsum_pos.le).mp
    ((memLp_two_iff_integrable_sq_norm
      (by have := F.continuous; have := G.continuous; fun_prop)).mp (memLp_mul F G))
  have hint_r := ((integrable_gaussianPlanarMeasure_iff hβ.out.le).mp
    G.integrable_norm_sq).const_mul (((α + β) / β) * ‖F‖ ^ 2)
  rw [norm_sq_eq_integral (mul F G), norm_sq_eq_integral G,
    integral_gaussianPlanarMeasure hsum_pos.le, integral_gaussianPlanarMeasure hβ.out.le,
    ← integral_const_mul (((α + β) / β) * ‖F‖ ^ 2)]
  exact (integral_congr_ae (ae_of_all _ fun z ↦ by simp)).trans_le
    (integral_mono hint_l hint_r (mul_integrand_le F G))

end ProductAlgebra

end BargmannFockSpace

/-! ### 2. Sets of Uniqueness and Phase-Space Symmetries -/

/-- A subset `Z : Set ℂ` is a *set of uniqueness* for `BargmannFockSpace α` if every element
vanishing on `Z` is identically zero. -/
@[expose] def IsFockUniquenessSet (α : ℝ) [Fact (0 < α)] (Z : Set ℂ) : Prop :=
  ∀ f : BargmannFockSpace α, (∀ z ∈ Z, f z = 0) → f = 0

/-- Definitional equation for `Complex.IsFockUniquenessSet`. -/
theorem isFockUniquenessSet_def (α : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    IsFockUniquenessSet α Z = ∀ f : BargmannFockSpace α, (∀ z ∈ Z, f z = 0) → f = 0 := rfl

/-- Characterization of `Complex.IsFockUniquenessSet`. -/
@[simp, grind =] theorem isFockUniquenessSet_iff {α : ℝ} [Fact (0 < α)] {Z : Set ℂ} :
    IsFockUniquenessSet α Z ↔ ∀ f : BargmannFockSpace α, (∀ z ∈ Z, f z = 0) → f = 0 := Iff.rfl

section UniquenessAPI

/-- Monotonicity of uniqueness sets under set inclusion. -/
theorem IsFockUniquenessSet.mono {α : ℝ} [Fact (0 < α)] {Z₁ Z₂ : Set ℂ} (hsub : Z₁ ⊆ Z₂)
    (hZ₁ : IsFockUniquenessSet α Z₁) : IsFockUniquenessSet α Z₂ :=
  fun f hf ↦ hZ₁ f fun z hz ↦ hf z (hsub hz)

/-- Every `(A, B)`-sampling set for `BargmannFockSpace α` is a uniqueness set. -/
theorem isFockUniquenessSet_of_isSamplingSet {α : ℝ} [Fact (0 < α)] {Z : Set ℂ} {A B : ℝ}
    (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Z A B) : IsFockUniquenessSet α Z := by
  intro f hf; obtain ⟨hA, _, _, hbound⟩ := RKHS.isSamplingSet_iff.mp hs
  obtain ⟨_, hle, _⟩ := hbound f
  rw [show (∑' x : Z, ‖f x‖ ^ 2 / ‖RKHS.scalarKer (BargmannFockSpace α) x‖ ^ 2) = 0 by
    simp [fun x : Z ↦ hf x.val x.property]] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hA) (sq_nonneg _)))

/-- Weight anti-monotonicity (`0 < α ≤ β`): `IsFockUniquenessSet β Z → IsFockUniquenessSet α Z`. -/
theorem IsFockUniquenessSet.anti_weight {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (hαβ : α ≤ β)
    {Z : Set ℂ} (hZ : IsFockUniquenessSet β Z) : IsFockUniquenessSet α Z := fun f hf ↦ by
  have h0 : BargmannFockSpace.mono α β hαβ f = 0 :=
    hZ _ fun z hz ↦ by rw [BargmannFockSpace.mono_apply, hf z hz]
  exact RKHS.ext fun z ↦ by simpa [BargmannFockSpace.mono_apply] using DFunLike.congr_fun h0 z

/-- Supercritical lower Beurling density implies uniqueness for sets with bounded disk counts. -/
theorem isFockUniquenessSet_of_div_pi_lt_lowerBeurlingDensity {α : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hB : HasBoundedDiskCounts Z) (hd : α / Real.pi < lowerBeurlingDensity Z) :
    IsFockUniquenessSet α Z := fun _ hf ↦ eq_zero_of_div_pi_lt_lowerBeurlingDensity hB hd hf

/-- Uniformly discrete sets with `α / π < D⁻(Z)` are uniqueness sets for `BargmannFockSpace α`. -/
theorem isFockUniquenessSet_of_isUniformlyDiscrete {α : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ : Metric.IsUniformlyDiscrete Z) (hd : α / Real.pi < lowerBeurlingDensity Z) :
    IsFockUniquenessSet α Z :=
  isFockUniquenessSet_of_div_pi_lt_lowerBeurlingDensity hZ.hasBoundedDiskCounts hd

/-- Right translation invariance of `IsFockUniquenessSet`. -/
theorem isFockUniquenessSet_image_add_right_iff {α : ℝ} [Fact (0 < α)] (Z : Set ℂ) (v : ℂ) :
    IsFockUniquenessSet α ((· + v) '' Z) ↔ IsFockUniquenessSet α Z := by
  have hshift : ∀ (u : ℂ) (S : Set ℂ), IsFockUniquenessSet α S →
      IsFockUniquenessSet α ((· + u) '' S) := fun u S hS f hf ↦
    (weylTranslation α (-u)).injective (by simpa using (hS _ fun z hz ↦ by
      rw [weylTranslation_apply, sub_neg_eq_add, hf (z + u) ⟨z, hz, rfl⟩, zero_mul] :
        weylTranslation α (-u) f = 0))
  refine ⟨fun h ↦ ?_, hshift v Z⟩
  have heq : (· + (-v)) '' ((· + v) '' Z) = Z := by
    ext z; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz]; simpa using hx, fun hz ↦ ⟨z, hz, by ring⟩⟩
  exact heq ▸ hshift (-v) ((· + v) '' Z) h

/-- Left translation invariance of `IsFockUniquenessSet`. -/
theorem isFockUniquenessSet_image_add_left_iff {α : ℝ} [Fact (0 < α)] (Z : Set ℂ) (v : ℂ) :
    IsFockUniquenessSet α ((v + ·) '' Z) ↔ IsFockUniquenessSet α Z := by
  rw [show (v + ·) '' Z = (· + v) '' Z by ext w; simp [add_comm]]
  exact isFockUniquenessSet_image_add_right_iff Z v

/-- Scale dilation covariance of `IsFockUniquenessSet`. -/
theorem isFockUniquenessSet_image_mul_left_iff {α : ℝ} [Fact (0 < α)] (Z : Set ℂ)
    (c : ℂ) [hc : NeZero c] :
    IsFockUniquenessSet (α / ‖c‖ ^ 2) ((c * ·) '' Z) ↔ IsFockUniquenessSet α Z := by
  let D := fockDilation α c
  refine ⟨fun h f hf ↦ D.injective (by simpa using (h _ fun w ⟨z, hz, hw⟩ ↦ by
      rw [← hw]; change D f (c * z) = 0
      rw [fockDilation_apply, mul_div_cancel_left₀ _ hc.out, hf z hz] : D f = 0)),
    fun h g hg ↦ D.symm.injective (by simpa using (h _ fun z hz ↦ by
      rw [fockDilation_symm_apply, hg (c * z) ⟨z, hz, rfl⟩] : D.symm g = 0))⟩

private lemma image_conj_eq_preimage_conj (Z : Set ℂ) :
    (starRingEnd ℂ : ℂ → ℂ) '' Z = (starRingEnd ℂ : ℂ → ℂ) ⁻¹' Z := by
  ext z; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rwa [← hwz, Complex.conj_conj],
    fun hz ↦ ⟨conj z, hz, Complex.conj_conj z⟩⟩

private lemma image_conj_inter_closedBall (Z : Set ℂ) (z : ℂ) (r : ℝ) :
    ((starRingEnd ℂ : ℂ → ℂ) '' Z) ∩ closedBall z r =
      (starRingEnd ℂ : ℂ → ℂ) '' (Z ∩ closedBall (conj z) r) := by
  ext w; simp only [mem_inter_iff, mem_image, mem_closedBall, dist_eq_norm]
  exact ⟨fun ⟨⟨x, hx, hxw⟩, hd⟩ ↦ ⟨x, ⟨hx, by
      rw [← hxw] at hd; rwa [← Complex.norm_conj, map_sub, Complex.conj_conj]⟩, hxw⟩,
    fun ⟨x, ⟨hx, hd⟩, hxw⟩ ↦ ⟨⟨x, hx, hxw⟩, by
      rw [← hxw]; rwa [← Complex.norm_conj, map_sub, Complex.conj_conj] at hd⟩⟩

/-- Bounded closed-disk counts are preserved under complex conjugation. -/
theorem hasBoundedDiskCounts_image_conj {Z : Set ℂ} (hZ : HasBoundedDiskCounts Z) :
    HasBoundedDiskCounts ((starRingEnd ℂ : ℂ → ℂ) '' Z) := by
  rw [hasBoundedDiskCounts_iff] at hZ ⊢; obtain ⟨r, hr, K, hK⟩ := hZ; refine ⟨r, hr, K, fun z ↦ ?_⟩
  rw [image_conj_inter_closedBall]
  exact ⟨(hK (conj z)).1.image _,
    (Set.ncard_image_of_injective _ (starRingEnd ℂ).injective).trans_le (hK (conj z)).2⟩

/-- Uniform discreteness is invariant under complex conjugation. -/
theorem isUniformlyDiscrete_image_conj_iff (Z : Set ℂ) :
    Metric.IsUniformlyDiscrete ((starRingEnd ℂ : ℂ → ℂ) '' Z) ↔ Metric.IsUniformlyDiscrete Z := by
  simp only [Metric.isUniformlyDiscrete_iff, dist_eq_norm]
  refine ⟨fun ⟨δ, hδ, hpair⟩ ↦ ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩, fun ⟨δ, hδ, hpair⟩ ↦ ⟨δ, hδ, ?_⟩⟩
  · simpa [← map_sub, Complex.norm_conj] using hpair (conj x) ⟨x, hx, rfl⟩ (conj y) ⟨y, hy, rfl⟩
      (fun h ↦ hxy ((starRingEnd ℂ).injective h))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    simpa [← map_sub, Complex.norm_conj] using hpair x hx y hy fun h ↦ hne (congrArg conj h)

/-- Lower Beurling density is invariant under complex conjugation (`conj '' Z`). -/
theorem lowerBeurlingDensity_image_conj (Z : Set ℂ) :
    lowerBeurlingDensity ((starRingEnd ℂ : ℂ → ℂ) '' Z) = lowerBeurlingDensity Z := by
  have hset : ∀ r : ℝ,
      ((fun z : ℂ ↦ (((starRingEnd ℂ : ℂ → ℂ) '' Z) ∩ closedBall z r).ncard) '' univ) =
        ((fun z : ℂ ↦ (Z ∩ closedBall z r).ncard) '' univ) := fun r ↦ by
    ext n; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨conj z, by
        rwa [image_conj_inter_closedBall, Set.ncard_image_of_injective _ (starRingEnd ℂ).injective]
          at hz⟩, fun ⟨z, hz⟩ ↦ ⟨conj z, by
        rw [image_conj_inter_closedBall, Complex.conj_conj,
          Set.ncard_image_of_injective _ (starRingEnd ℂ).injective, hz]⟩⟩
  simp only [lowerBeurlingDensity_def, minDiskCount_def, hset]

/-- Lower Beurling density is invariant under complex conjugation (`conj ⁻¹' Z`). -/
theorem lowerBeurlingDensity_preimage_conj (Z : Set ℂ) :
    lowerBeurlingDensity ((starRingEnd ℂ : ℂ → ℂ) ⁻¹' Z) = lowerBeurlingDensity Z := by
  rw [← image_conj_eq_preimage_conj, lowerBeurlingDensity_image_conj]

private lemma map_conj_volume :
    Measure.map (starRingEnd ℂ : ℂ → ℂ) (volume : Measure ℂ) = volume := by
  let L : ℂ →ₗ[ℝ] ℂ := (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
  have hdet : LinearMap.det L = -1 := Complex.det_conjLIE
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := L)
    (by rw [hdet]; norm_num)
  change Measure.map (starRingEnd ℂ : ℂ → ℂ) (volume : Measure ℂ) = _ at h
  rwa [hdet, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] at h

private lemma memLp_conj_comp_conj {α : ℝ} [hα : Fact (0 < α)] (f : BargmannFockSpace α) :
    MemLp (fun z : ℂ ↦ conj (f (conj z))) 2 (gaussianPlanarMeasure α) := by
  have := f.continuous
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    integrable_gaussianPlanarMeasure_iff hα.out.le]
  have he : MeasurableEmbedding (starRingEnd ℂ : ℂ → ℂ) :=
    Complex.conjLIE.toHomeomorph.measurableEmbedding
  have hint := (integrable_gaussianPlanarMeasure_iff hα.out.le).mp f.integrable_norm_sq
  rw [← map_conj_volume, he.integrable_map_iff] at hint
  exact hint.congr (ae_of_all _ fun z ↦ by
    change ((α / π) * Real.exp (-α * ‖conj z‖ ^ 2)) • ‖f (conj z)‖ ^ 2 = _; simp)

private def fockConj {α : ℝ} [Fact (0 < α)] (f : BargmannFockSpace α) : BargmannFockSpace α :=
  BargmannFockSpace.ofEntire
    (fun z ↦ differentiableAt_star_conj_iff.mpr (f.differentiable (conj z)))
    (memLp_conj_comp_conj f)

/-- Conjugation invariance of `IsFockUniquenessSet` (`conj '' Z`). -/
theorem isFockUniquenessSet_image_conj_iff {α : ℝ} [Fact (0 < α)] (Z : Set ℂ) :
    IsFockUniquenessSet α ((starRingEnd ℂ : ℂ → ℂ) '' Z) ↔ IsFockUniquenessSet α Z := by
  have hstep : ∀ S : Set ℂ, IsFockUniquenessSet α S →
      IsFockUniquenessSet α ((starRingEnd ℂ : ℂ → ℂ) '' S) := fun S hS f hf ↦ by
    have h0 : fockConj f = 0 := hS _ fun z hz ↦ by simp [fockConj, hf (conj z) ⟨z, hz, rfl⟩]
    exact RKHS.ext fun z ↦ by
      simpa [fockConj] using congrArg conj (DFunLike.congr_fun h0 (conj z))
  refine ⟨fun h ↦ ?_, hstep Z⟩
  have heq : (starRingEnd ℂ : ℂ → ℂ) '' ((starRingEnd ℂ : ℂ → ℂ) '' Z) = Z := by
    ext z; simp only [mem_image, exists_exists_and_eq_and, Complex.conj_conj, exists_eq_right]
  exact heq ▸ hstep _ h

/-- Conjugation invariance of `IsFockUniquenessSet` (`conj ⁻¹' Z`). -/
theorem isFockUniquenessSet_preimage_conj_iff {α : ℝ} [Fact (0 < α)] (Z : Set ℂ) :
    IsFockUniquenessSet α ((starRingEnd ℂ : ℂ → ℂ) ⁻¹' Z) ↔ IsFockUniquenessSet α Z := by
  rw [← image_conj_eq_preimage_conj, isFockUniquenessSet_image_conj_iff]

end UniquenessAPI

/-! ### 3. Generalized Weierstrass–Jacobi Sigma Function -/

section ModularLatticeSigma

private lemma int_shift_real_eq {f : ℂ → ℝ} {t : ℂ} (h : ∀ z, f (z + t) = f z) (k : ℤ) (z : ℂ) :
    f (z + (k : ℂ) * t) = f z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, h, ih]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
    have hstep := h (z + (-k : ℤ) * t - t); rw [sub_add_cancel] at hstep; rw [← hstep, ih]

private def shiftedTheta (τ z : ℂ) : ℂ := jacobiTheta₂ (z + (1 + τ) / 2) τ

private lemma differentiable_shiftedTheta {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (shiftedTheta τ) := fun z ↦
  (differentiableAt_jacobiTheta₂_fst (z + (1 + τ) / 2) hτ).comp z
    (differentiableAt_id.add (differentiableAt_const _))

private lemma shiftedTheta_add_one (τ z : ℂ) : shiftedTheta τ (z + 1) = shiftedTheta τ z := by
  simpa only [shiftedTheta, add_right_comm] using jacobiTheta₂_add_left (z + (1 + τ) / 2) τ

private lemma shiftedTheta_add_tau (τ z : ℂ) :
    shiftedTheta τ (z + τ) = -cexp (-2 * π * I * τ - 2 * π * I * z) * shiftedTheta τ z := by
  simp only [shiftedTheta, show z + τ + (1 + τ) / 2 = z + (1 + τ) / 2 + τ by ring]
  rw [jacobiTheta₂_add_left']; congr 1
  rw [show -π * I * (τ + 2 * (z + (1 + τ) / 2)) = (-2 * π * I * τ - 2 * π * I * z) + (-π * I) by
    ring, Complex.exp_add, show (-π * I : ℂ) = -(π * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; ring

private lemma shiftedTheta_zero (τ : ℂ) : shiftedTheta τ 0 = 0 := by
  have h1 : jacobiTheta₂ ((1 + τ) / 2) τ = jacobiTheta₂ (-((1 + τ) / 2) + τ + 1) τ := by
    congr 1; ring
  rw [jacobiTheta₂_add_left, jacobiTheta₂_add_left', jacobiTheta₂_neg_left,
    show -π * I * (τ + 2 * -((1 + τ) / 2)) = π * I by ring, Complex.exp_pi_mul_I, neg_one_mul] at h1
  have h2 : (2 : ℂ) * jacobiTheta₂ ((1 + τ) / 2) τ = 0 := by linear_combination h1
  simpa [shiftedTheta] using (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exists_shiftedTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ z : ℂ, shiftedTheta τ z ≠ 0 := by
  have hcont : ∀ n : ℤ, Continuous (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ) := fun n ↦ by
    unfold jacobiTheta₂_term; fun_prop
  have hF_int : ∀ n : ℤ, IntegrableOn (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ) (Ioc 0 1) :=
    fun n ↦ (hcont n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun n : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖jacobiTheta₂_term n (x : ℂ) τ‖) :=
    (summable_pow_mul_jacobiTheta₂_term_bound 0 hτ 0).congr fun n ↦ by
      have hn : ∀ x : ℝ, ‖jacobiTheta₂_term n (x : ℂ) τ‖ = Real.exp (-π * (τ.im * (n : ℝ) ^ 2)) :=
        fun x ↦ by rw [norm_jacobiTheta₂_term]; simp; ring_nf
      simp_rw [hn, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]; simp
  have hint_tsum := integral_tsum_of_summable_integral_norm hF_int hnorm_sum
  have htsum_eq : (∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ) = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, show (fun x : ℝ ↦ jacobiTheta₂ (x : ℂ) τ) =
      fun x : ℝ ↦ ∑' n : ℤ, jacobiTheta₂_term n (x : ℂ) τ from rfl, ← hint_tsum]
    have hterm_int : ∀ n : ℤ, ∫ x in Ioc (0 : ℝ) 1, jacobiTheta₂_term n (x : ℂ) τ =
        if n = 0 then (1 : ℂ) else 0 := fun n ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one, show
        (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ) = fun x : ℝ ↦
          cexp (π * I * (n : ℂ) ^ 2 * τ) * cexp ((2 * π * I * (n : ℂ)) * x) by
          ext x; rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring,
        intervalIntegral.integral_const_mul]
      by_cases hn : n = 0
      · subst hn; simp
      · have hexp1 : cexp (2 * π * I * (n : ℂ)) = 1 := Complex.exp_eq_one_iff.mpr ⟨n, by ring⟩
        rw [integral_exp_mul_complex (by simp [Real.pi_ne_zero, Complex.I_ne_zero, hn])]
        simp [hexp1, hn]
    simp_rw [hterm_int]; simp
  by_contra! hall
  have hzero : (∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun x _ ↦ by
      simpa [shiftedTheta] using hall ((x : ℂ) - (1 + τ) / 2)), intervalIntegral.integral_zero]
  exact zero_ne_one (hzero.symm.trans htsum_eq)

/-- Generalized Weierstrass–Jacobi sigma function for modular parameter `τ` (`0 < τ.im`):
`σ_τ(z) = exp ((π / (2 * τ.im)) * z ^ 2 + π * I * z) * jacobiTheta₂ (z + (1 + τ) / 2) τ`. -/
@[expose] def modularLatticeSigma (τ : ℂ) (z : ℂ) : ℂ :=
  cexp ((π / (2 * τ.im) : ℂ) * z ^ 2 + π * I * z) * jacobiTheta₂ (z + (1 + τ) / 2) τ

/-- Definitional formula for `Complex.modularLatticeSigma`. -/
theorem modularLatticeSigma_def (τ : ℂ) (z : ℂ) :
    modularLatticeSigma τ z =
      cexp ((π / (2 * τ.im) : ℂ) * z ^ 2 + π * I * z) * jacobiTheta₂ (z + (1 + τ) / 2) τ := rfl

/-- For `0 < τ.im`, `Complex.modularLatticeSigma τ` is an entire function. -/
theorem differentiable_modularLatticeSigma {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (modularLatticeSigma τ) := by
  have := differentiable_shiftedTheta hτ
  change Differentiable ℂ (fun z ↦ cexp ((π / (2 * τ.im) : ℂ) * z ^ 2 + π * I * z) *
    shiftedTheta τ z)
  fun_prop

/-- Exact `(ℤ + ℤ τ)`-periodicity of the Gaussian-weighted modulus of `modularLatticeSigma τ`. -/
theorem norm_modularLatticeSigma_mul_exp_add_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (m n : ℤ) :
    ‖modularLatticeSigma τ (z + ((m : ℂ) + (n : ℂ) * τ))‖ *
        Real.exp (-(π / (2 * τ.im)) * ‖z + ((m : ℂ) + (n : ℂ) * τ)‖ ^ 2) =
      ‖modularLatticeSigma τ z‖ * Real.exp (-(π / (2 * τ.im)) * ‖z‖ ^ 2) := by
  let u : ℂ → ℝ := fun w ↦ ‖modularLatticeSigma τ w‖ * Real.exp (-(π / (2 * τ.im)) * ‖w‖ ^ 2)
  have hu_simpl : ∀ w : ℂ,
      u w = Real.exp (-(π / τ.im) * w.im ^ 2 - π * w.im) * ‖shiftedTheta τ w‖ := fun w ↦ by
    have hre1 : (((π / (2 * τ.im) : ℂ) * w ^ 2 + π * I * w)).re =
        (π / (2 * τ.im)) * (w.re ^ 2 - w.im ^ 2) - π * w.im := by
      rw [show ((π / (2 * τ.im) : ℂ)) = (((π / (2 * τ.im) : ℝ) : ℂ)) by push_cast; rfl, add_re,
        Complex.re_ofReal_mul, show w ^ 2 = w * w from sq w, mul_re, mul_assoc,
        Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    dsimp only [u]
    rw [show modularLatticeSigma τ w =
      cexp ((π / (2 * τ.im) : ℂ) * w ^ 2 + π * I * w) * shiftedTheta τ w from rfl,
      norm_mul, Complex.norm_exp, mul_right_comm, ← Real.exp_add, hre1, hns]
    congr 2; field_simp [hτ.ne']; ring
  have hu1 : ∀ w : ℂ, u (w + 1) = u w := fun w ↦ by
    rw [hu_simpl, hu_simpl, shiftedTheta_add_one]; simp
  have huτ : ∀ w : ℂ, u (w + τ) = u w := fun w ↦ by
    have hre2 : (-2 * (π : ℂ) * I * τ - 2 * (π : ℂ) * I * w).re =
        2 * π * τ.im + 2 * π * w.im := by
      rw [show -2 * (π : ℂ) * I * τ - 2 * (π : ℂ) * I * w =
        ((-2 * π : ℝ) : ℂ) * (I * τ) - ((2 * π : ℝ) : ℂ) * (I * w) by push_cast; ring, sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.I_mul_re]; ring
    rw [hu_simpl, hu_simpl, shiftedTheta_add_tau, norm_mul, norm_neg, Complex.norm_exp,
      ← mul_assoc, ← Real.exp_add, hre2, add_im]
    congr 2; field_simp [hτ.ne']; ring
  change u (z + ((m : ℂ) + (n : ℂ) * τ)) = u z
  rw [← add_assoc, int_shift_real_eq huτ n (z + (m : ℂ)),
    show z + (m : ℂ) = z + (m : ℂ) * 1 by ring, int_shift_real_eq hu1 m z]

private lemma shiftedTheta_add_int_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (m n : ℤ) :
    shiftedTheta τ (z + (m : ℂ) + (n : ℂ) * τ) = 0 ↔ shiftedTheta τ z = 0 := by
  have heq := norm_modularLatticeSigma_mul_exp_add_lattice hτ z m n
  have hiff : ∀ w : ℂ, shiftedTheta τ w = 0 ↔
      ‖modularLatticeSigma τ w‖ * Real.exp (-(π / (2 * τ.im)) * ‖w‖ ^ 2) = 0 := fun w ↦ by
    rw [mul_eq_zero_iff_right (Real.exp_ne_zero _), norm_eq_zero, modularLatticeSigma_def,
      mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]; rfl
  rw [hiff, hiff, add_assoc z, heq]

private noncomputable def paraMap (τ : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun u := (u.re : ℂ) + (u.im : ℂ) * τ
  map_add' u v := by simp only [add_re, add_im, ofReal_add]; ring
  map_smul' c u := by simp [Complex.real_smul]; ring

private lemma paraMap_apply (τ u : ℂ) : paraMap τ u = (u.re : ℂ) + (u.im : ℂ) * τ := rfl

private lemma paraMap_injective {τ : ℂ} (hτ : 0 < τ.im) : Function.Injective (paraMap τ) := by
  intro u v huv
  have him : (paraMap τ u).im = (paraMap τ v).im := congrArg Complex.im huv
  have hre : (paraMap τ u).re = (paraMap τ v).re := congrArg Complex.re huv
  simp only [paraMap_apply, add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul, add_zero,
    add_re, mul_re, sub_zero] at him hre
  have huim : u.im = v.im := mul_right_cancel₀ hτ.ne' him
  exact Complex.ext (by linarith [show u.im * τ.re = v.im * τ.re by rw [huim]]) huim

private noncomputable def paraEquiv {τ : ℂ} (hτ : 0 < τ.im) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (paraMap τ) (paraMap_injective hτ)).toContinuousLinearEquiv

private lemma coe_paraEquiv {τ : ℂ} (hτ : 0 < τ.im) : (paraEquiv hτ : ℂ → ℂ) = paraMap τ := rfl

private lemma norm_paraMap_le (τ u : ℂ) : ‖paraMap τ u‖ ≤ (1 + ‖τ‖) * ‖u‖ := by
  rw [paraMap_apply]
  calc ‖(u.re : ℂ) + (u.im : ℂ) * τ‖
      ≤ ‖(u.re : ℂ)‖ + ‖(u.im : ℂ) * τ‖ := norm_add_le _ _
    _ = |u.re| + |u.im| * ‖τ‖ := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖u‖ + ‖u‖ * ‖τ‖ := by gcongr; exacts [Complex.abs_re_le_norm u, Complex.abs_im_le_norm u]
    _ = (1 + ‖τ‖) * ‖u‖ := by ring

private lemma poly_logDeriv_integral {τ z₀ : ℂ} (hτ : 0 < τ.im)
    (poly : Polygon ℂ 4) (hpoly : poly = ⟨![z₀, z₀ + 1, z₀ + 1 + τ, z₀ + τ]⟩)
    (hfr_ne : ∀ w ∈ poly.boundary ℝ, shiftedTheta τ w ≠ 0) :
    ∫ t in (0 : ℝ)..4, deriv poly.boundaryParam t •
      logDeriv (shiftedTheta τ) (poly.boundaryParam t) = 2 * π * I := by
  have han : AnalyticOnNhd ℂ (shiftedTheta τ) Set.univ :=
    (differentiable_shiftedTheta hτ).differentiableOn.analyticOnNhd isOpen_univ
  have hcont_ld : ContinuousOn (logDeriv (shiftedTheta τ)) (poly.boundary ℝ) := fun w hw ↦
    ((han w (mem_univ w)).deriv.continuousAt.div
      (han w (mem_univ w)).differentiableAt.continuousAt (hfr_ne w hw)).continuousWithinAt
  have hc := poly.integral_contourCycle hcont_ld
  rw [Polygon.contourCycle_def, Polygon.contourCurve_def,
    TauCeti.Contour.Cycle.integral_of_raw, Nat.cast_ofNat] at hc
  rw [hc, Fin.sum_univ_four]
  have hld_one : ∀ w : ℂ, logDeriv (shiftedTheta τ) (w + 1) = logDeriv (shiftedTheta τ) w :=
    fun w ↦ by
      simp only [logDeriv_apply, shiftedTheta_add_one]
      have hd1 : HasDerivAt (fun u ↦ shiftedTheta τ (u + 1)) (deriv (shiftedTheta τ) (w + 1)) w :=
        by simpa [Function.comp_def] using
          (differentiable_shiftedTheta hτ (w + 1)).hasDerivAt.comp w ((hasDerivAt_id w).add_const 1)
      rw [hd1.unique (by simpa only [shiftedTheta_add_one] using
        (differentiable_shiftedTheta hτ w).hasDerivAt)]
  have hld_tau : ∀ w : ℂ, shiftedTheta τ w ≠ 0 →
      logDeriv (shiftedTheta τ) (w + τ) = logDeriv (shiftedTheta τ) w - 2 * π * I := fun w hw ↦ by
    have hd1 : HasDerivAt (fun u ↦ shiftedTheta τ (u + τ)) (deriv (shiftedTheta τ) (w + τ)) w := by
      simpa [Function.comp_def] using
        (differentiable_shiftedTheta hτ (w + τ)).hasDerivAt.comp w ((hasDerivAt_id w).add_const τ)
    have hd_lin : HasDerivAt (fun u : ℂ ↦ -2 * π * I * τ - 2 * π * I * u) (-2 * π * I) w := by
      simpa using (hasDerivAt_const w (-2 * π * I * τ)).fun_sub
        ((hasDerivAt_id w).const_mul (2 * π * I))
    have hd2 := (hd_lin.cexp.fun_neg).fun_mul (differentiable_shiftedTheta hτ w).hasDerivAt
    simp only [logDeriv_apply, hd1.unique (by simpa [shiftedTheta_add_tau, mul_comm] using hd2),
      shiftedTheta_add_tau]
    field_simp [neg_ne_zero.mpr (Complex.exp_ne_zero _), hw]; ring
  have he0 : poly.vertices (finRotate 4 0) - poly.vertices 0 = 1 := by simp [hpoly, finRotate_apply]
  have he1 : poly.vertices (finRotate 4 1) - poly.vertices 1 = τ := by simp [hpoly, finRotate_apply]
  have he2 : poly.vertices (finRotate 4 2) - poly.vertices 2 = -1 := by
    simp [hpoly, finRotate_apply]
  have he3 : poly.vertices (finRotate 4 3) - poly.vertices 3 = -τ := by
    simp [hpoly, finRotate_apply]
  have hp0 : ∀ t : ℝ, poly.edgePath ℝ 0 t = z₀ + (t : ℂ) := fun t ↦ by
    simp [hpoly, Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring
  have hp1 : ∀ t : ℝ, poly.edgePath ℝ 1 t = z₀ + (t : ℂ) * τ + 1 := fun t ↦ by
    simp [hpoly, Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring
  have hp2 : ∀ t : ℝ, poly.edgePath ℝ 2 t = z₀ + (((1 - t : ℝ) : ℂ)) + τ := fun t ↦ by
    simp [hpoly, Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring
  have hp3 : ∀ t : ℝ, poly.edgePath ℝ 3 t = z₀ + (((1 - t : ℝ) : ℂ)) * τ := fun t ↦ by
    simp [hpoly, Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring
  have hint13 : (∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (poly.edgePath ℝ 1 t)) =
      ∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (poly.edgePath ℝ 3 t) := by
    have hr : (∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (poly.edgePath ℝ 3 t)) =
        ∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (z₀ + (t : ℂ) * τ) := by
      simp_rw [hp3]; simpa [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ logDeriv (shiftedTheta τ) (z₀ + (t : ℂ) * τ)) (1 : ℝ) (a := 0) (b := 1)
    exact (intervalIntegral.integral_congr fun t _ ↦ by rw [hp1, hld_one]).trans hr.symm
  have hbot_mem : ∀ t ∈ uIcc (0 : ℝ) 1, z₀ + (t : ℂ) ∈ poly.boundary ℝ := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact mem_iUnion.mpr ⟨0, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨t, ht, hp0 t⟩⟩
  have hbot_int : IntervalIntegrable (fun t : ℝ ↦ logDeriv (shiftedTheta τ) (z₀ + (t : ℂ)))
      volume 0 1 := (hcont_ld.comp ((continuous_const.add Complex.continuous_ofReal).continuousOn)
    hbot_mem).intervalIntegrable
  have hint2 : (∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (poly.edgePath ℝ 2 t)) =
      (∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (poly.edgePath ℝ 0 t)) - 2 * π * I := by
    have h2a : (∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (poly.edgePath ℝ 2 t)) =
        ∫ t in (0 : ℝ)..1, logDeriv (shiftedTheta τ) (z₀ + (t : ℂ) + τ) := by
      simp_rw [hp2]; simpa [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ logDeriv (shiftedTheta τ) (z₀ + (t : ℂ) + τ)) (1 : ℝ) (a := 0) (b := 1)
    rw [h2a, intervalIntegral.integral_congr (fun t ht ↦ hld_tau _ (hfr_ne _ (hbot_mem t ht))),
      intervalIntegral.integral_sub hbot_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]; simp_rw [hp0]
  rw [he0, he1, he2, he3, hint13, hint2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private lemma poly_windingNumber_eq_ite {τ : ℂ} (hτ : 0 < τ.im) {x₀ y₀ : ℝ}
    (u₀ v₀ : ℂ) (hu₀ : u₀ = (x₀ : ℂ) + (y₀ : ℂ) * I) (hv₀ : v₀ = u₀ + 1 + I)
    (poly : Polygon ℂ 4) (hpoly : poly = ⟨![paraMap τ u₀, paraMap τ u₀ + 1,
      paraMap τ u₀ + 1 + τ, paraMap τ u₀ + τ]⟩)
    (hbd_sub : poly.boundary ℝ ⊆ paraMap τ '' frontier (Rectangle u₀ v₀))
    {w : ℂ} (hfr_w : w ∉ paraMap τ '' frontier (Rectangle u₀ v₀))
    [Decidable (w ∈ paraMap τ '' Rectangle u₀ v₀)] :
    TauCeti.Contour.windingNumber poly.boundaryParam 0 4 w =
      if w ∈ paraMap τ '' Rectangle u₀ v₀ then 1 else 0 := by
  have hγ_ac : AbsolutelyContinuousOnInterval poly.boundaryParam 0 4 := by
    simpa using poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
  have hclosed : poly.boundaryParam 0 = poly.boundaryParam 4 := by
    simpa using (poly.periodic_boundaryParam 0).symm
  by_cases hw : w ∈ paraMap τ '' Rectangle u₀ v₀
  · simp only [hw, ↓reduceIte]; obtain ⟨u, hu_rect, rfl⟩ := hw
    have hu_int : u ∈ Ioo x₀ (x₀ + 1) ×ℂ Ioo y₀ (y₀ + 1) := by
      simpa [hu₀, hv₀] using Complex.mem_Ioo_reProdIm_of_mem_rectangle
        (by simp [hu₀, hv₀]) (by simp [hu₀, hv₀]) hu_rect (fun hfr ↦ hfr_w ⟨u, hfr, rfl⟩)
    have hbd_nmem : paraMap τ u ∉ poly.boundary ℝ := fun hbd ↦ hfr_w (hbd_sub hbd)
    have hsum := poly.windingNumber_contourCycle hbd_nmem
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def,
      TauCeti.Contour.Cycle.windingNumber_of_raw, Nat.cast_ofNat, Fin.sum_univ_four] at hsum
    have him_para : ∀ a b : ℂ, a ≠ 0 → 0 < a.re * b.im - a.im * b.re →
        0 < ((paraMap τ b) / (paraMap τ a)).im := fun a b ha hdet ↦ by
      have hpa : paraMap τ a ≠ 0 := fun h0 ↦ ha (paraMap_injective hτ (h0.trans (map_zero _).symm))
      rw [Complex.div_im, ← sub_div, show (paraMap τ b).im * (paraMap τ a).re -
          (paraMap τ b).re * (paraMap τ a).im = τ.im * (a.re * b.im - a.im * b.re) by
        simp only [paraMap_apply, add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul,
          add_zero, add_re, mul_re, sub_zero]; ring]
      exact div_pos (mul_pos hτ hdet) (Complex.normSq_pos.mpr hpa)
    have hedge : ∀ i : Fin 4, ∀ a b : ℂ,
        poly.vertices (finRotate 4 i) - poly.vertices i = paraMap τ a →
        paraMap τ u - poly.vertices i = paraMap τ b → a ≠ 0 → 0 < a.re * b.im - a.im * b.re →
        (TauCeti.Contour.windingNumber (poly.edgePath ℝ i) 0 1 (paraMap τ u)).re ∈
          Ioo 0 (1 / 2) := fun i a b ha hb hane hdet ↦ by
      rw [show ⇑(poly.edgePath ℝ i) = fun t : ℝ ↦
          poly.vertices i + t • (poly.vertices (finRotate 4 i) - poly.vertices i) by
        funext t; rw [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]]
      exact TauCeti.Contour.windingNumber_segment_re_mem_Ioo (ha ▸ hb ▸ him_para a b hane hdet)
    have e0 := hedge 0 1 (u - u₀) (by simp [hpoly, finRotate_apply, paraMap_apply])
      (by simp [hpoly, paraMap_apply]; ring) one_ne_zero (by simpa [hu₀] using hu_int.2.1)
    have e1 := hedge 1 I (u - (u₀ + 1)) (by simp [hpoly, finRotate_apply, paraMap_apply])
      (by simp [hpoly, paraMap_apply]; ring) I_ne_zero (by simp [hu₀]; linarith [hu_int.1.2])
    have e2 := hedge 2 (-1) (u - (u₀ + 1 + I)) (by simp [hpoly, finRotate_apply, paraMap_apply])
      (by simp [hpoly, paraMap_apply]; ring) (neg_ne_zero.mpr one_ne_zero)
      (by simp [hu₀]; linarith [hu_int.2.2])
    have e3 := hedge 3 (-I) (u - (u₀ + I)) (by simp [hpoly, finRotate_apply, paraMap_apply])
      (by simp [hpoly, paraMap_apply]; ring) (neg_ne_zero.mpr I_ne_zero)
      (by simp [hu₀]; linarith [hu_int.1.1])
    obtain ⟨n, hn⟩ := hγ_ac.exists_int_windingNumber (z := paraMap τ u) hclosed fun ⟨t, ht, htp⟩ ↦
      hbd_nmem (by rw [← htp, ← poly.image_boundaryParam, Nat.cast_ofNat]; exact ⟨t, ht, rfl⟩)
    have hre := congrArg Complex.re hsum; rw [hn] at hre; simp only [add_re, intCast_re] at hre
    have hpos : (0 : ℤ) < n := mod_cast (by linarith [e0.1, e1.1, e2.1, e3.1] : (0 : ℝ) < n)
    have hlt : n < 2 := mod_cast (by linarith [e0.2, e1.2, e2.2, e3.2] : (n : ℝ) < 2)
    rw [hn, show n = 1 by omega, Int.cast_one]
  · simp only [hw, ↓reduceIte]
    have hγ_img : ∀ t ∈ uIcc (0 : ℝ) 4, poly.boundaryParam t ∈ paraMap τ '' Rectangle u₀ v₀ :=
      fun t ht ↦ by
        obtain ⟨u, hu, heq⟩ := hbd_sub (by
          rw [← poly.image_boundaryParam, Nat.cast_ofNat]; exact ⟨t, ht, rfl⟩)
        exact ⟨u, (isClosed_rectangle u₀ v₀).frontier_subset hu, heq⟩
    exact hγ_ac.windingNumber_eq_zero_of_starConvex
      (((convex_rectangle u₀ v₀).linear_image (paraMap τ)).starConvex (hγ_img 0 left_mem_uIcc))
      hclosed hγ_img hw

private lemma shiftedTheta_zeros_and_simple {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ z : ℂ, shiftedTheta τ z = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ) ∧
      analyticOrderNatAt (shiftedTheta τ) 0 = 1 := by
  classical
  have han : AnalyticOnNhd ℂ (shiftedTheta τ) Set.univ :=
    (differentiable_shiftedTheta hτ).differentiableOn.analyticOnNhd isOpen_univ
  obtain ⟨z_ne, hz_ne⟩ := exists_shiftedTheta_ne_zero hτ
  let R₀ : ℝ := 3 * (1 + ‖τ‖); have hτ1_pos : 0 < 1 + ‖τ‖ := by positivity
  let Z : Set ℂ := {z ∈ closedBall (0 : ℂ) R₀ | shiftedTheta τ z = 0}
  have hZ_fin : Z.Finite := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ _) hz_ne (isCompact_closedBall 0 R₀) (subset_univ _)
  have hZ'_fin : (paraMap τ ⁻¹' Z).Finite := hZ_fin.preimage (paraMap_injective hτ).injOn
  obtain ⟨x₀, hx₀, hx₀Z⟩ := Set.not_subset.mp fun hsub ↦
    (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 0))
      (((hZ'_fin.image Complex.re).union (hZ'_fin.image fun u ↦ u.re - 1)).subset hsub)
  obtain ⟨y₀, hy₀, hy₀Z⟩ := Set.not_subset.mp fun hsub ↦
    (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 0))
      (((hZ'_fin.image Complex.im).union (hZ'_fin.image fun u ↦ u.im - 1)).subset hsub)
  let u₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I; let v₀ : ℂ := u₀ + 1 + I
  let poly : Polygon ℂ 4 := ⟨![paraMap τ u₀, paraMap τ u₀ + 1,
    paraMap τ u₀ + 1 + τ, paraMap τ u₀ + τ]⟩
  have hrect_mem : ∀ u : ℂ, u ∈ Rectangle u₀ v₀ ↔
      u.re ∈ Icc x₀ (x₀ + 1) ∧ u.im ∈ Icc y₀ (y₀ + 1) := fun u ↦ by
    rw [Rectangle, mem_reProdIm, show u₀.re = x₀ by simp [u₀], show v₀.re = x₀ + 1 by simp [v₀, u₀],
      show u₀.im = y₀ by simp [u₀], show v₀.im = y₀ + 1 by simp [v₀, u₀],
      uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
  have himg_ball : ∀ u ∈ Rectangle u₀ v₀, paraMap τ u ∈ ball (0 : ℂ) R₀ := fun u hu ↦ by
    rw [hrect_mem] at hu; rw [mem_ball_zero_iff]
    have h1 : |u.re| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1.1, hx₀.1], by linarith [hu.1.2, hx₀.2]⟩
    have h2 : |u.im| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2.1, hy₀.1], by linarith [hu.2.2, hy₀.2]⟩
    have hu2 : ‖u‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im u).trans (by linarith)
    exact (norm_paraMap_le τ u).trans_lt (by dsimp only [R₀]; nlinarith)
  have hfr_ne_u : ∀ u ∈ frontier (Rectangle u₀ v₀), shiftedTheta τ (paraMap τ u) ≠ 0 :=
    fun u hu h0 ↦ by
      have hu_Z' : u ∈ paraMap τ ⁻¹' Z := ⟨ball_subset_closedBall
        (himg_ball u ((isClosed_rectangle u₀ v₀).frontier_subset hu)), h0⟩
      have hfr : u ∈ (Icc x₀ (x₀ + 1) ×ℂ ({y₀, y₀ + 1} : Set ℝ)) ∪
          (({x₀, x₀ + 1} : Set ℝ) ×ℂ Icc y₀ (y₀ + 1)) := by
        simpa [Complex.frontier_rectangle, show u₀.re = x₀ by simp [u₀],
          show v₀.re = x₀ + 1 by simp [v₀, u₀], show u₀.im = y₀ by simp [u₀],
          show v₀.im = y₀ + 1 by simp [v₀, u₀],
          uIcc_of_le (by linarith : x₀ ≤ x₀ + 1), uIcc_of_le (by linarith : y₀ ≤ y₀ + 1)] using hu
      rcases hfr with ⟨_, him⟩ | ⟨hre, _⟩
      · rcases Set.mem_insert_iff.mp him with h1 | h2
        · exact hy₀Z (Or.inl ⟨u, hu_Z', h1⟩)
        · exact hy₀Z (Or.inr ⟨u, hu_Z', by linarith [Set.mem_singleton_iff.mp h2]⟩)
      · rcases Set.mem_insert_iff.mp hre with h1 | h2
        · exact hx₀Z (Or.inl ⟨u, hu_Z', h1⟩)
        · exact hx₀Z (Or.inr ⟨u, hu_Z', by linarith [Set.mem_singleton_iff.mp h2]⟩)
  have hbd_sub : poly.boundary ℝ ⊆ paraMap τ '' frontier (Rectangle u₀ v₀) := fun w hw ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw; rw [Polygon.edgeSet_eq_image_edgePath] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    refine ⟨AffineMap.lineMap (rectPolygon u₀ v₀ i) (rectPolygon u₀ v₀ (finRotate 4 i)) t, ?_, ?_⟩
    · rw [← Complex.boundary_rectPolygon u₀ v₀]
      exact mem_iUnion.mpr ⟨i, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨t, ht, rfl⟩⟩
    · fin_cases i <;>
        · simp [poly, Polygon.edgePath, AffineMap.lineMap_apply_module', paraMap_apply,
            finRotate_apply, rectPolygon_apply, u₀, v₀, Complex.real_smul]; ring
  have hfr_ne : ∀ w ∈ poly.boundary ℝ, shiftedTheta τ w ≠ 0 := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := hbd_sub hw; exact hfr_ne_u u hu
  have hγ_ball : ∀ t ∈ uIcc (0 : ℝ) 4, poly.boundaryParam t ∈ ball (0 : ℂ) R₀ := fun t ht ↦ by
    obtain ⟨u, hu, heq⟩ := hbd_sub (by
      rw [← poly.image_boundaryParam, Nat.cast_ofNat]; exact ⟨t, ht, rfl⟩)
    exact heq ▸ himg_ball u ((isClosed_rectangle u₀ v₀).frontier_subset hu)
  let S : Finset ℂ := hZ_fin.toFinset
  have hS_zeros : ∀ z ∈ ball (0 : ℂ) R₀, shiftedTheta τ z = 0 → z ∈ S := fun z hz h0 ↦
    hZ_fin.mem_toFinset.mpr ⟨ball_subset_closedBall hz, h0⟩
  have hγ_ac : AbsolutelyContinuousOnInterval poly.boundaryParam 0 4 := by
    simpa using poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
  have hclosed : poly.boundaryParam 0 = poly.boundaryParam 4 := by
    simpa using (poly.periodic_boundaryParam 0).symm
  have harg := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
    isOpen_ball (han.mono (subset_univ _)) hS_zeros hγ_ac hγ_ball hclosed
    (fun t ht ↦ hfr_ne _ (by rw [← poly.image_boundaryParam, Nat.cast_ofNat]; exact ⟨t, ht, rfl⟩))
    (hγ_ac.isNullHomologous_of_starConvex
      ((convex_ball (0 : ℂ) R₀).starConvex (hγ_ball 0 left_mem_uIcc)) hclosed hγ_ball)
  rw [poly_logDeriv_integral hτ poly rfl hfr_ne] at harg
  have hsum_one : ∑ w ∈ S with w ∈ paraMap τ '' Rectangle u₀ v₀,
      analyticOrderNatAt (shiftedTheta τ) w = 1 := by
    have hsum_rew : ∑ w ∈ S, TauCeti.Contour.windingNumber poly.boundaryParam 0 4 w *
        (analyticOrderNatAt (shiftedTheta τ) w : ℂ) =
        ∑ w ∈ S with w ∈ paraMap τ '' Rectangle u₀ v₀,
          (analyticOrderNatAt (shiftedTheta τ) w : ℂ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw0 : shiftedTheta τ w = 0
      · rw [poly_windingNumber_eq_ite hτ u₀ v₀ rfl rfl poly rfl hbd_sub
          (fun ⟨u, hu, heq⟩ ↦ hfr_ne_u u hu (heq ▸ hw0))]; split_ifs <;> simp
      · simp [analyticOrderNatAt, (han w (mem_univ w)).analyticOrderAt_eq_zero.mpr hw0]
    rw [hsum_rew] at harg
    have hC := mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * π * I : ℂ) ≠ 0)
      (by simpa using harg.symm)
    rw [← Nat.cast_sum] at hC; exact_mod_cast hC
  have hord_pos : ∀ w : ℂ, shiftedTheta τ w = 0 → 1 ≤ analyticOrderNatAt (shiftedTheta τ) w :=
    fun w hw ↦ by
      have hne_top : analyticOrderAt (shiftedTheta τ) w ≠ ⊤ := fun htop ↦
        hz_ne (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w
          (fun z ↦ han z (mem_univ z))).mp htop) _)
      have hne_zero := fun h0 ↦ ((han w (mem_univ w)).analyticOrderAt_eq_zero.mp h0) hw
      rw [analyticOrderNatAt]; lift analyticOrderAt (shiftedTheta τ) w to ℕ using hne_top with k
      simpa [ENat.toNat_natCast] using
        Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; exact hne_zero rfl
  have h0_mem_F : (0 : ℂ) ∈ S.filter (fun s ↦ s ∈ paraMap τ '' Rectangle u₀ v₀) :=
    Finset.mem_filter.mpr ⟨hS_zeros 0 (mem_ball_self (by positivity)) (shiftedTheta_zero τ), 0,
      (hrect_mem 0).mpr ⟨⟨by simp; linarith [hx₀.2], by simp; linarith [hx₀.1]⟩,
        ⟨by simp; linarith [hy₀.2], by simp; linarith [hy₀.1]⟩⟩, map_zero _⟩
  refine ⟨fun z ↦ ⟨fun hz ↦ ?_, fun ⟨m, n, h⟩ ↦ by
    simpa [h] using (shiftedTheta_add_int_eq_zero_iff hτ 0 m n).mpr (shiftedTheta_zero τ)⟩,
      le_antisymm (hsum_one ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem_F)
        (hord_pos 0 (shiftedTheta_zero τ))⟩
  let u := (paraEquiv hτ).symm z; let m : ℤ := ⌊u.re - x₀⌋; let n : ℤ := ⌊u.im - y₀⌋
  let v : ℂ := ((u.re - (m : ℝ) : ℝ) : ℂ) + ((u.im - (n : ℝ) : ℝ) : ℂ) * I
  let w : ℂ := paraMap τ v
  have hv_rect : v ∈ Rectangle u₀ v₀ := (hrect_mem v).mpr (by
    simp only [v, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add, mem_Icc]
    exact ⟨⟨by linarith [Int.floor_le (u.re - x₀)], by linarith [Int.lt_floor_add_one (u.re - x₀)]⟩,
      ⟨by linarith [Int.floor_le (u.im - y₀)], by linarith [Int.lt_floor_add_one (u.im - y₀)]⟩⟩)
  have hw_eq_z : w + (m : ℂ) + (n : ℂ) * τ = z := by
    rw [← (paraEquiv hτ).apply_symm_apply z, coe_paraEquiv hτ]
    simp only [w, v, paraMap_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]; push_cast; ring
  have hw_zero : shiftedTheta τ w = 0 :=
    (shiftedTheta_add_int_eq_zero_iff hτ w m n).mp (hw_eq_z.symm ▸ hz)
  have hw_eq : w = 0 := by
    by_contra hwne
    have hw_F : w ∈ S.filter (fun s ↦ s ∈ paraMap τ '' Rectangle u₀ v₀) := Finset.mem_filter.mpr
      ⟨hS_zeros w (himg_ball v hv_rect) hw_zero, ⟨v, hv_rect, rfl⟩⟩
    have := Finset.add_le_sum (f := fun s ↦ analyticOrderNatAt (shiftedTheta τ) s)
      (fun _ _ ↦ Nat.zero_le _) h0_mem_F hw_F (Ne.symm hwne)
    have := hord_pos 0 (shiftedTheta_zero τ); have := hord_pos w hw_zero; omega
  exact ⟨m, n, by linear_combination hw_eq_z.symm + hw_eq⟩

/-- Exact zero set of `Complex.modularLatticeSigma τ` (`0 < τ.im`): `σ_τ(z) = 0 ↔ z ∈ ℤ + ℤ τ`. -/
theorem modularLatticeSigma_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    modularLatticeSigma τ z = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ := by
  rw [modularLatticeSigma_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  exact (shiftedTheta_zeros_and_simple hτ).1 z

private lemma deriv_modularLatticeSigma_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (modularLatticeSigma τ) 0 ≠ 0 := by
  have hth_an : AnalyticOnNhd ℂ (shiftedTheta τ) Set.univ :=
    (differentiable_shiftedTheta hτ).differentiableOn.analyticOnNhd isOpen_univ
  obtain ⟨z_ne, hz_ne⟩ := exists_shiftedTheta_ne_zero hτ
  have hth_ord : analyticOrderAt (shiftedTheta τ) 0 = (1 : ℕ) := by
    have hne : analyticOrderAt (shiftedTheta τ) 0 ≠ ⊤ := fun htop ↦
      hz_ne (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
        (fun z ↦ hth_an z (mem_univ z))).mp htop) _)
    lift analyticOrderAt (shiftedTheta τ) 0 to ℕ using hne with n hn
    have h1 := (shiftedTheta_zeros_and_simple hτ).2
    rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast] at h1; exact_mod_cast h1
  have hderiv_th0 : deriv (shiftedTheta τ) 0 ≠ 0 :=
    (hth_an 0 (mem_univ 0)).deriv.analyticOrderAt_eq_zero.mp (by
      simpa using (analyticOrderAt_deriv_eq_iff (hth_an 0 (mem_univ 0))
        (shiftedTheta_zero τ) (n := 0)).mp (by simpa using hth_ord))
  have h2 : HasDerivAt (fun z : ℂ ↦ (π / (2 * τ.im) : ℂ) * z ^ 2 + π * I * z) (π * I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (π / (2 * τ.im) : ℂ)).fun_add
      ((hasDerivAt_id (0 : ℂ)).const_mul (π * I))
  have hd_sig : HasDerivAt (modularLatticeSigma τ) _ 0 :=
    h2.cexp.fun_mul (differentiable_shiftedTheta hτ 0).hasDerivAt
  rw [hd_sig.deriv, show jacobiTheta₂ (0 + (1 + τ) / 2) τ = shiftedTheta τ 0 from rfl,
    shiftedTheta_zero]; simpa using hderiv_th0

/-- Every lattice zero `(m : ℂ) + (n : ℂ) * τ` of `modularLatticeSigma τ` (`0 < τ.im`) is simple. -/
theorem analyticOrderAt_modularLatticeSigma_lattice {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    analyticOrderAt (modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ) = 1 := by
  have hlim : ∀ w : ℂ, Tendsto (fun t : ℂ ↦
      ‖(modularLatticeSigma τ (w + t) - modularLatticeSigma τ w) / t‖ *
        Real.exp (-(π / (2 * τ.im)) * ‖w + t‖ ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖deriv (modularLatticeSigma τ) w‖ * Real.exp (-(π / (2 * τ.im)) * ‖w‖ ^ 2))) :=
    fun w ↦ by
      have hd : HasDerivAt (fun t ↦ modularLatticeSigma τ (w + t))
          (deriv (modularLatticeSigma τ) w) 0 := by
        simpa [Function.comp_def, add_zero] using
          (differentiable_modularLatticeSigma hτ (w + 0)).hasDerivAt.comp 0
            ((hasDerivAt_id (0 : ℂ)).const_add w)
      have hc : ContinuousAt (fun t : ℂ ↦ Real.exp (-(π / (2 * τ.im)) * ‖w + t‖ ^ 2)) 0 := by
        fun_prop
      exact ((hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ by simp [slope_def_field]).norm.mul
        (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h0z := (modularLatticeSigma_eq_zero_iff hτ 0).mpr ⟨0, 0, by simp⟩
  have hpz := (modularLatticeSigma_eq_zero_iff hτ _).mpr ⟨m, n, rfl⟩
  have hnorm : ‖deriv (modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ)‖ *
      Real.exp (-(π / (2 * τ.im)) * ‖(m : ℂ) + (n : ℂ) * τ‖ ^ 2) =
      ‖deriv (modularLatticeSigma τ) 0‖ := by
    simpa using tendsto_nhds_unique ((hlim ((m : ℂ) + (n : ℂ) * τ)).congr fun t ↦ by
      rw [hpz, h0z, sub_zero, sub_zero, zero_add, norm_div, norm_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, add_comm ((m : ℂ) + (n : ℂ) * τ) t,
        norm_modularLatticeSigma_mul_exp_add_lattice hτ t m n]) (hlim 0)
  exact ((differentiable_modularLatticeSigma hτ).differentiableOn.analyticOnNhd isOpen_univ
    ((m : ℂ) + (n : ℂ) * τ) (mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hpz fun h0 ↦
      deriv_modularLatticeSigma_zero_ne_zero hτ
        (norm_eq_zero.mp (by rw [h0, norm_zero, zero_mul] at hnorm; exact hnorm.symm))

end ModularLatticeSigma

/-! ### 4. Perelomov's Lattice Uniqueness Theorem -/

section PerelomovUniqueness

private lemma modularLatticeSigma_bounded_weighted {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      ‖modularLatticeSigma τ z‖ * Real.exp (-(π / (2 * τ.im)) * ‖z‖ ^ 2) ≤ M := by
  let K : Set ℂ := paraMap τ '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)
  have hK_cpt : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).image
    (by rw [← coe_paraEquiv hτ]; exact (paraEquiv hτ).continuous)
  let u : ℂ → ℝ := fun z ↦ ‖modularLatticeSigma τ z‖ * Real.exp (-(π / (2 * τ.im)) * ‖z‖ ^ 2)
  have hu_cont : Continuous u := by
    have := (differentiable_modularLatticeSigma hτ).continuous; dsimp only [u]; fun_prop
  obtain ⟨w_max, _, hmax⟩ := hK_cpt.exists_isMaxOn ⟨0, ⟨0, by simp [mem_reProdIm], map_zero _⟩⟩
    hu_cont.continuousOn
  refine ⟨u w_max, mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, fun z ↦ ?_⟩
  let v := (paraEquiv hτ).symm z; let m : ℤ := ⌊v.re⌋; let n : ℤ := ⌊v.im⌋
  let v₀ : ℂ := ((v.re - (m : ℝ) : ℝ) : ℂ) + ((v.im - (n : ℝ) : ℝ) : ℂ) * I
  let w₀ : ℂ := paraMap τ v₀
  have hv₀_mem : v₀ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
    simp only [v₀, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, mem_Icc]
    exact ⟨⟨by linarith [Int.floor_le v.re], by linarith [Int.lt_floor_add_one v.re]⟩,
      ⟨by linarith [Int.floor_le v.im], by linarith [Int.lt_floor_add_one v.im]⟩⟩
  have hz_eq : w₀ + ((m : ℂ) + (n : ℂ) * τ) = z := by
    rw [← (paraEquiv hτ).apply_symm_apply z, coe_paraEquiv hτ]
    simp only [w₀, v₀, paraMap_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]; push_cast; ring
  change u z ≤ u w_max; rw [← hz_eq, show u (w₀ + ((m : ℂ) + (n : ℂ) * τ)) = u w₀ from
    norm_modularLatticeSigma_mul_exp_add_lattice hτ w₀ m n]
  exact hmax ⟨v₀, hv₀_mem, rfl⟩

private lemma not_isFockUniquenessSet_unit_tau_of_lt {τ : ℂ} (hτ : 0 < τ.im) {α : ℝ}
    [hα : Fact (0 < α)] (hlt : π / τ.im < α) :
    ¬ IsFockUniquenessSet α (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) := by
  have hα_pos : 0 < α := hα.out; obtain ⟨M, _, hbound⟩ := modularLatticeSigma_bounded_weighted hτ
  have hc : 0 < α - π / τ.im := sub_pos.mpr hlt
  have hint_c : Integrable (fun z : ℂ ↦ Real.exp (-(α - π / τ.im) * ‖z‖ ^ 2)) volume := by
    have h1 := ((integrable_gaussianPlanarMeasure_iff hc.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hc 0)).const_mul (π / (α - π / τ.im))
    have hc_mul : (π / (α - π / τ.im)) * ((α - π / τ.im) / π) = 1 := by
      rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero hc.ne' Real.pi_pos.ne')]
    exact h1.congr (ae_of_all _ fun z ↦ by
      simp only [pow_zero, mul_one, smul_eq_mul, ← mul_assoc, hc_mul, one_mul])
  have hmemLp : MemLp (modularLatticeSigma τ) 2 (gaussianPlanarMeasure α) := by
    have hs := (differentiable_modularLatticeSigma hτ).continuous
    rw [memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable,
      integrable_gaussianPlanarMeasure_iff hα_pos.le]
    refine (hint_c.const_mul ((α / π) * M ^ 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity), smul_eq_mul]
    have hsq : ‖modularLatticeSigma τ z‖ ^ 2 * Real.exp (-(π / τ.im) * ‖z‖ ^ 2) ≤ M ^ 2 := by
      have hb := pow_le_pow_left₀ (by positivity) (hbound z) 2
      rwa [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
        show 2 * (-(π / (2 * τ.im)) * ‖z‖ ^ 2) = -(π / τ.im) * ‖z‖ ^ 2 by ring] at hb
    have hfac_nn : 0 ≤ (α / π) * Real.exp (-(α - π / τ.im) * ‖z‖ ^ 2) := by positivity
    calc (α / π) * Real.exp (-α * ‖z‖ ^ 2) * ‖modularLatticeSigma τ z‖ ^ 2
        = ((α / π) * Real.exp (-(α - π / τ.im) * ‖z‖ ^ 2)) *
            (‖modularLatticeSigma τ z‖ ^ 2 * Real.exp (-(π / τ.im) * ‖z‖ ^ 2)) := by
          rw [show Real.exp (-α * ‖z‖ ^ 2) = Real.exp (-(α - π / τ.im) * ‖z‖ ^ 2) *
            Real.exp (-(π / τ.im) * ‖z‖ ^ 2) by rw [← Real.exp_add]; congr 1; ring]; ring
      _ ≤ ((α / π) * Real.exp (-(α - π / τ.im) * ‖z‖ ^ 2)) * M ^ 2 := by gcongr
      _ = (α / π) * M ^ 2 * Real.exp (-(α - π / τ.im) * ‖z‖ ^ 2) := by ring
  let F : BargmannFockSpace α := BargmannFockSpace.ofEntire
    (differentiable_modularLatticeSigma hτ) hmemLp
  intro hu
  have hF0 : F = 0 := hu F fun z hz ↦ by
    obtain ⟨m, n, rfl⟩ := mem_span_int_pair_iff.mp hz
    simpa [F] using (modularLatticeSigma_eq_zero_iff hτ _).mpr ⟨m, n, rfl⟩
  obtain ⟨z0, hz0⟩ := exists_shiftedTheta_ne_zero hτ
  have hFz0 := DFunLike.congr_fun hF0 z0
  simp only [F, BargmannFockSpace.ofEntire_apply, RKHS.coe_zero, Pi.zero_apply,
    modularLatticeSigma_def, mul_eq_zero, Complex.exp_ne_zero, false_or] at hFz0
  exact hz0 hFz0

private lemma quotient_entire_of_vanishing_unit_tau {τ : ℂ} (hτ : 0 < τ.im)
    [Fact (0 < π / τ.im)] (f : BargmannFockSpace (π / τ.im))
    (hf : ∀ z ∈ (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ), f z = 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, f z = h z * modularLatticeSigma τ z) ∧
      ∀ z ∉ (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ),
        h z = f z / modularLatticeSigma τ z := by
  classical
  let L : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
  have hL_mem : ∀ z : ℂ, z ∈ L ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ := fun z ↦ by
    simp [L, mem_span_int_pair_iff]
  have hL_sig : ∀ z : ℂ, z ∈ L ↔ modularLatticeSigma τ z = 0 := fun z ↦ by
    rw [hL_mem, modularLatticeSigma_eq_zero_iff hτ]
  have hL_disc := isUniformlyDiscrete_span_int_pair (ω₁ := 1) (ω₂ := τ) (by simpa using hτ.ne')
  let h : ℂ → ℂ := fun z ↦
    if z ∈ L then deriv f z / deriv (modularLatticeSigma τ) z else f z / modularLatticeSigma τ z
  refine ⟨h, fun z₀ ↦ ?_, fun z ↦ ?_, fun z hz ↦ by dsimp only [L, h]; simp [hz]⟩
  · by_cases hz₀ : z₀ ∈ L
    · obtain ⟨m, n, rfl⟩ := (hL_mem z₀).mp hz₀
      have han_sig := (differentiable_modularLatticeSigma hτ).differentiableOn.analyticOnNhd
        isOpen_univ ((m : ℂ) + (n : ℂ) * τ) (mem_univ _)
      have hderiv_ne : deriv (modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ) ≠ 0 :=
        han_sig.deriv.analyticOrderAt_eq_zero.mp (by
          simpa using (analyticOrderAt_deriv_eq_iff han_sig ((hL_sig _).mp hz₀) (n := 0)).mp
            (by simpa using analyticOrderAt_modularLatticeSigma_lattice hτ m n))
      obtain ⟨δ, hδ, hpair⟩ := Metric.isUniformlyDiscrete_iff.mp hL_disc
      have hd_f : Differentiable ℂ (dslope f ((m : ℂ) + (n : ℂ) * τ)) := differentiableOn_univ.mp
        ((differentiableOn_dslope univ_mem).mpr f.differentiable.differentiableOn)
      have hd_s : Differentiable ℂ (dslope (modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ)) :=
        differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
          (differentiable_modularLatticeSigma hτ).differentiableOn)
      refine ((hd_f _).div (hd_s _) (by rwa [dslope_same])).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
      by_cases hweq : w = (m : ℂ) + (n : ℂ) * τ
      · subst hweq; simp [h, hz₀, dslope_same]
      · have hw_nL : w ∉ L := fun hwL ↦ (hpair w hwL _ hz₀ hweq).not_gt (mem_ball.mp hw)
        change h w = dslope f ((m : ℂ) + (n : ℂ) * τ) w /
          dslope (modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ) w
        simp only [h, hw_nL, ↓reduceIte, dslope_of_ne _ hweq, slope_def_field, hf _ hz₀,
          (hL_sig _).mp hz₀, sub_zero]; field_simp [sub_ne_zero.mpr hweq]
    · have hs_ne : modularLatticeSigma τ z₀ ≠ 0 := mt (hL_sig z₀).mpr hz₀
      exact ((f.differentiable z₀).div (differentiable_modularLatticeSigma hτ z₀)
        hs_ne).congr_of_eventuallyEq (Eventually.mono
          (((differentiable_modularLatticeSigma hτ).continuous.isOpen_preimage _
            isOpen_ne).mem_nhds hs_ne) fun w hw ↦ by simp [h, mt (hL_sig w).mp hw])
  · by_cases hz : z ∈ L
    · simp [h, hz, hf z hz, (hL_sig z).mp hz]
    · simp [h, hz, div_mul_cancel₀ _ (mt (hL_sig z).mpr hz)]

private lemma eq_zero_of_const_mul_modularLatticeSigma {τ C : ℂ} (hτ : 0 < τ.im)
    [Fact (0 < π / τ.im)] (f : BargmannFockSpace (π / τ.im))
    (hC : ∀ z : ℂ, f z = C * modularLatticeSigma τ z) : f = 0 := by
  by_cases hC0 : C = 0
  · exact RKHS.ext fun z ↦ by simp [hC z, hC0]
  · exfalso; let L : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
    have hL_sig : ∀ z : ℂ, z ∈ L ↔ modularLatticeSigma τ z = 0 := fun z ↦ by
      simp [L, mem_span_int_pair_iff, modularLatticeSigma_eq_zero_iff hτ]
    let u_sig : ℂ → ℝ := fun z ↦
      ‖modularLatticeSigma τ z‖ * Real.exp (-(π / (2 * τ.im)) * ‖z‖ ^ 2)
    have hu_cont : Continuous u_sig := by
      have := (differentiable_modularLatticeSigma hτ).continuous; dsimp only [u_sig]; fun_prop
    let p₀ : ℂ := paraMap τ (1 / 2 + 1 / 2 * I)
    have hp₀_nL : p₀ ∉ L := fun hmem ↦ by
      obtain ⟨m, n, hmne⟩ := mem_span_int_pair_iff.mp hmem; dsimp only [p₀] at hmne
      have heq : (1 / 2 : ℂ) + 1 / 2 * I = (m : ℂ) + (n : ℂ) * I :=
        paraMap_injective hτ (by rw [hmne]; simp [paraMap_apply])
      have hre : (1 / 2 : ℝ) = (m : ℝ) := by simpa using congrArg Complex.re heq
      have : (2 * m : ℤ) = 1 := mod_cast (by linarith : 2 * (m : ℝ) = 1); omega
    have hp₀_pos : 0 < u_sig p₀ :=
      mul_pos (norm_pos_iff.mpr (mt (hL_sig p₀).mpr hp₀_nL)) (Real.exp_pos _)
    have hopen_P : IsOpen (paraMap τ '' (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1)) := by
      rw [← coe_paraEquiv hτ]
      exact (paraEquiv hτ).toHomeomorph.isOpenMap _ (isOpen_Ioo.reProdIm isOpen_Ioo)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_P p₀
      ⟨1 / 2 + 1 / 2 * I, by simp [mem_reProdIm]; norm_num, rfl⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt
      (u_sig p₀ / 2) (half_pos hp₀_pos)
    let ρ : ℝ := min r δ; have hρ_pos : 0 < ρ := lt_min hr_pos hδ_pos
    have hρ_sub : ball p₀ ρ ⊆ paraMap τ '' (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) :=
      (ball_subset_ball (min_le_left _ _)).trans hr_sub
    have hρ_val : ∀ w ∈ ball p₀ ρ, u_sig p₀ / 2 ≤ u_sig w := fun w hw ↦ by
      have h1 := hδ_ball ((ball_subset_ball (min_le_right _ _)) hw)
      rw [Real.dist_eq, abs_lt] at h1; linarith
    let B : ℕ → Set ℂ := fun m ↦ (· + (m : ℂ)) '' ball p₀ ρ
    have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦
      (Homeomorph.addRight (m : ℂ)).toMeasurableEquiv.measurableSet_image.mpr
        isOpen_ball.measurableSet
    have hB_disj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂) :=
      fun m₁ m₂ hmne ↦ Set.disjoint_left.mpr fun z ⟨w₁, hw₁, hz₁⟩ ⟨w₂, hw₂, hz₂⟩ ↦ by
        obtain ⟨u₁, hu₁, rfl⟩ := hρ_sub hw₁; obtain ⟨u₂, hu₂, rfl⟩ := hρ_sub hw₂
        have heq : paraMap τ (u₁ + (m₁ : ℂ)) = paraMap τ (u₂ + (m₂ : ℂ)) := by
          simp only [paraMap_apply, add_re, natCast_re, add_im, natCast_im, add_zero, ofReal_add,
            ofReal_natCast] at *; linear_combination hz₁.trans hz₂.symm
        have hre := congrArg Complex.re (paraMap_injective hτ heq)
        simp only [add_re, natCast_re] at hre
        have hlt1 : (m₁ : ℤ) - (m₂ : ℤ) < 1 :=
          mod_cast (by linarith [hu₁.1.1, hu₂.1.2] : (m₁ : ℝ) - (m₂ : ℝ) < 1)
        have hgt1 : (-1 : ℤ) < (m₁ : ℤ) - (m₂ : ℤ) :=
          mod_cast (by linarith [hu₁.1.2, hu₂.1.1] : (-1 : ℝ) < (m₁ : ℝ) - (m₂ : ℝ))
        exact hmne (by omega)
    have hB_vol : ∀ m : ℕ, volume (B m) = volume (ball p₀ ρ) := fun m ↦ by
      rw [show B m = (fun z : ℂ ↦ z + (-(m : ℂ))) ⁻¹' ball p₀ ρ by ext z; simp [B],
        measure_preimage_add_right]
    have hvol_pos : 0 < volume.real (ball p₀ ρ) := by
      rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; positivity
    have hint_f : Integrable (fun z : ℂ ↦ ‖C‖ ^ 2 * u_sig z ^ 2) volume :=
      (((integrable_gaussianPlanarMeasure_iff (div_pos Real.pi_pos hτ).le).mp
        f.integrable_norm_sq).const_mul τ.im).congr (ae_of_all _ fun z ↦ by
          dsimp only [u_sig]
          rw [smul_eq_mul, hC z, norm_mul, mul_pow, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
            show 2 * (-(π / (2 * τ.im)) * ‖z‖ ^ 2) = -(π / τ.im) * ‖z‖ ^ 2 by ring]
          field_simp [hτ.ne', Real.pi_pos.ne'])
    have hlow : ∀ m : ℕ, ‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ) ≤
        ∫ z in B m, ‖C‖ ^ 2 * u_sig z ^ 2 := fun m ↦ by
      rw [← show ∫ _ in B m, ‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 =
          ‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ) by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hB_vol m, mul_comm]; rfl]
      refine setIntegral_mono_on (integrableOn_const (hs := by
          rw [hB_vol m]; exact measure_ball_lt_top.ne)) hint_f.integrableOn (hB_meas m)
        fun z ⟨w, hw, hwz⟩ ↦ ?_
      have hu_sh : u_sig (w + (m : ℂ)) = u_sig w := by
        simpa [u_sig, neg_mul] using norm_modularLatticeSigma_mul_exp_add_lattice hτ w (m : ℤ) 0
      rw [← hwz, hu_sh]; have hw_le := hρ_val w hw; have := (half_pos hp₀_pos).le; gcongr
    have hsum_le : ∀ N : ℕ, (N : ℝ) * (‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ)) ≤
        ∫ z, ‖C‖ ^ 2 * u_sig z ^ 2 := fun N ↦
      calc (N : ℝ) * (‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ))
          = ∑ _m ∈ Finset.range N, ‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range N, ∫ z in B m, ‖C‖ ^ 2 * u_sig z ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ hlow m
        _ = ∫ z in ⋃ m ∈ Finset.range N, B m, ‖C‖ ^ 2 * u_sig z ^ 2 := by
            rw [integral_biUnion_finset _ (fun m _ ↦ hB_meas m) (hB_disj.set_pairwise _)
              (fun m _ ↦ hint_f.integrableOn)]
        _ ≤ ∫ z, ‖C‖ ^ 2 * u_sig z ^ 2 :=
            setIntegral_le_integral hint_f (ae_of_all _ fun z ↦ by positivity)
    have hpos_step : 0 < ‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ) := by
      have := norm_pos_iff.mpr hC0; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt
      ((∫ z, ‖C‖ ^ 2 * u_sig z ^ 2) / (‖C‖ ^ 2 * (u_sig p₀ / 2) ^ 2 * volume.real (ball p₀ ρ)))
    linarith [(div_lt_iff₀ hpos_step).mp hN, hsum_le N]

private lemma isFockUniquenessSet_unit_tau_critical {τ : ℂ} (hτ : 0 < τ.im)
    [Fact (0 < π / τ.im)] :
    IsFockUniquenessSet (π / τ.im) (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) := by
  let L : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
  have hL_mem : ∀ z : ℂ, z ∈ L ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ := fun z ↦ by
    simp [L, mem_span_int_pair_iff]
  have hL_sig : ∀ z : ℂ, z ∈ L ↔ modularLatticeSigma τ z = 0 := fun z ↦ by
    rw [hL_mem, modularLatticeSigma_eq_zero_iff hτ]
  have hpara_cont : Continuous (paraMap τ) := by
    rw [← coe_paraEquiv hτ]; exact (paraEquiv hτ).continuous
  have hrect_cpt : ∀ a b : ℂ, IsCompact (Rectangle a b) :=
    fun _ _ ↦ isCompact_uIcc.reProdIm isCompact_uIcc
  intro f hf
  obtain ⟨h, hdiff, hmul, hdiv⟩ := quotient_entire_of_vanishing_unit_tau hτ f hf
  let c₀ : ℂ := (-1 / 2 : ℝ) + (-1 / 2 : ℝ) * I; let d₀ : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * I
  have hfr_cd : frontier (Rectangle c₀ d₀) =
      (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ ({-1 / 2, 1 / 2} : Set ℝ)) ∪
        (({-1 / 2, 1 / 2} : Set ℝ) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [Complex.frontier_rectangle, show c₀.re = -1 / 2 by simp [c₀],
      show c₀.im = -1 / 2 by simp [c₀], show d₀.re = 1 / 2 by simp [d₀],
      show d₀.im = 1 / 2 by simp [d₀], uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  let B₀ : Set ℂ := paraMap τ '' frontier (Rectangle c₀ d₀)
  have hB₀_compact : IsCompact B₀ :=
    ((hrect_cpt c₀ d₀).of_isClosed_subset isClosed_frontier
      (isClosed_rectangle c₀ d₀).frontier_subset).image hpara_cont
  have hB₀_ne : B₀.Nonempty := ⟨paraMap τ ((1 / 2 : ℝ) : ℂ), ⟨((1 / 2 : ℝ) : ℂ), by
    rw [hfr_cd]; exact Or.inr ⟨by rw [mem_preimage]; exact Set.mem_insert_of_mem _ (by norm_num),
      by rw [mem_preimage, Complex.ofReal_im, mem_Icc]; norm_num⟩, rfl⟩⟩
  have hB₀_nL : ∀ z ∈ B₀, z ∉ L := by
    rintro _ ⟨u, hu, rfl⟩ hmem
    obtain ⟨m, n, hmne⟩ := (hL_mem _).mp hmem
    have hu_eq : u = (m : ℂ) + (n : ℂ) * I :=
      paraMap_injective hτ (by rw [hmne]; simp [paraMap_apply])
    rw [hfr_cd] at hu
    have hnot_half : ∀ k : ℤ, (k : ℝ) ∉ ({-1 / 2, 1 / 2} : Set ℝ) := fun k hk ↦ by
      rcases Set.mem_insert_iff.mp hk with hk1 | hk2
      · have : (2 * k : ℤ) = -1 := mod_cast (by linarith : 2 * (k : ℝ) = -1); omega
      · have : (2 * k : ℤ) = 1 :=
          mod_cast (by linarith [Set.mem_singleton_iff.mp hk2] : 2 * (k : ℝ) = 1); omega
    rcases hu with hu1 | hu2
    · exact hnot_half n (by simpa [hu_eq] using hu1.2)
    · exact hnot_half m (by simpa [hu_eq] using hu2.1)
  let u_sig : ℂ → ℝ := fun z ↦
    ‖modularLatticeSigma τ z‖ * Real.exp (-(π / (2 * τ.im)) * ‖z‖ ^ 2)
  have hu_cont : Continuous u_sig := by
    have := (differentiable_modularLatticeSigma hτ).continuous; dsimp only [u_sig]; fun_prop
  obtain ⟨w_min, hw_minB, hmin⟩ := hB₀_compact.exists_isMinOn hB₀_ne hu_cont.continuousOn
  have hc₀_pos : 0 < u_sig w_min :=
    mul_pos (norm_pos_iff.mpr (mt (hL_sig w_min).mpr (hB₀_nL w_min hw_minB))) (Real.exp_pos _)
  have hnorm_le : ∀ z : ℂ, ‖h z‖ ≤ ‖f‖ / u_sig w_min := fun z ↦ by
    let v := (paraEquiv hτ).symm z; let N : ℕ := Nat.ceil |v.re| + Nat.ceil |v.im| + 1
    let aN : ℂ := (-1 / 2 - (N : ℝ) : ℝ) + (-1 / 2 - (N : ℝ) : ℝ) * I
    let bN : ℂ := (1 / 2 + (N : ℝ) : ℝ) + (1 / 2 + (N : ℝ) : ℝ) * I
    let K_N : Set ℂ := paraMap τ '' Rectangle aN bN
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hz_KN : z ∈ K_N := by
      refine ⟨v, ?_, by rw [← coe_paraEquiv hτ]; exact (paraEquiv hτ).apply_symm_apply z⟩
      rw [Rectangle, mem_reProdIm, show aN.re = -1 / 2 - (N : ℝ) by simp [aN],
        show bN.re = 1 / 2 + (N : ℝ) by simp [bN], show aN.im = -1 / 2 - (N : ℝ) by simp [aN],
        show bN.im = 1 / 2 + (N : ℝ) by simp [bN], uIcc_of_le (by linarith)]
      have hre : |v.re| ≤ (N : ℝ) := (Nat.le_ceil _).trans (mod_cast (by omega))
      have him : |v.im| ≤ (N : ℝ) := (Nat.le_ceil _).trans (mod_cast (by omega))
      exact ⟨⟨by linarith [neg_abs_le v.re], by linarith [le_abs_self v.re]⟩,
        ⟨by linarith [neg_abs_le v.im], by linarith [le_abs_self v.im]⟩⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (((hrect_cpt aN bN).image hpara_cont).isBounded) hdiff.diffContOnCl
      (fun w hw ↦ ?_) (subset_closure hz_KN)
    rw [show frontier K_N = paraMap τ '' frontier (Rectangle aN bN) by
      dsimp only [K_N]; rw [← coe_paraEquiv hτ]
      exact ((paraEquiv hτ).toHomeomorph.image_frontier _).symm] at hw
    obtain ⟨u, hu_fr, rfl⟩ := hw; let m : ℤ := ⌈u.re - 1 / 2⌉; let n : ℤ := ⌈u.im - 1 / 2⌉
    let u₀ : ℂ := ((u.re - (m : ℝ) : ℝ) : ℂ) + ((u.im - (n : ℝ) : ℝ) : ℂ) * I
    have hu₀_fr : u₀ ∈ frontier (Rectangle c₀ d₀) := by
      rw [Complex.frontier_rectangle, show aN.re = -1 / 2 - (N : ℝ) by simp [aN],
        show bN.re = 1 / 2 + (N : ℝ) by simp [bN], show aN.im = -1 / 2 - (N : ℝ) by simp [aN],
        show bN.im = 1 / 2 + (N : ℝ) by simp [bN], uIcc_of_le (by linarith)] at hu_fr
      have hcm : ∀ x : ℝ, x - (⌈x - 1 / 2⌉ : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun x ↦
        ⟨by linarith [Int.ceil_lt_add_one (x - 1 / 2)], by linarith [Int.le_ceil (x - 1 / 2)]⟩
      have hch : ∀ x : ℝ, x ∈ ({-1 / 2 - (N : ℝ), 1 / 2 + (N : ℝ)} : Set ℝ) →
          x - (⌈x - 1 / 2⌉ : ℝ) ∈ ({-1 / 2, 1 / 2} : Set ℝ) := fun x hx ↦
        Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by
          rcases Set.mem_insert_iff.mp hx with rfl | hx2
          · rw [show (-1 / 2 - (N : ℝ)) - 1 / 2 = ((-1 - (N : ℤ) : ℤ) : ℝ) by push_cast; ring,
              Int.ceil_intCast]; push_cast; ring
          · rw [Set.mem_singleton_iff.mp hx2,
              show (1 / 2 + (N : ℝ)) - 1 / 2 = ((N : ℤ) : ℝ) by push_cast; ring,
              Int.ceil_intCast]; push_cast; ring))
      rw [hfr_cd]
      have hu₀_re : u₀.re = u.re - (m : ℝ) := by simp [u₀]
      have hu₀_im : u₀.im = u.im - (n : ℝ) := by simp [u₀]
      rcases hu_fr with ⟨_, him⟩ | ⟨hre, _⟩
      · exact Or.inl ⟨by rw [mem_preimage, hu₀_re]; exact hcm u.re,
          by rw [mem_preimage, hu₀_im]; exact hch u.im him⟩
      · exact Or.inr ⟨by rw [mem_preimage, hu₀_re]; exact hch u.re hre,
          by rw [mem_preimage, hu₀_im]; exact hcm u.im⟩
    have hu_eq : paraMap τ u = paraMap τ u₀ + ((m : ℂ) + (n : ℂ) * τ) := by
      simp only [u₀, paraMap_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]; push_cast; ring
    have hu_nL : paraMap τ u ∉ L := fun hmem ↦ hB₀_nL (paraMap τ u₀) ⟨u₀, hu₀_fr, rfl⟩ (by
      have hm_mem : (m : ℂ) + (n : ℂ) * τ ∈ L := (hL_mem _).mpr ⟨m, n, rfl⟩
      dsimp only [L] at hmem hm_mem ⊢; rw [SetLike.mem_coe] at hmem hm_mem ⊢
      have hsub := Submodule.sub_mem (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)) hmem hm_mem
      rwa [hu_eq, add_sub_cancel_right] at hsub)
    have hu_sig_ge : u_sig w_min ≤ u_sig (paraMap τ u) := by
      rw [hu_eq, show u_sig (paraMap τ u₀ + ((m : ℂ) + (n : ℂ) * τ)) = u_sig (paraMap τ u₀) from
        norm_modularLatticeSigma_mul_exp_add_lattice hτ (paraMap τ u₀) m n]
      exact hmin ⟨u₀, hu₀_fr, rfl⟩
    have hf_le : ‖f (paraMap τ u)‖ ≤ Real.exp ((π / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) * ‖f‖ := by
      simpa [show (π / τ.im) / 2 = π / (2 * τ.im) by ring] using f.norm_apply_le (paraMap τ u)
    have hsig_pos : 0 < ‖modularLatticeSigma τ (paraMap τ u)‖ :=
      norm_pos_iff.mpr (mt (hL_sig _).mpr hu_nL)
    have hden_ge : u_sig w_min * Real.exp ((π / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) ≤
        ‖modularLatticeSigma τ (paraMap τ u)‖ :=
      calc u_sig w_min * Real.exp ((π / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2)
          ≤ u_sig (paraMap τ u) * Real.exp ((π / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) := by gcongr
        _ = ‖modularLatticeSigma τ (paraMap τ u)‖ := by
            dsimp only [u_sig]; rw [mul_assoc, ← Real.exp_add]; simp
    rw [hdiv _ hu_nL, norm_div, div_le_div_iff₀ hsig_pos hc₀_pos]
    calc ‖f (paraMap τ u)‖ * u_sig w_min
        ≤ (Real.exp ((π / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) * ‖f‖) * u_sig w_min := by gcongr
      _ = ‖f‖ * (u_sig w_min * Real.exp ((π / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2)) := by ring
      _ ≤ ‖f‖ * ‖modularLatticeSigma τ (paraMap τ u)‖ := by gcongr
  obtain ⟨C, hC⟩ := hdiff.exists_eq_const_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨‖f‖ / u_sig w_min, fun _ ⟨z, hz⟩ ↦ hz ▸ hnorm_le z⟩)
  exact eq_zero_of_const_mul_modularLatticeSigma hτ f fun z ↦ by rw [hmul z, congrFun hC z]; rfl

private lemma isFockUniquenessSet_unit_tau_iff {τ : ℂ} (hτ : 0 < τ.im) (α : ℝ) [Fact (0 < α)] :
    IsFockUniquenessSet α (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) ↔
      α / π ≤ lowerBeurlingDensity (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) := by
  have : Fact (0 < π / τ.im) := ⟨div_pos Real.pi_pos hτ⟩
  rw [lowerBeurlingDensity_span_int_pair (by simpa using hτ.ne')]
  simp only [map_one, one_mul, abs_of_pos hτ]
  refine ⟨fun hu ↦ ?_, fun hle ↦ (isFockUniquenessSet_unit_tau_critical hτ).anti_weight ?_⟩
  · by_contra! hlt
    have h1 : τ.im⁻¹ * π < α := (lt_div_iff₀ Real.pi_pos).mp hlt
    exact not_isFockUniquenessSet_unit_tau_of_lt hτ (by rwa [div_eq_inv_mul]) hu
  · have h1 : α ≤ τ.im⁻¹ * π := (div_le_iff₀ Real.pi_pos).mp hle; rwa [div_eq_inv_mul]

private lemma isFockUniquenessSet_congr_weight {α₁ α₂ : ℝ} [Fact (0 < α₁)] [Fact (0 < α₂)]
    (h : α₁ = α₂) {Z : Set ℂ} : IsFockUniquenessSet α₁ Z ↔ IsFockUniquenessSet α₂ Z := by
  subst h; rfl

private lemma isFockUniquenessSet_mul_norm_sq_iff {α : ℝ} [Fact (0 < α)] (Z : Set ℂ)
    (c : ℂ) (hc : c ≠ 0) [Fact (0 < α * ‖c‖ ^ 2)] :
    IsFockUniquenessSet α ((c * ·) '' Z) ↔ IsFockUniquenessSet (α * ‖c‖ ^ 2) Z := by
  have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have : NeZero c := ⟨hc⟩
  exact (isFockUniquenessSet_congr_weight (mul_div_cancel_right₀ α hpos.ne').symm).trans
    (isFockUniquenessSet_image_mul_left_iff (α := α * ‖c‖ ^ 2) Z c)

/-- **Perelomov's lattice uniqueness theorem** for a two-generator planar lattice:
`IsFockUniquenessSet α (span ℤ {ω₁, ω₂}) ↔ α / π ≤ D⁻(span ℤ {ω₁, ω₂})`. -/
theorem isFockUniquenessSet_span_int_pair_iff {α : ℝ} [hα : Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    IsFockUniquenessSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ↔
      α / Real.pi ≤ lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
  have hω₁ : ω₁ ≠ 0 := fun h0 ↦ by simp [h0] at hω
  have hnorm_pos : 0 < ‖ω₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω₁)
  have : Fact (0 < α * ‖ω₁‖ ^ 2) := ⟨mul_pos hα.out hnorm_pos⟩
  let q : ℂ := ω₂ / ω₁
  have him_eq : (starRingEnd ℂ ω₁ * ω₂).im = ‖ω₁‖ ^ 2 * q.im := by
    rw [show ω₂ = ω₁ * q from (mul_div_cancel₀ ω₂ hω₁).symm, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hq_im : q.im ≠ 0 := fun h0 ↦ hω (by rw [him_eq, h0, mul_zero])
  have hspan_mul : (ω₁ * ·) '' (Submodule.span ℤ ({(1 : ℂ), q} : Set ℂ) : Set ℂ) =
      (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
    ext z; simp only [mem_image, SetLike.mem_coe, mem_span_int_pair_iff]
    constructor
    · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩; exact ⟨m, n, by
        rw [mul_add, mul_one, mul_comm ω₁ (m : ℂ), ← mul_assoc, mul_comm ω₁ (n : ℂ),
          mul_assoc, mul_div_cancel₀ _ hω₁]⟩
    · rintro ⟨m, n, rfl⟩; exact ⟨(m : ℂ) * 1 + (n : ℂ) * q, ⟨m, n, rfl⟩, by
        rw [mul_add, mul_one, mul_comm ω₁ (m : ℂ), ← mul_assoc, mul_comm ω₁ (n : ℂ), mul_assoc,
          mul_div_cancel₀ _ hω₁]⟩
  have hden_eq : lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) =
      ‖ω₁‖⁻¹ ^ 2 * lowerBeurlingDensity (Submodule.span ℤ ({(1 : ℂ), q} : Set ℂ) : Set ℂ) := by
    rw [lowerBeurlingDensity_span_int_pair hω,
      lowerBeurlingDensity_span_int_pair (by simpa using hq_im), him_eq, abs_mul,
      abs_of_nonneg (sq_nonneg _), mul_inv, ← inv_pow]; simp
  have hden_iff : α / π ≤ lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ↔
      (α * ‖ω₁‖ ^ 2) / π ≤
        lowerBeurlingDensity (Submodule.span ℤ ({(1 : ℂ), q} : Set ℂ) : Set ℂ) := by
    rw [hden_eq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hnorm_pos]; ring_nf
  rw [← hspan_mul, isFockUniquenessSet_mul_norm_sq_iff _ ω₁ hω₁, hspan_mul, hden_iff]
  rcases hq_im.lt_or_gt with hneg | hpos
  · let τ : ℂ := starRingEnd ℂ q
    have hτ_pos : 0 < τ.im := by simpa [τ] using neg_pos.mpr hneg
    have hconj_set : (starRingEnd ℂ : ℂ → ℂ) ''
        (Submodule.span ℤ ({(1 : ℂ), q} : Set ℂ) : Set ℂ) =
        (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) := by
      ext z; simp only [mem_image, SetLike.mem_coe, mem_span_int_pair_iff]; constructor
      · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩; exact ⟨m, n, by simp [τ]⟩
      · rintro ⟨m, n, rfl⟩; exact ⟨(m : ℂ) * 1 + (n : ℂ) * q, ⟨m, n, rfl⟩, by simp [τ]⟩
    rw [← isFockUniquenessSet_image_conj_iff, ← lowerBeurlingDensity_image_conj, hconj_set]
    exact isFockUniquenessSet_unit_tau_iff hτ_pos (α * ‖ω₁‖ ^ 2)
  · exact isFockUniquenessSet_unit_tau_iff hpos (α * ‖ω₁‖ ^ 2)

/-- Fundamental-parallelogram area form: `IsFockUniquenessSet α (span ℤ {ω₁, ω₂}) ↔
α * |(conj ω₁ * ω₂).im| ≤ π`. -/
theorem isFockUniquenessSet_span_int_pair_iff_area {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    IsFockUniquenessSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ↔
      α * |(starRingEnd ℂ ω₁ * ω₂).im| ≤ Real.pi := by
  rw [isFockUniquenessSet_span_int_pair_iff hω, lowerBeurlingDensity_span_int_pair hω,
    div_le_iff₀ Real.pi_pos, inv_mul_eq_div, le_div_iff₀ (abs_pos.mpr hω)]

/-- **Perelomov's lattice uniqueness theorem** for a full real `ℤ`-lattice `L : Submodule ℤ ℂ`:
`IsFockUniquenessSet α L ↔ α / π ≤ lowerBeurlingDensity L`. -/
theorem isFockUniquenessSet_zLattice_iff {α : ℝ} [Fact (0 < α)] (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsFockUniquenessSet α (L : Set ℂ) ↔ α / Real.pi ≤ lowerBeurlingDensity (L : Set ℂ) := by
  have := ZLattice.module_finite ℝ L; have := ZLattice.module_free ℝ L
  let e : Module.Free.ChooseBasisIndex ℤ L ≃ Fin 2 := Fintype.equivOfCardEq
    (by rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L,
      Complex.finrank_real_complex, Fintype.card_fin])
  let b : Module.Basis (Fin 2) ℤ L := (Module.Free.chooseBasis ℤ L).reindex e
  have hL : L = Submodule.span ℤ ({(b 0 : ℂ), (b 1 : ℂ)} : Set ℂ) :=
    (b.ofZLatticeBasis_span ℝ L).symm.trans (by congr 1; ext z; simp [Fin.exists_fin_two, eq_comm])
  have hω : (starRingEnd ℂ (b 0 : ℂ) * (b 1 : ℂ)).im ≠ 0 := by
    have hcov : ZLattice.covolume L = |(starRingEnd ℂ (b 0 : ℂ) * (b 1 : ℂ)).im| := by
      have hvol1 : volume.real (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
        rw [Measure.real_def, show ZSpan.fundamentalDomain Complex.basisOneI =
            Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) by
          ext z; simp [ZSpan.mem_fundamentalDomain, Fin.forall_fin_two,
            Complex.measurableEquivRealProd],
          Complex.volume_preserving_equiv_real_prod.measure_preimage
            (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
          mul_one, ENNReal.toReal_one]
      rw [ZLattice.covolume_eq_det_mul_measureReal L volume b Complex.basisOneI, hvol1, mul_one,
        Module.Basis.det_apply, Matrix.det_fin_two]
      simp only [Module.Basis.toMatrix_apply, Function.comp_apply, Complex.coe_basisOneI_repr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      congr 1; ring
    exact fun h0 ↦ ZLattice.covolume_ne_zero L volume (by simp [hcov, h0])
  rw [hL]; exact isFockUniquenessSet_span_int_pair_iff hω

/-- Covolume form for a full real `ℤ`-lattice: `IsFockUniquenessSet α L ↔ α * covolume L ≤ π`. -/
theorem isFockUniquenessSet_zLattice_iff_covolume {α : ℝ} [Fact (0 < α)] (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsFockUniquenessSet α (L : Set ℂ) ↔ α * ZLattice.covolume L ≤ Real.pi := by
  rw [isFockUniquenessSet_zLattice_iff L, lowerBeurlingDensity_zLattice L,
    div_le_iff₀ Real.pi_pos, inv_mul_eq_div, le_div_iff₀ (ZLattice.covolume_pos L volume)]

/-- Real `2 × 2` matrix lattice `A (ℤ + I ℤ) ⊆ ℂ` for `A : Matrix (Fin 2) (Fin 2) ℝ`. -/
@[expose] def realMatrixLattice (A : Matrix (Fin 2) (Fin 2) ℝ) : Set ℂ :=
  {z : ℂ | ∃ m n : ℤ, z = ((A 0 0 * (m : ℝ) + A 0 1 * (n : ℝ) : ℝ) : ℂ) +
    ((A 1 0 * (m : ℝ) + A 1 1 * (n : ℝ) : ℝ) : ℂ) * I}

/-- Definitional characterization of `Complex.realMatrixLattice`. -/
theorem realMatrixLattice_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    realMatrixLattice A = {z : ℂ | ∃ m n : ℤ, z = ((A 0 0 * (m : ℝ) + A 0 1 * (n : ℝ) : ℝ) : ℂ) +
      ((A 1 0 * (m : ℝ) + A 1 1 * (n : ℝ) : ℝ) : ℂ) * I} := rfl

/-- Membership characterization for `Complex.realMatrixLattice`. -/
theorem mem_realMatrixLattice_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ realMatrixLattice A ↔ ∃ m n : ℤ, z = ((A 0 0 * (m : ℝ) + A 0 1 * (n : ℝ) : ℝ) : ℂ) +
      ((A 1 0 * (m : ℝ) + A 1 1 * (n : ℝ) : ℝ) : ℂ) * I := Iff.rfl

/-- `realMatrixLattice A` equals the `ℤ`-span of the columns of `A` in `ℂ`. -/
theorem realMatrixLattice_eq_span_int_pair (A : Matrix (Fin 2) (Fin 2) ℝ) :
    realMatrixLattice A = (Submodule.span ℤ ({(A 0 0 : ℂ) + (A 1 0 : ℂ) * I,
      (A 0 1 : ℂ) + (A 1 1 : ℂ) * I} : Set ℂ) : Set ℂ) := by
  ext z; simp only [mem_realMatrixLattice_iff, SetLike.mem_coe, mem_span_int_pair_iff]
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m, n, by push_cast; ring⟩

private lemma im_conj_mul_realMatrixLattice_cols (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * I)).im = A.det := by
  rw [Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add]; ring

/-- Uniform discreteness of `realMatrixLattice A` when `A.det ≠ 0`. -/
theorem isUniformlyDiscrete_realMatrixLattice {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    Metric.IsUniformlyDiscrete (realMatrixLattice A) := by
  rw [realMatrixLattice_eq_span_int_pair]
  exact isUniformlyDiscrete_span_int_pair (by rwa [im_conj_mul_realMatrixLattice_cols])

/-- Bounded closed-disk counts for `realMatrixLattice A` when `A.det ≠ 0`. -/
theorem hasBoundedDiskCounts_realMatrixLattice {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    HasBoundedDiskCounts (realMatrixLattice A) :=
  (isUniformlyDiscrete_realMatrixLattice hA).hasBoundedDiskCounts

/-- Exact lower Beurling density `|A.det|⁻¹` of `realMatrixLattice A` (`A.det ≠ 0`). -/
theorem lowerBeurlingDensity_realMatrixLattice {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    lowerBeurlingDensity (realMatrixLattice A) = |A.det|⁻¹ := by
  rw [realMatrixLattice_eq_span_int_pair,
    lowerBeurlingDensity_span_int_pair (by rwa [im_conj_mul_realMatrixLattice_cols]),
    im_conj_mul_realMatrixLattice_cols]

/-- **Perelomov's theorem** for `realMatrixLattice A` (`A.det ≠ 0`): `α * |A.det| ≤ π`. -/
theorem isFockUniquenessSet_realMatrixLattice_iff {α : ℝ} [Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    IsFockUniquenessSet α (realMatrixLattice A) ↔ α * |A.det| ≤ Real.pi := by
  rw [realMatrixLattice_eq_span_int_pair,
    isFockUniquenessSet_span_int_pair_iff_area (by rwa [im_conj_mul_realMatrixLattice_cols]),
    im_conj_mul_realMatrixLattice_cols]

/-- Translated matrix lattice Perelomov theorem: `IsFockUniquenessSet α ((v + ·) '' ...) ↔
α * |A.det| ≤ π`. -/
theorem isFockUniquenessSet_shifted_realMatrixLattice_iff {α : ℝ} [Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (v : ℂ) :
    IsFockUniquenessSet α ((v + ·) '' realMatrixLattice A) ↔ α * |A.det| ≤ Real.pi := by
  rw [isFockUniquenessSet_image_add_left_iff, isFockUniquenessSet_realMatrixLattice_iff hA]

/-- Beurling-density form of Perelomov's theorem for translated matrix lattices. -/
theorem isFockUniquenessSet_shifted_realMatrixLattice_iff_density {α : ℝ} [Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (v : ℂ) :
    IsFockUniquenessSet α ((v + ·) '' realMatrixLattice A) ↔
      α / Real.pi ≤ lowerBeurlingDensity ((v + ·) '' realMatrixLattice A) := by
  rw [isFockUniquenessSet_image_add_left_iff, lowerBeurlingDensity_image_add_left,
    realMatrixLattice_eq_span_int_pair]
  exact isFockUniquenessSet_span_int_pair_iff (by rwa [im_conj_mul_realMatrixLattice_cols])

/-- Exact lower Beurling density of `realMatrixLattice` for `g : GL₂(ℝ)`. -/
theorem lowerBeurlingDensity_realMatrixLattice_gl (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    lowerBeurlingDensity (realMatrixLattice (g : Matrix (Fin 2) (Fin 2) ℝ)) =
      |(g : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹ :=
  lowerBeurlingDensity_realMatrixLattice g.det_ne_zero

/-- `GL₂(ℝ)` specialization of Perelomov's lattice uniqueness theorem. -/
theorem isFockUniquenessSet_realMatrixLattice_gl_iff {α : ℝ} [Fact (0 < α)]
    (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    IsFockUniquenessSet α (realMatrixLattice (g : Matrix (Fin 2) (Fin 2) ℝ)) ↔
      α * |(g : Matrix (Fin 2) (Fin 2) ℝ).det| ≤ Real.pi :=
  isFockUniquenessSet_realMatrixLattice_iff g.det_ne_zero

/-- Translated `GL₂(ℝ)` specialization of Perelomov's lattice uniqueness theorem. -/
theorem isFockUniquenessSet_shifted_realMatrixLattice_gl_iff {α : ℝ} [Fact (0 < α)]
    (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (v : ℂ) :
    IsFockUniquenessSet α ((v + ·) '' realMatrixLattice (g : Matrix (Fin 2) (Fin 2) ℝ)) ↔
      α * |(g : Matrix (Fin 2) (Fin 2) ℝ).det| ≤ Real.pi :=
  isFockUniquenessSet_shifted_realMatrixLattice_iff g.det_ne_zero v

/-- `[Nontrivial]` positive witness: at `α = π`, `ℤ + I ℤ` is a uniqueness set. -/
theorem isFockUniquenessSet_pi_gaussianIntegers :
    IsFockUniquenessSet Real.pi (Submodule.span ℤ ({(1 : ℂ), Complex.I} : Set ℂ) : Set ℂ) := by
  rw [isFockUniquenessSet_span_int_pair_iff_area (by simp)]; simp

/-- `[Nontrivial]` negative witness: at `α = π`, `2ℤ + 2Iℤ` is not a uniqueness set. -/
theorem not_isFockUniquenessSet_pi_two_mul_gaussianIntegers :
    ¬ IsFockUniquenessSet Real.pi
      (Submodule.span ℤ ({(2 : ℂ), 2 * Complex.I} : Set ℂ) : Set ℂ) := by
  have him : (starRingEnd ℂ (2 : ℂ) * (2 * Complex.I)).im = 4 := by simp [Complex.mul_im]; norm_num
  rw [isFockUniquenessSet_span_int_pair_iff_area (by rw [him]; norm_num), him,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [Real.pi_pos]

end PerelomovUniqueness

end Complex
