/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Distributions, Differential Operators, and Pseudomeasure Spaces on Tori

This module develops vector-valued periodic distributions `Fourier.PeriodicDist d E` on the
$2\pi$-periodic $d$-dimensional torus `Fourier.TwoPiTorus d = Fin d → AddCircle (2 * Real.pi)` and
constructs the pseudomeasure Banach spaces `Fourier.Pseudomeasure d E a` ($PM^a$) and their
zero-mean subspaces `Fourier.ZeroMeanPM d E a` ($PM^a_0$).

## Main declarations

* `Fourier.TwoPiTorus`, `Fourier.CVec`, `Fourier.twoPiHaarMeasure`, `Fourier.intVec`:
  $2\pi$-periodic $d$-torus carrier, complex Euclidean space, normalized Haar probability measure,
  and Euclidean embedding of integer frequency vectors `Fin d → ℤ`.
* `Fourier.twoPiToUnit`, `Fourier.measurePreserving_twoPiToUnit`, `Fourier.twoPiQuot`,
  `Fourier.twoPiChar`: measure-preserving rescaling isomorphism onto `UnitAddTorus (Fin d)`,
  Euclidean quotient map, and $2\pi$-periodic exponential characters.
* `Fourier.SmoothTwoPiFun`, `Fourier.smoothTwoPiLinearEquiv`, `Fourier.twoPiCharSmooth`,
  `Fourier.PeriodicDist`, `Fourier.fourierCoeffDist`, `Fourier.PeriodicDist.ext_fourierCoeff`,
  `Fourier.IsTemperateFourier`, `Fourier.PeriodicDist.ofFourierCoeffs`,
  `Fourier.PeriodicDist.ofIntegrableFun`: smooth test space, vector-valued periodic distributions,
  Fourier uniqueness, temperate Fourier synthesis, and $L^1$ embedding.
* `Fourier.periodicPartialDeriv`, `Fourier.periodicLaplacian`, `Fourier.periodicDiv`,
  `Fourier.IsDivergenceFree`, `Fourier.IsRealVecDist`, `Fourier.periodicLeraySymbol`,
  `Fourier.periodicLerayProj`, `Fourier.periodicHeatDist`, `Fourier.periodicExpNegAbsDDist`:
  distributional differential operators, Leray projection, and parabolic/Poisson multipliers.
* `Fourier.MemPseudomeasure`, `Fourier.Pseudomeasure`, `Fourier.ZeroMeanPM`,
  `Fourier.ZeroMeanPM.ofBoundedCoeffs`, `Fourier.ZeroMeanPM.toLowerCLM`,
  `Fourier.exists_zeroMeanPM_two_not_wienerDeriv`,
  `Fourier.exists_wienerDeriv_not_memPseudomeasure_two`: Banach spaces $PM^a(\mathbb{T}^d; E)$ and
  $PM^a_0(\mathbb{T}^d; E)$, completeness, monotonicity, and $d = 3$ critical-space separation.

## References

* David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes, *Improved regularity and
  analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the
  torus*, arXiv:2402.01038 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

namespace Fourier

/-! ### 1. Torus Carrier, Haar Probability Measure, and Integer Lattice Vectors -/

/-- The $2\pi$-periodic $d$-dimensional torus $(\mathbb{R}/2\pi\mathbb{Z})^d$. -/
abbrev TwoPiTorus (d : ℕ) : Type := Fin d → AddCircle (2 * π)
/-- Complex $d$-dimensional Euclidean space $\mathbb{C}^d$ with the $\ell^2$ norm. -/
abbrev CVec (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)
/-- Positivity of the period $2\pi$ as a `Fact` instance for `AddCircle (2 * π)`. -/
instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Normalized Haar probability measure $(2\pi)^{-d}\,\mathrm{d}x$ on `TwoPiTorus d`. -/
def twoPiHaarMeasure (d : ℕ) : Measure (TwoPiTorus d) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
theorem twoPiHaarMeasure_def (d : ℕ) :
    twoPiHaarMeasure d = Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle := rfl
/-- `twoPiHaarMeasure d` is a probability measure on `TwoPiTorus d`. -/
instance instIsProbabilityMeasureTwoPiHaarMeasure (d : ℕ) :
    IsProbabilityMeasure (twoPiHaarMeasure d) := by rw [twoPiHaarMeasure_def]; infer_instance

/-- Euclidean $\ell^2$ embedding of `k : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (k j : ℝ)
theorem intVec_def {d : ℕ} (k : Fin d → ℤ) :
    intVec k = WithLp.toLp 2 fun j : Fin d ↦ (k j : ℝ) := rfl
@[simp, grind =] theorem intVec_apply {d : ℕ} (k : Fin d → ℤ) (j : Fin d) :
    (intVec k).ofLp j = (k j : ℝ) := rfl
@[simp] theorem intVec_zero {d : ℕ} : intVec (0 : Fin d → ℤ) = 0 := by ext j; simp
@[simp] theorem intVec_add {d : ℕ} (k m : Fin d → ℤ) : intVec (k + m) = intVec k + intVec m := by
  ext j; simp
@[simp] theorem intVec_neg {d : ℕ} (k : Fin d → ℤ) : intVec (-k) = -intVec k := by ext j; simp
@[simp] theorem intVec_sub {d : ℕ} (k m : Fin d → ℤ) : intVec (k - m) = intVec k - intVec m := by
  ext j; simp
theorem intVec_injective {d : ℕ} : Function.Injective (intVec (d := d)) := fun k m h ↦ by
  ext j; exact Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp j) h)
@[simp] theorem intVec_eq_zero {d : ℕ} {k : Fin d → ℤ} : intVec k = 0 ↔ k = 0 :=
  ⟨fun h ↦ intVec_injective (h.trans intVec_zero.symm), fun h ↦ h ▸ intVec_zero⟩
theorem inner_intVec {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪intVec k, x⟫_ℝ = ∑ j : Fin d, (k j : ℝ) * x.ofLp j := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
theorem norm_intVec_sq {d : ℕ} (k : Fin d → ℤ) : ‖intVec k‖ ^ 2 = ∑ j : Fin d, (k j : ℝ) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (intVec k)
theorem one_le_norm_intVec_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ ‖intVec k‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have habs : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by nlinarith [sq_abs (k j : ℝ)]
  have hsum : (1 : ℝ) ≤ ‖intVec k‖ ^ 2 := norm_intVec_sq k ▸
    h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ j))
  nlinarith [norm_nonneg (intVec k)]
theorem norm_intVec_pos_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < ‖intVec k‖ :=
  zero_lt_one.trans_le (one_le_norm_intVec_of_ne_zero hk)
theorem norm_intVec_le_sq {d : ℕ} (k : Fin d → ℤ) : ‖intVec k‖ ≤ ‖intVec k‖ ^ 2 := by
  by_cases hk : k = 0; · simp [hk]
  nlinarith [one_le_norm_intVec_of_ne_zero hk]
theorem norm_pi_le_norm_intVec {d : ℕ} (k : Fin d → ℤ) : ‖k‖ ≤ ‖intVec k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (intVec k))).2 fun j ↦ ?_
  have hsq : ‖k j‖ ^ 2 ≤ ‖intVec k‖ ^ 2 := by
    rw [norm_intVec_sq, Int.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (intVec k))).2
theorem norm_intVec_le_sqrt_card_mul_norm {d : ℕ} (k : Fin d → ℤ) :
    ‖intVec k‖ ≤ √(d : ℝ) * ‖k‖ := by
  have hsq : ‖intVec k‖ ^ 2 ≤ (√(d : ℝ) * ‖k‖) ^ 2 := by
    rw [norm_intVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ j : Fin d, (k j : ℝ) ^ 2
        ≤ ∑ _j : Fin d, ‖k‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ sq_le_sq.2 <| by
          rw [abs_of_nonneg (norm_nonneg k)]; simpa [Int.norm_eq_abs] using norm_le_pi_norm k j
      _ = (d : ℝ) * ‖k‖ ^ 2 := by simp
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ### 2. Characters and the `UnitAddTorus` Scaling Bridge -/

/-- Topological additive group isomorphism rescaling `TwoPiTorus d` onto `UnitAddTorus (Fin d)`. -/
def twoPiToUnit (d : ℕ) : TwoPiTorus d ≃ₜ+ UnitAddTorus (Fin d) where
  toAddEquiv := AddEquiv.piCongrRight fun _ : Fin d ↦
    AddCircle.equivAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero
  continuous_toFun := continuous_pi fun j ↦
    (AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero).continuous.comp
      (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦
    (AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero).symm.continuous.comp
      (continuous_apply j)

theorem twoPiToUnit_def (d : ℕ) (x : TwoPiTorus d) (j : Fin d) :
    twoPiToUnit d x j = AddCircle.equivAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero (x j) :=
  rfl
@[simp, grind =] theorem twoPiToUnit_apply (d : ℕ) (x : TwoPiTorus d) (j : Fin d) :
    twoPiToUnit d x j = AddCircle.equivAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero (x j) :=
  rfl
@[simp, grind =] theorem twoPiToUnit_symm_apply (d : ℕ) (y : UnitAddTorus (Fin d)) (j : Fin d) :
    (twoPiToUnit d).symm y j =
      (AddCircle.equivAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero).symm (y j) := rfl

/-- `twoPiToUnit d` pushes `twoPiHaarMeasure d` forward to `volume` on `UnitAddTorus (Fin d)`. -/
theorem measurePreserving_twoPiToUnit (d : ℕ) :
    MeasurePreserving (twoPiToUnit d) (twoPiHaarMeasure d) volume := by
  rw [twoPiHaarMeasure_def, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  let e := AddCircle.equivAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero
  let h := AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero
  exact measurePreserving_pi _ _ fun _ ↦ e.toAddMonoidHom.measurePreserving h.continuous
    e.surjective (by rw [IsProbabilityMeasure.measure_univ, IsProbabilityMeasure.measure_univ])

/-- Canonical quotient map from `EuclideanSpace ℝ (Fin d)` onto `TwoPiTorus d`. -/
def twoPiQuot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : TwoPiTorus d :=
  fun j ↦ (x.ofLp j : AddCircle (2 * π))

theorem twoPiQuot_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    twoPiQuot x = fun j ↦ (x.ofLp j : AddCircle (2 * π)) := rfl
@[simp, grind =] theorem twoPiQuot_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    twoPiQuot x j = (x.ofLp j : AddCircle (2 * π)) := rfl
@[simp] theorem twoPiQuot_zero {d : ℕ} : twoPiQuot (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j; simp
@[simp] theorem twoPiQuot_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    twoPiQuot (x + y) = twoPiQuot x + twoPiQuot y := by ext j; simp
@[simp] theorem twoPiQuot_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    twoPiQuot (-x) = -twoPiQuot x := by ext j; simp
@[simp] theorem twoPiQuot_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    twoPiQuot (x - y) = twoPiQuot x - twoPiQuot y := by ext j; simp

theorem twoPiToUnit_twoPiQuot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    twoPiToUnit d (twoPiQuot x) = fun j ↦ ((x.ofLp j * (2 * π)⁻¹ : ℝ) : UnitAddCircle) := by
  ext j; simp

/-- The $2\pi$-periodic exponential character $e_k(x) = \prod_{j=1}^d e^{i k_j x_j}$ on
`TwoPiTorus d` as a bundled continuous map. -/
def twoPiChar {d : ℕ} (k : Fin d → ℤ) : C(TwoPiTorus d, ℂ) :=
  ⟨fun x ↦ ∏ j : Fin d, AddCircle.fourier (k j) (x j), by fun_prop⟩

theorem twoPiChar_def {d : ℕ} (k : Fin d → ℤ) (x : TwoPiTorus d) :
    twoPiChar k x = ∏ j : Fin d, AddCircle.fourier (k j) (x j) := rfl
@[simp, grind =] theorem twoPiChar_apply {d : ℕ} (k : Fin d → ℤ) (x : TwoPiTorus d) :
    twoPiChar k x = ∏ j : Fin d, AddCircle.fourier (k j) (x j) := rfl

theorem twoPiChar_eq_mFourier_comp {d : ℕ} (k : Fin d → ℤ) (x : TwoPiTorus d) :
    twoPiChar k x = UnitAddTorus.mFourier k (twoPiToUnit d x) := by
  rw [twoPiChar_apply]
  change (∏ j : Fin d, AddCircle.fourier (k j) (x j)) =
    ∏ j : Fin d, AddCircle.fourier (k j) (twoPiToUnit d x j)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x j)
  rw [twoPiToUnit_apply, ← hr, AddCircle.equivAddCircle_apply_mk]
  change AddCircle.fourier (k j) (r : AddCircle (2 * π)) =
    AddCircle.fourier (k j) ((r * ((2 * π)⁻¹ * 1) : ℝ) : UnitAddCircle)
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]; congr 1
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Evaluating `twoPiChar k` at the quotient of `x` yields `exp (i ⟪intVec k, x⟫_ℝ)`. -/
theorem twoPiChar_twoPiQuot {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    twoPiChar k (twoPiQuot x) = cexp (I * (⟪intVec k, x⟫_ℝ : ℂ)) := by
  rw [twoPiChar_apply, inner_intVec]; push_cast; rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [twoPiQuot_apply, AddCircle.fourier_coe_apply]; congr 1
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Every torus character `twoPiChar k` has pointwise complex norm `1`. -/
theorem norm_twoPiChar_apply {d : ℕ} (k : Fin d → ℤ) (x : TwoPiTorus d) :
    ‖twoPiChar k x‖ = 1 := by simp [twoPiChar_apply]
@[simp] theorem twoPiChar_zero {d : ℕ} : twoPiChar (0 : Fin d → ℤ) = 1 := by ext x; simp
/-- Multiplicativity of `twoPiChar` in the frequency vector. -/
theorem twoPiChar_add {d : ℕ} (k m : Fin d → ℤ) (x : TwoPiTorus d) :
    twoPiChar (k + m) x = twoPiChar k x * twoPiChar m x := by
  simp only [twoPiChar_eq_mFourier_comp, UnitAddTorus.mFourier_add]
/-- Frequency negation conjugates `twoPiChar`. -/
theorem twoPiChar_neg {d : ℕ} (k : Fin d → ℤ) (x : TwoPiTorus d) :
    twoPiChar (-k) x = conj (twoPiChar k x) := by
  simp only [twoPiChar_eq_mFourier_comp, UnitAddTorus.mFourier_neg]

/-! ### 3. Smooth Periodic Test Functions and Vector-Valued Periodic Distributions -/

/-- The complex vector space $C^\infty(\mathbb{T}^d)$ of functions on `TwoPiTorus d` whose
$2\pi\mathbb{Z}^d$-periodic lift to `Fin d → ℝ` is $C^\infty$. -/
def SmoothTwoPiFun (d : ℕ) : Submodule ℂ (TwoPiTorus d → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ φ fun j ↦ (x j : AddCircle (2 * π))}
  add_mem' hf hg := by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; exact hf.add hg
  zero_mem' := by simpa only [Set.mem_ofPred_eq, Pi.zero_apply] using
    (contDiff_const : ContDiff ℝ ∞ fun _ : Fin d → ℝ ↦ (0 : ℂ))
  smul_mem' c _ hf := by simp only [Set.mem_ofPred_eq, Pi.smul_apply] at *; exact hf.const_smul c

@[simp, grind =] theorem mem_smoothTwoPiFun {d : ℕ} {φ : TwoPiTorus d → ℂ} :
    φ ∈ SmoothTwoPiFun d ↔
      ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ φ fun j ↦ (x j : AddCircle (2 * π)) := by
  simp [SmoothTwoPiFun]

/-- Linear isomorphism identifying `SmoothTwoPiFun d` with
`TauCeti.UnitAddTorus.smoothFunctions (Fin d)` via composition with `(twoPiToUnit d).symm`. -/
def smoothTwoPiLinearEquiv (d : ℕ) :
    SmoothTwoPiFun d ≃ₗ[ℂ] TauCeti.UnitAddTorus.smoothFunctions (Fin d) where
  toFun φ := ⟨(φ : TwoPiTorus d → ℂ) ∘ (twoPiToUnit d).symm, by
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
    have hcomp : (fun y : Fin d → ℝ ↦
        ((φ : TwoPiTorus d → ℂ) ∘ (twoPiToUnit d).symm) fun j ↦ (y j : UnitAddCircle)) =
        (fun x : Fin d → ℝ ↦ (φ : TwoPiTorus d → ℂ) fun j ↦ (x j : AddCircle (2 * π))) ∘
          fun y : Fin d → ℝ ↦ fun j ↦ y j * (2 * π) :=
      funext fun y ↦ congrArg (φ : TwoPiTorus d → ℂ) (funext fun j ↦ by simp)
    rw [hcomp]; exact (mem_smoothTwoPiFun.1 φ.property).comp
      (contDiff_pi.2 fun j ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).mul contDiff_const)⟩
  invFun ψ := ⟨(ψ : UnitAddTorus (Fin d) → ℂ) ∘ twoPiToUnit d, by
    rw [mem_smoothTwoPiFun]
    have hcomp : (fun x : Fin d → ℝ ↦
        ((ψ : UnitAddTorus (Fin d) → ℂ) ∘ twoPiToUnit d) fun j ↦ (x j : AddCircle (2 * π))) =
        (fun y : Fin d → ℝ ↦ (ψ : UnitAddTorus (Fin d) → ℂ) fun j ↦ (y j : UnitAddCircle)) ∘
          fun x : Fin d → ℝ ↦ fun j ↦ x j * (2 * π)⁻¹ :=
      funext fun x ↦ congrArg (ψ : UnitAddTorus (Fin d) → ℂ) (funext fun j ↦ by simp)
    rw [hcomp]; exact (TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ.property).comp
      (contDiff_pi.2 fun j ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).mul contDiff_const)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by simp
  right_inv ψ := Subtype.ext <| funext fun y ↦ by simp
@[simp, grind =] theorem smoothTwoPiLinearEquiv_apply (d : ℕ) (φ : SmoothTwoPiFun d)
    (y : UnitAddTorus (Fin d)) : (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) y =
      (φ : TwoPiTorus d → ℂ) ((twoPiToUnit d).symm y) := rfl
@[simp, grind =] theorem smoothTwoPiLinearEquiv_symm_apply (d : ℕ)
    (ψ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (x : TwoPiTorus d) :
    ((smoothTwoPiLinearEquiv d).symm ψ : TwoPiTorus d → ℂ) x =
      (ψ : UnitAddTorus (Fin d) → ℂ) (twoPiToUnit d x) := rfl
theorem continuous_of_mem_smoothTwoPiFun {d : ℕ} (φ : SmoothTwoPiFun d) :
    Continuous (φ : TwoPiTorus d → ℂ) := by
  have heq : (φ : TwoPiTorus d → ℂ) =
      (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) ∘ twoPiToUnit d := by funext x; simp
  exact heq ▸ (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
    (smoothTwoPiLinearEquiv d φ).property).comp (twoPiToUnit d).continuous

/-- The $2\pi$-periodic character `twoPiChar k` as an element of `SmoothTwoPiFun d`. -/
def twoPiCharSmooth {d : ℕ} (k : Fin d → ℤ) : SmoothTwoPiFun d :=
  (smoothTwoPiLinearEquiv d).symm (TauCeti.UnitAddTorus.mFourierSmooth k)
@[simp] theorem coe_twoPiCharSmooth {d : ℕ} (k : Fin d → ℤ) :
    ((twoPiCharSmooth k : SmoothTwoPiFun d) : TwoPiTorus d → ℂ) = twoPiChar k := by
  funext x; rw [twoPiCharSmooth, smoothTwoPiLinearEquiv_symm_apply,
    TauCeti.UnitAddTorus.coe_mFourierSmooth, twoPiChar_eq_mFourier_comp]
@[simp] theorem smoothTwoPiLinearEquiv_twoPiCharSmooth {d : ℕ} (k : Fin d → ℤ) :
    smoothTwoPiLinearEquiv d (twoPiCharSmooth k) = TauCeti.UnitAddTorus.mFourierSmooth k :=
  (smoothTwoPiLinearEquiv d).apply_symm_apply _
@[simp] theorem smoothTwoPiLinearEquiv_symm_mFourierSmooth {d : ℕ} (k : Fin d → ℤ) :
    (smoothTwoPiLinearEquiv d).symm (TauCeti.UnitAddTorus.mFourierSmooth k) =
      twoPiCharSmooth k := rfl

/-- An $E$-valued periodic distribution on `TwoPiTorus d`, modeled as a $\mathbb{C}$-linear
functional on `SmoothTwoPiFun d` bounded with respect to some finite $C^N$ derivative order. -/
@[ext]
structure PeriodicDist (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The underlying $\mathbb{C}$-linear map on smooth $2\pi$-periodic test functions. -/
  toLinearMap : SmoothTwoPiFun d →ₗ[ℂ] E
  /-- Continuity with respect to a finite derivative order `N` on the torus. -/
  bound' : ∃ (C : ℝ) (N : ℕ), ∀ (φ : SmoothTwoPiFun d) (M : ℝ),
    TauCeti.UnitAddTorus.DerivBound N M
      (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) → ‖toLinearMap φ‖ ≤ C * M

namespace PeriodicDist
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Function-like coercion evaluating a periodic distribution on `SmoothTwoPiFun d`. -/
instance instFunLike : FunLike (PeriodicDist d E) (SmoothTwoPiFun d) E :=
  { coe := fun u ↦ u.toLinearMap, coe_injective := fun _ _ h ↦ by ext φ; exact congrFun h φ }
@[simp] theorem coe_toLinearMap (u : PeriodicDist d E) : ⇑u.toLinearMap = u := rfl
@[simp] theorem toLinearMap_apply (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    u.toLinearMap φ = u φ := rfl
@[simp] theorem map_add_dist (u : PeriodicDist d E) (φ ψ : SmoothTwoPiFun d) :
    u (φ + ψ) = u φ + u ψ := u.toLinearMap.map_add φ ψ
@[simp] theorem map_smul_dist (u : PeriodicDist d E) (c : ℂ) (φ : SmoothTwoPiFun d) :
    u (c • φ) = c • u φ := u.toLinearMap.map_smul c φ
/-- Zero periodic distribution. -/
instance instZero : Zero (PeriodicDist d E) := ⟨⟨0, 0, 0, fun _ _ _ ↦ by simp⟩⟩
/-- Sum of two periodic distributions. -/
instance instAdd : Add (PeriodicDist d E) where
  add u v := ⟨u.toLinearMap + v.toLinearMap, by
    obtain ⟨C₁, N₁, h₁⟩ := u.bound'; obtain ⟨C₂, N₂, h₂⟩ := v.bound'
    refine ⟨max C₁ 0 + max C₂ 0, max N₁ N₂, fun φ M hM ↦ ?_⟩
    have hu := (h₁ φ M (hM.of_le (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hM.nonneg)
    have hv := (h₂ φ M (hM.of_le (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hM.nonneg)
    exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (add_mul _ _ _).symm)⟩
/-- Negation of a periodic distribution. -/
instance instNeg : Neg (PeriodicDist d E) where
  neg u := ⟨-u.toLinearMap, by
    obtain ⟨C, N, h⟩ := u.bound'; exact ⟨C, N, fun φ M hM ↦ by simpa using h φ M hM⟩⟩
/-- Difference of two periodic distributions. -/
instance instSub : Sub (PeriodicDist d E) where
  sub u v := ⟨u.toLinearMap - v.toLinearMap, by
    obtain ⟨C, N, h⟩ := (u + -v).bound'; refine ⟨C, N, fun φ M hM ↦ ?_⟩
    have heq : (u.toLinearMap - v.toLinearMap) φ = (u + -v).toLinearMap φ :=
      sub_eq_add_neg (u.toLinearMap φ) (v.toLinearMap φ)
    rw [heq]; exact h φ M hM⟩
/-- Complex scalar multiplication on `PeriodicDist d E`. -/
instance instSMulComplex : SMul ℂ (PeriodicDist d E) where
  smul c u := ⟨c • u.toLinearMap, by
    obtain ⟨C, N, h⟩ := u.bound'; refine ⟨‖c‖ * max C 0, N, fun φ M hM ↦ ?_⟩
    rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((h φ M hM).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hM.nonneg)) (norm_nonneg c)⟩
@[simp] theorem zero_apply (φ : SmoothTwoPiFun d) : (0 : PeriodicDist d E) φ = 0 := rfl
@[simp] theorem add_apply (u v : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    (u + v) φ = u φ + v φ := rfl
@[simp] theorem neg_apply (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) : (-u) φ = -u φ := rfl
@[simp] theorem sub_apply (u v : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    (u - v) φ = u φ - v φ := rfl
@[simp] theorem smul_apply (c : ℂ) (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    (c • u) φ = c • u φ := rfl
/-- Additive commutative group structure on `PeriodicDist d E`. -/
instance instAddCommGroup : AddCommGroup (PeriodicDist d E) :=
  { add_assoc := fun _ _ _ ↦ by ext φ; exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext φ; exact zero_add _, add_zero := fun _ ↦ by ext φ; exact add_zero _,
    neg_add_cancel := fun _ ↦ by ext φ; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext φ; exact add_comm _ _,
    sub_eq_add_neg := fun _ _ ↦ by ext φ; exact sub_eq_add_neg _ _,
    nsmul := nsmulRec, zsmul := zsmulRec }
/-- Complex vector space structure on `PeriodicDist d E` (inducing `Module ℝ` automatically). -/
instance instModuleComplex : Module ℂ (PeriodicDist d E) :=
  { one_smul := fun u ↦ by ext φ; exact one_smul ℂ (u φ),
    mul_smul := fun a b u ↦ by ext φ; exact mul_smul a b (u φ),
    smul_zero := fun a ↦ by ext φ; exact smul_zero a,
    smul_add := fun a u v ↦ by ext φ; exact smul_add a (u φ) (v φ),
    add_smul := fun a b u ↦ by ext φ; exact add_smul a b (u φ),
    zero_smul := fun u ↦ by ext φ; exact zero_smul ℂ (u φ) }
@[simp] theorem real_smul_apply (r : ℝ) (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    (r • u) φ = r • u φ := by rw [← algebraMap_smul ℂ r u, smul_apply, algebraMap_smul]
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → PeriodicDist d E)
    (φ : SmoothTwoPiFun d) : (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]
/-- Pushforward of a periodic distribution along a continuous $\mathbb{C}$-linear map. -/
def mapCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (u : PeriodicDist d E) : PeriodicDist d F where
  toLinearMap := L.toLinearMap.comp u.toLinearMap
  bound' := by
    obtain ⟨C, N, h⟩ := u.bound'; refine ⟨‖L‖ * max C 0, N, fun φ M hM ↦ ?_⟩
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, mul_assoc]
    exact (L.le_opNorm (u φ)).trans <| mul_le_mul_of_nonneg_left
      ((h φ M hM).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hM.nonneg)) (norm_nonneg L)
@[simp] theorem mapCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) : u.mapCLM L φ = L (u φ) := rfl
end PeriodicDist

/-- Polynomial (temperate) growth predicate on `c : (Fin d → ℤ) → E`. -/
def IsTemperateFourier {d : ℕ} {E : Type*} [NormedAddCommGroup E] (c : (Fin d → ℤ) → E) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : Fin d → ℤ, ‖c k‖ ≤ C * (1 + ‖intVec k‖) ^ N
theorem isTemperateFourier_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] {c : (Fin d → ℤ) → E} :
    IsTemperateFourier c ↔
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : Fin d → ℤ, ‖c k‖ ≤ C * (1 + ‖intVec k‖) ^ N := Iff.rfl

section FourierDist

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The $k$-th distributional Fourier coefficient $\hat{u}(k) = u(e_{-k})$ of
`u : PeriodicDist d E`. -/
def fourierCoeffDist (u : PeriodicDist d E) (k : Fin d → ℤ) : E := u (twoPiCharSmooth (-k))

theorem fourierCoeffDist_def (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist u k = u (twoPiCharSmooth (-k)) := rfl
@[simp] theorem fourierCoeffDist_zero (k : Fin d → ℤ) :
    fourierCoeffDist (0 : PeriodicDist d E) k = 0 := rfl
@[simp] theorem fourierCoeffDist_add (u v : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (u + v) k = fourierCoeffDist u k + fourierCoeffDist v k := rfl
@[simp] theorem fourierCoeffDist_neg (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (-u) k = -fourierCoeffDist u k := rfl
@[simp] theorem fourierCoeffDist_sub (u v : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (u - v) k = fourierCoeffDist u k - fourierCoeffDist v k := rfl
@[simp] theorem fourierCoeffDist_smul (c : ℂ) (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (c • u) k = c • fourierCoeffDist u k := rfl
@[simp] theorem fourierCoeffDist_real_smul (r : ℝ) (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (r • u) k = r • fourierCoeffDist u k :=
  PeriodicDist.real_smul_apply r u (twoPiCharSmooth (-k))
@[simp] theorem fourierCoeffDist_sum {ι : Type*} (s : Finset ι) (f : ι → PeriodicDist d E)
    (k : Fin d → ℤ) : fourierCoeffDist (∑ i ∈ s, f i) k = ∑ i ∈ s, fourierCoeffDist (f i) k :=
  PeriodicDist.sum_apply s f (twoPiCharSmooth (-k))
@[simp] theorem fourierCoeffDist_mapCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (u.mapCLM L) k = L (fourierCoeffDist u k) := rfl

/-- **Fourier uniqueness for periodic distributions**: two periodic distributions with the same
Fourier coefficients are equal. -/
theorem PeriodicDist.ext_fourierCoeff {u v : PeriodicDist d E}
    (h : ∀ k : Fin d → ℤ, fourierCoeffDist u k = fourierCoeffDist v k) : u = v := by
  let e := smoothTwoPiLinearEquiv d
  let T := u.toLinearMap.comp e.symm.toLinearMap; let T' := v.toLinearMap.comp e.symm.toLinearMap
  have hT : ∃ (C : ℝ) (N : ℕ), ∀ (ψ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (M : ℝ),
      TauCeti.UnitAddTorus.DerivBound N M (ψ : UnitAddTorus (Fin d) → ℂ) → ‖T ψ‖ ≤ C * M :=
    let ⟨C, N, hu⟩ := u.bound'; ⟨C, N, fun ψ M hM ↦ hu (e.symm ψ) M (by simpa [e] using hM)⟩
  have hT' : ∃ (C : ℝ) (N : ℕ), ∀ (ψ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (M : ℝ),
      TauCeti.UnitAddTorus.DerivBound N M (ψ : UnitAddTorus (Fin d) → ℂ) → ‖T' ψ‖ ≤ C * M :=
    let ⟨C, N, hv⟩ := v.bound'; ⟨C, N, fun ψ M hM ↦ hv (e.symm ψ) M (by simpa [e] using hM)⟩
  have hTT' := TauCeti.UnitAddTorus.linearMap_eq_of_apply_mFourierSmooth_eq hT hT' fun n ↦ by
    simpa [T, T', e, fourierCoeffDist_def] using h (-n)
  ext φ; simpa [T, T', e] using LinearMap.congr_fun hTT' (e φ)

/-- The Fourier coefficients of any periodic distribution have temperate growth. -/
theorem isTemperateFourier_fourierCoeffDist (u : PeriodicDist d E) :
    IsTemperateFourier (fourierCoeffDist u) := by
  obtain ⟨C₀, N, hu⟩ := u.bound'; set A : ℝ := max 1 (2 * π * d)
  refine ⟨max C₀ 0 * A ^ N, N, by positivity, fun k ↦ ?_⟩
  have hbound := hu (twoPiCharSmooth (-k)) ((1 + 2 * π * Fintype.card (Fin d) * ‖-k‖) ^ N)
    (by simpa using TauCeti.UnitAddTorus.derivBound_mFourier (-k) N)
  have h1 : 1 + 2 * π * Fintype.card (Fin d) * ‖-k‖ ≤ A * (1 + ‖intVec k‖) := by
    rw [Fintype.card_fin, norm_neg]
    calc 1 + 2 * π * (d : ℝ) * ‖k‖
        ≤ A + A * ‖intVec k‖ := add_le_add (le_max_left _ _)
          (mul_le_mul (le_max_right _ _) (norm_pi_le_norm_intVec k) (norm_nonneg k) (by positivity))
      _ = A * (1 + ‖intVec k‖) := by ring
  exact hbound.trans <| (mul_le_mul (le_max_left C₀ 0) (pow_le_pow_left₀ (by positivity) h1 N)
    (by positivity) (le_max_right C₀ 0)).trans_eq (by rw [mul_pow, ← mul_assoc])

private theorem norm_mFourierCoeff_neg_smul_le {c : (Fin d → ℤ) → E} {C M : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hc : ∀ k : Fin d → ℤ, ‖c k‖ ≤ C * (1 + ‖intVec k‖) ^ N)
    (ψ : TauCeti.UnitAddTorus.smoothFunctions (Fin d))
    (hM : TauCeti.UnitAddTorus.DerivBound (N + Fintype.card (Fin d) + 1) M
      (ψ : UnitAddTorus (Fin d) → ℂ)) (k : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-k) • c k‖ ≤
      C * (1 + √(d : ℝ)) ^ N * 2 ^ (N + Fintype.card (Fin d) + 2) * M *
        ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := by
  have hdecay := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ.property).of_le (mod_cast le_top)) hM (-k)
  rw [norm_neg] at hdecay
  have hvec : 1 + ‖intVec k‖ ≤ (1 + √(d : ℝ)) * (1 + ‖k‖) := by
    nlinarith [norm_intVec_le_sqrt_card_mul_norm k, Real.sqrt_nonneg d, norm_nonneg k]
  calc ‖UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-k) • c k‖
      ≤ ‖UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-k)‖ *
          (C * ((1 + √(d : ℝ)) * (1 + ‖k‖)) ^ N) := by
        rw [norm_smul]; gcongr; exact (hc k).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hvec N) hC)
    _ = C * (1 + √(d : ℝ)) ^ N * ((1 + ‖k‖) ^ N *
          ‖UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-k)‖) := by rw [mul_pow]; ring
    _ ≤ C * (1 + √(d : ℝ)) ^ N * (2 ^ (N + Fintype.card (Fin d) + 2) * M *
          ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹) := by gcongr
    _ = _ := by ring

private theorem summable_mFourierCoeff_neg_smul {c : (Fin d → ℤ) → E} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hc : ∀ k : Fin d → ℤ, ‖c k‖ ≤ C * (1 + ‖intVec k‖) ^ N)
    (ψ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    Summable fun k : Fin d → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-k) • c k‖ := by
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound ψ.property (N + Fintype.card (Fin d) + 1)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_mFourierCoeff_neg_smul_le hC hc ψ hM)
    ((TauCeti.summable_pi_int_one_add_norm_pow_inv (d := Fin d) (Nat.lt_succ_self _)).mul_left _)

/-- **Fourier synthesis of a periodic distribution**: when `E` is complete, every temperate
sequence `c : (Fin d → ℤ) → E` is the Fourier coefficient sequence of a periodic distribution. -/
def PeriodicDist.ofFourierCoeffs [CompleteSpace E] (c : (Fin d → ℤ) → E)
    (hc : IsTemperateFourier c) : PeriodicDist d E where
  toLinearMap :=
    { toFun := fun φ ↦ ∑' k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff
          (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) (-k) • c k
      map_add' := fun φ₁ φ₂ ↦ by
        obtain ⟨C, N, hC, hck⟩ := hc
        let ψ₁ := smoothTwoPiLinearEquiv d φ₁; let ψ₂ := smoothTwoPiLinearEquiv d φ₂
        have hadd (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff
            (smoothTwoPiLinearEquiv d (φ₁ + φ₂) : UnitAddTorus (Fin d) → ℂ) (-k) • c k =
            UnitAddTorus.mFourierCoeff (ψ₁ : UnitAddTorus (Fin d) → ℂ) (-k) • c k +
              UnitAddTorus.mFourierCoeff (ψ₂ : UnitAddTorus (Fin d) → ℂ) (-k) • c k := by
          rw [map_add, Submodule.coe_add, UnitAddTorus.mFourierCoeff_add
            (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions ψ₁.property)
            (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions ψ₂.property), add_smul]
        simp_rw [hadd]
        exact (summable_mFourierCoeff_neg_smul hC hck ψ₁).of_norm.tsum_add
          (summable_mFourierCoeff_neg_smul hC hck ψ₂).of_norm
      map_smul' := fun α φ ↦ by
        obtain ⟨C, N, hC, hck⟩ := hc
        simp only [map_smul, Submodule.coe_smul_of_tower, UnitAddTorus.mFourierCoeff_smul,
          smul_assoc, RingHom.id_apply]
        exact (summable_mFourierCoeff_neg_smul hC hck
          (smoothTwoPiLinearEquiv d φ)).of_norm.tsum_const_smul α }
  bound' := by
    obtain ⟨C, N, hC, hck⟩ := hc
    set S : ℝ := ∑' k : Fin d → ℤ, ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹
    refine ⟨C * (1 + √(d : ℝ)) ^ N * 2 ^ (N + Fintype.card (Fin d) + 2) * S,
      N + Fintype.card (Fin d) + 1, fun φ M hM ↦ ?_⟩
    let ψ := smoothTwoPiLinearEquiv d φ
    exact (norm_tsum_le_tsum_norm (summable_mFourierCoeff_neg_smul hC hck ψ)).trans <|
      (Summable.tsum_le_tsum (norm_mFourierCoeff_neg_smul_le hC hck ψ hM)
        (summable_mFourierCoeff_neg_smul hC hck ψ)
        ((TauCeti.summable_pi_int_one_add_norm_pow_inv
          (d := Fin d) (Nat.lt_succ_self _)).mul_left _)).trans_eq
        (by rw [tsum_mul_left]; ring)

/-- The Fourier coefficients of `PeriodicDist.ofFourierCoeffs c hc` equal `c`. -/
@[simp] theorem fourierCoeffDist_ofFourierCoeffs [CompleteSpace E]
    (c : (Fin d → ℤ) → E) (hc : IsTemperateFourier c) (k : Fin d → ℤ) :
    fourierCoeffDist (PeriodicDist.ofFourierCoeffs c hc) k = c k := by
  classical
  change (∑' m : Fin d → ℤ, UnitAddTorus.mFourierCoeff
    (smoothTwoPiLinearEquiv d (twoPiCharSmooth (-k)) : UnitAddTorus (Fin d) → ℂ) (-m) • c m) = c k
  simp only [smoothTwoPiLinearEquiv_twoPiCharSmooth, TauCeti.UnitAddTorus.coe_mFourierSmooth,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  rw [tsum_eq_single k]; · simp
  intro m hm; simp [Pi.single_eq_of_ne (mt neg_inj.mp hm)]

/-- Canonical embedding of a Bochner-integrable function `f` on `TwoPiTorus d` into
`PeriodicDist d E`. -/
def PeriodicDist.ofIntegrableFun {f : TwoPiTorus d → E}
    (hf : Integrable f (twoPiHaarMeasure d)) : PeriodicDist d E where
  toLinearMap :=
    { toFun := fun φ ↦ ∫ x, (φ : TwoPiTorus d → ℂ) x • f x ∂(twoPiHaarMeasure d)
      map_add' := fun φ₁ φ₂ ↦ by
        have hint (φ : SmoothTwoPiFun d) :
            Integrable (fun x ↦ (φ : TwoPiTorus d → ℂ) x • f x) (twoPiHaarMeasure d) := by
          let g : C(TwoPiTorus d, ℂ) := ⟨φ, continuous_of_mem_smoothTwoPiFun φ⟩
          exact hf.bdd_smul ‖g‖ g.continuous.aestronglyMeasurable
            (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        exact integral_add (hint φ₁) (hint φ₂)
      map_smul' := fun c φ ↦ by
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_assoc, RingHom.id_apply,
          integral_smul] }
  bound' := ⟨∫ x, ‖f x‖ ∂(twoPiHaarMeasure d), 0, fun φ M hM ↦ by
    have hpt (x : TwoPiTorus d) : ‖(φ : TwoPiTorus d → ℂ) x‖ ≤ M := by
      obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe (twoPiToUnit d x)
      rw [show (φ : TwoPiTorus d → ℂ) x = (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ)
        (fun i ↦ (y i : UnitAddCircle)) by
        rw [← (twoPiToUnit d).symm_apply_apply x, ← hy, ← smoothTwoPiLinearEquiv_apply]]
      simpa [norm_iteratedFDeriv_zero] using hM.norm_iteratedFDeriv_le le_rfl y
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.norm.const_mul M)
      (Eventually.of_forall fun x ↦ ?_)).trans_eq (by rw [integral_const_mul, mul_comm])
    dsimp only; rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)⟩

@[simp] theorem PeriodicDist.ofIntegrableFun_apply {f : TwoPiTorus d → E}
    (hf : Integrable f (twoPiHaarMeasure d)) (φ : SmoothTwoPiFun d) :
    PeriodicDist.ofIntegrableFun hf φ =
      ∫ x, (φ : TwoPiTorus d → ℂ) x • f x ∂(twoPiHaarMeasure d) := rfl

/-- The distributional Fourier coefficients of `PeriodicDist.ofIntegrableFun hf` coincide with the
classical Bochner Fourier integrals against `twoPiChar (-k)`. -/
@[simp] theorem fourierCoeffDist_ofIntegrableFun {f : TwoPiTorus d → E}
    (hf : Integrable f (twoPiHaarMeasure d)) (k : Fin d → ℤ) :
    fourierCoeffDist (PeriodicDist.ofIntegrableFun hf) k =
      ∫ x, twoPiChar (-k) x • f x ∂(twoPiHaarMeasure d) := by simp [fourierCoeffDist_def]

end FourierDist

/-! ### 4. Distributional Differential, Leray, and Multiplier Operators -/

section Operators

private theorem derivBound_lineDeriv_single {d : ℕ} (j : Fin d)
    (ψ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound (N + 1) M (ψ : UnitAddTorus (Fin d) → ℂ)) :
    TauCeti.UnitAddTorus.DerivBound N M
      (UnitAddTorus.lineDeriv (ψ : UnitAddTorus (Fin d) → ℂ) (Pi.single j 1)) := by
  set w : Fin d → ℝ := Pi.single j 1
  set F : (Fin d → ℝ) → ℂ := fun y ↦ (ψ : UnitAddTorus (Fin d) → ℂ) fun i ↦ (y i : UnitAddCircle)
  have hF : ContDiff ℝ ∞ F := TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ.property
  let L : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa [L, w, Pi.norm_single] using T.le_opNorm w
  have hlift : (fun y : Fin d → ℝ ↦
      UnitAddTorus.lineDeriv (ψ : UnitAddTorus (Fin d) → ℂ) w fun i ↦ (y i : UnitAddCircle)) =
      L ∘ fderiv ℝ F :=
    funext fun y ↦ UnitAddTorus.lineDeriv_coe y w (hF.differentiable (by simp) y)
  rw [TauCeti.UnitAddTorus.derivBound_iff]; intro r hr x; rw [hlift]
  exact (L.norm_iteratedFDeriv_comp_left ((contDiff_infty_iff_fderiv.1 hF).2.contDiffAt)
    (WithTop.coe_le_coe.2 le_top)).trans <| (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans <|
    by rw [one_mul, norm_iteratedFDeriv_fderiv]; exact hM.norm_iteratedFDeriv_le (by omega) x

/-- Partial derivative $\partial_j \varphi$ of a smooth $2\pi$-periodic test function. -/
def smoothPartialDeriv {d : ℕ} (j : Fin d) : SmoothTwoPiFun d →ₗ[ℂ] SmoothTwoPiFun d where
  toFun φ := (smoothTwoPiLinearEquiv d).symm
    ⟨((2 * π : ℝ) : ℂ)⁻¹ • UnitAddTorus.lineDeriv
        (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) (Pi.single j 1),
      Submodule.smul_mem _ _
        (UnitAddTorus.lineDeriv_mem_smoothFunctions (smoothTwoPiLinearEquiv d φ).property _)⟩
  map_add' φ₁ φ₂ := by
    ext x; simp only [smoothTwoPiLinearEquiv_symm_apply, Submodule.coe_add, Pi.add_apply,
      Pi.smul_apply, ← smul_add]; congr 1
    let ψ₁ := smoothTwoPiLinearEquiv d φ₁; let ψ₂ := smoothTwoPiLinearEquiv d φ₂
    exact (UnitAddTorus.hasDerivAt_lineDeriv
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 (ψ₁ + ψ₂).property).differentiable (by simp))
        (Pi.single j 1)).unique
      ((UnitAddTorus.hasDerivAt_lineDeriv
          ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ₁.property).differentiable (by simp)) _).add
        (UnitAddTorus.hasDerivAt_lineDeriv
          ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ₂.property).differentiable (by simp)) _))
  map_smul' c φ := by
    ext x; simp only [smoothTwoPiLinearEquiv_symm_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]; congr 1
    let ψ := smoothTwoPiLinearEquiv d φ
    exact (UnitAddTorus.hasDerivAt_lineDeriv
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 (c • ψ).property).differentiable (by simp))
        (Pi.single j 1)).unique
      ((UnitAddTorus.hasDerivAt_lineDeriv
          ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ.property).differentiable (by simp))
          _).const_smul c)

@[simp] theorem smoothPartialDeriv_twoPiCharSmooth {d : ℕ} (j : Fin d) (n : Fin d → ℤ) :
    smoothPartialDeriv j (twoPiCharSmooth n) = (I * (n j : ℂ)) • twoPiCharSmooth n := by
  apply (smoothTwoPiLinearEquiv d).injective; refine Subtype.ext ?_
  rw [show (smoothTwoPiLinearEquiv d (smoothPartialDeriv j (twoPiCharSmooth n)) :
      UnitAddTorus (Fin d) → ℂ) = ((2 * π : ℝ) : ℂ)⁻¹ •
      UnitAddTorus.lineDeriv (UnitAddTorus.mFourier n) (Pi.single j 1) by simp [smoothPartialDeriv],
    show (smoothTwoPiLinearEquiv d ((I * (n j : ℂ)) • twoPiCharSmooth n) :
      UnitAddTorus (Fin d) → ℂ) = (I * (n j : ℂ)) • ⇑(UnitAddTorus.mFourier n) by simp [map_smul]]
  have hmem₁ : (((2 * π : ℝ) : ℂ)⁻¹ •
      UnitAddTorus.lineDeriv (UnitAddTorus.mFourier n) (Pi.single j 1)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    Submodule.smul_mem _ _ (UnitAddTorus.lineDeriv_mem_smoothFunctions
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n) _)
  have hmem₂ : ((I * (n j : ℂ)) • ⇑(UnitAddTorus.mFourier n)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    Submodule.smul_mem _ _ (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n)
  have hcoeff : ∀ m : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (((2 * π : ℝ) : ℂ)⁻¹ •
        UnitAddTorus.lineDeriv (UnitAddTorus.mFourier n) (Pi.single j 1)) m =
      UnitAddTorus.mFourierCoeff ((I * (n j : ℂ)) • ⇑(UnitAddTorus.mFourier n)) m := fun m ↦ by
    rw [UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_smul,
      UnitAddTorus.mFourierCoeff_lineDeriv
        ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n)).of_le (by simp)),
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    rw [show (∑ i : Fin d, (m i : ℂ) * ((Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℂ)) = m j by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp]
    by_cases hmn : m = n
    · subst hmn; have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hpi]
    · simp [Pi.single_eq_of_ne hmn]
  exact (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hmem₁).unique
    (by simpa only [hcoeff] using TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hmem₂)

/-- Distributional partial derivative $\partial_j u$ on `PeriodicDist d E`, defined genuinely by
duality: $(\partial_j u)(\varphi) = -u(\partial_j \varphi)$. -/
def periodicPartialDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : Fin d) (u : PeriodicDist d E) : PeriodicDist d E where
  toLinearMap := -u.toLinearMap.comp (smoothPartialDeriv j)
  bound' := by
    obtain ⟨C, N, hu⟩ := u.bound'; refine ⟨max C 0 * (2 * π)⁻¹, N + 1, fun φ M hM ↦ ?_⟩
    have hline := derivBound_lineDeriv_single j (smoothTwoPiLinearEquiv d φ) hM
    have hcd := (TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (UnitAddTorus.lineDeriv_mem_smoothFunctions (smoothTwoPiLinearEquiv d φ).property
        (Pi.single j 1))).of_le (WithTop.coe_le_coe.2 (le_top : (N : ℕ∞) ≤ ⊤))
    have hψ : TauCeti.UnitAddTorus.DerivBound N (‖(((2 * π : ℝ) : ℂ)⁻¹)‖ * M)
        (smoothTwoPiLinearEquiv d (smoothPartialDeriv j φ) : UnitAddTorus (Fin d) → ℂ) := by
      simpa [smoothPartialDeriv] using hline.const_smul hcd (((2 * π : ℝ) : ℂ)⁻¹)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le] at hψ
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, PeriodicDist.toLinearMap_apply, norm_neg]
    exact (hu _ _ hψ).trans <| (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by positivity) hM.nonneg)).trans_eq (mul_assoc _ _ _).symm

theorem periodicPartialDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : Fin d) (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    periodicPartialDeriv j u φ = -u (smoothPartialDeriv j φ) := rfl
@[simp, grind =] theorem periodicPartialDeriv_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (j : Fin d) (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    periodicPartialDeriv j u φ = -u (smoothPartialDeriv j φ) := rfl
@[simp] theorem fourierCoeffDist_periodicPartialDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (j : Fin d) (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (periodicPartialDeriv j u) k = (I * (k j : ℂ)) • fourierCoeffDist u k := by
  rw [fourierCoeffDist_def, periodicPartialDeriv_apply, smoothPartialDeriv_twoPiCharSmooth,
    PeriodicDist.map_smul_dist, ← neg_smul]; congr 1; simp

/-- Distributional Laplacian $\Delta u = \sum_{j=1}^d \partial_j^2 u$ on `PeriodicDist d E`. -/
def periodicLaplacian {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : PeriodicDist d E) : PeriodicDist d E :=
  ∑ j : Fin d, periodicPartialDeriv j (periodicPartialDeriv j u)
theorem periodicLaplacian_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : PeriodicDist d E) :
    periodicLaplacian u = ∑ j : Fin d, periodicPartialDeriv j (periodicPartialDeriv j u) := rfl
@[simp] theorem fourierCoeffDist_periodicLaplacian {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (periodicLaplacian u) k =
      (-(‖intVec k‖ ^ 2 : ℝ) : ℂ) • fourierCoeffDist u k := by
  rw [periodicLaplacian_def, fourierCoeffDist_sum]
  simp only [fourierCoeffDist_periodicPartialDeriv, smul_smul, ← Finset.sum_smul]; congr 1
  rw [norm_intVec_sq]; push_cast; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc I * (k j : ℂ) * (I * (k j : ℂ)) = (I * I) * (k j : ℂ) ^ 2 := by ring
    _ = -(k j : ℂ) ^ 2 := by simp [I_mul_I]

/-- Distributional divergence $\mathrm{div}\,u = \sum_{j=1}^d \partial_j u_j$ on `CVec d`. -/
def periodicDiv {d : ℕ} (u : PeriodicDist d (CVec d)) : PeriodicDist d ℂ :=
  ∑ j : Fin d, (periodicPartialDeriv j u).mapCLM (EuclideanSpace.proj j)
theorem periodicDiv_def {d : ℕ} (u : PeriodicDist d (CVec d)) :
    periodicDiv u = ∑ j : Fin d, (periodicPartialDeriv j u).mapCLM (EuclideanSpace.proj j) := rfl
@[simp] theorem fourierCoeffDist_periodicDiv {d : ℕ} (u : PeriodicDist d (CVec d)) (k : Fin d → ℤ) :
    fourierCoeffDist (periodicDiv u) k =
      I * ∑ j : Fin d, (k j : ℂ) * (fourierCoeffDist u k).ofLp j := by
  rw [periodicDiv_def, fourierCoeffDist_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

/-- Distributional divergence-free (incompressibility) condition $\mathrm{div}\,u = 0$. -/
def IsDivergenceFree {d : ℕ} (u : PeriodicDist d (CVec d)) : Prop := periodicDiv u = 0
theorem isDivergenceFree_def {d : ℕ} {u : PeriodicDist d (CVec d)} :
    IsDivergenceFree u ↔ periodicDiv u = 0 := Iff.rfl
/-- Characterization of `IsDivergenceFree` by orthogonality of every Fourier mode to `k`. -/
theorem isDivergenceFree_iff_fourierCoeff {d : ℕ} {u : PeriodicDist d (CVec d)} :
    IsDivergenceFree u ↔
      ∀ k : Fin d → ℤ, ∑ j : Fin d, (k j : ℂ) * (fourierCoeffDist u k).ofLp j = 0 := by
  rw [isDivergenceFree_def]
  refine ⟨fun h k ↦ ?_, fun h ↦ PeriodicDist.ext_fourierCoeff fun k ↦ ?_⟩
  · have hk := congrArg (fun v ↦ fourierCoeffDist v k) h
    rw [fourierCoeffDist_periodicDiv, fourierCoeffDist_zero, mul_eq_zero] at hk
    exact hk.resolve_left I_ne_zero
  · rw [fourierCoeffDist_periodicDiv, h k, mul_zero, fourierCoeffDist_zero]

/-- Reality condition on Fourier coefficients of an $m$-component periodic vector distribution:
$\hat{u}_j(-k) = \overline{\hat{u}_j(k)}$ for all $k \in \mathbb{Z}^d$, $j \in \mathrm{Fin}\,m$. -/
def IsRealVecDist {d m : ℕ} (u : PeriodicDist d (CVec m)) : Prop :=
  ∀ (k : Fin d → ℤ) (j : Fin m),
    (fourierCoeffDist u (-k)).ofLp j = conj ((fourierCoeffDist u k).ofLp j)
theorem isRealVecDist_def {d m : ℕ} {u : PeriodicDist d (CVec m)} :
    IsRealVecDist u ↔ ∀ (k : Fin d → ℤ) (j : Fin m),
      (fourierCoeffDist u (-k)).ofLp j = conj ((fourierCoeffDist u k).ofLp j) := Iff.rfl

private theorem inner_toLp_intCast {d : ℕ} (k : Fin d → ℤ) (w : CVec d) :
    inner ℂ (WithLp.toLp 2 fun j : Fin d ↦ (k j : ℂ)) w =
      ∑ j : Fin d, (k j : ℂ) * w.ofLp j := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Fourier symbol $P_k \colon \mathbb{C}^d \to \mathbb{C}^d$ of the periodic Leray projection,
vanishing at $k = 0$ and projecting orthogonally onto $k^\perp$ for $k \neq 0$. -/
def periodicLeraySymbol {d : ℕ} (k : Fin d → ℤ) : CVec d →L[ℂ] CVec d :=
  if k = 0 then 0
  else
    let ξ : CVec d := WithLp.toLp 2 fun j : Fin d ↦ (k j : ℂ)
    ContinuousLinearMap.id ℂ (CVec d) - (((‖intVec k‖ ^ 2 : ℂ)⁻¹ • innerSL ℂ ξ).smulRight ξ)
theorem periodicLeraySymbol_def {d : ℕ} (k : Fin d → ℤ) (w : CVec d) :
    periodicLeraySymbol k w =
      if k = 0 then 0
      else w - ((∑ j : Fin d, (k j : ℂ) * w.ofLp j) / (‖intVec k‖ ^ 2 : ℂ)) •
        WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℂ)) := by
  unfold periodicLeraySymbol; split_ifs with hk; · rfl
  dsimp only; rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, inner_toLp_intCast, smul_eq_mul, inv_mul_eq_div]
@[simp] theorem periodicLeraySymbol_zero {d : ℕ} : periodicLeraySymbol (0 : Fin d → ℤ) = 0 := by
  simp [periodicLeraySymbol]
theorem periodicLeraySymbol_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) (w : CVec d) :
    periodicLeraySymbol k w =
      w - ((∑ j : Fin d, (k j : ℂ) * w.ofLp j) / (‖intVec k‖ ^ 2 : ℂ)) •
        WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℂ)) := by rw [periodicLeraySymbol_def]; simp [hk]

@[simp] theorem sum_mul_periodicLeraySymbol {d : ℕ} (k : Fin d → ℤ) (w : CVec d) :
    (∑ i : Fin d, (k i : ℂ) * (periodicLeraySymbol k w).ofLp i) = 0 := by
  by_cases hk : k = 0; · simp [hk]
  rw [periodicLeraySymbol_of_ne_zero hk]
  have hsq : (‖intVec k‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (norm_intVec_pos_of_ne_zero hk) 2).ne'
  have hsum_k : (∑ i : Fin d, (k i : ℂ) * (k i : ℂ)) = (‖intVec k‖ ^ 2 : ℂ) := by
    have h := congrArg (algebraMap ℝ ℂ) (norm_intVec_sq k); push_cast at h
    exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans h.symm
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ i : Fin d, (k i : ℂ) *
      (((∑ j : Fin d, (k j : ℂ) * w.ofLp j) / (‖intVec k‖ ^ 2 : ℂ)) * (k i : ℂ))) =
      ((∑ j : Fin d, (k j : ℂ) * w.ofLp j) / (‖intVec k‖ ^ 2 : ℂ)) *
        ∑ i : Fin d, (k i : ℂ) * (k i : ℂ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    hsum_k, div_mul_cancel₀ _ hsq, sub_self]

@[simp] theorem periodicLeraySymbol_idem {d : ℕ} (k : Fin d → ℤ) (w : CVec d) :
    periodicLeraySymbol k (periodicLeraySymbol k w) = periodicLeraySymbol k w := by
  by_cases hk : k = 0; · simp [hk]
  rw [periodicLeraySymbol_of_ne_zero hk (periodicLeraySymbol k w), sum_mul_periodicLeraySymbol,
    zero_div, zero_smul, sub_zero]

theorem norm_periodicLeraySymbol_apply_le {d : ℕ} (k : Fin d → ℤ) (w : CVec d) :
    ‖periodicLeraySymbol k w‖ ≤ ‖w‖ := by
  by_cases hk : k = 0; · simp [hk]
  set ξ : CVec d := WithLp.toLp 2 fun j : Fin d ↦ (k j : ℂ)
  set p := periodicLeraySymbol k w
  set q : CVec d := ((∑ j : Fin d, (k j : ℂ) * w.ofLp j) / (‖intVec k‖ ^ 2 : ℂ)) • ξ
  have hw : w = p + q := by ext i; simp [p, q, ξ, periodicLeraySymbol_of_ne_zero hk]
  have horth : inner ℂ p q = 0 := by
    rw [inner_smul_right, ← inner_conj_symm p ξ, inner_toLp_intCast,
      sum_mul_periodicLeraySymbol, map_zero, mul_zero]
  have hpyth : ‖w‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by rw [hw, norm_add_sq (𝕜 := ℂ) p q, horth]; simp
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖q‖]) (norm_nonneg w)).2

theorem periodicLeraySymbol_neg_conj {d : ℕ} (k : Fin d → ℤ) (w : CVec d) (j : Fin d) :
    (periodicLeraySymbol (-k) (WithLp.toLp 2 fun i ↦ conj (w.ofLp i))).ofLp j =
      conj ((periodicLeraySymbol k w).ofLp j) := by
  by_cases hk : k = 0; · simp [hk]
  rw [periodicLeraySymbol_of_ne_zero (mt neg_eq_zero.mp hk), periodicLeraySymbol_of_ne_zero hk]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.neg_apply, Int.cast_neg, intVec_neg,
    norm_neg, map_sub, map_mul, map_div₀, map_sum, map_intCast, conj_ofReal, map_pow, neg_mul,
    Finset.sum_neg_distrib, neg_div, mul_neg, neg_neg]

theorem isTemperateFourier_of_norm_le_fourierCoeffDist {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    (u : PeriodicDist d E) {c : (Fin d → ℤ) → F}
    (hc : ∀ k : Fin d → ℤ, ‖c k‖ ≤ ‖fourierCoeffDist u k‖) : IsTemperateFourier c :=
  let ⟨C, N, hC, hu⟩ := isTemperateFourier_fourierCoeffDist u
  ⟨C, N, hC, fun k ↦ (hc k).trans (hu k)⟩

/-- Periodic Leray projection $\mathbb{P}$ on `PeriodicDist d (CVec d)` via Fourier synthesis. -/
def periodicLerayProj {d : ℕ} (u : PeriodicDist d (CVec d)) : PeriodicDist d (CVec d) :=
  PeriodicDist.ofFourierCoeffs (fun k ↦ periodicLeraySymbol k (fourierCoeffDist u k))
    (isTemperateFourier_of_norm_le_fourierCoeffDist u fun k ↦ norm_periodicLeraySymbol_apply_le k _)
@[simp] theorem fourierCoeffDist_periodicLerayProj {d : ℕ} (u : PeriodicDist d (CVec d))
    (k : Fin d → ℤ) :
    fourierCoeffDist (periodicLerayProj u) k = periodicLeraySymbol k (fourierCoeffDist u k) :=
  fourierCoeffDist_ofFourierCoeffs _ _ k
/-- Every Leray-projected periodic distribution is divergence-free. -/
theorem isDivergenceFree_periodicLerayProj {d : ℕ} (u : PeriodicDist d (CVec d)) :
    IsDivergenceFree (periodicLerayProj u) :=
  isDivergenceFree_iff_fourierCoeff.2 fun k ↦ by simp
@[simp] theorem periodicLerayProj_idem {d : ℕ} (u : PeriodicDist d (CVec d)) :
    periodicLerayProj (periodicLerayProj u) = periodicLerayProj u :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by simp
theorem isRealVecDist_periodicLerayProj {d : ℕ} {u : PeriodicDist d (CVec d)}
    (hu : IsRealVecDist u) : IsRealVecDist (periodicLerayProj u) := fun k j ↦ by
  have hvec : fourierCoeffDist u (-k) =
      WithLp.toLp 2 fun i ↦ conj ((fourierCoeffDist u k).ofLp i) := by ext i; exact hu k i
  rw [fourierCoeffDist_periodicLerayProj, fourierCoeffDist_periodicLerayProj, hvec,
    periodicLeraySymbol_neg_conj]
/-- On zero-mean divergence-free distributions, `periodicLerayProj` acts as the identity. -/
theorem periodicLerayProj_eq_self_of_isDivergenceFree {d : ℕ} {u : PeriodicDist d (CVec d)}
    (hdiv : IsDivergenceFree u) (h0 : fourierCoeffDist u 0 = 0) : periodicLerayProj u = u := by
  refine PeriodicDist.ext_fourierCoeff fun k ↦ ?_; rw [fourierCoeffDist_periodicLerayProj]
  by_cases hk : k = 0; · subst hk; simp [h0]
  rw [periodicLeraySymbol_of_ne_zero hk, isDivergenceFree_iff_fourierCoeff.mp hdiv k,
    zero_div, zero_smul, sub_zero]
/-- Periodic heat semigroup $e^{\mu t \Delta} u$ on `PeriodicDist d E` ($\mu \ge 0$, $t \ge 0$). -/
def periodicHeatDist {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (u : PeriodicDist d E) :
    PeriodicDist d E :=
  PeriodicDist.ofFourierCoeffs (fun k ↦ Real.exp (-μ * t * ‖intVec k‖ ^ 2) • fourierCoeffDist u k)
    (isTemperateFourier_of_norm_le_fourierCoeffDist u fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hμ ht, sq_nonneg ‖intVec k‖])))
@[simp] theorem fourierCoeffDist_periodicHeatDist {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (periodicHeatDist hμ ht u) k =
      Real.exp (-μ * t * ‖intVec k‖ ^ 2) • fourierCoeffDist u k :=
  fourierCoeffDist_ofFourierCoeffs _ _ k
/-- Radial exponential Fourier multiplier $e^{-r|D|} u$ on `PeriodicDist d E` ($r \ge 0$). -/
def periodicExpNegAbsDDist {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r : ℝ} (hr : 0 ≤ r) (u : PeriodicDist d E) : PeriodicDist d E :=
  PeriodicDist.ofFourierCoeffs (fun k ↦ Real.exp (-r * ‖intVec k‖) • fourierCoeffDist u k)
    (isTemperateFourier_of_norm_le_fourierCoeffDist u fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr (norm_nonneg (intVec k))])))
@[simp] theorem fourierCoeffDist_periodicExpNegAbsDDist {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {r : ℝ} (hr : 0 ≤ r)
    (u : PeriodicDist d E) (k : Fin d → ℤ) :
    fourierCoeffDist (periodicExpNegAbsDDist hr u) k =
      Real.exp (-r * ‖intVec k‖) • fourierCoeffDist u k :=
  fourierCoeffDist_ofFourierCoeffs _ _ k

end Operators

/-! ### 5. Pseudomeasure Banach Spaces `Pseudomeasure` and `ZeroMeanPM` -/

/-- Membership predicate for $PM^a(\mathbb{T}^d; E)$: `‖intVec k‖ ^ a * ‖fourierCoeffDist u k‖` is
bounded above over `k : Fin d → ℤ`. -/
def MemPseudomeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℝ) (u : PeriodicDist d E) : Prop :=
  BddAbove (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist u k‖)
theorem memPseudomeasure_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℝ} {u : PeriodicDist d E} :
    MemPseudomeasure a u ↔
      BddAbove (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist u k‖) := Iff.rfl

theorem isTemperateFourier_of_rpow_norm_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {a M : ℝ} {c : (Fin d → ℤ) → E}
    (hc : ∀ k : Fin d → ℤ, k ≠ 0 → ‖intVec k‖ ^ a * ‖c k‖ ≤ M) : IsTemperateFourier c := by
  set N : ℕ := ⌈max 0 (-a)⌉₊; set C : ℝ := ‖c 0‖ + max M 0
  refine ⟨C, N, by positivity, fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; exact (le_add_of_nonneg_right (le_max_right M 0)).trans_eq (by simp [C])
  have h1 := one_le_norm_intVec_of_ne_zero hk; have hpos := zero_lt_one.trans_le h1
  have hck : ‖c k‖ ≤ max M 0 * ‖intVec k‖ ^ (-a) := by
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos a),
      mul_comm]
    exact (hc k hk).trans (le_max_left M 0)
  have hpow : ‖intVec k‖ ^ (-a) ≤ (1 + ‖intVec k‖) ^ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 ((le_max_right 0 (-a)).trans (Nat.le_ceil _))).trans <|
      (Real.rpow_natCast _ _).le.trans (pow_le_pow_left₀ hpos.le (by linarith) N)
  exact hck.trans <| mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) hpow
    (Real.rpow_nonneg hpos.le _) (by positivity)

section MemLemmas

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem MemPseudomeasure.zero (a : ℝ) : MemPseudomeasure a (0 : PeriodicDist d E) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩
theorem MemPseudomeasure.neg {a : ℝ} {u : PeriodicDist d E} (hu : MemPseudomeasure a u) :
    MemPseudomeasure a (-u) := let ⟨M, hM⟩ := hu; ⟨M, by rintro _ ⟨k, rfl⟩; simpa using hM ⟨k, rfl⟩⟩
theorem MemPseudomeasure.add {a : ℝ} {u v : PeriodicDist d E}
    (hu : MemPseudomeasure a u) (hv : MemPseudomeasure a v) : MemPseudomeasure a (u + v) := by
  obtain ⟨M₁, hM₁⟩ := hu; obtain ⟨M₂, hM₂⟩ := hv; refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only
  have h1 := mul_le_mul_of_nonneg_left (norm_add_le (fourierCoeffDist u k) (fourierCoeffDist v k))
    (Real.rpow_nonneg (norm_nonneg (intVec k)) a)
  rw [mul_add] at h1; exact h1.trans (add_le_add (hM₁ ⟨k, rfl⟩) (hM₂ ⟨k, rfl⟩))
theorem MemPseudomeasure.sub {a : ℝ} {u v : PeriodicDist d E}
    (hu : MemPseudomeasure a u) (hv : MemPseudomeasure a v) : MemPseudomeasure a (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg
theorem MemPseudomeasure.smul {a : ℝ} (c : ℂ) {u : PeriodicDist d E}
    (hu : MemPseudomeasure a u) : MemPseudomeasure a (c • u) := by
  obtain ⟨M, hM⟩ := hu; refine ⟨‖c‖ * M, ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only; rw [fourierCoeffDist_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg c)

end MemLemmas

/-- The pseudomeasure Banach space $PM^a(\mathbb{T}^d; E)$ with norm adding `‖f̂(0)‖` to the
supremum of `‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖`. -/
@[ext]
structure Pseudomeasure (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℝ) where
  /-- The underlying periodic distribution. -/
  toDist : PeriodicDist d E
  /-- Boundedness of `‖intVec k‖ ^ a * ‖fourierCoeffDist toDist k‖` over `k : Fin d → ℤ`. -/
  mem_pm : MemPseudomeasure a toDist

namespace Pseudomeasure

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : ℝ}

/-- Zero element of `Pseudomeasure d E a`. -/
instance instZero : Zero (Pseudomeasure d E a) := ⟨⟨0, .zero a⟩⟩
/-- Addition on `Pseudomeasure d E a`. -/
instance instAdd : Add (Pseudomeasure d E a) :=
    ⟨fun f g ↦ ⟨f.toDist + g.toDist, f.mem_pm.add g.mem_pm⟩⟩
/-- Negation on `Pseudomeasure d E a`. -/
instance instNeg : Neg (Pseudomeasure d E a) := ⟨fun f ↦ ⟨-f.toDist, f.mem_pm.neg⟩⟩
/-- Subtraction on `Pseudomeasure d E a`. -/
instance instSub : Sub (Pseudomeasure d E a) :=
    ⟨fun f g ↦ ⟨f.toDist - g.toDist, f.mem_pm.sub g.mem_pm⟩⟩
/-- Complex scalar multiplication on `Pseudomeasure d E a`. -/
instance instSMulComplex : SMul ℂ (Pseudomeasure d E a) :=
    ⟨fun c f ↦ ⟨c • f.toDist, f.mem_pm.smul c⟩⟩

@[simp] theorem toDist_zero : (0 : Pseudomeasure d E a).toDist = 0 := rfl
@[simp] theorem toDist_add (f g : Pseudomeasure d E a) : (f + g).toDist = f.toDist + g.toDist := rfl
@[simp] theorem toDist_neg (f : Pseudomeasure d E a) : (-f).toDist = -f.toDist := rfl
@[simp] theorem toDist_sub (f g : Pseudomeasure d E a) : (f - g).toDist = f.toDist - g.toDist := rfl
@[simp] theorem toDist_smul (c : ℂ) (f : Pseudomeasure d E a) : (c • f).toDist = c • f.toDist := rfl

/-- Additive commutative group structure on `Pseudomeasure d E a`. -/
instance instAddCommGroup : AddCommGroup (Pseudomeasure d E a) :=
  { add_assoc := fun _ _ _ ↦ by ext1; exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext1; exact zero_add _, add_zero := fun _ ↦ by ext1; exact add_zero _,
    neg_add_cancel := fun _ ↦ by ext1; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext1; exact add_comm _ _,
    sub_eq_add_neg := fun _ _ ↦ by ext1; exact sub_eq_add_neg _ _,
    nsmul := nsmulRec, zsmul := zsmulRec }
/-- Complex module structure on `Pseudomeasure d E a`. -/
instance instModuleComplex : Module ℂ (Pseudomeasure d E a) :=
  { one_smul := fun f ↦ by ext1; exact one_smul ℂ f.toDist,
    mul_smul := fun c₁ c₂ f ↦ by ext1; exact mul_smul c₁ c₂ f.toDist,
    smul_zero := fun c ↦ by ext1; exact smul_zero c,
    smul_add := fun c f g ↦ by ext1; exact smul_add c f.toDist g.toDist,
    add_smul := fun c₁ c₂ f ↦ by ext1; exact add_smul c₁ c₂ f.toDist,
    zero_smul := fun f ↦ by ext1; exact zero_smul ℂ f.toDist }
/-- Norm on `Pseudomeasure d E a`. -/
instance instNorm : Norm (Pseudomeasure d E a) where
  norm f := ‖fourierCoeffDist f.toDist 0‖ +
    sSup (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖)
theorem norm_def (f : Pseudomeasure d E a) :
    ‖f‖ = ‖fourierCoeffDist f.toDist 0‖ +
      sSup (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖) := rfl
theorem mul_norm_fourierCoeff_le_sSup (f : Pseudomeasure d E a) (k : Fin d → ℤ) :
    ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ ≤
      sSup (range fun m : Fin d → ℤ ↦ ‖intVec m‖ ^ a * ‖fourierCoeffDist f.toDist m‖) :=
  le_csSup f.mem_pm ⟨k, rfl⟩
private theorem sSup_nonneg_of_pm (f : Pseudomeasure d E a) :
    0 ≤ sSup (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖) :=
  le_trans (by positivity) (mul_norm_fourierCoeff_le_sSup f 0)

protected theorem normedSpaceCore : NormedSpace.Core ℂ (Pseudomeasure d E a) where
  norm_nonneg f := add_nonneg (norm_nonneg _) (sSup_nonneg_of_pm f)
  norm_eq_zero_iff f := ⟨fun hf ↦ by
    have hs0 := sSup_nonneg_of_pm f
    have h0 : ‖fourierCoeffDist f.toDist 0‖ = 0 :=
      by linarith [norm_def f, norm_nonneg (fourierCoeffDist f.toDist 0)]
    have hs : sSup (range fun k : Fin d → ℤ ↦
        ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖) = 0 :=
      by linarith [norm_def f, norm_nonneg (fourierCoeffDist f.toDist 0)]
    ext1; refine PeriodicDist.ext_fourierCoeff fun k ↦ ?_; rw [toDist_zero, fourierCoeffDist_zero]
    by_cases hk : k = 0; · subst hk; exact norm_eq_zero.mp h0
    have hpos : 0 < ‖intVec k‖ ^ a := Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) a
    exact norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right ((mul_norm_fourierCoeff_le_sSup f k).trans_eq hs) hpos)
      (norm_nonneg _)),
    fun hf ↦ by
      subst hf
      have hrange : (range fun k : Fin d → ℤ ↦
          ‖intVec k‖ ^ a * ‖fourierCoeffDist (0 : PeriodicDist d E) k‖) = {0} := by ext r; simp
      rw [norm_def, toDist_zero, fourierCoeffDist_zero, norm_zero, hrange, csSup_singleton,
        add_zero]⟩
  norm_smul c f := by
    rw [norm_def, norm_def, toDist_smul, fourierCoeffDist_smul, norm_smul, mul_add]; congr 1
    have hrange : (range fun k : Fin d → ℤ ↦
        ‖intVec k‖ ^ a * ‖fourierCoeffDist (c • f.toDist) k‖) =
        ‖c‖ • range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ := by
      ext r; simp only [mem_range, mem_smul_set, fourierCoeffDist_smul, norm_smul, smul_eq_mul]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, ⟨k, rfl⟩, by rw [← hk]; ring⟩,
        fun ⟨_, ⟨k, rfl⟩, hr⟩ ↦ ⟨k, by rw [← hr]; ring⟩⟩
    rw [hrange, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def, add_add_add_comm]
    refine add_le_add (by rw [toDist_add, fourierCoeffDist_add]; exact norm_add_le _ _) ?_
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩; dsimp only; rw [toDist_add, fourierCoeffDist_add]
    have h1 := mul_le_mul_of_nonneg_left
      (norm_add_le (fourierCoeffDist f.toDist k) (fourierCoeffDist g.toDist k))
      (Real.rpow_nonneg (norm_nonneg (intVec k)) a)
    rw [mul_add] at h1
    exact h1.trans (add_le_add (mul_norm_fourierCoeff_le_sSup f k)
      (mul_norm_fourierCoeff_le_sSup g k))

/-- Normed additive commutative group structure on `Pseudomeasure d E a`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (Pseudomeasure d E a) :=
  .ofCore Pseudomeasure.normedSpaceCore
/-- Complex normed space structure on `Pseudomeasure d E a` (inducing `NormedSpace ℝ`). -/
instance instNormedSpaceComplex : NormedSpace ℂ (Pseudomeasure d E a) :=
  .ofCore Pseudomeasure.normedSpaceCore

theorem norm_fourierCoeff_zero_le_norm (f : Pseudomeasure d E a) :
    ‖fourierCoeffDist f.toDist 0‖ ≤ ‖f‖ := by linarith [norm_def f, sSup_nonneg_of_pm f]

theorem mul_norm_fourierCoeff_le_norm (f : Pseudomeasure d E a) (k : Fin d → ℤ) :
    ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ ≤ ‖f‖ :=
  (mul_norm_fourierCoeff_le_sSup f k).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Banach completeness of `Pseudomeasure d E a` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (Pseudomeasure d E a) := by
  let w : (Fin d → ℤ) → ℝ := fun k ↦ if k = 0 then 1 else ‖intVec k‖ ^ a
  have hw_pos (k : Fin d → ℤ) : 0 < w k := by
    dsimp [w]; split_ifs with hk; · exact zero_lt_one
    exact Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) a
  have hw_le (g : Pseudomeasure d E a) (k : Fin d → ℤ) :
      w k * ‖fourierCoeffDist g.toDist k‖ ≤ ‖g‖ := by
    dsimp [w]; split_ifs with hk
    · subst hk; simpa using norm_fourierCoeff_zero_le_norm g
    · exact mul_norm_fourierCoeff_le_norm g k
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hcauchy_k (k : Fin d → ℤ) : CauchySeq fun n ↦ fourierCoeffDist (u n).toDist k := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu (w k * ε) (mul_pos (hw_pos k) hε)
    refine ⟨N, fun m hm n hn ↦ lt_of_mul_lt_mul_left ?_ (hw_pos k).le⟩
    rw [dist_eq_norm, ← fourierCoeffDist_sub, ← toDist_sub]
    exact (hw_le (u m - u n) k).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  choose c hc using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy_k k)
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have hdiff (n : ℕ) {δ : ℝ} (hδ : ∀ m ≥ n, dist (u n) (u m) < δ) (k : Fin d → ℤ) :
      w k * ‖fourierCoeffDist (u n).toDist k - c k‖ ≤ δ :=
    le_of_tendsto ((((hc k).const_sub (fourierCoeffDist (u n).toDist k)).norm).const_mul _)
      (eventually_atTop.2 ⟨n, fun m hm ↦ by
        rw [← fourierCoeffDist_sub, ← toDist_sub]
        exact (hw_le (u n - u m) k).trans (by simpa [dist_eq_norm] using (hδ m hm).le)⟩)
  have hdiff_pm (n : ℕ) {δ : ℝ} (hδ : ∀ m ≥ n, dist (u n) (u m) < δ) (k : Fin d → ℤ) :
      ‖intVec k‖ ^ a * ‖fourierCoeffDist (u n).toDist k - c k‖ ≤ δ := by
    by_cases hk : k = 0
    · subst hk
      have h0 : ‖fourierCoeffDist (u n).toDist 0 - c 0‖ ≤ δ := by simpa [w] using hdiff n hδ 0
      have hr0 : (0 : ℝ) ^ a ≤ 1 := by
        by_cases ha0 : a = 0; · simp [ha0]
        simp [Real.zero_rpow ha0]
      rw [intVec_zero, norm_zero]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr0).trans h0
    · simpa [w, hk] using hdiff n hδ k
  have hc_bdd (k : Fin d → ℤ) : ‖intVec k‖ ^ a * ‖c k‖ ≤ ‖u N₁‖ + 1 := by
    have htri : ‖c k‖ ≤ ‖fourierCoeffDist (u N₁).toDist k‖ +
        ‖fourierCoeffDist (u N₁).toDist k - c k‖ := by
      calc ‖c k‖ = ‖fourierCoeffDist (u N₁).toDist k -
            (fourierCoeffDist (u N₁).toDist k - c k)‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
    have h1 := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (norm_nonneg (intVec k)) a)
    rw [mul_add] at h1
    exact h1.trans (add_le_add (mul_norm_fourierCoeff_le_norm (u N₁) k)
      (hdiff_pm N₁ (fun m hm ↦ hN₁ N₁ le_rfl m hm) k))
  let f : Pseudomeasure d E a :=
    ⟨PeriodicDist.ofFourierCoeffs c (isTemperateFourier_of_rpow_norm_le fun k _ ↦ hc_bdd k),
      ⟨_, by rintro _ ⟨k, rfl⟩; simpa using hc_bdd k⟩⟩
  refine ⟨f, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have h0 : ‖fourierCoeffDist (u n - f).toDist 0‖ ≤ ε / 3 := by
    simpa [f, w] using hdiff n (fun m hm ↦ hN n hn m (hn.trans hm)) 0
  have hs : sSup (range fun k : Fin d → ℤ ↦
      ‖intVec k‖ ^ a * ‖fourierCoeffDist (u n - f).toDist k‖) ≤ ε / 3 := by
    refine csSup_le (range_nonempty _) ?_; rintro _ ⟨k, rfl⟩
    simpa [f] using hdiff_pm n (fun m hm ↦ hN n hn m (hn.trans hm)) k
  linarith

end Pseudomeasure

/-- The zero-mean pseudomeasure Banach space $PM^a_0(\mathbb{T}^d; E)$ consisting of periodic
distributions `toDist` with `fourierCoeffDist toDist 0 = 0` and `MemPseudomeasure a toDist`. -/
@[ext]
structure ZeroMeanPM (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℝ) where
  /-- The underlying periodic distribution. -/
  toDist : PeriodicDist d E
  /-- Vanishing of the zero-frequency (mean) Fourier coefficient. -/
  mean_zero : fourierCoeffDist toDist 0 = 0
  /-- Boundedness of `‖intVec k‖ ^ a * ‖fourierCoeffDist toDist k‖` over `k : Fin d → ℤ`. -/
  mem_pm : MemPseudomeasure a toDist

namespace ZeroMeanPM

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : ℝ}

/-- Canonical inclusion of `ZeroMeanPM d E a` into `Pseudomeasure d E a`. -/
def toPseudomeasure (f : ZeroMeanPM d E a) : Pseudomeasure d E a := ⟨f.toDist, f.mem_pm⟩

@[simp] theorem toDist_toPseudomeasure (f : ZeroMeanPM d E a) :
    f.toPseudomeasure.toDist = f.toDist := rfl

theorem toPseudomeasure_injective :
    Function.Injective (toPseudomeasure (d := d) (E := E) (a := a)) :=
  fun _ _ h ↦ ZeroMeanPM.ext (congrArg Pseudomeasure.toDist h)

/-- Zero element of `ZeroMeanPM d E a`. -/
instance instZero : Zero (ZeroMeanPM d E a) := ⟨⟨0, rfl, .zero a⟩⟩
/-- Addition on `ZeroMeanPM d E a`. -/
instance instAdd : Add (ZeroMeanPM d E a) :=
  ⟨fun f g ↦ ⟨f.toDist + g.toDist,
    by rw [fourierCoeffDist_add, f.mean_zero, g.mean_zero, add_zero], f.mem_pm.add g.mem_pm⟩⟩
/-- Negation on `ZeroMeanPM d E a`. -/
instance instNeg : Neg (ZeroMeanPM d E a) :=
  ⟨fun f ↦ ⟨-f.toDist, by rw [fourierCoeffDist_neg, f.mean_zero, neg_zero], f.mem_pm.neg⟩⟩
/-- Subtraction on `ZeroMeanPM d E a`. -/
instance instSub : Sub (ZeroMeanPM d E a) :=
  ⟨fun f g ↦ ⟨f.toDist - g.toDist,
    by rw [fourierCoeffDist_sub, f.mean_zero, g.mean_zero, sub_self], f.mem_pm.sub g.mem_pm⟩⟩
/-- Complex scalar multiplication on `ZeroMeanPM d E a`. -/
instance instSMulComplex : SMul ℂ (ZeroMeanPM d E a) :=
  ⟨fun c f ↦ ⟨c • f.toDist, by rw [fourierCoeffDist_smul, f.mean_zero, smul_zero],
    f.mem_pm.smul c⟩⟩

@[simp] theorem toDist_zero : (0 : ZeroMeanPM d E a).toDist = 0 := rfl
@[simp] theorem toDist_add (f g : ZeroMeanPM d E a) : (f + g).toDist = f.toDist + g.toDist := rfl
@[simp] theorem toDist_neg (f : ZeroMeanPM d E a) : (-f).toDist = -f.toDist := rfl
@[simp] theorem toDist_sub (f g : ZeroMeanPM d E a) : (f - g).toDist = f.toDist - g.toDist := rfl
@[simp] theorem toDist_smul (c : ℂ) (f : ZeroMeanPM d E a) : (c • f).toDist = c • f.toDist := rfl

/-- Additive commutative group structure on `ZeroMeanPM d E a`. -/
instance instAddCommGroup : AddCommGroup (ZeroMeanPM d E a) :=
  { add_assoc := fun _ _ _ ↦ by ext1; exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext1; exact zero_add _, add_zero := fun _ ↦ by ext1; exact add_zero _,
    neg_add_cancel := fun _ ↦ by ext1; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext1; exact add_comm _ _,
    sub_eq_add_neg := fun _ _ ↦ by ext1; exact sub_eq_add_neg _ _,
    nsmul := nsmulRec, zsmul := zsmulRec }
/-- Complex module structure on `ZeroMeanPM d E a`. -/
instance instModuleComplex : Module ℂ (ZeroMeanPM d E a) :=
  { one_smul := fun f ↦ by ext1; exact one_smul ℂ f.toDist,
    mul_smul := fun c₁ c₂ f ↦ by ext1; exact mul_smul c₁ c₂ f.toDist,
    smul_zero := fun c ↦ by ext1; exact smul_zero c,
    smul_add := fun c f g ↦ by ext1; exact smul_add c f.toDist g.toDist,
    add_smul := fun c₁ c₂ f ↦ by ext1; exact add_smul c₁ c₂ f.toDist,
    zero_smul := fun f ↦ by ext1; exact zero_smul ℂ f.toDist }
/-- Norm on `ZeroMeanPM d E a`. -/
instance instNorm : Norm (ZeroMeanPM d E a) where
  norm f := sSup (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖)
theorem norm_def (f : ZeroMeanPM d E a) :
    ‖f‖ = sSup (range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖) := rfl
end ZeroMeanPM

section ZeroMeanPMAPI

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inclusion `toPseudomeasure` preserves the norm isometrically. -/
@[simp] theorem norm_toPseudomeasure {a : ℝ} (f : ZeroMeanPM d E a) :
    ‖f.toPseudomeasure‖ = ‖f‖ := by
  simp [Pseudomeasure.norm_def, ZeroMeanPM.norm_def, f.mean_zero]
protected theorem ZeroMeanPM.normedSpaceCore {a : ℝ} : NormedSpace.Core ℂ (ZeroMeanPM d E a) where
  norm_nonneg f := norm_toPseudomeasure f ▸ norm_nonneg f.toPseudomeasure
  norm_eq_zero_iff f := by
    rw [← norm_toPseudomeasure, norm_eq_zero]
    exact ⟨fun h ↦ ZeroMeanPM.toPseudomeasure_injective h, fun h ↦ h ▸ rfl⟩
  norm_smul c f := by
    have hsm : (c • f).toPseudomeasure = c • f.toPseudomeasure := rfl
    rw [← norm_toPseudomeasure, ← norm_toPseudomeasure f, hsm]; exact norm_smul c f.toPseudomeasure
  norm_triangle f g := by
    have hfg : (f + g).toPseudomeasure = f.toPseudomeasure + g.toPseudomeasure := rfl
    rw [← norm_toPseudomeasure, ← norm_toPseudomeasure f, ← norm_toPseudomeasure g, hfg]
    exact norm_add_le f.toPseudomeasure g.toPseudomeasure
/-- Normed additive commutative group structure on `ZeroMeanPM d E a`. -/
instance ZeroMeanPM.instNormedAddCommGroup {a : ℝ} : NormedAddCommGroup (ZeroMeanPM d E a) :=
  .ofCore ZeroMeanPM.normedSpaceCore
/-- Complex normed space structure on `ZeroMeanPM d E a` (inducing `NormedSpace ℝ`). -/
instance ZeroMeanPM.instNormedSpaceComplex {a : ℝ} : NormedSpace ℂ (ZeroMeanPM d E a) :=
  .ofCore ZeroMeanPM.normedSpaceCore
/-- Banach completeness of `ZeroMeanPM d E a` when `E` is complete. -/
instance ZeroMeanPM.instCompleteSpace [CompleteSpace E] {a : ℝ} :
    CompleteSpace (ZeroMeanPM d E a) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq fun n ↦ (u n).toPseudomeasure := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub : (u m).toPseudomeasure - (u n).toPseudomeasure = (u m - u n).toPseudomeasure := rfl
    simpa [dist_eq_norm, hsub] using hN m hm n hn
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hu'
  have hmean : fourierCoeffDist F.toDist 0 = 0 := by
    have htend : Tendsto (fun n ↦ ‖fourierCoeffDist (u n).toDist 0 -
        fourierCoeffDist F.toDist 0‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        have hsub : (u n).toDist - F.toDist = ((u n).toPseudomeasure - F).toDist := rfl
        rw [← fourierCoeffDist_sub, hsub]; exact Pseudomeasure.norm_fourierCoeff_zero_le_norm _)
        (tendsto_iff_norm_sub_tendsto_zero.1 hF)
    simp only [(u _).mean_zero, zero_sub, norm_neg] at htend
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)
  let f : ZeroMeanPM d E a := ⟨F.toDist, hmean, F.mem_pm⟩
  refine ⟨f, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hF ε hε] with n hn
  have hsub : (u n).toPseudomeasure - F = (u n - f).toPseudomeasure := rfl
  simpa [dist_eq_norm, hsub] using hn
/-- In positive spatial dimension `[NeZero d]`, the norm of `f : ZeroMeanPM d E a` equals the
supremum over nonzero frequencies `k ≠ 0`. -/
theorem norm_zeroMeanPM_eq_sSup_ne_zero [NeZero d] {a : ℝ} (f : ZeroMeanPM d E a) :
    ‖f‖ = sSup { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
      r = ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ } := by
  rw [ZeroMeanPM.norm_def]
  set S := { r : ℝ | ∃ (k : Fin d → ℤ) (_ : k ≠ 0),
    r = ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ }
  let k₁ : Fin d → ℤ := fun j ↦ if j = ⟨0, NeZero.pos d⟩ then 1 else 0
  have hk₁ : k₁ ≠ 0 := fun h ↦ by have := congrFun h ⟨0, NeZero.pos d⟩; simp [k₁] at this
  have hSsub : S ⊆ range fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ :=
    fun _ ⟨k, _, hr⟩ ↦ ⟨k, hr.symm⟩
  have hSbdd : BddAbove S := f.mem_pm.mono hSsub
  refine le_antisymm (csSup_le (range_nonempty _) ?_)
    (csSup_le_csSup f.mem_pm ⟨_, k₁, hk₁, rfl⟩ hSsub)
  rintro _ ⟨k, rfl⟩; dsimp only
  by_cases hk : k = 0
  · subst hk; rw [f.mean_zero, norm_zero, mul_zero]
    exact le_trans (by positivity) (le_csSup hSbdd ⟨k₁, hk₁, rfl⟩)
  · exact le_csSup hSbdd ⟨k, hk, rfl⟩
/-- Every nonzero-mode weighted Fourier norm of `f : ZeroMeanPM d E a` is bounded by `‖f‖`. -/
theorem mul_norm_fourierCoeff_le_norm {a : ℝ} (f : ZeroMeanPM d E a) {k : Fin d → ℤ}
    (hk : k ≠ 0) : ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ ≤ ‖f‖ := by
  have : NeZero d := ⟨fun hd ↦ hk (by subst hd; ext i; exact i.elim0)⟩
  rw [norm_zeroMeanPM_eq_sSup_ne_zero]
  refine le_csSup (f.mem_pm.mono fun r hr ↦ ?_) ⟨k, hk, rfl⟩
  obtain ⟨m, -, rfl⟩ := hr; exact ⟨m, rfl⟩
/-- Upper-bound characterization of `‖f‖` on `ZeroMeanPM d E a` for `0 ≤ M`. -/
theorem norm_zeroMeanPM_le_iff {a M : ℝ} {f : ZeroMeanPM d E a} (hM : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ k : Fin d → ℤ, k ≠ 0 → ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ ≤ M := by
  refine ⟨fun h k hk ↦ (mul_norm_fourierCoeff_le_norm f hk).trans h, fun h ↦ ?_⟩
  rw [ZeroMeanPM.norm_def]; refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩; dsimp only
  by_cases hk : k = 0; · subst hk; simpa [f.mean_zero] using hM
  exact h k hk
omit [NormedSpace ℂ E] in
/-- Proof helper that nonnegatively weighted bounded zero-mean coefficients are temperate. -/
theorem isTemperateFourier_of_nonneg_rpow_le {a M : ℝ} (ha : 0 ≤ a) {c : (Fin d → ℤ) → E}
    (hc0 : c 0 = 0) (hc : ∀ k : Fin d → ℤ, k ≠ 0 → ‖intVec k‖ ^ a * ‖c k‖ ≤ M) :
    IsTemperateFourier c :=
  ⟨max M 0, 0, le_max_right M 0, fun k ↦ by
    rw [pow_zero, mul_one]
    by_cases hk : k = 0; · subst hk; simp [hc0]
    have h1 : 1 ≤ ‖intVec k‖ ^ a := Real.one_le_rpow (one_le_norm_intVec_of_ne_zero hk) ha
    exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans ((hc k hk).trans (le_max_left M 0))⟩
/-- Fourier synthesis into `ZeroMeanPM d E a` from bounded weighted coefficients on `k ≠ 0`
when `E` is complete and `0 ≤ a`. -/
def ZeroMeanPM.ofBoundedCoeffs [CompleteSpace E] {a M : ℝ} (ha : 0 ≤ a)
    (c : (Fin d → ℤ) → E) (hc0 : c 0 = 0)
    (hc : ∀ k : Fin d → ℤ, k ≠ 0 → ‖intVec k‖ ^ a * ‖c k‖ ≤ M) : ZeroMeanPM d E a where
  toDist := PeriodicDist.ofFourierCoeffs c (isTemperateFourier_of_nonneg_rpow_le ha hc0 hc)
  mean_zero := by simp [hc0]
  mem_pm := ⟨max M 0, by
    rintro _ ⟨k, rfl⟩; dsimp only; rw [fourierCoeffDist_ofFourierCoeffs]
    by_cases hk : k = 0; · subst hk; simp [hc0]
    exact (hc k hk).trans (le_max_left M 0)⟩
@[simp] theorem ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs [CompleteSpace E] {a M : ℝ}
    (ha : 0 ≤ a) (c : (Fin d → ℤ) → E) (hc0 : c 0 = 0)
    (hc : ∀ k : Fin d → ℤ, k ≠ 0 → ‖intVec k‖ ^ a * ‖c k‖ ≤ M) (k : Fin d → ℤ) :
    fourierCoeffDist (ZeroMeanPM.ofBoundedCoeffs ha c hc0 hc).toDist k = c k :=
  fourierCoeffDist_ofFourierCoeffs c (isTemperateFourier_of_nonneg_rpow_le ha hc0 hc) k
theorem ZeroMeanPM.norm_ofBoundedCoeffs_le [CompleteSpace E] {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (c : (Fin d → ℤ) → E) (hc0 : c 0 = 0)
    (hc : ∀ k : Fin d → ℤ, k ≠ 0 → ‖intVec k‖ ^ a * ‖c k‖ ≤ M) :
    ‖ZeroMeanPM.ofBoundedCoeffs ha c hc0 hc‖ ≤ M :=
  (norm_zeroMeanPM_le_iff hM).2 fun k hk ↦ by simpa using hc k hk

/-- Continuous linear inclusion `ZeroMeanPM d E b →L[ℂ] ZeroMeanPM d E a` for `a ≤ b`. -/
def ZeroMeanPM.toLowerCLM {a b : ℝ} (hab : a ≤ b) :
    ZeroMeanPM d E b →L[ℂ] ZeroMeanPM d E a :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ({
        toDist := f.toDist, mean_zero := f.mean_zero
        mem_pm := ⟨‖f‖, by
          rintro _ ⟨k, rfl⟩; dsimp only
          by_cases hk : k = 0; · subst hk; simp [f.mean_zero]
          exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (one_le_norm_intVec_of_ne_zero hk) hab)
            (norm_nonneg _)).trans (mul_norm_fourierCoeff_le_norm f hk)⟩ } : ZeroMeanPM d E a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]; refine (norm_zeroMeanPM_le_iff (norm_nonneg f)).2 fun k hk ↦ ?_
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_norm_intVec_of_ne_zero hk) hab)
        (norm_nonneg _)).trans (mul_norm_fourierCoeff_le_norm f hk)

@[simp] theorem ZeroMeanPM.toDist_toLowerCLM {a b : ℝ} (hab : a ≤ b) (f : ZeroMeanPM d E b) :
    (ZeroMeanPM.toLowerCLM hab f).toDist = f.toDist := by simp [ZeroMeanPM.toLowerCLM]

theorem ZeroMeanPM.norm_toLowerCLM_apply_le {a b : ℝ} (hab : a ≤ b) (f : ZeroMeanPM d E b) :
    ‖ZeroMeanPM.toLowerCLM hab f‖ ≤ ‖f‖ :=
  (norm_zeroMeanPM_le_iff (norm_nonneg f)).2 fun k hk ↦ by
    rw [ZeroMeanPM.toDist_toLowerCLM]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_norm_intVec_of_ne_zero hk) hab)
      (norm_nonneg _)).trans (mul_norm_fourierCoeff_le_norm f hk)

end ZeroMeanPMAPI

/-! ### 6. Critical Separation Between $PM^2(\mathbb{T}^3)$ and $X^{-1}(\mathbb{T}^3)$ -/

/-- **Separation witness ($PM^2_0(\mathbb{T}^3) \not\subset X^{-1}(\mathbb{T}^3)$)**: there exists
`f : ZeroMeanPM 3 ℂ 2` with `‖f‖ = 1` failing the derivative-Wiener summability condition. -/
theorem exists_zeroMeanPM_two_not_wienerDeriv :
    ∃ f : ZeroMeanPM 3 ℂ 2, ‖f‖ = 1 ∧
      ¬ Summable fun k : Fin 3 → ℤ ↦ ‖intVec k‖⁻¹ * ‖fourierCoeffDist f.toDist k‖ := by
  let c : (Fin 3 → ℤ) → ℂ := fun k ↦ if k = 0 then 0 else ((‖intVec k‖ ^ 2 : ℝ) : ℂ)⁻¹
  have hc0 : c 0 = 0 := by simp [c]
  have hcnorm (k : Fin 3 → ℤ) (hk : k ≠ 0) : ‖c k‖ = (‖intVec k‖ ^ 2)⁻¹ := by simp [c, hk]
  have hc_bdd : ∀ k : Fin 3 → ℤ, k ≠ 0 → ‖intVec k‖ ^ (2 : ℝ) * ‖c k‖ ≤ 1 := fun k hk ↦ by
    rw [hcnorm k hk, Real.rpow_two, mul_inv_cancel₀ (pow_pos (norm_intVec_pos_of_ne_zero hk) 2).ne']
  let f : ZeroMeanPM 3 ℂ 2 := ZeroMeanPM.ofBoundedCoeffs (by positivity) c hc0 hc_bdd
  refine ⟨f, ?_, ?_⟩
  · apply le_antisymm (ZeroMeanPM.norm_ofBoundedCoeffs_le (by positivity) zero_le_one c hc0 hc_bdd)
    let e₁ : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
    have he₁ : e₁ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e₁] at this
    simpa [f, hcnorm e₁ he₁, Real.rpow_two,
      mul_inv_cancel₀ (pow_pos (norm_intVec_pos_of_ne_zero he₁) 2).ne'] using
      mul_norm_fourierCoeff_le_norm f he₁
  · intro hsum
    let ι : (Σ n : ℕ, Fin (n + 1) × Fin (n + 1)) → (Fin 3 → ℤ) :=
      fun p i ↦ match i with | 0 => p.1 + 1 | 1 => p.2.1 | 2 => p.2.2
    have hι_inj : Function.Injective ι := by
      rintro ⟨n₁, a₁, b₁⟩ ⟨n₂, a₂, b₂⟩ h
      have h0 : (n₁ + 1 : ℤ) = n₂ + 1 := congrFun h 0
      obtain rfl : n₁ = n₂ := by omega
      congr 2; exacts [Fin.ext (Int.ofNat.inj (congrFun h 1)),
        Fin.ext (Int.ofNat.inj (congrFun h 2))]
    have hsigma : Summable (fun n : ℕ ↦ ∑ x : Fin (n + 1) × Fin (n + 1),
        ‖intVec (ι ⟨n, x⟩)‖⁻¹ * ‖fourierCoeffDist f.toDist (ι ⟨n, x⟩)‖) := by
      simpa [tsum_fintype] using ((summable_sigma_of_nonneg fun p ↦
        mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)).mp
        (hsum.comp_injective hι_inj)).2
    have hlower (n : ℕ) : (8 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ ≤ ∑ x : Fin (n + 1) × Fin (n + 1),
        ‖intVec (ι ⟨n, x⟩)‖⁻¹ * ‖fourierCoeffDist f.toDist (ι ⟨n, x⟩)‖ := by
      have hpt (x : Fin (n + 1) × Fin (n + 1)) : (8 * (n + 1 : ℝ) ^ 3)⁻¹ ≤
          ‖intVec (ι ⟨n, x⟩)‖⁻¹ * ‖fourierCoeffDist f.toDist (ι ⟨n, x⟩)‖ := by
        have hne : ι ⟨n, x⟩ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [ι] at this; omega
        have hsq_le : ‖intVec (ι ⟨n, x⟩)‖ ^ 2 ≤ (2 * (n + 1 : ℝ)) ^ 2 := by
          rw [norm_intVec_sq, Fin.sum_univ_three]
          have ha : (x.1.val : ℝ) ≤ n + 1 := by exact_mod_cast x.1.isLt.le
          have hb : (x.2.val : ℝ) ≤ n + 1 := by exact_mod_cast x.2.isLt.le
          rw [show (ι ⟨n, x⟩ 0 : ℝ) = n + 1 by simp [ι], show (ι ⟨n, x⟩ 1 : ℝ) = x.1.val from rfl,
            show (ι ⟨n, x⟩ 2 : ℝ) = x.2.val from rfl]; nlinarith
        have hnorm_le := (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
        have hpos := norm_intVec_pos_of_ne_zero hne
        rw [ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs, hcnorm _ hne, ← mul_inv]
        exact inv_anti₀ (by positivity) <| by
          calc ‖intVec (ι ⟨n, x⟩)‖ * ‖intVec (ι ⟨n, x⟩)‖ ^ 2 = ‖intVec (ι ⟨n, x⟩)‖ ^ 3 := by ring
            _ ≤ (2 * (n + 1 : ℝ)) ^ 3 := pow_le_pow_left₀ hpos.le hnorm_le 3
            _ = 8 * (n + 1 : ℝ) ^ 3 := by ring
      calc (8 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ = ((n + 1 : ℝ) ^ 2) * (8 * (n + 1 : ℝ) ^ 3)⁻¹ := by field_simp
        _ = ∑ _x : Fin (n + 1) × Fin (n + 1), (8 * (n + 1 : ℝ) ^ 3)⁻¹ := by simp [sq]
        _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hpt x
    have hharm1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsigma).mul_left 8
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hharm1)

/-- **Separation witness ($X^{-1}(\mathbb{T}^3) \not\subset PM^2(\mathbb{T}^3)$)**: there exists a
zero-mean periodic distribution `u : PeriodicDist 3 ℂ` satisfying the derivative-Wiener summability
condition such that `¬ MemPseudomeasure 2 u`. -/
theorem exists_wienerDeriv_not_memPseudomeasure_two :
    ∃ u : PeriodicDist 3 ℂ, fourierCoeffDist u 0 = 0 ∧
      (Summable fun k : Fin 3 → ℤ ↦ ‖intVec k‖⁻¹ * ‖fourierCoeffDist u k‖) ∧
      ¬ MemPseudomeasure 2 u := by
  classical
  let ξ : ℕ → (Fin 3 → ℤ) := fun m i ↦ if i = 0 then (2 ^ (m + 1) : ℤ) else 0
  have hξ_inj : Function.Injective ξ := fun m₁ m₂ h ↦ by
    have h0 : ξ m₁ 0 = ξ m₂ 0 := congrFun h 0; simp only [ξ, ↓reduceIte] at h0
    have hnat : (2 : ℕ) ^ (m₁ + 1) = 2 ^ (m₂ + 1) := by exact_mod_cast h0
    exact Nat.add_right_cancel (Nat.pow_right_injective (by norm_num) hnat)
  have hξ_ne_zero (m : ℕ) : ξ m ≠ 0 := fun h ↦ by have := congrFun h 0; simp [ξ] at this
  have hξ_norm (m : ℕ) : ‖intVec (ξ m)‖ = (2 : ℝ) ^ (m + 1) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
      (by rw [norm_intVec_sq, Fin.sum_univ_three]; simp [ξ])
  let b : (Fin 3 → ℤ) → ℂ := fun k ↦ if ∃ m : ℕ, ξ m = k then 1 else 0
  have hb : IsTemperateFourier b :=
    ⟨1, 0, zero_le_one, fun k ↦ by by_cases hk : ∃ m : ℕ, ξ m = k <;> simp [b, hk]⟩
  let u : PeriodicDist 3 ℂ := PeriodicDist.ofFourierCoeffs b hb
  refine ⟨u, ?_, ?_, ?_⟩
  · have h0 : ¬ ∃ m : ℕ, ξ m = 0 := fun ⟨m, hm⟩ ↦ hξ_ne_zero m hm
    rw [show fourierCoeffDist u 0 = b 0 from fourierCoeffDist_ofFourierCoeffs b hb 0]
    simp [b, h0]
  · have hgeo : Summable fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ (m + 1) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (by norm_num))
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := ∑' m : ℕ, ((2 : ℝ)⁻¹) ^ (m + 1))
      fun s ↦ ?_
    have hpre : ∑ k ∈ s, ‖intVec k‖⁻¹ * ‖fourierCoeffDist u k‖ =
        ∑ m ∈ s.preimage ξ hξ_inj.injOn, ((2 : ℝ)⁻¹) ^ (m + 1) := by
      rw [← s.sum_preimage ξ hξ_inj.injOn
        (fun k ↦ ‖intVec k‖⁻¹ * ‖fourierCoeffDist u k‖) fun k _ hk ↦ by
          have hnot : ¬ ∃ m : ℕ, ξ m = k := fun ⟨m, hm⟩ ↦ hk ⟨m, hm⟩
          rw [show fourierCoeffDist u k = b k from fourierCoeffDist_ofFourierCoeffs b hb k]
          simp [b, hnot]]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hex : ∃ n : ℕ, ξ n = ξ m := ⟨m, rfl⟩
      rw [show fourierCoeffDist u (ξ m) = b (ξ m) from fourierCoeffDist_ofFourierCoeffs b hb (ξ m)]
      simp [b, hex, hξ_norm, inv_pow]
    rw [hpre]; exact hgeo.sum_le_tsum _ fun _ _ ↦ by positivity
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
    have hmem : ‖intVec (ξ n)‖ ^ (2 : ℝ) * ‖fourierCoeffDist u (ξ n)‖ ≤ M := hM ⟨ξ n, rfl⟩
    have hbn : ‖fourierCoeffDist u (ξ n)‖ = 1 := by
      have hex : ∃ m : ℕ, ξ m = ξ n := ⟨n, rfl⟩
      rw [show fourierCoeffDist u (ξ n) = b (ξ n) from fourierCoeffDist_ofFourierCoeffs b hb (ξ n)]
      simp [b, hex]
    rw [hξ_norm, Real.rpow_two, hbn, mul_one] at hmem
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    nlinarith [le_max_left M 0]

end Fourier
