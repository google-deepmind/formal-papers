/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Bochner
public import TauCeti.Analysis.Bochner.Gaussian.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import PaperLib.Analysis.PositiveDefinite.Aronszajn

/-!
# Random Fourier Features, Centered Kernel Maps, and Gaussian Spectral Measures

This module develops centered Hilbert feature maps and Rahimi–Recht trigonometric random Fourier
feature approximations on real inner-product spaces (both paired sine/cosine and phase-shifted
cosine forms), empirical and spectral cosine kernels, Bochner spectral representations, and
Gaussian RBF kernel unbiasedness. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `InnerProductSpace.basepointCenteredFeature`: orthogonal projection of a Hilbert-space feature
  map `φ : X → H` against a normalized basepoint feature `φ x₀` (`‖φ x₀‖ = 1`).
* `ProbabilityTheory.randomFourierFeature`: normalized `K * 2`-dimensional Euclidean sine/cosine
  feature map `V → EuclideanSpace ℝ (Fin (K * 2))` on a real inner-product space `V`.
* `ProbabilityTheory.rffFeatureMap` and `ProbabilityTheory.rffKernel`: cosine–sine random Fourier
  feature map `E → EuclideanSpace ℝ (Fin D ⊕ Fin D)` and its empirical cosine kernel.
* `ProbabilityTheory.rffCosFeatureMap` and `ProbabilityTheory.rffCosKernel`: phase-shifted cosine
  random Fourier feature map `E → EuclideanSpace ℝ (Fin D)` and its empirical kernel.
* `ProbabilityTheory.cosKernelOfMeasure`: shift-invariant spectral cosine kernel
  `∫ w, Real.cos ⟪w, x - y⟫_ℝ ∂Λ` induced by a spectral measure `Λ` on `E`.
* `MeasureTheory.bochnerSpectralMeasure`: unique Borel probability measure representing a
  continuous normalized difference-positive-definite real kernel `k : V → ℝ` via Bochner's
  theorem.
* `MeasureTheory.IsShiftInvariantPosSemidefKernel`: predicate for continuous, symmetric,
  shift-invariant, normalized (`κ 0 = 1`), positive-semidefinite real kernels on
  `EuclideanSpace ℝ (Fin m)`.
* `ProbabilityTheory.gaussianSpectralMeasure`: scaled Gaussian spectral probability measure
  obtained by pushing forward `stdGaussian V` along `q ↦ √(2 * γ) • q`.

## Main results

* `InnerProductSpace.inner_basepointCenteredFeature_eq`, `Matrix.PosSemidef.sub_mul_of_diag_eq_one`,
  `Matrix.PosSemidef.shift_sub_mul`: exact inner-product identity and positive semidefiniteness of
  the centered remainder kernels `k x y - k x x₀ * k y x₀` and `k (x - y) - k x * k y`.
* `Matrix.PosSemidef.sub_neg_eq`, `Matrix.PosSemidef.isPositiveDefiniteSub_ofReal`: symmetry and
  complex positive-definiteness bridge for real shift-invariant positive-semidefinite kernels.
* `ProbabilityTheory.inner_randomFourierFeature_eq`,
  `ProbabilityTheory.inner_randomFourierFeature_self_eq`,
  `ProbabilityTheory.norm_randomFourierFeature`,
  `ProbabilityTheory.abs_inner_randomFourierFeature_le`,
  `ProbabilityTheory.posSemidef_inner_randomFourierFeature`: deterministic cosine difference-sum
  identities, unit-sphere normalization for `0 < K`, Cauchy–Schwarz bound, and positive
  semidefiniteness for trigonometric random Fourier features.
* `ProbabilityTheory.inner_rffFeatureMap_eq_rffKernel`,
  `ProbabilityTheory.norm_rffFeatureMap_sub_le_frob`,
  `ProbabilityTheory.norm_rffFeatureMap_sub_le_opNorm`,
  `ProbabilityTheory.posSemidef_rffKernel`, `ProbabilityTheory.posSemidef_rffCosKernel`,
  `ProbabilityTheory.intervalIntegral_two_mul_cos_add_mul_cos_add`,
  `ProbabilityTheory.integral_two_cos_mul_cos_uniform`: inner-product identities, Lipschitz
  distance bounds, positive semidefiniteness, and uniform-phase averaging for cosine–sine and
  phase-shifted cosine random Fourier features.
* `MeasureTheory.integral_cos_inner_eq_re_charFun`,
  `MeasureTheory.integral_sin_inner_eq_im_charFun`,
  `MeasureTheory.charFun_bochnerSpectralMeasure`,
  `MeasureTheory.exists_probabilityMeasure_integral_cos_eq`: real-part and imaginary-part
  characteristic function identities and Bochner spectral representations.
* `ProbabilityTheory.integral_inner_randomFourierFeature_eq`,
  `ProbabilityTheory.integral_inner_randomFourierFeature_indep_eq`,
  `ProbabilityTheory.integral_rffKernel_eq_cosKernelOfMeasure`,
  `ProbabilityTheory.integral_rffKernel_pi`,
  `ProbabilityTheory.integral_rffCosKernel_eq_cosKernelOfMeasure`,
  `ProbabilityTheory.posSemidef_cosKernelOfMeasure`,
  `ProbabilityTheory.cosKernelOfMeasure_lipschitz_sq`: exact unbiasedness for shift-invariant
  kernels, phase-shifted cosine kernels, and independent cross-feature product kernels, plus
  positive semidefiniteness and second-moment Lipschitz bounds for spectral cosine kernels.
* `ProbabilityTheory.charFun_gaussianSpectralMeasure`,
  `ProbabilityTheory.integral_inner_randomFourierFeature_gaussian`,
  `ProbabilityTheory.exists_product_randomFourierFeature_gaussian`,
  `ProbabilityTheory.exp_neg_two_ne_exp_neg_half`: Gaussian spectral characteristic function
  `exp (-γ * ‖v‖ ^ 2)`, RBF random Fourier feature unbiasedness, canonical product-space
  realization, and bandwidth parameter sharpness at `γ = 2`.

## Implementation notes

* At `K = 0`, `ProbabilityTheory.randomFourierFeature` uses Mathlib's totalized division `1 / 0 = 0`
  and evaluates to `0`.
* `PaperLib.Analysis.PositiveDefinite.Aronszajn` is imported privately since it is needed only
  for the Moore–Aronszajn feature realization inside positive-semidefiniteness proofs.

## References

* S. Bochner, *Harmonic Analysis and the Theory of Probability*, University of California Press,
  1955 (`doi:10.1525/9780520345294`).
* A. Rahimi and B. Recht, *Random Features for Large-Scale Kernel Machines*, Advances in Neural
  Information Processing Systems **20** (2007), 1177–1184.
* F. Liu, X. Huang, Y. Chen, and J. A. K. Suykens, *Random Features for Kernel Approximation: A
  Survey on Algorithms, Theory, and Beyond*, IEEE Trans. Pattern Anal. Mach. Intell. **44** (2022),
  7128–7148 (`doi:10.1109/tpami.2021.3097011`).
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., Chapman and Hall/CRC, 2016
  (`doi:10.1201/b19172`).
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990 (`doi:10.1002/9781118165621`).
* Kimia Kazemian, Yahya Sattar, Sarah Dean, *Random Features Approximation for Control-Affine
  Systems*, arXiv:2406.06514 (2024) (source licensed under CC BY 4.0).

## Tags

random Fourier features, Bochner theorem, positive semidefinite kernel, Gaussian spectral measure
-/

public section

open Complex Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal
  Topology

/-! ### 1. Centered Hilbert Feature Maps -/

namespace InnerProductSpace

section BasepointCenteredFeature

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_self_eq_one_of_norm_eq_one {v : H} (hv : ‖v‖ = 1) : ⟪v, v⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv, one_pow]

/-- Basepoint-centered Hilbert feature map `x ↦ φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀` given by
subtracting the orthogonal projection of `φ x` onto the basepoint feature vector `φ x₀`. -/
@[expose]
def basepointCenteredFeature (φ : X → H) (x₀ x : X) : H :=
  φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀

/-- Unfolding equation for `InnerProductSpace.basepointCenteredFeature`. -/
lemma basepointCenteredFeature_def (φ : X → H) (x₀ : X) :
    basepointCenteredFeature φ x₀ = fun x ↦ φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀ :=
  rfl

/-- Evaluation formula for `InnerProductSpace.basepointCenteredFeature`. -/
@[simp, grind =]
lemma basepointCenteredFeature_apply (φ : X → H) (x₀ x : X) :
    basepointCenteredFeature φ x₀ x = φ x - ⟪φ x, φ x₀⟫_ℝ • φ x₀ :=
  rfl

/-- At the basepoint `x₀`, if `‖φ x₀‖ = 1` then
`InnerProductSpace.basepointCenteredFeature φ x₀ x₀ = 0`. -/
lemma basepointCenteredFeature_basepoint {φ : X → H} {x₀ : X} (h0 : ‖φ x₀‖ = 1) :
    basepointCenteredFeature φ x₀ x₀ = 0 := by
  rw [basepointCenteredFeature_apply, inner_self_eq_one_of_norm_eq_one h0, one_smul, sub_self]

/-- **Basepoint-centered feature inner-product identity**: when `‖φ x₀‖ = 1`, the inner product
of basepoint-centered features equals `⟪φ x, φ y⟫_ℝ - ⟪φ x, φ x₀⟫_ℝ * ⟪φ y, φ x₀⟫_ℝ`. -/
theorem inner_basepointCenteredFeature_eq {φ : X → H} {x₀ : X} (h0 : ‖φ x₀‖ = 1) (x y : X) :
    ⟪basepointCenteredFeature φ x₀ x, basepointCenteredFeature φ x₀ y⟫_ℝ =
      ⟪φ x, φ y⟫_ℝ - ⟪φ x, φ x₀⟫_ℝ * ⟪φ y, φ x₀⟫_ℝ := by
  have hnorm := inner_self_eq_one_of_norm_eq_one h0
  simp only [basepointCenteredFeature_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hnorm, mul_one]
  rw [real_inner_comm (φ x₀) (φ y)]
  ring

end BasepointCenteredFeature

end InnerProductSpace

namespace Matrix

section CenteredPosSemidef

/-- For any positive-semidefinite real kernel `k : X → X → ℝ` normalized by `k x₀ x₀ = 1` at a
basepoint `x₀ : X`, the centered remainder kernel `(x, y) ↦ k x y - k x x₀ * k y x₀` is positive
semidefinite. -/
theorem PosSemidef.sub_mul_of_diag_eq_one {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {x₀ : X} (h0 : k x₀ x₀ = 1) :
    Matrix.PosSemidef (fun x y : X ↦ k x y - k x x₀ * k y x₀) := by
  have h1 := (TauCeti.posSemidef_feature_rkhs_tfae k).out 1 2
  obtain ⟨E, _, _, _, φ, hφ⟩ := h1.mp hk
  have hnorm : ‖φ x₀‖ = 1 := by
    have hsq : ‖φ x₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hφ, h0]
    nlinarith [norm_nonneg (φ x₀)]
  refine TauCeti.posSemidef_of_inner_eq
    (E₀ := E) (Φ₀ := InnerProductSpace.basepointCenteredFeature φ x₀) fun x y ↦ ?_
  rw [InnerProductSpace.inner_basepointCenteredFeature_eq hnorm x y, hφ x y, hφ x x₀, hφ y x₀]

/-- For any real shift-invariant kernel `k : E → ℝ` on an additive commutative group `E` with
`k 0 = 1` and `(x, y) ↦ k (x - y)` positive semidefinite, `(x, y) ↦ k (x - y) - k x * k y` is
positive semidefinite. -/
theorem PosSemidef.shift_sub_mul {E : Type*} [AddCommGroup E] {k : E → ℝ}
    (hk : Matrix.PosSemidef (fun x y : E ↦ k (x - y))) (h0 : k 0 = 1) :
    Matrix.PosSemidef (fun x y : E ↦ k (x - y) - k x * k y) := by
  have h := hk.sub_mul_of_diag_eq_one (x₀ := (0 : E)) (by simpa using h0)
  simpa only [sub_zero] using h

/-- Symmetry `k (-v) = k v` of any real shift-invariant positive-semidefinite kernel on an additive
commutative group. -/
theorem PosSemidef.sub_neg_eq {V : Type*} [AddCommGroup V] {k : V → ℝ}
    (hk : Matrix.PosSemidef (fun x y : V ↦ k (x - y))) (v : V) :
    k (-v) = k v := by
  have h := hk.isHermitian.apply (0 : V) v
  simp only [star_trivial, sub_zero, zero_sub] at h
  exact h.symm

/-- Bridge from `Matrix.PosSemidef (fun x y : V ↦ k (x - y))` on a real kernel `k : V → ℝ` to
`TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))`. -/
theorem PosSemidef.isPositiveDefiniteSub_ofReal {V : Type*} [AddCommGroup V] {k : V → ℝ}
    (hk : Matrix.PosSemidef (fun x y : V ↦ k (x - y))) :
    TauCeti.IsPositiveDefiniteSub (fun v : V ↦ (k v : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_posSemidef]
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp [RCLike.star_def, show k (b - a) = k (a - b) by rw [← neg_sub a b, hk.sub_neg_eq]]
  · have ha := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 v (fun i ↦ (c i).re)
    have hb := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 v (fun i ↦ (c i).im)
    simp only [star_trivial] at ha hb
    have hcross : ∑ i : ι, ∑ j : ι, (c i).re * k (v i - v j) * (c j).im =
        ∑ i : ι, ∑ j : ι, (c i).im * k (v i - v j) * (c j).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k (v i - v j) = k (v j - v i) by rw [← neg_sub (v j) (v i), hk.sub_neg_eq]]
      ring
    have hterm_eq (i j : ι) : star (c i) * (k (v i - v j) : ℂ) * c j =
        (((c i).re * k (v i - v j) * (c j).re +
          (c i).im * k (v i - v j) * (c j).im : ℝ) : ℂ) +
        (((c i).re * k (v i - v j) * (c j).im -
          (c i).im * k (v i - v j) * (c j).re : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one]
      constructor <;> ring
    have heq : (∑ i : ι, ∑ j : ι, star (c i) * (k (v i - v j) : ℂ) * c j) =
        (((∑ i : ι, ∑ j : ι, (c i).re * k (v i - v j) * (c j).re) +
          (∑ i : ι, ∑ j : ι, (c i).im * k (v i - v j) * (c j).im) : ℝ) : ℂ) := by
      simp only [hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      have him : ∑ i : ι, ∑ j : ι, ((c i).re * k (v i - v j) * (c j).im -
          (c i).im * k (v i - v j) * (c j).re) = 0 := by
        simp only [Finset.sum_sub_distrib]
        linarith [hcross]
      rw [him, Complex.ofReal_zero, zero_mul, add_zero]
    rw [heq, Complex.nonneg_iff]
    simp only [Complex.ofReal_re]
    exact ⟨by linarith, rfl⟩

end CenteredPosSemidef

end Matrix

/-! ### 2. Trigonometric Random Fourier Maps -/

namespace ProbabilityTheory

section TrigonometricRFF

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normalized `K * 2`-dimensional Rahimi–Recht trigonometric random Fourier feature map on a real
inner-product space `V`, sending frequency tuple `ω : Fin K → V` and point `x : V` to the vector
in `EuclideanSpace ℝ (Fin (K * 2))` with coordinate pairs
`(√(1 / K) * sin ⟪ω j, x⟫_ℝ, √(1 / K) * cos ⟪ω j, x⟫_ℝ)`. -/
@[expose]
noncomputable def randomFourierFeature {K : ℕ} (ω : Fin K → V) (x : V) :
    EuclideanSpace ℝ (Fin (K * 2)) :=
  WithLp.toLp 2 fun r : Fin (K * 2) ↦
    let jb := (finProdFinEquiv (m := K) (n := 2)).symm r
    if jb.2 = 0 then
      Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω jb.1, x⟫_ℝ
    else
      Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω jb.1, x⟫_ℝ

/-- Unfolding equation for `ProbabilityTheory.randomFourierFeature`. -/
lemma randomFourierFeature_def {K : ℕ} (ω : Fin K → V) (x : V) :
    randomFourierFeature ω x =
      WithLp.toLp 2 fun r : Fin (K * 2) ↦
        let jb := (finProdFinEquiv (m := K) (n := 2)).symm r
        if jb.2 = 0 then
          Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω jb.1, x⟫_ℝ
        else
          Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω jb.1, x⟫_ℝ :=
  rfl

/-- Evaluation of `ProbabilityTheory.randomFourierFeature` on the sine coordinate `(j, 0)`. -/
@[simp]
lemma randomFourierFeature_apply_zero {K : ℕ} (ω : Fin K → V) (x : V) (j : Fin K) :
    randomFourierFeature ω x (finProdFinEquiv (j, 0)) =
      Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω j, x⟫_ℝ := by
  dsimp only [randomFourierFeature_def]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `ProbabilityTheory.randomFourierFeature` on the cosine coordinate `(j, 1)`. -/
@[simp]
lemma randomFourierFeature_apply_one {K : ℕ} (ω : Fin K → V) (x : V) (j : Fin K) :
    randomFourierFeature ω x (finProdFinEquiv (j, 1)) =
      Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω j, x⟫_ℝ := by
  dsimp only [randomFourierFeature_def]
  rw [Equiv.symm_apply_apply]
  simp

/-- Exact inner-product expansion for two trigonometric random Fourier feature vectors across
independent or distinct frequency tuples `ω₁, ω₂ : Fin K → V`. -/
theorem inner_randomFourierFeature_eq {K : ℕ} (ω₁ ω₂ : Fin K → V) (x₁ x₂ : V) :
    ⟪randomFourierFeature ω₁ x₁, randomFourierFeature ω₂ x₂⟫_ℝ =
      (K : ℝ)⁻¹ * ∑ j : Fin K,
        (Real.sin ⟪ω₁ j, x₁⟫_ℝ * Real.sin ⟪ω₂ j, x₂⟫_ℝ +
          Real.cos ⟪ω₁ j, x₁⟫_ℝ * Real.cos ⟪ω₂ j, x₂⟫_ℝ) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (finProdFinEquiv (m := K) (n := 2)),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, randomFourierFeature_apply_zero,
    randomFourierFeature_apply_one]
  have hsq : Real.sqrt (1 / (K : ℝ)) * Real.sqrt (1 / (K : ℝ)) = (K : ℝ)⁻¹ := by
    rw [Real.mul_self_sqrt (by positivity), one_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω₂ j, x₂⟫_ℝ) *
          (Real.sqrt (1 / (K : ℝ)) * Real.sin ⟪ω₁ j, x₁⟫_ℝ) +
        (Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω₂ j, x₂⟫_ℝ) *
          (Real.sqrt (1 / (K : ℝ)) * Real.cos ⟪ω₁ j, x₁⟫_ℝ)
      = (Real.sqrt (1 / (K : ℝ)) * Real.sqrt (1 / (K : ℝ))) *
          (Real.sin ⟪ω₁ j, x₁⟫_ℝ * Real.sin ⟪ω₂ j, x₂⟫_ℝ +
            Real.cos ⟪ω₁ j, x₁⟫_ℝ * Real.cos ⟪ω₂ j, x₂⟫_ℝ) := by ring
    _ = (K : ℝ)⁻¹ * (Real.sin ⟪ω₁ j, x₁⟫_ℝ * Real.sin ⟪ω₂ j, x₂⟫_ℝ +
          Real.cos ⟪ω₁ j, x₁⟫_ℝ * Real.cos ⟪ω₂ j, x₂⟫_ℝ) := by rw [hsq]

/-- Exact cosine shift-difference formula for
`⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ`. -/
theorem inner_randomFourierFeature_self_eq {K : ℕ} (ω : Fin K → V) (x x' : V) :
    ⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ =
      (K : ℝ)⁻¹ * ∑ j : Fin K, Real.cos ⟪ω j, x - x'⟫_ℝ := by
  rw [inner_randomFourierFeature_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sub_right, Real.cos_sub]
  ring

/-- For `0 < K`, every trigonometric random Fourier feature vector has squared norm `1`. -/
theorem norm_sq_randomFourierFeature {K : ℕ} (hK : 0 < K) (ω : Fin K → V) (x : V) :
    ‖randomFourierFeature ω x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_randomFourierFeature_self_eq]
  simp only [sub_self, inner_zero_right, Real.cos_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')

/-- For `0 < K`, every trigonometric random Fourier feature vector has Euclidean norm `1`. -/
@[simp]
theorem norm_randomFourierFeature {K : ℕ} (hK : 0 < K) (ω : Fin K → V) (x : V) :
    ‖randomFourierFeature ω x‖ = 1 := by
  have hsq := norm_sq_randomFourierFeature hK ω x
  nlinarith [norm_nonneg (randomFourierFeature ω x)]

/-- For every `K : ℕ`, `ω : Fin K → V`, and `x, x' : V`, the random Fourier feature inner product
satisfies `|⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ| ≤ 1`. -/
theorem abs_inner_randomFourierFeature_le {K : ℕ} (ω : Fin K → V) (x x' : V) :
    |⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ| ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [inner_randomFourierFeature_self_eq]
    simp
  · calc |⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ|
        ≤ ‖randomFourierFeature ω x‖ * ‖randomFourierFeature ω x'‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 * 1 := by rw [norm_randomFourierFeature hK, norm_randomFourierFeature hK]
      _ = 1 := one_mul 1

/-- For every `K : ℕ` and frequency tuple `ω : Fin K → V`, the induced feature kernel
`(x, x') ↦ ⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ` is positive semidefinite. -/
theorem posSemidef_inner_randomFourierFeature {K : ℕ} (ω : Fin K → V) :
    Matrix.PosSemidef (fun x x' : V ↦ ⟪randomFourierFeature ω x, randomFourierFeature ω x'⟫_ℝ) :=
  TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl

end TrigonometricRFF

section CosineSineAndPhaseShiftedRFF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The empirical shift-invariant cosine kernel induced by `D` frequency vectors `W : Fin D → E`.
Defined as the inner product of `randomFourierFeature W x` and `randomFourierFeature W y`. -/
@[expose]
noncomputable def rffKernel {D : ℕ} (W : Fin D → E) (x y : E) : ℝ :=
  ⟪randomFourierFeature W x, randomFourierFeature W y⟫_ℝ

/-- Unfolding identity for `ProbabilityTheory.rffKernel`. -/
theorem rffKernel_def {D : ℕ} (W : Fin D → E) (x y : E) :
    rffKernel W x y = (D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos ⟪W i, x - y⟫_ℝ :=
  inner_randomFourierFeature_self_eq W x y

/-- Symmetry of the empirical RFF cosine kernel. -/
theorem rffKernel_symm {D : ℕ} (W : Fin D → E) (x y : E) :
    rffKernel W x y = rffKernel W y x :=
  real_inner_comm _ _

/-- On the diagonal, `rffKernel W x x = 1` whenever `0 < D`. -/
theorem rffKernel_self {D : ℕ} (hD : 0 < D) (W : Fin D → E) (x : E) :
    rffKernel W x x = 1 := by
  rw [rffKernel, real_inner_self_eq_norm_sq, norm_sq_randomFourierFeature hD]

/-- The empirical RFF cosine kernel is bounded in absolute value by `1` whenever `0 < D`. -/
theorem abs_rffKernel_le_one {D : ℕ} (hD : 0 < D) (W : Fin D → E) (x y : E) :
    |rffKernel W x y| ≤ 1 := by
  let _ := hD
  exact abs_inner_randomFourierFeature_le W x y

/-- Translation invariance of the empirical RFF cosine kernel. -/
theorem rffKernel_translation_invariant {D : ℕ} (W : Fin D → E) (x y z : E) :
    rffKernel W (x + z) (y + z) = rffKernel W x y := by
  simp [rffKernel_def]

/-- Positive semidefiniteness of `ProbabilityTheory.rffKernel`. -/
theorem posSemidef_rffKernel {D : ℕ} (W : Fin D → E) :
    Matrix.PosSemidef (rffKernel W) :=
  posSemidef_inner_randomFourierFeature W

/-- The cosine--sine Random Fourier Feature map associated with `D` frequency vectors
`W : Fin D → E`, obtained by splitting `randomFourierFeature W x` into cosine (`Sum.inl i`)
and sine (`Sum.inr i`) blocks in `EuclideanSpace ℝ (Fin D ⊕ Fin D)`. -/
@[expose]
noncomputable def rffFeatureMap {D : ℕ} (W : Fin D → E) (x : E) :
    EuclideanSpace ℝ (Fin D ⊕ Fin D) :=
  WithLp.toLp 2 (Sum.elim
    (fun i ↦ randomFourierFeature W x (finProdFinEquiv (i, 1)))
    (fun i ↦ randomFourierFeature W x (finProdFinEquiv (i, 0))))

/-- Coordinate evaluation of `ProbabilityTheory.rffFeatureMap` on the cosine block `Sum.inl i`. -/
@[simp, grind =]
theorem rffFeatureMap_apply_inl {D : ℕ} (W : Fin D → E) (x : E) (i : Fin D) :
    rffFeatureMap W x (Sum.inl i) = (Real.sqrt (D : ℝ))⁻¹ * Real.cos ⟪W i, x⟫_ℝ := by
  change randomFourierFeature W x (finProdFinEquiv (i, 1)) = _
  rw [randomFourierFeature_apply_one, one_div, Real.sqrt_inv]

/-- Coordinate evaluation of `ProbabilityTheory.rffFeatureMap` on the sine block `Sum.inr i`. -/
@[simp, grind =]
theorem rffFeatureMap_apply_inr {D : ℕ} (W : Fin D → E) (x : E) (i : Fin D) :
    rffFeatureMap W x (Sum.inr i) = (Real.sqrt (D : ℝ))⁻¹ * Real.sin ⟪W i, x⟫_ℝ := by
  change randomFourierFeature W x (finProdFinEquiv (i, 0)) = _
  rw [randomFourierFeature_apply_zero, one_div, Real.sqrt_inv]

/-- Unfolding identity for `ProbabilityTheory.rffFeatureMap`. -/
theorem rffFeatureMap_def {D : ℕ} (W : Fin D → E) (x : E) :
    rffFeatureMap W x = WithLp.toLp 2 (Sum.elim
      (fun i ↦ (Real.sqrt (D : ℝ))⁻¹ * Real.cos ⟪W i, x⟫_ℝ)
      (fun i ↦ (Real.sqrt (D : ℝ))⁻¹ * Real.sin ⟪W i, x⟫_ℝ)) := by
  ext s
  rcases s with i | i
  · exact rffFeatureMap_apply_inl W x i
  · exact rffFeatureMap_apply_inr W x i

/-- Exact inner product identity for `ProbabilityTheory.rffFeatureMap`:
`⟪rffFeatureMap W x, rffFeatureMap W y⟫_ℝ = rffKernel W x y` for every `D : ℕ`. -/
theorem inner_rffFeatureMap_eq_rffKernel {D : ℕ} (W : Fin D → E) (x y : E) :
    ⟪rffFeatureMap W x, rffFeatureMap W y⟫_ℝ = rffKernel W x y := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, rffKernel_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rffFeatureMap_apply_inl, rffFeatureMap_apply_inr, RCLike.inner_apply, conj_trivial]
  have hsq : (Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹ = (D : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg D)]
  rw [inner_sub_right, Real.cos_sub]
  calc
    (Real.sqrt (D : ℝ))⁻¹ * Real.cos ⟪W i, y⟫_ℝ * ((Real.sqrt (D : ℝ))⁻¹ * Real.cos ⟪W i, x⟫_ℝ) +
        (Real.sqrt (D : ℝ))⁻¹ * Real.sin ⟪W i, y⟫_ℝ *
          ((Real.sqrt (D : ℝ))⁻¹ * Real.sin ⟪W i, x⟫_ℝ)
      = ((Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹) *
          (Real.cos ⟪W i, x⟫_ℝ * Real.cos ⟪W i, y⟫_ℝ +
            Real.sin ⟪W i, x⟫_ℝ * Real.sin ⟪W i, y⟫_ℝ) := by ring
    _ = (D : ℝ)⁻¹ * (Real.cos ⟪W i, x⟫_ℝ * Real.cos ⟪W i, y⟫_ℝ +
          Real.sin ⟪W i, x⟫_ℝ * Real.sin ⟪W i, y⟫_ℝ) := by rw [hsq]

/-- Every feature vector `rffFeatureMap W x` has unit Euclidean norm when `0 < D`. -/
theorem norm_rffFeatureMap_sq {D : ℕ} (hD : 0 < D) (W : Fin D → E) (x : E) :
    ‖rffFeatureMap W x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_rffFeatureMap_eq_rffKernel, rffKernel_self hD]

/-- Exact squared Euclidean distance formula for `rffFeatureMap`. -/
theorem norm_rffFeatureMap_sub_sq {D : ℕ} (hD : 0 < D) (W : Fin D → E) (x y : E) :
    ‖rffFeatureMap W x - rffFeatureMap W y‖ ^ 2 = 2 - 2 * rffKernel W x y := by
  rw [norm_sub_sq_real, norm_rffFeatureMap_sq hD, norm_rffFeatureMap_sq hD,
    inner_rffFeatureMap_eq_rffKernel]
  ring

/-- Quadratic upper bound on the squared Euclidean distance of `rffFeatureMap`. -/
theorem norm_rffFeatureMap_sub_sq_le {D : ℕ} (hD : 0 < D) (W : Fin D → E) (x y : E) :
    ‖rffFeatureMap W x - rffFeatureMap W y‖ ^ 2 ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, ⟪W i, x - y⟫_ℝ ^ 2 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  rw [norm_rffFeatureMap_sub_sq hD, rffKernel_def]
  have h2 : (2 : ℝ) = (D : ℝ)⁻¹ * ∑ _i : Fin D, (2 : ℝ) := by
    simp [hDne]
  calc
    2 - 2 * ((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos ⟪W i, x - y⟫_ℝ)
      = (D : ℝ)⁻¹ * ∑ i : Fin D, (2 - 2 * Real.cos ⟪W i, x - y⟫_ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, ← h2]
        ring
    _ ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, ⟪W i, x - y⟫_ℝ ^ 2 := by
        gcongr with i
        have hcos := Real.one_sub_sq_div_two_le_cos (x := ⟪W i, x - y⟫_ℝ)
        linarith

/-- Frobenius-norm Lipschitz bound for `rffFeatureMap`. -/
theorem norm_rffFeatureMap_sub_le_frob {D : ℕ} (hD : 0 < D) (W : Fin D → E) (x y : E) :
    ‖rffFeatureMap W x - rffFeatureMap W y‖ ≤
      Real.sqrt ((D : ℝ)⁻¹ * ∑ i : Fin D, ‖W i‖ ^ 2) * ‖x - y‖ := by
  have hDnn : (0 : ℝ) ≤ (D : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg D)
  have hsum_nn : 0 ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, ‖W i‖ ^ 2 :=
    mul_nonneg hDnn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ‖rffFeatureMap W x - rffFeatureMap W y‖ ^ 2 ≤
      (Real.sqrt ((D : ℝ)⁻¹ * ∑ i : Fin D, ‖W i‖ ^ 2) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nn]
    calc
      ‖rffFeatureMap W x - rffFeatureMap W y‖ ^ 2
        ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, ⟪W i, x - y⟫_ℝ ^ 2 :=
          norm_rffFeatureMap_sub_sq_le hD W x y
      _ ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, (‖W i‖ * ‖x - y‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hDnn
          rw [← sq_abs ⟪W i, x - y⟫_ℝ]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (W i) (x - y)) 2
      _ = ((D : ℝ)⁻¹ * ∑ i : Fin D, ‖W i‖ ^ 2) * ‖x - y‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Spectral-norm Lipschitz bound `‖A‖ / √D` for `rffFeatureMap`, where `A` is the linear
frequency operator `x ↦ (⟪W i, x⟫_ℝ)_i`. -/
theorem norm_rffFeatureMap_sub_le_opNorm {D : ℕ} (hD : 0 < D) (W : Fin D → E)
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin D)) (hA : ∀ x i, A x i = ⟪W i, x⟫_ℝ) (x y : E) :
    ‖rffFeatureMap W x - rffFeatureMap W y‖ ≤ (‖A‖ / Real.sqrt D) * ‖x - y‖ := by
  have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hsum : ∑ i : Fin D, ⟪W i, x - y⟫_ℝ ^ 2 = ‖A (x - y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA, Real.norm_eq_abs, sq_abs]
  have hsq : ‖rffFeatureMap W x - rffFeatureMap W y‖ ^ 2 ≤
      ((‖A‖ / Real.sqrt D) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hDnn]
    calc
      ‖rffFeatureMap W x - rffFeatureMap W y‖ ^ 2
        ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, ⟪W i, x - y⟫_ℝ ^ 2 :=
          norm_rffFeatureMap_sub_sq_le hD W x y
      _ = (D : ℝ)⁻¹ * ‖A (x - y)‖ ^ 2 := by rw [hsum]
      _ ≤ (D : ℝ)⁻¹ * (‖A‖ * ‖x - y‖) ^ 2 := by
          gcongr
          exact A.le_opNorm (x - y)
      _ = ‖A‖ ^ 2 / (D : ℝ) * ‖x - y‖ ^ 2 := by
          rw [mul_pow]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (norm_nonneg _))

/-- The phase-shifted cosine Random Fourier Feature map with frequencies `W : Fin D → E` and
phases `b : Fin D → ℝ`. -/
@[expose]
noncomputable def rffCosFeatureMap {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x : E) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (2 / (D : ℝ)) * Real.cos (⟪W i, x⟫_ℝ + b i))

/-- Unfolding identity for `ProbabilityTheory.rffCosFeatureMap`. -/
theorem rffCosFeatureMap_def {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x : E) :
    rffCosFeatureMap W b x =
      WithLp.toLp 2 (fun i ↦ Real.sqrt (2 / (D : ℝ)) * Real.cos (⟪W i, x⟫_ℝ + b i)) :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.rffCosFeatureMap`. -/
@[simp, grind =]
theorem rffCosFeatureMap_apply {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x : E) (i : Fin D) :
    rffCosFeatureMap W b x i = Real.sqrt (2 / (D : ℝ)) * Real.cos (⟪W i, x⟫_ℝ + b i) :=
  rfl

/-- The empirical phase-shifted cosine RFF kernel, defined as the inner product of
`rffCosFeatureMap W b x` and `rffCosFeatureMap W b y`. -/
@[expose]
noncomputable def rffCosKernel {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x y : E) : ℝ :=
  ⟪rffCosFeatureMap W b x, rffCosFeatureMap W b y⟫_ℝ

/-- Unfolding identity for `ProbabilityTheory.rffCosKernel`. -/
theorem rffCosKernel_def {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x y : E) :
    rffCosKernel W b x y =
      (2 / (D : ℝ)) * ∑ i : Fin D, Real.cos (⟪W i, x⟫_ℝ + b i) * Real.cos (⟪W i, y⟫_ℝ + b i) := by
  have hnn : 0 ≤ 2 / (D : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg D)
  rw [rffCosKernel, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rffCosFeatureMap_apply, RCLike.inner_apply, conj_trivial]
  calc
    Real.sqrt (2 / (D : ℝ)) * Real.cos (⟪W i, y⟫_ℝ + b i) *
        (Real.sqrt (2 / (D : ℝ)) * Real.cos (⟪W i, x⟫_ℝ + b i))
      = (Real.sqrt (2 / (D : ℝ)) * Real.sqrt (2 / (D : ℝ))) *
          (Real.cos (⟪W i, x⟫_ℝ + b i) * Real.cos (⟪W i, y⟫_ℝ + b i)) := by ring
    _ = (2 / (D : ℝ)) * (Real.cos (⟪W i, x⟫_ℝ + b i) * Real.cos (⟪W i, y⟫_ℝ + b i)) := by
        rw [Real.mul_self_sqrt hnn]

/-- Symmetry of the phase-shifted cosine RFF kernel. -/
theorem rffCosKernel_symm {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x y : E) :
    rffCosKernel W b x y = rffCosKernel W b y x :=
  real_inner_comm _ _

/-- Exact inner product identity for the phase-shifted cosine Random Fourier Feature map. -/
theorem inner_rffCosFeatureMap_eq_rffCosKernel {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) (x y : E) :
    ⟪rffCosFeatureMap W b x, rffCosFeatureMap W b y⟫_ℝ = rffCosKernel W b x y :=
  rfl

/-- Positive semidefiniteness of `ProbabilityTheory.rffCosKernel`. -/
theorem posSemidef_rffCosKernel {D : ℕ} (W : Fin D → E) (b : Fin D → ℝ) :
    Matrix.PosSemidef (rffCosKernel W b) :=
  TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl

/-- Exact uniform-phase averaging identity over `[0, 2π]`:
`(2π)⁻¹ ∫_0^{2π} 2 cos(u + b) cos(v + b) db = cos(u - v)`. -/
theorem intervalIntegral_two_mul_cos_add_mul_cos_add (u v : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ b in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.cos (u + b) * Real.cos (v + b)) = Real.cos (u - v) := by
  have htrig : ∀ b : ℝ,
      2 * Real.cos (u + b) * Real.cos (v + b) =
        Real.cos (u - v) + Real.cos (u + v + 2 * b) := by
    intro b
    have h1 := Real.cos_sub (u + b) (v + b)
    have h2 := Real.cos_add (u + b) (v + b)
    have hsub : u + b - (v + b) = u - v := by ring
    have hadd : u + b + (v + b) = u + v + 2 * b := by ring
    rw [hsub] at h1
    rw [hadd] at h2
    linarith
  simp_rw [htrig]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ Real.cos (u - v)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hcont_osc : Continuous (fun b : ℝ ↦ Real.cos (u + v + 2 * b)) :=
    Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hint_osc : IntervalIntegrable (fun b : ℝ ↦ Real.cos (u + v + 2 * b))
      volume 0 (2 * Real.pi) :=
    hcont_osc.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_const hint_osc, intervalIntegral.integral_const]
  have hosc : ∫ b in (0 : ℝ)..(2 * Real.pi), Real.cos (u + v + 2 * b) = 0 := by
    have hderiv : ∀ b ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (u + v + 2 * t))
          (Real.cos (u + v + 2 * b)) b := by
      intro b _
      have hlin : HasDerivAt (fun t : ℝ ↦ u + v + 2 * t) 2 b := by
        simpa using ((hasDerivAt_id b).const_mul (2 : ℝ)).const_add (u + v)
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (u + v + 2 * t))
          (Real.cos (u + v + 2 * b) * 2) b :=
        hlin.sin
      convert hsin.const_mul (1 / 2 : ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_osc]
    have hper : u + v + 2 * (2 * Real.pi) =
        (u + v + 2 * 0) + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hper, Real.sin_add_nat_mul_two_pi (u + v + 2 * 0) 2]
    ring
  rw [hosc, add_zero, sub_zero, smul_eq_mul]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

/-- Exact expectation of `2 * cos(u + b) * cos(v + b)` under `b ~ Uniform[0, 2π)`. -/
theorem integral_two_cos_mul_cos_uniform (u v : ℝ) :
    ∫ b : ℝ, 2 * Real.cos (u + b) * Real.cos (v + b)
        ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) = Real.cos (u - v) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by positivity), sub_zero, smul_eq_mul]
  exact intervalIntegral_two_mul_cos_add_mul_cos_add u v

end CosineSineAndPhaseShiftedRFF

end ProbabilityTheory

/-! ### 3. Bochner Spectral Measures and Random Fourier Unbiasedness -/

namespace MeasureTheory

section BochnerRFF

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrable_exp_inner_mul_I (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    Integrable (fun ω : V ↦ Complex.exp (⟪ω, v⟫_ℝ * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun ω ↦ ?_)
  have hmul : (⟪ω, v⟫_ℝ : ℂ) * Complex.I = ((⟪ω, v⟫_ℝ : ℝ) : ℂ) * Complex.I := rfl
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

/-- For any finite Borel measure `μ` on a finite-dimensional real inner-product space `V`, the
cosine integral `∫ ω, cos ⟪ω, v⟫_ℝ ∂μ` equals `(charFun μ v).re`. -/
theorem integral_cos_inner_eq_re_charFun (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    ∫ ω, Real.cos ⟪ω, v⟫_ℝ ∂μ = (charFun μ v).re := by
  rw [charFun_apply]
  have hre := integral_re (integrable_exp_inner_mul_I μ v)
  simp only [RCLike.re_to_complex] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only
  rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- For any finite Borel measure `μ` on a finite-dimensional real inner-product space `V`, the
sine integral `∫ ω, sin ⟪ω, v⟫_ℝ ∂μ` equals `(charFun μ v).im`. -/
theorem integral_sin_inner_eq_im_charFun (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    ∫ ω, Real.sin ⟪ω, v⟫_ℝ ∂μ = (charFun μ v).im := by
  rw [charFun_apply]
  have him := integral_im (integrable_exp_inner_mul_I μ v)
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Canonical Bochner spectral probability measure on `V` associated with a continuous,
normalized, difference-positive-definite real kernel `k : V → ℝ`. -/
@[expose]
noncomputable def bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) : Measure V :=
  (TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩ |>.choose

/-- Unfolding equation for `MeasureTheory.bochnerSpectralMeasure`. -/
lemma bochnerSpectralMeasure_def {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) :
    bochnerSpectralMeasure hcont hpd h0 =
      ((TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
        ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩).choose :=
  rfl

/-- `MeasureTheory.bochnerSpectralMeasure` is a Borel probability measure on `V`. -/
instance instIsProbabilityMeasureBochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) :
    IsProbabilityMeasure (bochnerSpectralMeasure hcont hpd h0) :=
  ((TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩).choose_spec.1.1

/-- Characteristic function identity
`charFun (bochnerSpectralMeasure hcont hpd h0) v = (k v : ℂ)`. -/
@[simp]
theorem charFun_bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) (v : V) :
    charFun (bochnerSpectralMeasure hcont hpd h0) v = (k v : ℂ) := by
  have h := ((TauCeti.bochner_charFun_probabilityMeasure (V := V) (fun v ↦ (k v : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hcont, hpd, by simp [h0]⟩).choose_spec.1.2
  exact congrFun h v

/-- Cosine expectation identity
`∫ ω, cos ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = k v`. -/
@[simp]
theorem integral_cos_bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) (v : V) :
    ∫ ω, Real.cos ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = k v := by
  rw [integral_cos_inner_eq_re_charFun, charFun_bochnerSpectralMeasure, Complex.ofReal_re]

/-- Sine expectation identity
`∫ ω, sin ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = 0`. -/
@[simp]
theorem integral_sin_bochnerSpectralMeasure {k : V → ℝ} (hcont : Continuous k)
    (hpd : TauCeti.IsPositiveDefiniteSub (fun v ↦ (k v : ℂ))) (h0 : k 0 = 1) (v : V) :
    ∫ ω, Real.sin ⟪ω, v⟫_ℝ ∂(bochnerSpectralMeasure hcont hpd h0) = 0 := by
  rw [integral_sin_inner_eq_im_charFun, charFun_bochnerSpectralMeasure, Complex.ofReal_im]

end BochnerRFF

section ShiftInvariantBochner

/-- A real-valued kernel `f` on `EuclideanSpace ℝ (Fin m)` is a normalized continuous
shift-invariant positive-semidefinite kernel if it is jointly continuous, admits a shift-invariant
profile `κ` with `κ 0 = 1` and `f x y = κ (x - y)`, is symmetric, and has positive-semidefinite
finite Gram matrices. -/
@[expose]
def IsShiftInvariantPosSemidefKernel {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧
  (∃ κ : EuclideanSpace ℝ (Fin m) → ℝ, κ 0 = 1 ∧ ∀ x y, f x y = κ (x - y)) ∧
  (∀ x y, f x y = f y x) ∧
  (∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)),
    (Matrix.of fun i j ↦ f (x i) (x j)).PosSemidef)

/-- Definitional unfolding of `MeasureTheory.IsShiftInvariantPosSemidefKernel`. -/
theorem isShiftInvariantPosSemidefKernel_def {m : ℕ} :
    IsShiftInvariantPosSemidefKernel (m := m) = fun f ↦
      Continuous (Function.uncurry f) ∧
      (∃ κ : EuclideanSpace ℝ (Fin m) → ℝ, κ 0 = 1 ∧ ∀ x y, f x y = κ (x - y)) ∧
      (∀ x y, f x y = f y x) ∧
      (∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)),
        (Matrix.of fun i j ↦ f (x i) (x j)).PosSemidef) :=
  rfl

/-- Characterization of `MeasureTheory.IsShiftInvariantPosSemidefKernel`. -/
@[grind =]
theorem isShiftInvariantPosSemidefKernel_iff {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsShiftInvariantPosSemidefKernel f ↔
      Continuous (Function.uncurry f) ∧
      (∃ κ : EuclideanSpace ℝ (Fin m) → ℝ, κ 0 = 1 ∧ ∀ x y, f x y = κ (x - y)) ∧
      (∀ x y, f x y = f y x) ∧
      (∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)),
        (Matrix.of fun i j ↦ f (x i) (x j)).PosSemidef) :=
  Iff.rfl

/-- **Real cosine Bochner representation.** Every continuous, even, normalized (`κ 0 = 1`)
function `κ : EuclideanSpace ℝ (Fin m) → ℝ` with positive-semidefinite finite difference Gram
matrices is the cosine transform `z ↦ ∫ q, cos(2π ⟪q, z⟫_ℝ) dμ(q)` of a Borel probability measure
`μ` on `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_probabilityMeasure_integral_cos_eq {m : ℕ}
    {κ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : Continuous κ) (h0 : κ 0 = 1) (hsym : ∀ z, κ (-z) = κ z)
    (hpsd : ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)),
      (Matrix.of fun i j ↦ κ (x i - x j)).PosSemidef) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin m)),
      IsProbabilityMeasure μ ∧
      ∀ z, κ z = ∫ q, Real.cos (2 * Real.pi * @inner ℝ _ _ q z) ∂μ := by
  have hk_psd : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin m) ↦ κ (x - y)) := by
    refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
    · simp [star_trivial, show κ (b - a) = κ (a - b) by rw [← neg_sub a b, hsym]]
    · let e := Fintype.equivFin ι
      have hquad := (hpsd (Fintype.card ι) (v ∘ e.symm)).dotProduct_mulVec_nonneg (c ∘ e.symm)
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum] at hquad
      rw [← e.symm.sum_comp]
      refine hquad.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp; ring
  have hpd : TauCeti.IsPositiveDefiniteSub (fun z : EuclideanSpace ℝ (Fin m) ↦ (κ z : ℂ)) :=
    hk_psd.isPositiveDefiniteSub_ofReal
  let μ₀ := bochnerSpectralMeasure hcont hpd h0
  let s : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun ω ↦ (2 * Real.pi)⁻¹ • ω
  let μ := μ₀.map s
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (show Continuous s by fun_prop).aemeasurable).mpr
      inferInstance
  refine ⟨μ, hμ, fun z ↦ ?_⟩
  have hcont_cos : Continuous (fun q : EuclideanSpace ℝ (Fin m) ↦
      Real.cos (2 * Real.pi * @inner ℝ _ _ q z)) := by fun_prop
  have hmap := integral_map (μ := μ₀) (show Continuous s by fun_prop).aemeasurable
    hcont_cos.aemeasurable.aestronglyMeasurable
  change κ z = ∫ q, Real.cos (2 * Real.pi * @inner ℝ _ _ q z) ∂(μ₀.map s)
  rw [hmap]
  have heq : (fun ω : EuclideanSpace ℝ (Fin m) ↦
      Real.cos (2 * Real.pi * @inner ℝ _ _ (s ω) z)) =
      fun ω ↦ Real.cos ⟪ω, z⟫_ℝ := by
    ext ω
    dsimp only [s]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [heq, integral_cos_bochnerSpectralMeasure hcont hpd h0]

end ShiftInvariantBochner

end MeasureTheory

namespace ProbabilityTheory

section UnbiasedRFF

variable {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω] {P : Measure Ω}

omit [FiniteDimensional ℝ V] in
private lemma integrable_trig_inner_of_hasLaw [IsProbabilityMeasure P] {X : Ω → V}
    {μ : Measure V} (hX : HasLaw X μ P) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ t, |g t| ≤ 1) (x : V) :
    Integrable (fun θ ↦ g ⟪X θ, x⟫_ℝ) P := by
  have hcont : Continuous (fun u : V ↦ g ⟪u, x⟫_ℝ) := by fun_prop
  exact Integrable.of_bound
    (hcont.aemeasurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable 1
    (ae_of_all P fun θ ↦ by simpa [Real.norm_eq_abs] using hg_bd ⟪X θ, x⟫_ℝ)

omit [FiniteDimensional ℝ V] in
private lemma integrable_mul_of_abs_le_one [IsFiniteMeasure P] {f₁ f₂ : Ω → ℝ}
    (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hb₁ : ∀ θ, |f₁ θ| ≤ 1) (hb₂ : ∀ θ, |f₂ θ| ≤ 1) :
    Integrable (fun θ ↦ f₁ θ * f₂ θ) P :=
  Integrable.of_bound (hf₁.aestronglyMeasurable.mul hf₂.aestronglyMeasurable) 1
    (ae_of_all P fun θ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hb₁ θ) (hb₂ θ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma integral_cos_inner_of_hasLaw [IsProbabilityMeasure P] {X : Ω → V} {μ : Measure V}
    (hX : HasLaw X μ P) {k : V → ℝ} (hchar : ∀ v, charFun μ v = (k v : ℂ)) (x : V) :
    ∫ θ, Real.cos ⟪X θ, x⟫_ℝ ∂P = k x := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹_›
  have hcont : Continuous (fun u : V ↦ Real.cos ⟪u, x⟫_ℝ) := by fun_prop
  have hmap := integral_map hX.aemeasurable hcont.aemeasurable.aestronglyMeasurable
  rw [hX.map_eq] at hmap
  rw [← hmap, MeasureTheory.integral_cos_inner_eq_re_charFun, hchar, Complex.ofReal_re]

private lemma integral_sin_inner_of_hasLaw [IsProbabilityMeasure P] {X : Ω → V} {μ : Measure V}
    (hX : HasLaw X μ P) {k : V → ℝ} (hchar : ∀ v, charFun μ v = (k v : ℂ)) (x : V) :
    ∫ θ, Real.sin ⟪X θ, x⟫_ℝ ∂P = 0 := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹_›
  have hcont : Continuous (fun u : V ↦ Real.sin ⟪u, x⟫_ℝ) := by fun_prop
  have hmap := integral_map hX.aemeasurable hcont.aemeasurable.aestronglyMeasurable
  rw [hX.map_eq] at hmap
  rw [← hmap, MeasureTheory.integral_sin_inner_eq_im_charFun, hchar, Complex.ofReal_im]

/-- **Unbiasedness of trigonometric random Fourier features**: for `0 < K`, if each frequency
coordinate `ω j : Ω → V` has marginal law `μ` under probability measure `P` with real-valued
characteristic function `charFun μ v = (k v : ℂ)`, then the random Fourier feature inner product
has expectation `k (x - x')`. -/
theorem integral_inner_randomFourierFeature_eq [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {ω : Fin K → Ω → V} {μ : Measure V} (hω : ∀ j, HasLaw (ω j) μ P) {k : V → ℝ}
    (hchar : ∀ v, charFun μ v = (k v : ℂ)) (x x' : V) :
    ∫ θ, ⟪randomFourierFeature (fun j ↦ ω j θ) x,
        randomFourierFeature (fun j ↦ ω j θ) x'⟫_ℝ ∂P =
      k (x - x') := by
  simp_rw [inner_randomFourierFeature_self_eq]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun θ ↦ Real.cos ⟪ω j θ, x - x'⟫_ℝ) P := fun j _ ↦
    integrable_trig_inner_of_hasLaw (hω j) Real.continuous_cos Real.abs_cos_le_one (x - x')
  rw [integral_const_mul, integral_finsetSum Finset.univ hint]
  simp only [integral_cos_inner_of_hasLaw (hω _) hchar, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

/-- **Independent cross-feature expectation**: for `0 < K`, if for each `j : Fin K` the frequency
vectors `ω₁ j` and `ω₂ j` are independent (`IndepFun (ω₁ j) (ω₂ j) P`) with marginal laws `μ₁` and
`μ₂` satisfying `charFun μ₁ x₁ = (k₁ x₁ : ℂ)` and `charFun μ₂ x₂ = (k₂ x₂ : ℂ)`, then the cross
random Fourier feature inner product has expectation `k₁ x₁ * k₂ x₂`. -/
theorem integral_inner_randomFourierFeature_indep_eq [IsProbabilityMeasure P] {K : ℕ}
    (hK : 0 < K) {ω₁ ω₂ : Fin K → Ω → V} (hindep : ∀ j, IndepFun (ω₁ j) (ω₂ j) P)
    {μ₁ μ₂ : Measure V} (hω₁ : ∀ j, HasLaw (ω₁ j) μ₁ P) (hω₂ : ∀ j, HasLaw (ω₂ j) μ₂ P)
    {k₁ k₂ : V → ℝ} (hchar₁ : ∀ v, charFun μ₁ v = (k₁ v : ℂ))
    (hchar₂ : ∀ v, charFun μ₂ v = (k₂ v : ℂ)) (x₁ x₂ : V) :
    ∫ θ, ⟪randomFourierFeature (fun j ↦ ω₁ j θ) x₁,
        randomFourierFeature (fun j ↦ ω₂ j θ) x₂⟫_ℝ ∂P =
      k₁ x₁ * k₂ x₂ := by
  simp_rw [inner_randomFourierFeature_eq]
  have hsin₁_int : ∀ j, Integrable (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₁ j) Real.continuous_sin Real.abs_sin_le_one x₁
  have hsin₂_int : ∀ j, Integrable (fun θ ↦ Real.sin ⟪ω₂ j θ, x₂⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₂ j) Real.continuous_sin Real.abs_sin_le_one x₂
  have hcos₁_int : ∀ j, Integrable (fun θ ↦ Real.cos ⟪ω₁ j θ, x₁⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₁ j) Real.continuous_cos Real.abs_cos_le_one x₁
  have hcos₂_int : ∀ j, Integrable (fun θ ↦ Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P := fun j ↦
    integrable_trig_inner_of_hasLaw (hω₂ j) Real.continuous_cos Real.abs_cos_le_one x₂
  have hs12 : ∀ j, Integrable (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ * Real.sin ⟪ω₂ j θ, x₂⟫_ℝ) P :=
    fun j ↦ integrable_mul_of_abs_le_one (hsin₁_int j) (hsin₂_int j)
      (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
  have hc12 : ∀ j, Integrable (fun θ ↦ Real.cos ⟪ω₁ j θ, x₁⟫_ℝ * Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P :=
    fun j ↦ integrable_mul_of_abs_le_one (hcos₁_int j) (hcos₂_int j)
      (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
  have hterm_int : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ * Real.sin ⟪ω₂ j θ, x₂⟫_ℝ +
        Real.cos ⟪ω₁ j θ, x₁⟫_ℝ * Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P :=
    fun j _ ↦ (hs12 j).add (hc12 j)
  rw [integral_const_mul, integral_finsetSum Finset.univ hterm_int]
  have hterm : ∀ j : Fin K,
      (∫ θ, Real.sin ⟪ω₁ j θ, x₁⟫_ℝ * Real.sin ⟪ω₂ j θ, x₂⟫_ℝ +
        Real.cos ⟪ω₁ j θ, x₁⟫_ℝ * Real.cos ⟪ω₂ j θ, x₂⟫_ℝ ∂P) = k₁ x₁ * k₂ x₂ := fun j ↦ by
    rw [integral_add (hs12 j) (hc12 j)]
    have hind_sin : IndepFun (fun θ ↦ Real.sin ⟪ω₁ j θ, x₁⟫_ℝ)
        (fun θ ↦ Real.sin ⟪ω₂ j θ, x₂⟫_ℝ) P :=
      (hindep j).comp
        (show Continuous (fun u : V ↦ Real.sin ⟪u, x₁⟫_ℝ) by fun_prop).measurable
        (show Continuous (fun u : V ↦ Real.sin ⟪u, x₂⟫_ℝ) by fun_prop).measurable
    have hind_cos : IndepFun (fun θ ↦ Real.cos ⟪ω₁ j θ, x₁⟫_ℝ)
        (fun θ ↦ Real.cos ⟪ω₂ j θ, x₂⟫_ℝ) P :=
      (hindep j).comp
        (show Continuous (fun u : V ↦ Real.cos ⟪u, x₁⟫_ℝ) by fun_prop).measurable
        (show Continuous (fun u : V ↦ Real.cos ⟪u, x₂⟫_ℝ) by fun_prop).measurable
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_sin
        (hsin₁_int j).aestronglyMeasurable (hsin₂_int j).aestronglyMeasurable,
      IndepFun.integral_fun_mul_eq_mul_integral hind_cos
        (hcos₁_int j).aestronglyMeasurable (hcos₂_int j).aestronglyMeasurable,
      integral_sin_inner_of_hasLaw (hω₁ j) hchar₁ x₁,
      integral_sin_inner_of_hasLaw (hω₂ j) hchar₂ x₂,
      integral_cos_inner_of_hasLaw (hω₁ j) hchar₁ x₁,
      integral_cos_inner_of_hasLaw (hω₂ j) hchar₂ x₂]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

end UnbiasedRFF

section SpectralCosineKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The shift-invariant cosine kernel induced by a spectral measure `Λ` on `E`:
`cosKernelOfMeasure Λ x y = ∫ w, Real.cos ⟪w, x - y⟫_ℝ ∂Λ`. -/
@[expose]
noncomputable def cosKernelOfMeasure (Λ : Measure E) (x y : E) : ℝ :=
  ∫ w, Real.cos ⟪w, x - y⟫_ℝ ∂Λ

/-- Unfolding identity for `ProbabilityTheory.cosKernelOfMeasure`. -/
theorem cosKernelOfMeasure_def (Λ : Measure E) (x y : E) :
    cosKernelOfMeasure Λ x y = ∫ w, Real.cos ⟪w, x - y⟫_ℝ ∂Λ :=
  rfl

/-- Symmetry of the spectral cosine kernel `ProbabilityTheory.cosKernelOfMeasure`. -/
theorem cosKernelOfMeasure_symm (Λ : Measure E) (x y : E) :
    cosKernelOfMeasure Λ x y = cosKernelOfMeasure Λ y x := by
  simp only [cosKernelOfMeasure_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [← neg_sub x y, inner_neg_right, Real.cos_neg]

/-- On the diagonal, `cosKernelOfMeasure Λ x x = 1` for every probability measure `Λ`. -/
theorem cosKernelOfMeasure_self (Λ : Measure E) [IsProbabilityMeasure Λ] (x : E) :
    cosKernelOfMeasure Λ x x = 1 := by
  simp [cosKernelOfMeasure_def]

/-- Translation invariance of the spectral cosine kernel `ProbabilityTheory.cosKernelOfMeasure`. -/
theorem cosKernelOfMeasure_translation_invariant (Λ : Measure E) (x y z : E) :
    cosKernelOfMeasure Λ (x + z) (y + z) = cosKernelOfMeasure Λ x y := by
  simp [cosKernelOfMeasure_def]

private lemma integrable_cos_inner [BorelSpace E] (Λ : Measure E) [IsFiniteMeasure Λ] (z : E) :
    Integrable (fun w : E ↦ Real.cos ⟪w, z⟫_ℝ) Λ := by
  have hcont : Continuous (fun w : E ↦ Real.cos ⟪w, z⟫_ℝ) :=
    Real.continuous_cos.comp (continuous_id.inner continuous_const)
  exact Integrable.of_bound hcont.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)

/-- On a finite-dimensional real inner-product space `V`, `cosKernelOfMeasure μ x y` equals
`(charFun μ (x - y)).re` for any finite Borel measure `μ`. -/
theorem cosKernelOfMeasure_eq_re_charFun {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsFiniteMeasure μ] (x y : V) :
    cosKernelOfMeasure μ x y = (charFun μ (x - y)).re :=
  MeasureTheory.integral_cos_inner_eq_re_charFun μ (x - y)

/-- Spectral unbiasedness of `rffKernel` for any probability space where each frequency `ω i` has
marginal law `Λ`. -/
theorem integral_rffKernel_eq_cosKernelOfMeasure [BorelSpace E] {D : ℕ} (hD : 0 < D)
    (Λ : Measure E) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Fin D → Ω → E}
    (hω : ∀ i, HasLaw (ω i) Λ P) (x y : E) :
    ∫ θ, rffKernel (fun i ↦ ω i θ) x y ∂P = cosKernelOfMeasure Λ x y := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hcont : Continuous (fun w : E ↦ Real.cos ⟪w, x - y⟫_ℝ) := by fun_prop
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      Integrable (fun θ ↦ Real.cos ⟪ω i θ, x - y⟫_ℝ) P := fun i _ ↦
    Integrable.of_bound
      (hcont.aemeasurable.comp_aemeasurable (hω i).aemeasurable).aestronglyMeasurable 1
      (ae_of_all P fun θ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  simp_rw [rffKernel_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ hterm]
  have heval : ∀ i : Fin D, ∫ θ, Real.cos ⟪ω i θ, x - y⟫_ℝ ∂P = cosKernelOfMeasure Λ x y :=
    fun i ↦ (hω i).integral_comp hcont.aestronglyMeasurable
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hDne, one_mul]

/-- Spectral unbiasedness of the empirical RFF kernel under the i.i.d. product measure
`Measure.pi (fun _ : Fin D ↦ Λ)` for any probability measure `Λ` on `E` and `0 < D`. -/
theorem integral_rffKernel_pi [BorelSpace E] {D : ℕ} (hD : 0 < D) (Λ : Measure E)
    [IsProbabilityMeasure Λ] (x y : E) :
    ∫ W : Fin D → E, rffKernel W x y ∂(Measure.pi fun _ : Fin D ↦ Λ) =
      cosKernelOfMeasure Λ x y :=
  integral_rffKernel_eq_cosKernelOfMeasure hD Λ
    (fun i ↦ (measurePreserving_eval (fun _ : Fin D ↦ Λ) i).hasLaw) x y

/-- Spectral unbiasedness of the phase-shifted cosine RFF kernel `rffCosKernel`: for `0 < D`, if
each `(W ω i, b ω i)` has marginal law `Λ × Uniform[0, 2π)`, then
`∫ ω, rffCosKernel (W ω) (b ω) x y ∂P = cosKernelOfMeasure Λ x y`. -/
theorem integral_rffCosKernel_eq_cosKernelOfMeasure [BorelSpace E] {D : ℕ} (hD : 0 < D)
    (Λ : Measure E) [IsProbabilityMeasure Λ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Fin D → E} {b : Ω → Fin D → ℝ}
    (h_law : ∀ i : Fin D, HasLaw (fun ω ↦ (W ω i, b ω i))
      (Λ.prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) P)
    (x y : E) :
    ∫ ω, rffCosKernel (W ω) (b ω) x y ∂P = cosKernelOfMeasure Λ x y := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let atom : E × ℝ → ℝ := fun p ↦
    2 * Real.cos (⟪p.1, x⟫_ℝ + p.2) * Real.cos (⟪p.1, y⟫_ℝ + p.2)
  have hatom_cont : Continuous atom := by fun_prop
  have hatom_bd : ∀ p : E × ℝ, ‖atom p‖ ≤ 2 := fun p ↦ by
    dsimp only [atom]
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.abs_cos_le_one (⟪p.1, x⟫_ℝ + p.2)
    have h2 := Real.abs_cos_le_one (⟪p.1, y⟫_ℝ + p.2)
    calc
      (2 : ℝ) * |Real.cos (⟪p.1, x⟫_ℝ + p.2) * Real.cos (⟪p.1, y⟫_ℝ + p.2)|
        = 2 * (|Real.cos (⟪p.1, x⟫_ℝ + p.2)| * |Real.cos (⟪p.1, y⟫_ℝ + p.2)|) := by
            rw [abs_mul]
      _ ≤ 2 * (1 * 1) := by gcongr
      _ = 2 := by norm_num
  have hatom_int : Integrable atom (Λ.prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) :=
    Integrable.of_bound hatom_cont.aestronglyMeasurable 2 (ae_of_all _ hatom_bd)
  have hatom_eval : ∫ p, atom p ∂(Λ.prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) =
      cosKernelOfMeasure Λ x y := by
    rw [integral_prod _ hatom_int, cosKernelOfMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [atom]
    rw [integral_two_cos_mul_cos_uniform, inner_sub_right]
  have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      Integrable (fun ω ↦ atom (W ω i, b ω i)) P := fun i _ ↦
    Integrable.of_bound
      (hatom_cont.aemeasurable.comp_aemeasurable (h_law i).aemeasurable).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ hatom_bd (W ω i, b ω i))
  have hrff_eq : ∀ ω, rffCosKernel (W ω) (b ω) x y =
      (D : ℝ)⁻¹ * ∑ i : Fin D, atom (W ω i, b ω i) := fun ω ↦ by
    rw [rffCosKernel_def, div_eq_mul_inv, mul_comm (2 : ℝ) (D : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [atom]
    ring
  simp_rw [hrff_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ hterm_int]
  have heval : ∀ i : Fin D, ∫ ω, atom (W ω i, b ω i) ∂P = cosKernelOfMeasure Λ x y := fun i ↦
    ((h_law i).integral_comp hatom_cont.aestronglyMeasurable).trans hatom_eval
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hDne, one_mul]

/-- The spectral cosine kernel `ProbabilityTheory.cosKernelOfMeasure Λ` is positive semidefinite
for every finite Borel measure `Λ` on `E`. -/
theorem posSemidef_cosKernelOfMeasure [BorelSpace E] (Λ : Measure E) [IsFiniteMeasure Λ] :
    Matrix.PosSemidef (cosKernelOfMeasure Λ) := by
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp [star_trivial, cosKernelOfMeasure_symm]
  · have hpair : ∀ i j : ι,
        Integrable (fun w : E ↦ star (c i) * Real.cos ⟪w, v i - v j⟫_ℝ * c j) Λ := fun i j ↦
      ((integrable_cos_inner Λ (v i - v j)).const_mul (c i * c j)).congr
        (ae_of_all Λ fun w ↦ by simp [star_trivial]; ring)
    have hrow : ∀ i : ι,
        Integrable (fun w : E ↦ ∑ j : ι, star (c i) * Real.cos ⟪w, v i - v j⟫_ℝ * c j) Λ :=
      fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hpair i j
    have hquad : ∑ i : ι, ∑ j : ι, star (c i) * cosKernelOfMeasure Λ (v i) (v j) * c j =
        ∫ w, ((∑ i : ι, c i * Real.cos ⟪w, v i⟫_ℝ) ^ 2 +
          (∑ i : ι, c i * Real.sin ⟪w, v i⟫_ℝ) ^ 2) ∂Λ := by
      have h2 : ∑ i : ι, ∑ j : ι, star (c i) * cosKernelOfMeasure Λ (v i) (v j) * c j =
          ∫ w, ∑ i : ι, ∑ j : ι, star (c i) * Real.cos ⟪w, v i - v j⟫_ℝ * c j ∂Λ := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hrow i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hpair i j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq : (fun w : E ↦ star (c i) * Real.cos ⟪w, v i - v j⟫_ℝ * c j) =
            fun w ↦ (c i * c j) * Real.cos ⟪w, v i - v j⟫_ℝ := by
          ext w; simp [star_trivial]; ring
        rw [heq, MeasureTheory.integral_const_mul, cosKernelOfMeasure_def]
        simp [star_trivial]; ring
      rw [h2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      have hexp :
          (∑ i : ι, c i * Real.cos ⟪w, v i⟫_ℝ) ^ 2 +
            (∑ i : ι, c i * Real.sin ⟪w, v i⟫_ℝ) ^ 2 =
          ∑ i : ι, ∑ j : ι, star (c i) * Real.cos ⟪w, v i - v j⟫_ℝ * c j := by
        simp_rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sub_right, Real.cos_sub, star_trivial]
        ring
      exact hexp.symm
    rw [hquad]
    exact MeasureTheory.integral_nonneg fun w ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Spectral second-moment Lipschitz bound for `ProbabilityTheory.cosKernelOfMeasure Λ`: whenever
the second moment `w ↦ ‖w‖ ^ 2` is integrable under a probability measure `Λ`,
`K(x, x) + K(y, y) - 2 K(x, y) ≤ ∫ w, ⟪w, x - y⟫_ℝ ^ 2 ∂Λ`. -/
theorem cosKernelOfMeasure_lipschitz_sq [BorelSpace E] (Λ : Measure E) [IsProbabilityMeasure Λ]
    (h2 : Integrable (fun w : E ↦ ‖w‖ ^ 2) Λ) (x y : E) :
    cosKernelOfMeasure Λ x x + cosKernelOfMeasure Λ y y - 2 * cosKernelOfMeasure Λ x y ≤
      ∫ w, ⟪w, x - y⟫_ℝ ^ 2 ∂Λ := by
  have hint_lhs : Integrable (fun w : E ↦ 2 - 2 * Real.cos ⟪w, x - y⟫_ℝ) Λ :=
    (integrable_const (2 : ℝ)).sub ((integrable_cos_inner Λ (x - y)).const_mul 2)
  have hint_rhs : Integrable (fun w : E ↦ ⟪w, x - y⟫_ℝ ^ 2) Λ := by
    have hcont : Continuous (fun w : E ↦ ⟪w, x - y⟫_ℝ ^ 2) :=
      (continuous_id.inner continuous_const).pow 2
    refine (h2.const_mul (‖x - y‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : ⟪w, x - y⟫_ℝ ^ 2 ≤ (‖w‖ * ‖x - y‖) ^ 2 := by
      rw [← sq_abs ⟪w, x - y⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (x - y)) 2
    calc
      ⟪w, x - y⟫_ℝ ^ 2 ≤ (‖w‖ * ‖x - y‖) ^ 2 := hsq
      _ = ‖x - y‖ ^ 2 * ‖w‖ ^ 2 := by ring
  have hlhs : cosKernelOfMeasure Λ x x + cosKernelOfMeasure Λ y y - 2 * cosKernelOfMeasure Λ x y =
      ∫ w, (2 - 2 * Real.cos ⟪w, x - y⟫_ℝ) ∂Λ := by
    rw [cosKernelOfMeasure_self, cosKernelOfMeasure_self, cosKernelOfMeasure_def,
      MeasureTheory.integral_sub (integrable_const (2 : ℝ))
        ((integrable_cos_inner Λ (x - y)).const_mul 2),
      MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
    simp only [MeasureTheory.probReal_univ, one_smul]
    ring
  rw [hlhs]
  refine MeasureTheory.integral_mono hint_lhs hint_rhs fun w ↦ ?_
  have hcos := Real.one_sub_sq_div_two_le_cos (x := ⟪w, x - y⟫_ℝ)
  linarith

end SpectralCosineKernel

/-! ### 4. Gaussian Spectral Measure and Squared-Exponential Random Features -/

section GaussianRFF

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scaled Gaussian spectral probability measure on a real inner-product space `V` with bandwidth
parameter `γ : ℝ`, defined as the pushforward of `stdGaussian V` under `q ↦ √(2 * γ) • q`. When
`V` is finite-dimensional and `γ ≥ 0`, its characteristic function is `v ↦ exp (-γ * ‖v‖ ^ 2)`. -/
@[expose]
noncomputable def gaussianSpectralMeasure (γ : ℝ) : Measure V :=
  (stdGaussian V).map (fun q : V ↦ Real.sqrt (2 * γ) • q)

omit [BorelSpace V] in
/-- Unfolding equation for `ProbabilityTheory.gaussianSpectralMeasure`. -/
lemma gaussianSpectralMeasure_def (γ : ℝ) :
    gaussianSpectralMeasure V γ = (stdGaussian V).map (fun q : V ↦ Real.sqrt (2 * γ) • q) :=
  rfl

/-- `ProbabilityTheory.gaussianSpectralMeasure V γ` is a Borel probability measure on `V` for
every `γ : ℝ`. -/
instance instIsProbabilityMeasureGaussianSpectralMeasure (γ : ℝ) :
    IsProbabilityMeasure (gaussianSpectralMeasure V γ) :=
  ⟨by rw [gaussianSpectralMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

variable {V}

/-- For `0 ≤ γ`, the characteristic function of `gaussianSpectralMeasure V γ` at `v` equals
`Complex.exp (-(γ * ‖v‖ ^ 2 : ℝ))`. -/
@[simp]
theorem charFun_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    charFun (gaussianSpectralMeasure V γ) v = Complex.exp (-(γ * ‖v‖ ^ 2 : ℝ)) := by
  rw [gaussianSpectralMeasure_def, charFun_map_smul, TauCeti.charFun_stdGaussian_sqrt_smul hγ]

/-- For `0 ≤ γ`, `∫ ω, cos ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = exp (-γ * ‖v‖ ^ 2)`. -/
@[simp]
theorem integral_cos_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    ∫ ω, Real.cos ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = Real.exp (-γ * ‖v‖ ^ 2) := by
  rw [MeasureTheory.integral_cos_inner_eq_re_charFun, charFun_gaussianSpectralMeasure hγ]
  rw [show (-(γ * ‖v‖ ^ 2 : ℝ) : ℂ) = ((-γ * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- For `0 ≤ γ`, `∫ ω, sin ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = 0`. -/
@[simp]
theorem integral_sin_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    ∫ ω, Real.sin ⟪ω, v⟫_ℝ ∂(gaussianSpectralMeasure V γ) = 0 := by
  rw [MeasureTheory.integral_sin_inner_eq_im_charFun, charFun_gaussianSpectralMeasure hγ]
  rw [show (-(γ * ‖v‖ ^ 2 : ℝ) : ℂ) = ((-γ * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_im]

/-- **Gaussian random Fourier feature unbiasedness**: for `0 < K` and `0 ≤ γ`, if each frequency
coordinate `ω j : Ω → V` has marginal law `gaussianSpectralMeasure V γ` under probability measure
`P`, then the random Fourier feature inner product is an unbiased estimator of the squared
exponential RBF kernel `x, x' ↦ exp (-γ * ‖x - x'‖ ^ 2)`. -/
theorem integral_inner_randomFourierFeature_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {ω : Fin K → Ω → V} (hω : ∀ j, HasLaw (ω j) (gaussianSpectralMeasure V γ) P)
    (x x' : V) :
    ∫ θ, ⟪randomFourierFeature (fun j ↦ ω j θ) x,
        randomFourierFeature (fun j ↦ ω j θ) x'⟫_ℝ ∂P =
      Real.exp (-γ * ‖x - x'‖ ^ 2) :=
  integral_inner_randomFourierFeature_eq hK hω (k := fun v : V ↦ Real.exp (-γ * ‖v‖ ^ 2))
    (fun v ↦ by
      rw [charFun_gaussianSpectralMeasure hγ, Complex.ofReal_exp]
      congr 1
      push_cast
      ring) x x'

/-- **Canonical product-space realization**: for every `K > 0` and `γ ≥ 0` on `V`, the product
probability measure `(gaussianSpectralMeasure V γ)` on `Fin K → V` yields an independent family
of frequency projections whose random Fourier feature inner product has exact expectation
`exp (-γ * ‖x - x'‖ ^ 2)`. -/
theorem exists_product_randomFourierFeature_gaussian {K : ℕ} (hK : 0 < K) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∃ (P : Measure (Fin K → V)), IsProbabilityMeasure P ∧
      iIndepFun (fun (j : Fin K) (θ : Fin K → V) ↦ θ j) P ∧
      ∀ x x' : V,
        (∫ θ : Fin K → V,
          ⟪randomFourierFeature θ x, randomFourierFeature θ x'⟫_ℝ ∂P) =
          Real.exp (-γ * ‖x - x'‖ ^ 2) := by
  let P : Measure (Fin K → V) := Measure.pi fun _ : Fin K ↦ gaussianSpectralMeasure V γ
  have hP : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun (fun (j : Fin K) (θ : Fin K → V) ↦ θ j) P :=
    iIndepFun_pi (X := fun _ ↦ (id : V → V)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ j : Fin K, HasLaw (fun θ : Fin K → V ↦ θ j) (gaussianSpectralMeasure V γ) P :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  exact ⟨P, hP, hind, fun x x' ↦ integral_inner_randomFourierFeature_gaussian hK hγ hlaw x x'⟩

/-- **Bandwidth parameter sharpness**: with spectral covariance `2 * γ` at `γ = 2` on `ℝ`
and `x = 1, x' = 0`, the exact RBF kernel value `exp (-2 * ‖1 - 0‖ ^ 2)` differs from the inverted
exponent `exp (-2⁻¹ * ‖1 - 0‖ ^ 2)`. -/
theorem exp_neg_two_ne_exp_neg_half :
    Real.exp (-(2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2) ≠
      Real.exp (-(2 : ℝ)⁻¹ * ‖(1 : ℝ) - 0‖ ^ 2) := by
  simp only [sub_zero, norm_one, one_pow, mul_one, ne_eq, Real.exp_eq_exp]
  norm_num

end GaussianRFF

end ProbabilityTheory
