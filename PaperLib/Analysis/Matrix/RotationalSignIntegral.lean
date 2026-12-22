/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.EuclideanDomain

/-!
# Rotational Integral Representation of the Matrix Sign Function

For a complex square matrix $N \in M_m(\mathbb{C})$ whose spectrum is disjoint from the imaginary
axis $i\mathbb{R}$, the Roberts–Barnett–Lothe rotational integral
$$S(N) = \frac{1}{\pi} \int_0^\pi
  \bigl((\cos\theta)\,I + i(\sin\theta)\,N\bigr)^{-1}
  \bigl((\cos\theta)\,N + i(\sin\theta)\,I\bigr)\,d\theta$$
computes the holomorphic matrix sign function $S(N) = P_+ - P_-$, where $P_+$ and $P_-$ are the
spectral projectors of $N$ onto the open right and left half-planes $\{z \in \mathbb{C} :
\mathrm{Re}\,z > 0\}$ and $\{z \in \mathbb{C} : \mathrm{Re}\,z < 0\}$ (Barnett and Lothe 1973;
Roberts 1980; Fu and Mielke 2002). Unlike contour integrals, the integration domain $[0, \pi]$ is
fixed and independent of spectral bounds, making $S(N)$ central to Stroh elastodynamics, Riccati
subspace iteration, and spectral dichotomy projections. All results in this module are proved
under standard Lean axioms.

## Main declarations

- `Matrix.rotationalResolvent`, `Matrix.rotationalResolvent_def`,
  `Matrix.rotationalResolvent_zero`, `Matrix.rotationalResolvent_pi`,
  `Matrix.rotationalResolvent_one`, `Matrix.rotationalResolvent_neg_one`,
  `Matrix.rotationalResolvent_sub_pi`, `Matrix.commute_rotationalResolvent`: angular integrand
  $(\cos\theta\,I + i\sin\theta\,N)^{-1}(\cos\theta\,N + i\sin\theta\,I)$ and its reflection and
  commutation identities.
- `Matrix.rotationalSignIntegral`, `Matrix.rotationalSignIntegral_def`,
  `Matrix.rotationalSignIntegral_one`, `Matrix.rotationalSignIntegral_neg_one`,
  `Matrix.rotationalSignIntegral_neg`: the rotational matrix sign integral
  $\pi^{-1} \int_0^\pi R(N, \theta)\,d\theta$ and its oddness $S(-E) = -S(E)$.
- `Matrix.isUnit_cos_add_I_sin_smul_of_re_ne_zero`,
  `Matrix.continuous_rotationalResolvent_of_re_ne_zero`,
  `Matrix.intervalIntegrable_rotationalResolvent_of_re_ne_zero`,
  `Matrix.rotationalSignIntegral_apply_of_re_ne_zero`,
  `Matrix.rotationalSignIntegral_eq_one_of_re_pos`,
  `Matrix.rotationalSignIntegral_eq_neg_one_of_re_neg`: global angular invertibility off the
  imaginary axis, entrywise integral representation, and linear-homotopy evaluation $S(E) = \pm I$
  on matrices with spectrum in the open right or left half-plane.
- `Matrix.rotationalResolvent_mul_intertwine`, `Matrix.rotationalSignIntegral_mul_intertwine`,
  `Matrix.rotationalSignIntegral_mul_self`, `Matrix.rotationalSignIntegral_sq_eq_one`,
  `Matrix.isUnit_rotationalSignIntegral`, `Matrix.inv_rotationalSignIntegral`,
  `Matrix.commute_rotationalSignIntegral`: intertwining functoriality, hyperbolic Bézout–Cayley–
  Hamilton spectral splitting $S(N) = P_+ - P_-$, involution $S(N)^2 = I$, and commutativity with
  $N$.
- `Matrix.rotationalSignIntegral_mul_eq_of_re_pos`,
  `Matrix.rotationalSignIntegral_mul_eq_neg_of_re_neg`,
  `Matrix.re_pos_of_rotationalSignIntegral_mul_eq`,
  `Matrix.rotationalSignIntegral_mul_eq_iff_re_pos`,
  `Matrix.re_pos_of_rotationalSignIntegral_mul_eq_of_mul_eq_one`,
  `Matrix.rotationalSignIntegral_mul_eq_iff_re_pos_of_mul_eq_one`: right-half-plane spectral
  characterizations for intertwined invariant frames $N V = V E$.
- `Matrix.rotationalSignNonNormalFin2`, `Matrix.rotationalSignImagAxisFin2`: explicit non-normal
  $2 \times 2$ witness with non-diagonal sign matrix $\neq \pm I$ and imaginary-axis singularity
  sharpness witness at $\theta = \pi / 4$.

## References

* Marius Apetrii, Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff,
  *Propagation of Love waves in linear elastic isotropic Cosserat materials*, arXiv:2505.11103
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Rotational Resolvent and Rotational Matrix Sign Integral -/

section Definitions

private lemma real_smul_eq_complex_smul {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma inv_neg_matrix (A : Matrix m m ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv A hA])
  · have hA0 : A.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hA
    have hneg0 : (-A).det = 0 := by rw [Matrix.det_neg, hA0, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit A (by simp [hA0]),
      Matrix.nonsing_inv_apply_not_isUnit (-A) (by simp [hneg0]), neg_zero]

private lemma inv_eq_ringInverse (A : Matrix m m ℂ) : A⁻¹ = Ring.inverse A := by
  by_cases hA : IsUnit A
  · obtain ⟨u, rfl⟩ := hA
    rw [Ring.inverse_unit]
    exact Matrix.inv_eq_right_inv u.mul_inv
  · have hdet : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    rw [Ring.inverse_non_unit _ hA, Matrix.nonsing_inv_apply_not_isUnit A hdet]

private lemma cos_add_I_sin_ne_zero (θ : ℝ) :
    (Real.cos θ : ℂ) + Complex.I * Real.sin θ ≠ 0 := by
  intro h
  have hre : Real.cos θ = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at this
    exact this
  have him : Real.sin θ = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at this
    exact this
  have hsq := Real.cos_sq_add_sin_sq θ
  rw [hre, him] at hsq
  norm_num at hsq

/-- The angular integrand
$(\cos\theta\,I + i\sin\theta\,N)^{-1}(\cos\theta\,N + i\sin\theta\,I)$ of the rotational matrix
sign representation for $N \in M_m(\mathbb{C})$ at angle $\theta \in \mathbb{R}$. -/
def rotationalResolvent (N : Matrix m m ℂ) (θ : ℝ) : Matrix m m ℂ :=
  (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N)⁻¹ *
    (Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ))

/-- Definitional expansion of `Matrix.rotationalResolvent`. -/
theorem rotationalResolvent_def (N : Matrix m m ℂ) (θ : ℝ) :
    rotationalResolvent N θ =
      (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N)⁻¹ *
        (Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ)) := by
  rfl

/-- At $\theta = 0$, the rotational resolvent evaluates to $N$. -/
@[simp, grind =]
theorem rotationalResolvent_zero (N : Matrix m m ℂ) :
    rotationalResolvent N 0 = N := by
  simp [rotationalResolvent_def]

/-- At $\theta = \pi$, the rotational resolvent evaluates to $N$. -/
@[simp, grind =]
theorem rotationalResolvent_pi (N : Matrix m m ℂ) :
    rotationalResolvent N Real.pi = N := by
  rw [rotationalResolvent_def]
  simp [Real.cos_pi, Real.sin_pi, inv_neg_matrix]

/-- The rotational resolvent of the identity matrix is identically $I$ for every angle $\theta$. -/
@[simp, grind =]
theorem rotationalResolvent_one (θ : ℝ) :
    rotationalResolvent (1 : Matrix m m ℂ) θ = 1 := by
  rw [rotationalResolvent_def, real_smul_eq_complex_smul, ← add_smul]
  set z : ℂ := (Real.cos θ : ℂ) + Complex.I * Real.sin θ
  have hz : z ≠ 0 := cos_add_I_sin_ne_zero θ
  have hinv : (z • (1 : Matrix m m ℂ))⁻¹ = z⁻¹ • (1 : Matrix m m ℂ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, mul_one])
  rw [hinv, smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul, Matrix.mul_one]

/-- Supplemental-angle reflection identity $R(E, \pi - \theta) = -R(-E, \theta)$ for the
rotational resolvent. -/
theorem rotationalResolvent_sub_pi (E : Matrix m m ℂ) (θ : ℝ) :
    rotationalResolvent E (Real.pi - θ) = -rotationalResolvent (-E) θ := by
  rw [rotationalResolvent_def, rotationalResolvent_def, Real.cos_pi_sub, Real.sin_pi_sub]
  have h1 : (-Real.cos θ) • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • E =
      -(Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • (-E)) := by
    rw [neg_smul, smul_neg, neg_add_rev, neg_neg, add_comm]
  have h2 : (-Real.cos θ) • E + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ) =
      Real.cos θ • (-E) + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ) := by
    rw [neg_smul, smul_neg]
  rw [h1, h2, inv_neg_matrix, Matrix.neg_mul]

/-- The rotational resolvent of $-I$ is identically $-I$ for every angle $\theta$. -/
@[simp, grind =]
theorem rotationalResolvent_neg_one (θ : ℝ) :
    rotationalResolvent (-1 : Matrix m m ℂ) θ = -1 := by
  have h := rotationalResolvent_sub_pi (1 : Matrix m m ℂ) θ
  rw [rotationalResolvent_one] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma commute_inv_left_of_isUnit {A X : Matrix m m ℂ} (hA : IsUnit A)
    (hcomm : Commute A X) : Commute A⁻¹ X := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  change A⁻¹ * X = X * A⁻¹
  calc
    A⁻¹ * X = A⁻¹ * (X * A) * A⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
    _ = A⁻¹ * (A * X) * A⁻¹ := by rw [hcomm.eq]
    _ = X * A⁻¹ := by
      rw [← Matrix.mul_assoc A⁻¹ A X, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

private lemma commute_poly_one {E : Matrix m m ℂ} (α₁ β₁ α₂ β₂ : ℂ) :
    Commute (α₁ • (1 : Matrix m m ℂ) + β₁ • E) (α₂ • (1 : Matrix m m ℂ) + β₂ • E) := by
  change (α₁ • (1 : Matrix m m ℂ) + β₁ • E) * (α₂ • (1 : Matrix m m ℂ) + β₂ • E) =
    (α₂ • (1 : Matrix m m ℂ) + β₂ • E) * (α₁ • (1 : Matrix m m ℂ) + β₁ • E)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Whenever $\cos\theta\,I + i\sin\theta\,N$ is invertible, the rotational resolvent commutes
with $N$. -/
theorem commute_rotationalResolvent (N : Matrix m m ℂ) (θ : ℝ)
    (hunit : IsUnit (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N)) :
    Commute (rotationalResolvent N θ) N := by
  rw [rotationalResolvent_def]
  have hN1 : N = (0 : ℂ) • (1 : Matrix m m ℂ) + (1 : ℂ) • N := by simp
  have hA : Commute (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N) N := by
    rw [real_smul_eq_complex_smul]; conv_rhs => rw [hN1]
    exact commute_poly_one _ _ _ _
  have hB : Commute (Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ)) N := by
    rw [real_smul_eq_complex_smul, add_comm]; conv_rhs => rw [hN1]
    exact commute_poly_one _ _ _ _
  exact (commute_inv_left_of_isUnit hunit hA).mul_left hB

/-- The Roberts–Barnett–Lothe rotational matrix sign integral
$$S(N) = \frac{1}{\pi} \int_0^\pi
  (\cos\theta\,I + i\sin\theta\,N)^{-1}(\cos\theta\,N + i\sin\theta\,I)\,d\theta$$
on $M_m(\mathbb{C})$. -/
def rotationalSignIntegral (N : Matrix m m ℂ) : Matrix m m ℂ :=
  (Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..Real.pi, rotationalResolvent N θ

/-- Definitional expansion of `Matrix.rotationalSignIntegral`. -/
theorem rotationalSignIntegral_def (N : Matrix m m ℂ) :
    rotationalSignIntegral N =
      (Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..Real.pi, rotationalResolvent N θ := by
  rfl

/-- The rotational matrix sign integral of the identity matrix is $I$. -/
@[simp, grind =]
theorem rotationalSignIntegral_one :
    rotationalSignIntegral (1 : Matrix m m ℂ) = 1 := by
  rw [rotationalSignIntegral_def]; simp [Real.pi_ne_zero]

/-- Oddness of the rotational matrix sign integral: $S(-E) = -S(E)$ for every matrix $E$. -/
@[simp, grind =]
theorem rotationalSignIntegral_neg (E : Matrix m m ℂ) :
    rotationalSignIntegral (-E) = -rotationalSignIntegral E := by
  rw [rotationalSignIntegral_def, rotationalSignIntegral_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ rotationalResolvent (-E) θ) Real.pi (a := (0 : ℝ)) (b := Real.pi)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  have hcongr : (fun θ ↦ rotationalResolvent (-E) (Real.pi - θ)) =
      fun θ ↦ -rotationalResolvent E θ := by
    funext θ; simpa using rotationalResolvent_sub_pi (-E) θ
  rw [hcongr, intervalIntegral.integral_neg, smul_neg]

/-- The rotational matrix sign integral of $-I$ is $-I$. -/
theorem rotationalSignIntegral_neg_one :
    rotationalSignIntegral (-1 : Matrix m m ℂ) = -1 := by
  rw [rotationalSignIntegral_neg, rotationalSignIntegral_one]

end Definitions

/-! ### 2. Imaginary-Axis Regularity and Half-Plane Sign Evaluation -/

section HalfPlane

open scoped Interval

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma mem_spectrum_of_mulVec_eq_smul {M : Matrix m m ℂ} {μ : ℂ} {v : m → ℂ}
    (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]⟩

private lemma exists_eigenvector_of_mem_spectrum {M : Matrix m m ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : m → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv, hsub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  exact ⟨v, hv, hsub.symm⟩

/-- If no eigenvalue of $N \in M_m(\mathbb{C})$ lies on the imaginary axis $i\mathbb{R}$, then
$\cos\theta\,I + i\sin\theta\,N$ is invertible for every angle $\theta \in \mathbb{R}$. -/
theorem isUnit_cos_add_I_sin_smul_of_re_ne_zero {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) (θ : ℝ) :
    IsUnit (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.add_mulVec, real_smul_eq_complex_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec] at hAv
  by_cases hsin : Real.sin θ = 0
  · rw [hsin, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, smul_eq_zero] at hAv
    rcases hAv with hcos | hv0
    · have hsq := Real.cos_sq_add_sin_sq θ
      rw [Complex.ofReal_eq_zero.mp hcos, hsin] at hsq; norm_num at hsq
    · exact hv hv0
  · have hIsin : Complex.I * (Real.sin θ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin)
    set μ : ℂ := Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)
    have hNv : N *ᵥ v = μ • v := by
      apply smul_right_injective (M := m → ℂ) hIsin
      dsimp only; rw [smul_smul]
      have hmul : (Complex.I * (Real.sin θ : ℂ)) * μ = -(Real.cos θ : ℂ) := by
        simp only [μ, Complex.ofReal_div]
        calc
          Complex.I * (Real.sin θ : ℂ) * (Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)))
            = (Complex.I * Complex.I) *
                ((Real.sin θ : ℂ) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ))) := by ring
          _ = -(Real.cos θ : ℂ) := by
              rw [Complex.I_mul_I, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsin),
                neg_one_mul]
      rw [hmul, neg_smul]; exact eq_neg_of_add_eq_zero_right hAv
    have hμ_re : μ.re = 0 := by
      simp only [μ, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero]
    exact hN μ (mem_spectrum_of_mulVec_eq_smul hv hNv) hμ_re

private lemma continuousAt_matrix_inv_of_isUnit {X : Type*} [TopologicalSpace X]
    {A : X → Matrix m m ℂ} {x : X} (hA : ContinuousAt A x) (hunit : IsUnit (A x)) :
    ContinuousAt (fun y ↦ (A y)⁻¹) x := by
  obtain ⟨u, hu⟩ := hunit
  have hfun : (fun y ↦ (A y)⁻¹) = Ring.inverse ∘ A := funext fun y ↦ inv_eq_ringInverse (A y)
  rw [hfun]
  have hinv : ContinuousAt (@Ring.inverse (Matrix m m ℂ) _) (A x) := by
    rw [← hu]; exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  exact hinv.comp hA

private lemma hasDerivAt_matrix_inv_of_isUnit {A : ℝ → Matrix m m ℂ} {A' : Matrix m m ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hunit : IsUnit (A t)) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) t := by
  obtain ⟨u, hu⟩ := hunit
  have hfun : (fun s ↦ (A s)⁻¹) = Ring.inverse ∘ A := funext fun s ↦ inv_eq_ringInverse (A s)
  rw [hfun]
  have hfderiv : HasFDerivAt (@Ring.inverse (Matrix m m ℂ) _)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix m m ℂ) ↑u⁻¹ ↑u⁻¹) (A t) := by
    rw [← hu]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hu_inv : (↑u⁻¹ : Matrix m m ℂ) = (A t)⁻¹ := by
    rw [← hu, inv_eq_ringInverse, Ring.inverse_unit]
  refine (hfderiv.comp_hasDerivAt t hA).congr_deriv ?_
  simp [ContinuousLinearMap.mulLeftRight_apply, hu_inv, Matrix.mul_assoc]

/-- When $N$ has no eigenvalues on the imaginary axis, $\theta \mapsto R(N, \theta)$ is continuous
on all of $\mathbb{R}$. -/
theorem continuous_rotationalResolvent_of_re_ne_zero {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    Continuous (rotationalResolvent N) := by
  have hA : Continuous (fun θ : ℝ ↦
      Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N) :=
    (Real.continuous_cos.smul continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
        continuous_const)
  have hB : Continuous (fun θ : ℝ ↦
      Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ)) :=
    (Real.continuous_cos.smul continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
        continuous_const)
  have hAinv : Continuous (fun θ : ℝ ↦
      (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N)⁻¹) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      continuousAt_matrix_inv_of_isUnit hA.continuousAt
        (isUnit_cos_add_I_sin_smul_of_re_ne_zero hN θ)
  exact hAinv.mul hB

/-- When $N$ has no eigenvalues on the imaginary axis, $\theta \mapsto R(N, \theta)$ is interval
integrable on $[a, b]$ for all $a, b \in \mathbb{R}$. -/
theorem intervalIntegrable_rotationalResolvent_of_re_ne_zero {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) (a b : ℝ) :
    IntervalIntegrable (rotationalResolvent N) volume a b :=
  (continuous_rotationalResolvent_of_re_ne_zero hN).intervalIntegrable a b

private def entryCLM (i j : m) : Matrix m m ℂ →L[ℝ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

/-- Entrywise representation of `Matrix.rotationalSignIntegral` when the spectrum of $N$ avoids
the imaginary axis. -/
theorem rotationalSignIntegral_apply_of_re_ne_zero {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) (i j : m) :
    rotationalSignIntegral N i j =
      (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, rotationalResolvent N θ i j := by
  rw [rotationalSignIntegral_def, Matrix.smul_apply, Complex.real_smul]
  congr 1
  exact ((entryCLM i j).intervalIntegral_comp_comm
    (intervalIntegrable_rotationalResolvent_of_re_ne_zero hN 0 Real.pi)).symm

private def linearHomotopy (E : Matrix m m ℂ) (s : ℝ) : Matrix m m ℂ :=
  (1 - s) • (1 : Matrix m m ℂ) + s • E

private lemma re_pos_of_mem_spectrum_linearHomotopy {E : Matrix m m ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ ν ∈ spectrum ℂ (linearHomotopy E s), 0 < ν.re := by
  intro ν hν
  obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum hν
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp only [linearHomotopy, sub_zero, one_smul, zero_smul, add_zero, Matrix.one_mulVec] at hEv
    have hν1 : (1 : ℂ) = ν := smul_left_injective ℂ hv (by simpa using hEv)
    rw [← hν1]; simp
  · have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    set μ : ℂ := (ν - ((1 - s : ℝ) : ℂ)) / (s : ℂ)
    have hμv : E *ᵥ v = μ • v := by
      apply smul_right_injective (M := m → ℂ) hs_ne
      dsimp only; rw [smul_smul, mul_div_cancel₀ _ hs_ne, sub_smul]
      rw [linearHomotopy, Matrix.add_mulVec, real_smul_eq_complex_smul,
        real_smul_eq_complex_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec] at hEv
      exact eq_sub_of_add_eq' hEv
    have hμ_re : 0 < μ.re := hE μ (mem_spectrum_of_mulVec_eq_smul hv hμv)
    have hν_eq : ν = ((1 - s : ℝ) : ℂ) + (s : ℂ) * μ := by
      simp only [μ, mul_div_cancel₀ _ hs_ne, add_sub_cancel]
    rw [hν_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    nlinarith

private lemma hasDerivAt_homotopy_s {E : Matrix m m ℂ} (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    let A := Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • linearHomotopy E s
    HasDerivAt (fun t : ℝ ↦ rotationalResolvent (linearHomotopy E t) θ)
      (A⁻¹ * A⁻¹ * (E - 1)) s := by
  intro A
  have hunit : IsUnit A :=
    isUnit_cos_add_I_sin_smul_of_re_ne_zero
      (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE hs ν hν).ne') θ
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hEs : HasDerivAt (linearHomotopy E) (E - 1) s := by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const (1 : Matrix m m ℂ)
    have h2 := (hasDerivAt_id s).smul_const E
    refine (h1.add h2).congr_deriv ?_
    simp [sub_eq_add_neg, add_comm]
  have hA_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.cos θ • (1 : Matrix m m ℂ) +
        (Complex.I * Real.sin θ) • linearHomotopy E t)
      ((Complex.I * Real.sin θ) • (E - 1)) s :=
    (hEs.const_smul (Complex.I * Real.sin θ)).const_add (Real.cos θ • (1 : Matrix m m ℂ))
  have hB_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.cos θ • linearHomotopy E t +
        (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ))
      (Real.cos θ • (E - 1)) s :=
    (hEs.const_smul (Real.cos θ)).add_const ((Complex.I * Real.sin θ) • (1 : Matrix m m ℂ))
  have hprod := (hasDerivAt_matrix_inv_of_isUnit hA_deriv hunit).mul hB_deriv
  refine hprod.congr_deriv ?_
  set B := Real.cos θ • linearHomotopy E s + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ)
  have hAE_comm : Commute A (E - 1) := by
    have hlin : A = ((Real.cos θ : ℂ) + (Complex.I * Real.sin θ) * (1 - s : ℝ)) • 1 +
        ((Complex.I * Real.sin θ) * (s : ℂ)) • E := by
      simp only [A, linearHomotopy, real_smul_eq_complex_smul, smul_add, smul_smul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hE1 : E - 1 = (-1 : ℂ) • (1 : Matrix m m ℂ) + (1 : ℂ) • E := by
      ext i j; simp [sub_eq_add_neg, add_comm]
    rw [hlin, hE1]; exact commute_poly_one _ _ _ _
  have hAinv_E1 : A⁻¹ * (E - 1) = (E - 1) * A⁻¹ := (commute_inv_left_of_isUnit hunit hAE_comm).eq
  have hB_E1 : B * (E - 1) = (E - 1) * B := by
    have hlin : B = ((Real.cos θ : ℂ) * (1 - s : ℝ) + Complex.I * Real.sin θ) • 1 +
        ((Real.cos θ : ℂ) * (s : ℂ)) • E := by
      simp only [B, linearHomotopy, real_smul_eq_complex_smul, smul_add, smul_smul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hE1 : E - 1 = (-1 : ℂ) • (1 : Matrix m m ℂ) + (1 : ℂ) • E := by
      ext i j; simp [sub_eq_add_neg, add_comm]
    rw [hlin, hE1]; exact (commute_poly_one _ _ _ _).eq
  have htrig : -((Complex.I * Real.sin θ) • B) + (Real.cos θ : ℂ) • A = (1 : Matrix m m ℂ) := by
    simp only [A, B, real_smul_eq_complex_smul, smul_add, smul_smul]
    ext i j
    set eij : ℂ := (1 : Matrix m m ℂ) i j
    set lij : ℂ := linearHomotopy E s i j
    change -((Complex.I * ↑(Real.sin θ) * ↑(Real.cos θ)) * lij +
        (Complex.I * ↑(Real.sin θ) * (Complex.I * ↑(Real.sin θ))) * eij) +
      ((↑(Real.cos θ) * ↑(Real.cos θ)) * eij +
        (↑(Real.cos θ) * (Complex.I * ↑(Real.sin θ))) * lij) = eij
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    linear_combination Complex.I_sq * (-(Real.sin θ : ℂ) ^ 2 * eij) + hcs * eij
  rw [real_smul_eq_complex_smul (Real.cos θ) (E - 1)]
  set cI : ℂ := Complex.I * ↑(Real.sin θ)
  set cR : ℂ := ↑(Real.cos θ)
  set D : Matrix m m ℂ := E - 1
  have hterm1 : (-A⁻¹ * (cI • D) * A⁻¹) * B = A⁻¹ * A⁻¹ * (-(cI • B)) * D := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, smul_mul_assoc,
      smul_mul_assoc, Matrix.mul_assoc A⁻¹ D A⁻¹, ← hAinv_E1,
      ← Matrix.mul_assoc A⁻¹ A⁻¹ D, Matrix.mul_assoc (A⁻¹ * A⁻¹) D B,
      ← hB_E1, ← Matrix.mul_assoc (A⁻¹ * A⁻¹) B D,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, smul_mul_assoc]
  have hterm2 : A⁻¹ * (cR • D) = A⁻¹ * A⁻¹ * (cR • A) * D := by
    calc
      A⁻¹ * (cR • D) = (A⁻¹ * A⁻¹ * A) * (cR • D) := by
        rw [Matrix.mul_assoc A⁻¹ A⁻¹ A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]
      _ = A⁻¹ * A⁻¹ * (cR • (A * D)) := by
        rw [Matrix.mul_assoc (A⁻¹ * A⁻¹) A, Matrix.mul_smul]
      _ = A⁻¹ * A⁻¹ * (cR • (D * A)) := by rw [hAE_comm.eq]
      _ = A⁻¹ * A⁻¹ * (cR • A) * D := by
        rw [hAE_comm.symm.eq, ← smul_mul_assoc, Matrix.mul_assoc (A⁻¹ * A⁻¹)]
  rw [hterm1, hterm2, ← add_mul, ← Matrix.mul_add, htrig, Matrix.mul_one]

private lemma hasDerivAt_homotopy_theta {E : Matrix m m ℂ} (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    let A := fun τ : ℝ ↦
      Real.cos τ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin τ) • linearHomotopy E s
    HasDerivAt (fun τ : ℝ ↦ Real.sin τ • ((A τ)⁻¹ * (E - 1)))
      ((A θ)⁻¹ * (A θ)⁻¹ * (E - 1)) θ := by
  intro A
  have hunit : IsUnit (A θ) :=
    isUnit_cos_add_I_sin_smul_of_re_ne_zero
      (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE hs ν hν).ne') θ
  have hdet : IsUnit (A θ).det := (Matrix.isUnit_iff_isUnit_det (A θ)).mp hunit
  set A' := (-Real.sin θ) • (1 : Matrix m m ℂ) +
    (Complex.I * (Real.cos θ : ℂ)) • linearHomotopy E s
  have hIsin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (Real.sin τ : ℂ))
      (Complex.I * (Real.cos θ : ℂ)) θ := by
    simpa using ((Real.hasDerivAt_sin θ).ofReal_comp).const_mul Complex.I
  have hA_deriv : HasDerivAt A A' θ :=
    ((Real.hasDerivAt_cos θ).smul_const (1 : Matrix m m ℂ)).add
      (hIsin.smul_const (linearHomotopy E s))
  set D : Matrix m m ℂ := E - 1
  have hinvD : HasDerivAt (fun τ : ℝ ↦ (A τ)⁻¹ * D)
      ((-(A θ)⁻¹ * A' * (A θ)⁻¹) * D) θ :=
    (hasDerivAt_matrix_inv_of_isUnit hA_deriv hunit).mul_const D
  have hprod := (Real.hasDerivAt_sin θ).smul hinvD
  refine hprod.congr_deriv ?_
  have hAA'_comm : Commute (A θ) A' := by
    simp only [A, A', real_smul_eq_complex_smul]
    exact commute_poly_one _ _ _ _
  have hAinv_A' : A' * (A θ)⁻¹ = (A θ)⁻¹ * A' :=
    (commute_inv_left_of_isUnit hunit hAA'_comm).eq.symm
  have htrig : (Real.cos θ : ℂ) • A θ - (Real.sin θ : ℂ) • A' = (1 : Matrix m m ℂ) := by
    simp only [A, A', real_smul_eq_complex_smul, smul_add, smul_smul, Complex.ofReal_neg]
    ext i j
    set eij : ℂ := (1 : Matrix m m ℂ) i j
    set lij : ℂ := linearHomotopy E s i j
    change ((↑(Real.cos θ) * ↑(Real.cos θ)) * eij +
        (↑(Real.cos θ) * (Complex.I * ↑(Real.sin θ))) * lij) -
      ((↑(Real.sin θ) * -↑(Real.sin θ)) * eij +
        (↑(Real.sin θ) * (Complex.I * ↑(Real.cos θ))) * lij) = eij
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    linear_combination hcs * eij
  rw [real_smul_eq_complex_smul (Real.sin θ), real_smul_eq_complex_smul (Real.cos θ), add_comm]
  set cS : ℂ := ↑(Real.sin θ)
  set cC : ℂ := ↑(Real.cos θ)
  have hterm1 : cC • ((A θ)⁻¹ * D) = (A θ)⁻¹ * (A θ)⁻¹ * (cC • A θ) * D := by
    calc
      cC • ((A θ)⁻¹ * D) = ((A θ)⁻¹ * (A θ)⁻¹ * A θ) * (cC • D) := by
        rw [Matrix.mul_assoc (A θ)⁻¹ (A θ)⁻¹ (A θ), Matrix.nonsing_inv_mul (A θ) hdet,
          Matrix.mul_one, Matrix.mul_smul]
      _ = (A θ)⁻¹ * (A θ)⁻¹ * (cC • A θ) * D := by
        rw [Matrix.mul_assoc ((A θ)⁻¹ * (A θ)⁻¹) (A θ), Matrix.mul_smul, ← smul_mul_assoc,
          Matrix.mul_assoc ((A θ)⁻¹ * (A θ)⁻¹)]
  have hterm2 : cS • ((-(A θ)⁻¹ * A' * (A θ)⁻¹) * D) =
      -((A θ)⁻¹ * (A θ)⁻¹ * (cS • A') * D) := by
    calc
      cS • ((-(A θ)⁻¹ * A' * (A θ)⁻¹) * D)
        = -(cS • (((A θ)⁻¹ * (A' * (A θ)⁻¹)) * D)) := by
            rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, smul_neg,
              Matrix.mul_assoc (A θ)⁻¹ A' (A θ)⁻¹]
      _ = -(cS • (((A θ)⁻¹ * (A θ)⁻¹ * A') * D)) := by
            rw [hAinv_A', Matrix.mul_assoc (A θ)⁻¹ (A θ)⁻¹ A']
      _ = -((A θ)⁻¹ * (A θ)⁻¹ * (cS • A') * D) := by
            rw [← smul_mul_assoc, ← Matrix.mul_smul, Matrix.mul_assoc ((A θ)⁻¹ * (A θ)⁻¹)]
  rw [hterm1, hterm2, ← sub_eq_add_neg, ← sub_mul, ← Matrix.mul_sub, htrig, Matrix.mul_one]

private def homotopyDenom (E : Matrix m m ℂ) (s θ : ℝ) : Matrix m m ℂ :=
  Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • linearHomotopy E s

private def homotopyResolvent (E : Matrix m m ℂ) (s θ : ℝ) : Matrix m m ℂ :=
  rotationalResolvent (linearHomotopy E s) θ

private def homotopyDeriv (E : Matrix m m ℂ) (s θ : ℝ) : Matrix m m ℂ :=
  (homotopyDenom E s θ)⁻¹ * (homotopyDenom E s θ)⁻¹ * (E - 1)

private def homotopyIntegral (E : Matrix m m ℂ) (s : ℝ) : Matrix m m ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, homotopyResolvent E s θ

/-- **Half-plane rotational sign evaluation (right half-plane)**: if every eigenvalue of
$E \in M_m(\mathbb{C})$ has strictly positive real part, then $S(E) = I$. -/
theorem rotationalSignIntegral_eq_one_of_re_pos {E : Matrix m m ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) :
    rotationalSignIntegral E = 1 := by
  have hEs_cont : Continuous (linearHomotopy E) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hA_cont : Continuous (homotopyDenom E).uncurry :=
    ((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp continuous_snd))).smul (hEs_cont.comp continuous_fst))
  have hB_cont : Continuous (fun p : ℝ × ℝ ↦
      Real.cos p.2 • linearHomotopy E p.1 + (Complex.I * Real.sin p.2) • (1 : Matrix m m ℂ)) :=
    ((Real.continuous_cos.comp continuous_snd).smul (hEs_cont.comp continuous_fst)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp continuous_snd))).smul continuous_const)
  have hAinv_sub : Continuous (fun q : Icc (0 : ℝ) 1 × ℝ ↦ (homotopyDenom E q.1.val q.2)⁻¹) :=
    continuous_iff_continuousAt.mpr fun q ↦
      continuousAt_matrix_inv_of_isUnit
        (hA_cont.comp (continuous_subtypeVal.prodMap continuous_id)).continuousAt
        (isUnit_cos_add_I_sin_smul_of_re_ne_zero
          (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE q.1.property ν hν).ne') q.2)
  have hF_sub : Continuous
      (Function.uncurry fun (q : Icc (0 : ℝ) 1) (θ : ℝ) ↦ homotopyResolvent E q.val θ) :=
    hAinv_sub.mul (hB_cont.comp (continuous_subtypeVal.prodMap continuous_id))
  have hΦ_contOn : ContinuousOn (homotopyIntegral E) (Icc 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_sub 0 Real.pi)
  have hΦ_deriv : ∀ s₀ ∈ Ioo (0 : ℝ) 1, HasDerivAt (homotopyIntegral E) 0 s₀ := by
    intro s₀ hs₀
    set u : Set ℝ := Icc (s₀ / 2) ((s₀ + 1) / 2)
    have hu_sub : u ⊆ Icc 0 1 := fun x hx ↦
      ⟨by linarith [hs₀.1, hx.1], by linarith [hs₀.2, hx.2]⟩
    have hu_nhds : u ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith [hs₀.1]) (by linarith [hs₀.2])
    have hK_compact : IsCompact (u ×ˢ Icc (0 : ℝ) Real.pi) := isCompact_Icc.prod isCompact_Icc
    have hF'_contOn : ContinuousOn (homotopyDeriv E).uncurry (u ×ˢ Icc (0 : ℝ) Real.pi) := by
      intro p hp
      have hunit_p := isUnit_cos_add_I_sin_smul_of_re_ne_zero
        (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE (hu_sub hp.1) ν hν).ne') p.2
      have hinv_p := continuousAt_matrix_inv_of_isUnit hA_cont.continuousAt hunit_p
      exact ((hinv_p.mul hinv_p).mul continuousAt_const).continuousWithinAt
    obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hF'_contOn
    have hF_meas : ∀ᶠ s in 𝓝 s₀,
        AEStronglyMeasurable (homotopyResolvent E s) (volume.restrict (Ι 0 Real.pi)) := by
      filter_upwards [hu_nhds] with s hs
      exact (continuous_rotationalResolvent_of_re_ne_zero
        (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE (hu_sub hs) ν hν).ne')
        ).aestronglyMeasurable
    have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₀
    have hF_int : IntervalIntegrable (homotopyResolvent E s₀) volume 0 Real.pi :=
      intervalIntegrable_rotationalResolvent_of_re_ne_zero
        (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE hs₀_Icc ν hν).ne') 0 Real.pi
    have hA_s₀_cont : Continuous (homotopyDenom E s₀) :=
      (Real.continuous_cos.smul continuous_const).add
        ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
          continuous_const)
    have hAinv_s₀_cont : Continuous (fun θ : ℝ ↦ (homotopyDenom E s₀ θ)⁻¹) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        continuousAt_matrix_inv_of_isUnit hA_s₀_cont.continuousAt
          (isUnit_cos_add_I_sin_smul_of_re_ne_zero
            (fun ν hν ↦ (re_pos_of_mem_spectrum_linearHomotopy hE hs₀_Icc ν hν).ne') θ)
    have hF'_s₀_cont : Continuous (homotopyDeriv E s₀) :=
      (hAinv_s₀_cont.mul hAinv_s₀_cont).mul continuous_const
    have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) Real.pi → ∀ s ∈ u,
        ‖homotopyDeriv E s θ‖ ≤ C :=
      Filter.Eventually.of_forall fun θ hθ s hs ↦
        hC (s, θ) ⟨hs, uIoc_of_le Real.pi_pos.le ▸ hθ |> Ioc_subset_Icc_self⟩
    have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) Real.pi → ∀ s ∈ u,
        HasDerivAt (fun x ↦ homotopyResolvent E x θ) (homotopyDeriv E s θ) s :=
      Filter.Eventually.of_forall fun θ _ s hs ↦ hasDerivAt_homotopy_s hE (hu_sub hs) θ
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hu_nhds hF_meas hF_int hF'_s₀_cont.aestronglyMeasurable h_bound
      intervalIntegrable_const h_diff).2
    have hftc : ∫ θ in (0 : ℝ)..Real.pi, homotopyDeriv E s₀ θ = 0 := by
      have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ ↦ Real.sin θ • ((homotopyDenom E s₀ θ)⁻¹ * (E - 1)))
        (f' := homotopyDeriv E s₀) (a := 0) (b := Real.pi)
        (fun θ _ ↦ hasDerivAt_homotopy_theta hE hs₀_Icc θ)
        (hF'_s₀_cont.intervalIntegrable 0 Real.pi)
      simp [hG]
    rwa [hftc] at hleib
  have hΦ_eq : homotopyIntegral E 1 - homotopyIntegral E 0 = 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_contOn
      hΦ_deriv intervalIntegrable_const
    simpa using h0.symm
  have h10 : homotopyIntegral E 1 = homotopyIntegral E 0 := sub_eq_zero.mp hΦ_eq
  have hE1 : linearHomotopy E 1 = E := by simp [linearHomotopy]
  have hE0 : linearHomotopy E 0 = 1 := by simp [linearHomotopy]
  have hsign : rotationalSignIntegral E = rotationalSignIntegral (1 : Matrix m m ℂ) := by
    rw [rotationalSignIntegral_def, rotationalSignIntegral_def]
    congr 1; simpa [homotopyIntegral, homotopyResolvent, hE1, hE0] using h10
  rw [hsign, rotationalSignIntegral_one]

/-- **Half-plane rotational sign evaluation (left half-plane)**: if every eigenvalue of
$E \in M_m(\mathbb{C})$ has strictly negative real part, then $S(E) = -I$. -/
theorem rotationalSignIntegral_eq_neg_one_of_re_neg {E : Matrix m m ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, μ.re < 0) :
    rotationalSignIntegral E = -1 := by
  have hneg : ∀ μ ∈ spectrum ℂ (-E), 0 < μ.re := by
    intro μ hμ
    obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum hμ
    rw [Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hEv
    simpa using hE (-μ) (mem_spectrum_of_mulVec_eq_smul hv hEv)
  have h1 := rotationalSignIntegral_eq_one_of_re_pos hneg
  rw [rotationalSignIntegral_neg] at h1
  exact neg_eq_iff_eq_neg.mp h1

end HalfPlane

/-! ### 3. Intertwining Relations and Right-Half-Plane Spectral Characterization -/

section Intertwining

private def mulRightEntryCLM {m k : Type*} [Fintype m] (V : Matrix m k ℂ)
    (i : m) (j : k) : Matrix m m ℂ →L[ℝ] ℂ where
  toFun X := (X * V) i j
  map_add' X Y := by rw [Matrix.add_mul, Matrix.add_apply]
  map_smul' r X := by rw [Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply]
  cont := (continuous_apply_apply i j).comp (continuous_id.matrix_mul continuous_const)

private def mulLeftEntryCLM {m k : Type*} [Fintype k] (V : Matrix m k ℂ)
    (i : m) (j : k) : Matrix k k ℂ →L[ℝ] ℂ where
  toFun Y := (V * Y) i j
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' r Y := by rw [Matrix.mul_smul, Matrix.smul_apply, RingHom.id_apply]
  cont := (continuous_apply_apply i j).comp (continuous_const.matrix_mul continuous_id)

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **Resolvent intertwining**: if $N V = V E$ and both $\cos\theta\,I + i\sin\theta\,N$ and
$\cos\theta\,I + i\sin\theta\,E$ are invertible, then $R(N, \theta)\,V = V\,R(E, \theta)$. -/
theorem rotationalResolvent_mul_intertwine {N : Matrix m m ℂ} {E : Matrix k k ℂ}
    {V : Matrix m k ℂ} (hinter : N * V = V * E) (θ : ℝ)
    (hN : IsUnit (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N))
    (hE : IsUnit (Real.cos θ • (1 : Matrix k k ℂ) + (Complex.I * Real.sin θ) • E)) :
    rotationalResolvent N θ * V = V * rotationalResolvent E θ := by
  set AN := Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N
  set BN := Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ)
  set AE := Real.cos θ • (1 : Matrix k k ℂ) + (Complex.I * Real.sin θ) • E
  set BE := Real.cos θ • E + (Complex.I * Real.sin θ) • (1 : Matrix k k ℂ)
  have hdetN : IsUnit AN.det := (Matrix.isUnit_iff_isUnit_det AN).mp hN
  have hdetE : IsUnit AE.det := (Matrix.isUnit_iff_isUnit_det AE).mp hE
  have hA : AN * V = V * AE := by
    change (Real.cos θ • (1 : Matrix m m ℂ) + (Complex.I * Real.sin θ) • N) * V =
      V * (Real.cos θ • (1 : Matrix k k ℂ) + (Complex.I * Real.sin θ) • E)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hinter]
  have hB : BN * V = V * BE := by
    change (Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix m m ℂ)) * V =
      V * (Real.cos θ • E + (Complex.I * Real.sin θ) • (1 : Matrix k k ℂ))
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hinter]
  have hAinv : AN⁻¹ * V = V * AE⁻¹ := by
    calc
      AN⁻¹ * V = AN⁻¹ * (V * AE) * AE⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv AE hdetE, Matrix.mul_one]
      _ = AN⁻¹ * (AN * V) * AE⁻¹ := by rw [hA]
      _ = V * AE⁻¹ := by
        rw [← Matrix.mul_assoc AN⁻¹ AN V, Matrix.nonsing_inv_mul AN hdetN, Matrix.one_mul]
  rw [rotationalResolvent_def, rotationalResolvent_def]
  calc
    AN⁻¹ * BN * V = AN⁻¹ * (BN * V) := Matrix.mul_assoc _ _ _
    _ = AN⁻¹ * (V * BE) := by rw [hB]
    _ = (AN⁻¹ * V) * BE := (Matrix.mul_assoc _ _ _).symm
    _ = (V * AE⁻¹) * BE := by rw [hAinv]
    _ = V * (AE⁻¹ * BE) := Matrix.mul_assoc _ _ _

/-- **Rotational sign intertwining**: if $N V = V E$ and neither $N$ nor $E$ has eigenvalues on
the imaginary axis, then $S(N)\,V = V\,S(E)$. -/
theorem rotationalSignIntegral_mul_intertwine {N : Matrix m m ℂ} {E : Matrix k k ℂ}
    {V : Matrix m k ℂ} (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) (hE : ∀ μ ∈ spectrum ℂ E, μ.re ≠ 0) :
    rotationalSignIntegral N * V = V * rotationalSignIntegral E := by
  rw [rotationalSignIntegral_def, rotationalSignIntegral_def, Matrix.smul_mul, Matrix.mul_smul]
  congr 1; ext i j
  have hL := ((mulRightEntryCLM V i j).intervalIntegral_comp_comm
    (intervalIntegrable_rotationalResolvent_of_re_ne_zero hN 0 Real.pi)).symm
  have hR := ((mulLeftEntryCLM V i j).intervalIntegral_comp_comm
    (intervalIntegrable_rotationalResolvent_of_re_ne_zero hE 0 Real.pi)).symm
  change (mulRightEntryCLM V i j) (∫ θ in (0 : ℝ)..Real.pi, rotationalResolvent N θ) =
    (mulLeftEntryCLM V i j) (∫ θ in (0 : ℝ)..Real.pi, rotationalResolvent E θ)
  rw [hL, hR]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  exact congrArg (fun M ↦ M i j)
    (rotationalResolvent_mul_intertwine hinter θ
      (isUnit_cos_add_I_sin_smul_of_re_ne_zero hN θ)
      (isUnit_cos_add_I_sin_smul_of_re_ne_zero hE θ))

/-- If $N V = V E$, $N$ has no imaginary-axis eigenvalues, and every eigenvalue of $E$ has
strictly positive real part, then $S(N)\,V = V$. -/
theorem rotationalSignIntegral_mul_eq_of_re_pos {N : Matrix m m ℂ} {E : Matrix k k ℂ}
    {V : Matrix m k ℂ} (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) :
    rotationalSignIntegral N * V = V := by
  rw [rotationalSignIntegral_mul_intertwine hinter hN fun μ hμ ↦ (hE μ hμ).ne',
    rotationalSignIntegral_eq_one_of_re_pos hE, Matrix.mul_one]

/-- If $N V = V E$, $N$ has no imaginary-axis eigenvalues, and every eigenvalue of $E$ has
strictly negative real part, then $S(N)\,V = -V$. -/
theorem rotationalSignIntegral_mul_eq_neg_of_re_neg {N : Matrix m m ℂ} {E : Matrix k k ℂ}
    {V : Matrix m k ℂ} (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) (hE : ∀ μ ∈ spectrum ℂ E, μ.re < 0) :
    rotationalSignIntegral N * V = -V := by
  rw [rotationalSignIntegral_mul_intertwine hinter hN fun μ hμ ↦ (hE μ hμ).ne,
    rotationalSignIntegral_eq_neg_one_of_re_neg hE, Matrix.mul_neg, Matrix.mul_one]

/-- **Converse right-half-plane spectral criterion**: if $N V = V E$, $N$ has no imaginary-axis
eigenvalues, $V$ has injective column action `V.mulVec`, and $S(N)\,V = V$, then every eigenvalue
of $E$ has strictly positive real part. -/
theorem re_pos_of_rotationalSignIntegral_mul_eq {N : Matrix m m ℂ} {E : Matrix k k ℂ}
    {V : Matrix m k ℂ} (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0)
    (hinj : Function.Injective V.mulVec)
    (hSV : rotationalSignIntegral N * V = V) :
    ∀ μ ∈ spectrum ℂ E, 0 < μ.re := by
  intro μ hμ
  obtain ⟨w, hw, hEw⟩ := exists_eigenvector_of_mem_spectrum hμ
  set u : m → ℂ := V *ᵥ w
  have hu : u ≠ 0 := fun hu0 ↦ hw (hinj (by simpa [u] using hu0))
  have hNu : N *ᵥ u = μ • u := by
    calc
      N *ᵥ u = (N * V) *ᵥ w := Matrix.mulVec_mulVec w N V
      _ = (V * E) *ᵥ w := by rw [hinter]
      _ = V *ᵥ (E *ᵥ w) := (Matrix.mulVec_mulVec w V E).symm
      _ = V *ᵥ (μ • w) := by rw [hEw]
      _ = μ • u := Matrix.mulVec_smul V μ w
  have hμ_ne : μ.re ≠ 0 := hN μ (mem_spectrum_of_mulVec_eq_smul hu hNu)
  by_contra hnot_pos
  have hμ_neg : μ.re < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) hμ_ne
  let V₀ : Matrix m Unit ℂ := Matrix.of fun i (_ : Unit) ↦ u i
  let E₀ : Matrix Unit Unit ℂ := μ • 1
  have hinter₀ : N * V₀ = V₀ * E₀ := by
    ext i ⟨⟩
    simpa [V₀, E₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hNu i
  have hE₀ : ∀ ν ∈ spectrum ℂ E₀, ν.re < 0 := by
    intro ν hν
    obtain ⟨z, hz, hEz⟩ := exists_eigenvector_of_mem_spectrum hν
    have hν_eq : μ = ν :=
      smul_left_injective ℂ hz (by simpa [E₀, Matrix.smul_mulVec, Matrix.one_mulVec] using hEz)
    rwa [← hν_eq]
  have hneg₀ := rotationalSignIntegral_mul_eq_neg_of_re_neg hinter₀ hN hE₀
  have hSu_neg : rotationalSignIntegral N *ᵥ u = -u := by
    ext i
    simpa [V₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrArg (fun M ↦ M i ()) hneg₀
  have hSu_pos : rotationalSignIntegral N *ᵥ u = u := by
    rw [Matrix.mulVec_mulVec w _ V, hSV]
  have hu_eq_neg : u = -u := hSu_pos.symm.trans hSu_neg
  have htwo : (2 : ℂ) • u = 0 := by
    ext i
    have hi : u i = -(u i) := congrFun hu_eq_neg i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination hi
  exact hu ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- **Right-half-plane spectral equivalence**: for any injective frame $V$ intertwining $N V = V E$
with $\sigma(N) \cap i\mathbb{R} = \emptyset$, one has $S(N)\,V = V$ if and only if every
eigenvalue of $E$ lies in the open right half-plane. -/
theorem rotationalSignIntegral_mul_eq_iff_re_pos {N : Matrix m m ℂ} {E : Matrix k k ℂ}
    {V : Matrix m k ℂ} (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0)
    (hinj : Function.Injective V.mulVec) :
    rotationalSignIntegral N * V = V ↔ ∀ μ ∈ spectrum ℂ E, 0 < μ.re :=
  ⟨re_pos_of_rotationalSignIntegral_mul_eq hinter hN hinj,
    rotationalSignIntegral_mul_eq_of_re_pos hinter hN⟩

/-- Left-invertible frame specialization of `Matrix.re_pos_of_rotationalSignIntegral_mul_eq`: if
$L V = I_k$, $N V = V E$, $\sigma(N) \cap i\mathbb{R} = \emptyset$, and $S(N)\,V = V$, then every
eigenvalue of $E$ has strictly positive real part. -/
theorem re_pos_of_rotationalSignIntegral_mul_eq_of_mul_eq_one {N : Matrix m m ℂ}
    {E : Matrix k k ℂ} {V : Matrix m k ℂ} {L : Matrix k m ℂ}
    (hLV : L * V = 1) (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0)
    (hSV : rotationalSignIntegral N * V = V) :
    ∀ μ ∈ spectrum ℂ E, 0 < μ.re := by
  refine re_pos_of_rotationalSignIntegral_mul_eq hinter hN ?_ hSV
  intro x y hxy
  calc
    x = (L * V) *ᵥ x := by rw [hLV, Matrix.one_mulVec]
    _ = L *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec x L V).symm
    _ = L *ᵥ (V *ᵥ y) := by rw [hxy]
    _ = (L * V) *ᵥ y := Matrix.mulVec_mulVec y L V
    _ = y := by rw [hLV, Matrix.one_mulVec]

/-- Left-invertible frame specialization of `Matrix.rotationalSignIntegral_mul_eq_iff_re_pos`. -/
theorem rotationalSignIntegral_mul_eq_iff_re_pos_of_mul_eq_one {N : Matrix m m ℂ}
    {E : Matrix k k ℂ} {V : Matrix m k ℂ} {L : Matrix k m ℂ}
    (hLV : L * V = 1) (hinter : N * V = V * E)
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    rotationalSignIntegral N * V = V ↔ ∀ μ ∈ spectrum ℂ E, 0 < μ.re :=
  ⟨re_pos_of_rotationalSignIntegral_mul_eq_of_mul_eq_one hLV hinter hN,
    rotationalSignIntegral_mul_eq_of_re_pos hinter hN⟩

end Intertwining

/-! ### 4. Hyperbolic Bézout Spectral Splitting, Involution, and Commutativity -/

section BezoutInvolution

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma eval_prod_X_sub_C_eq_zero_iff (s : Multiset ℂ) (z : ℂ) :
    eval z (s.map fun w : ℂ ↦ X - C w).prod = 0 ↔ z ∈ s := by
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]; simp [sub_eq_zero]

private lemma aeval_mulVec_of_mulVec_eq_smul {M : Matrix m m ℂ} {μ : ℂ} {v : m → ℂ}
    (hMv : M *ᵥ v = μ • v) (q : ℂ[X]) :
    (aeval M q) *ᵥ v = (eval μ q) • v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial n c =>
      rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec]
      have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul,
              ← pow_succ]
      rw [hpow n, smul_smul]

private lemma pow_orth_proj_decomp {P₁ P₂ M₁ M₂ : Matrix m m ℂ}
    (hsum : P₁ + P₂ = 1) (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂)
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (hc1 : Commute M₁ P₁) (hc2 : Commute M₂ P₂) (n : ℕ) :
    (M₁ * P₁ + M₂ * P₂) ^ n = M₁ ^ n * P₁ + M₂ ^ n * P₂ := by
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
      rw [pow_succ, ih]
      have hA : (M₁ ^ n * P₁) * (M₁ * P₁) = M₁ ^ (n + 1) * P₁ := by
        rw [Matrix.mul_assoc (M₁ ^ n) P₁ (M₁ * P₁), ← Matrix.mul_assoc P₁ M₁ P₁,
          hc1.symm.eq, Matrix.mul_assoc M₁ P₁ P₁, h11, ← Matrix.mul_assoc, ← pow_succ]
      have hB : (M₁ ^ n * P₁) * (M₂ * P₂) = 0 := by
        have hc21 : P₁ * M₂ = M₂ * P₁ := by
          rw [eq_sub_of_add_eq hsum, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
            hc2.symm.eq]
        rw [Matrix.mul_assoc (M₁ ^ n) P₁ (M₂ * P₂), ← Matrix.mul_assoc P₁ M₂ P₂, hc21,
          Matrix.mul_assoc M₂ P₁ P₂, h12, Matrix.mul_zero, Matrix.mul_zero]
      have hC : (M₂ ^ n * P₂) * (M₁ * P₁) = 0 := by
        have hc12 : P₂ * M₁ = M₁ * P₂ := by
          rw [eq_sub_of_add_eq' hsum, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
            hc1.symm.eq]
        rw [Matrix.mul_assoc (M₂ ^ n) P₂ (M₁ * P₁), ← Matrix.mul_assoc P₂ M₁ P₁, hc12,
          Matrix.mul_assoc M₁ P₂ P₁, h21, Matrix.mul_zero, Matrix.mul_zero]
      have hD : (M₂ ^ n * P₂) * (M₂ * P₂) = M₂ ^ (n + 1) * P₂ := by
        rw [Matrix.mul_assoc (M₂ ^ n) P₂ (M₂ * P₂), ← Matrix.mul_assoc P₂ M₂ P₂,
          hc2.symm.eq, Matrix.mul_assoc M₂ P₂ P₂, h22, ← Matrix.mul_assoc, ← pow_succ]
      rw [add_mul, mul_add, mul_add, hA, hB, hC, hD, add_zero, zero_add]

private lemma aeval_orth_proj_decomp {P₁ P₂ M₁ M₂ : Matrix m m ℂ}
    (hsum : P₁ + P₂ = 1) (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂)
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (hc1 : Commute M₁ P₁) (hc2 : Commute M₂ P₂) (q : ℂ[X]) :
    aeval (M₁ * P₁ + M₂ * P₂) q = aeval M₁ q * P₁ + aeval M₂ q * P₂ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_mul, add_mul]; abel
  | monomial n c =>
      rw [aeval_monomial, aeval_monomial, aeval_monomial,
        pow_orth_proj_decomp hsum h11 h22 h12 h21 hc1 hc2 n, Matrix.mul_add, Matrix.mul_assoc,
        Matrix.mul_assoc]

private lemma commute_aeval_self (N : Matrix m m ℂ) (p : ℂ[X]) : Commute (aeval N p) N := by
  change aeval N p * N = N * aeval N p
  calc
    aeval N p * N = aeval N p * aeval N (X : ℂ[X]) := by rw [aeval_X]
    _ = aeval N (p * X) := (map_mul (aeval N) p X).symm
    _ = aeval N (X * p) := by rw [mul_comm]
    _ = N * aeval N p := by rw [map_mul, aeval_X]

private lemma exists_bezout_projectors {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    ∃ Ppos Pneg : Matrix m m ℂ,
      Ppos + Pneg = 1 ∧ Ppos * Ppos = Ppos ∧ Pneg * Pneg = Pneg ∧
      Ppos * Pneg = 0 ∧ Pneg * Ppos = 0 ∧
      Commute Ppos N ∧ Commute Pneg N ∧ rotationalSignIntegral N = Ppos - Pneg := by
  classical
  set R : Multiset ℂ := N.charpoly.roots
  set rPos : Multiset ℂ := R.filter fun z : ℂ ↦ 0 < z.re
  set rNeg : Multiset ℂ := R.filter fun z : ℂ ↦ ¬ 0 < z.re
  set pPos : ℂ[X] := (rPos.map fun z : ℂ ↦ X - C z).prod
  set pNeg : ℂ[X] := (rNeg.map fun z : ℂ ↦ X - C z).prod
  have hp_mul : pPos * pNeg = N.charpoly := by
    calc
      pPos * pNeg = ((rPos + rNeg).map fun z : ℂ ↦ X - C z).prod := by
        rw [Multiset.map_add, Multiset.prod_add]
      _ = (R.map fun z : ℂ ↦ X - C z).prod := by rw [Multiset.filter_add_not _ R]
      _ = N.charpoly :=
        ((IsAlgClosed.splits N.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic N)).symm
  have hcoprime : IsCoprime pNeg pPos := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnot_unit
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _
      (mt Polynomial.isUnit_iff_degree_eq_zero.mpr hnot_unit)
    have hz_neg := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (EuclideanDomain.gcd_dvd_left pNeg pPos) hz
    have hz_pos := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (EuclideanDomain.gcd_dvd_right pNeg pPos) hz
    exact (Multiset.mem_filter.mp ((eval_prod_X_sub_C_eq_zero_iff rNeg z).mp hz_neg)).2
      (Multiset.mem_filter.mp ((eval_prod_X_sub_C_eq_zero_iff rPos z).mp hz_pos)).2
  obtain ⟨a, b, hab⟩ := hcoprime
  set Ppos : Matrix m m ℂ := aeval N (a * pNeg)
  set Pneg : Matrix m m ℂ := aeval N (b * pPos)
  have hP_sum : Ppos + Pneg = 1 := by rw [← map_add, hab, map_one]
  have hP_pos_neg : Ppos * Pneg = 0 := by
    calc
      Ppos * Pneg = aeval N ((a * b) * (pPos * pNeg)) := by rw [← map_mul]; congr 1; ring
      _ = aeval N (a * b) * aeval N N.charpoly := by rw [hp_mul, map_mul]
      _ = 0 := by rw [Matrix.aeval_self_charpoly, Matrix.mul_zero]
  have hP_neg_pos : Pneg * Ppos = 0 := by
    calc
      Pneg * Ppos = aeval N ((a * b) * (pPos * pNeg)) := by rw [← map_mul]; congr 1; ring
      _ = aeval N (a * b) * aeval N N.charpoly := by rw [hp_mul, map_mul]
      _ = 0 := by rw [Matrix.aeval_self_charpoly, Matrix.mul_zero]
  have hP_pos_idem : Ppos * Ppos = Ppos := by
    calc
      Ppos * Ppos = Ppos * (1 - Pneg) := by rw [← eq_sub_of_add_eq hP_sum]
      _ = Ppos := by rw [mul_sub, Matrix.mul_one, hP_pos_neg, sub_zero]
  have hP_neg_idem : Pneg * Pneg = Pneg := by
    calc
      Pneg * Pneg = Pneg * (1 - Ppos) := by rw [← eq_sub_of_add_eq' hP_sum]
      _ = Pneg := by rw [mul_sub, Matrix.mul_one, hP_neg_pos, sub_zero]
  have hcomm_pos : Commute Ppos N := commute_aeval_self N (a * pNeg)
  have hcomm_neg : Commute Pneg N := commute_aeval_self N (b * pPos)
  set Epos : Matrix m m ℂ := N * Ppos + (1 : Matrix m m ℂ) * Pneg
  set Eneg : Matrix m m ℂ := (-1 : Matrix m m ℂ) * Ppos + N * Pneg
  have hEpos_annih : aeval Epos (pPos * (X - 1)) = 0 := by
    rw [aeval_orth_proj_decomp hP_sum hP_pos_idem hP_neg_idem hP_pos_neg hP_neg_pos
      hcomm_pos.symm (Commute.one_left Pneg)]
    have h1 : aeval N (pPos * (X - 1)) * Ppos = 0 := by
      calc
        aeval N (pPos * (X - 1)) * aeval N (a * pNeg) =
            aeval N (((X - 1) * a) * (pPos * pNeg)) := by rw [← map_mul]; congr 1; ring
        _ = aeval N ((X - 1) * a) * aeval N N.charpoly := by rw [hp_mul, map_mul]
        _ = 0 := by rw [Matrix.aeval_self_charpoly, Matrix.mul_zero]
    have h2 : aeval (1 : Matrix m m ℂ) (pPos * (X - 1)) = 0 := by
      rw [map_mul, map_sub, aeval_X, map_one, sub_self, Matrix.mul_zero]
    rw [h1, h2, Matrix.zero_mul, add_zero]
  have hEneg_annih : aeval Eneg (pNeg * (X + 1)) = 0 := by
    rw [aeval_orth_proj_decomp hP_sum hP_pos_idem hP_neg_idem hP_pos_neg hP_neg_pos
      (Commute.one_left Ppos).neg_left hcomm_neg.symm]
    have h1 : aeval (-1 : Matrix m m ℂ) (pNeg * (X + 1)) = 0 := by
      rw [map_mul, map_add, aeval_X, map_one, neg_add_cancel, Matrix.mul_zero]
    have h2 : aeval N (pNeg * (X + 1)) * Pneg = 0 := by
      calc
        aeval N (pNeg * (X + 1)) * aeval N (b * pPos) =
            aeval N (((X + 1) * b) * (pPos * pNeg)) := by rw [← map_mul]; congr 1; ring
        _ = aeval N ((X + 1) * b) * aeval N N.charpoly := by rw [hp_mul, map_mul]
        _ = 0 := by rw [Matrix.aeval_self_charpoly, Matrix.mul_zero]
    rw [h1, h2, Matrix.zero_mul, add_zero]
  have hEpos_spec : ∀ μ ∈ spectrum ℂ Epos, 0 < μ.re := by
    intro μ hμ
    obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum hμ
    have hv0 : (eval μ (pPos * (X - 1))) • v = 0 := by
      rw [← aeval_mulVec_of_mulVec_eq_smul hEv, hEpos_annih, Matrix.zero_mulVec]
    have heval : eval μ (pPos * (X - 1)) = 0 := (smul_eq_zero.mp hv0).resolve_right hv
    rw [eval_mul, eval_sub, eval_X, eval_one, mul_eq_zero] at heval
    rcases heval with hp | h1
    · exact (Multiset.mem_filter.mp ((eval_prod_X_sub_C_eq_zero_iff rPos μ).mp hp)).2
    · rw [sub_eq_zero.mp h1]; simp
  have hEneg_spec : ∀ μ ∈ spectrum ℂ Eneg, μ.re < 0 := by
    intro μ hμ
    obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum hμ
    have hv0 : (eval μ (pNeg * (X + 1))) • v = 0 := by
      rw [← aeval_mulVec_of_mulVec_eq_smul hEv, hEneg_annih, Matrix.zero_mulVec]
    have heval : eval μ (pNeg * (X + 1)) = 0 := (smul_eq_zero.mp hv0).resolve_right hv
    rw [eval_mul, eval_add, eval_X, eval_one, mul_eq_zero] at heval
    rcases heval with hp | h1
    · have hmem := Multiset.mem_filter.mp ((eval_prod_X_sub_C_eq_zero_iff rNeg μ).mp hp)
      have hroot : N.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hmem.1
      exact lt_of_le_of_ne (not_lt.mp hmem.2)
        (hN μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot))
    · rw [add_eq_zero_iff_eq_neg.mp h1]; simp
  have hinterPos : N * Ppos = Ppos * Epos := by
    simp only [Epos, Matrix.one_mul, mul_add, hP_pos_neg, add_zero]
    rw [← Matrix.mul_assoc Ppos N Ppos, hcomm_pos.eq, Matrix.mul_assoc N Ppos Ppos, hP_pos_idem]
  have hinterNeg : N * Pneg = Pneg * Eneg := by
    simp only [Eneg, mul_add, Matrix.neg_mul, Matrix.one_mul, mul_neg, hP_neg_pos, neg_zero,
      zero_add]
    rw [← Matrix.mul_assoc Pneg N Pneg, hcomm_neg.eq, Matrix.mul_assoc N Pneg Pneg, hP_neg_idem]
  have hS_pos := rotationalSignIntegral_mul_eq_of_re_pos hinterPos hN hEpos_spec
  have hS_neg := rotationalSignIntegral_mul_eq_neg_of_re_neg hinterNeg hN hEneg_spec
  have hS_eq : rotationalSignIntegral N = Ppos - Pneg := by
    calc
      rotationalSignIntegral N = rotationalSignIntegral N * (Ppos + Pneg) := by
        rw [hP_sum, Matrix.mul_one]
      _ = Ppos - Pneg := by rw [Matrix.mul_add, hS_pos, hS_neg, sub_eq_add_neg]
  exact ⟨Ppos, Pneg, hP_sum, hP_pos_idem, hP_neg_idem, hP_pos_neg, hP_neg_pos,
    hcomm_pos, hcomm_neg, hS_eq⟩

/-- **Involution identity (product form)**: when $\sigma(N) \cap i\mathbb{R} = \emptyset$, the
rotational matrix sign integral satisfies $S(N) S(N) = I$. -/
theorem rotationalSignIntegral_mul_self {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    rotationalSignIntegral N * rotationalSignIntegral N = 1 := by
  obtain ⟨Ppos, Pneg, hsum, h11, h22, h12, h21, -, -, hS⟩ := exists_bezout_projectors hN
  rw [hS, sub_mul, mul_sub, mul_sub, h11, h12, h21, h22, sub_zero, zero_sub, sub_neg_eq_add, hsum]

/-- **Involution identity (square form)**: when $\sigma(N) \cap i\mathbb{R} = \emptyset$, the
rotational matrix sign integral satisfies $S(N)^2 = I$. -/
theorem rotationalSignIntegral_sq_eq_one {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    rotationalSignIntegral N ^ 2 = 1 := by
  rw [sq, rotationalSignIntegral_mul_self hN]

/-- When $\sigma(N) \cap i\mathbb{R} = \emptyset$, the rotational matrix sign integral $S(N)$ is
an invertible matrix. -/
theorem isUnit_rotationalSignIntegral {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    IsUnit (rotationalSignIntegral N) :=
  IsUnit.of_mul_eq_one _ (rotationalSignIntegral_mul_self hN)

/-- When $\sigma(N) \cap i\mathbb{R} = \emptyset$, the inverse of $S(N)$ equals $S(N)$. -/
theorem inv_rotationalSignIntegral {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    (rotationalSignIntegral N)⁻¹ = rotationalSignIntegral N :=
  Matrix.inv_eq_right_inv (rotationalSignIntegral_mul_self hN)

/-- When $\sigma(N) \cap i\mathbb{R} = \emptyset$, the rotational matrix sign integral $S(N)$
commutes with $N$. -/
theorem commute_rotationalSignIntegral {N : Matrix m m ℂ}
    (hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0) :
    Commute (rotationalSignIntegral N) N := by
  obtain ⟨Ppos, Pneg, -, -, -, -, -, hcPos, hcNeg, hS⟩ := exists_bezout_projectors hN
  rw [hS]; exact hcPos.sub_left hcNeg

end BezoutInvolution

/-! ### 5. Concrete Non-Normal and Imaginary-Axis Sharpness Witnesses -/

section Witnesses

/-- Non-normal upper-triangular $2 \times 2$ witness
$\begin{pmatrix} 1 & 2 \\ 0 & -3 \end{pmatrix}$ with spectrum $\{1, -3\}$ split across both open
half-planes. -/
def rotationalSignNonNormalFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 2], ![0, -3]]

/-- Definitional expansion of `Matrix.rotationalSignNonNormalFin2`. -/
theorem rotationalSignNonNormalFin2_def :
    rotationalSignNonNormalFin2 = Matrix.of ![![(1 : ℂ), 2], ![0, -3]] := by
  rfl

/-- `Matrix.rotationalSignNonNormalFin2` is genuinely non-normal ($W W^* \neq W^* W$). -/
theorem not_isStarNormal_rotationalSignNonNormalFin2 :
    ¬ IsStarNormal rotationalSignNonNormalFin2 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h.star_comm_self
  simp [rotationalSignNonNormalFin2_def, star_eq_conjTranspose, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

/-- Every eigenvalue of `Matrix.rotationalSignNonNormalFin2` has nonzero real part. -/
theorem re_ne_zero_of_mem_spectrum_rotationalSignNonNormalFin2 :
    ∀ μ ∈ spectrum ℂ rotationalSignNonNormalFin2, μ.re ≠ 0 := by
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, rotationalSignNonNormalFin2_def, Matrix.det_fin_two] at hμ
  have hpoly : (μ - 1) * (μ + 3) = 0 := by simpa [sub_neg_eq_add] using hμ
  rcases mul_eq_zero.mp hpoly with h1 | h3
  · rw [sub_eq_zero.mp h1]; simp
  · rw [eq_neg_of_add_eq_zero_left h3]; simp

/-- Explicit evaluation of the rotational matrix sign integral on the non-normal witness:
$S\begin{pmatrix} 1 & 2 \\ 0 & -3 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix}$. -/
theorem rotationalSignIntegral_rotationalSignNonNormalFin2 :
    rotationalSignIntegral rotationalSignNonNormalFin2 =
      Matrix.of ![![(1 : ℂ), 1], ![0, -1]] := by
  let V₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let V₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![-2]]
  have hinter₁ : rotationalSignNonNormalFin2 * V₁ = V₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases j; fin_cases i <;>
      simp [rotationalSignNonNormalFin2_def, V₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hinter₂ : rotationalSignNonNormalFin2 * V₂ =
      V₂ * ((-3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j; fin_cases j; fin_cases i <;>
      simp [rotationalSignNonNormalFin2_def, V₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h1_pos : ∀ μ ∈ spectrum ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ), 0 < μ.re := by
    intro μ hμ
    obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum hμ
    rw [Matrix.one_mulVec] at hEv
    have hv1 : (1 : ℂ) • v = μ • v := by rw [one_smul]; exact hEv
    have hμ1 : (1 : ℂ) = μ := smul_left_injective ℂ hv hv1
    rw [← hμ1]; simp
  have h3_neg : ∀ μ ∈ spectrum ℂ ((-3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)), μ.re < 0 := by
    intro μ hμ
    obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum hμ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hEv
    have hμ3 : (-3 : ℂ) = μ := smul_left_injective ℂ hv hEv
    rw [← hμ3]; simp
  have hSV₁ := rotationalSignIntegral_mul_eq_of_re_pos hinter₁
    re_ne_zero_of_mem_spectrum_rotationalSignNonNormalFin2 h1_pos
  have hSV₂ := rotationalSignIntegral_mul_eq_neg_of_re_neg hinter₂
    re_ne_zero_of_mem_spectrum_rotationalSignNonNormalFin2 h3_neg
  set S := rotationalSignIntegral rotationalSignNonNormalFin2
  have hc00 : S 0 0 = 1 := by
    simpa [V₁, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 0) hSV₁
  have hc10 : S 1 0 = 0 := by
    simpa [V₁, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 1 0) hSV₁
  have hc01 : S 0 0 + S 0 1 * (-2 : ℂ) = -1 := by
    simpa [V₂, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 0) hSV₂
  have hc11 : S 1 0 + S 1 1 * (-2 : ℂ) = 2 := by
    simpa [V₂, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 1 0) hSV₂
  have hs01 : S 0 1 = 1 := by linear_combination -hc01 / 2 + hc00 / 2
  have hs11 : S 1 1 = -1 := by linear_combination -hc11 / 2 + hc10 / 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [hc00, hc10, hs01, hs11]

/-- The rotational sign matrix of `Matrix.rotationalSignNonNormalFin2` is distinct from $+I$. -/
theorem rotationalSignIntegral_rotationalSignNonNormalFin2_ne_one :
    rotationalSignIntegral rotationalSignNonNormalFin2 ≠ 1 := by
  rw [rotationalSignIntegral_rotationalSignNonNormalFin2]
  intro h; have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h; norm_num at h11

/-- The rotational sign matrix of `Matrix.rotationalSignNonNormalFin2` is distinct from $-I$. -/
theorem rotationalSignIntegral_rotationalSignNonNormalFin2_ne_neg_one :
    rotationalSignIntegral rotationalSignNonNormalFin2 ≠ -1 := by
  rw [rotationalSignIntegral_rotationalSignNonNormalFin2]
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; norm_num at h00

/-- Diagonal $2 \times 2$ witness $\begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$ with spectrum
$\{\pm i\} \subset i\mathbb{R}$ on the imaginary axis. -/
def rotationalSignImagAxisFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]

/-- Definitional expansion of `Matrix.rotationalSignImagAxisFin2`. -/
theorem rotationalSignImagAxisFin2_def :
    rotationalSignImagAxisFin2 = Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] := by
  rfl

/-- Sharpness of the imaginary-axis spectral hypothesis: for
$N = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$, the rotational denominator
$\cos(\pi/4)\,I + i\sin(\pi/4)\,N$ is singular. -/
theorem not_isUnit_cos_add_I_sin_rotationalSignImagAxisFin2_pi_div_four :
    ¬ IsUnit (Real.cos (Real.pi / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * Real.sin (Real.pi / 4)) • rotationalSignImagAxisFin2) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    rotationalSignImagAxisFin2_def, Matrix.det_fin_two]
  set r : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have h00 : (Real.cos (Real.pi / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * Real.sin (Real.pi / 4)) •
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 0 0 = 0 := by
    simp only [Real.cos_pi_div_four, Real.sin_pi_div_four, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Complex.real_smul,
      smul_eq_mul, mul_one]
    linear_combination Complex.I_sq * r
  have h10 : (Real.cos (Real.pi / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * Real.sin (Real.pi / 4)) •
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 1 0 = 0 := by
    simp
  rw [h00, h10, zero_mul, mul_zero, sub_self]

end Witnesses

end Matrix
