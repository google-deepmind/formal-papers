module

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric Difference Combinations, Fourier Diffusion Symbols, and $h$-Elliptic Damping

This module develops the general theory of multi-stencil symmetric second-difference combinations on
uniform 1D lattices (`ℤ → V`), their Fourier diffusion symbols, odd-even / 2-periodic grid
decoupling criteria, $h$-ellipticity for high-frequency damping, the canonical 6th-order 7-point
diffusion stencil (bridged to `truncatedArsinhLaplacian1D 3`), and the 2-grid-step central stencil
witness showing that consistency near $\theta = 0$ does not imply $h$-ellipticity:

1. **Symmetric second-difference combinations and Fourier symbols**: `symmetricDiffComb` and
   `diffusionSymbol`, linearity, translation invariance, stencil locality, cosine reformulation,
   and exact complex Fourier mode action `symmetricDiffComb_fourierMode`.
2. **Two-periodic / odd-even decoupling and $h$-ellipticity**: `diffusionSymbol_pi`,
   `symmetricDiffComb_twoPeriodic`, `symmetricDiffComb_alternating`,
   `symmetricDiffComb_alternating_eq_zero_iff`, `diffusionSymbol_pi_eq_zero_iff`,
   `diffusionSymbol_pi_neg_of_odd_nonneg`, and `IsHEllipticSymbol`.
3. **Canonical 6th-order 7-point stencil**: `sixthDiffusionWeights`, 7-point stencil expansion,
   equivalence with `truncatedArsinhLaplacian1D 3`, $\mathcal{O}(h^6)$ consistency, exactness on
   degree $< 8$, sharp leading error $72 h^6$ on $t^8$, factored positive-damping Fourier symbol,
   strict negativity on $(0, 2\pi)$, and $h$-ellipticity (`diffusionSymbol_sixth_pi = -272/45`).
4. **Sharpness / non-$h$-ellipticity witness**: `twoDxCentralWeights`, exact symbol $-\sin^2\theta$,
   second-order consistency (fourth-order symbol error
   $\widehat{\sigma}(\theta) + \theta^2 = \mathcal{O}(\theta^4)$) near $\theta = 0$, vanishing
   Nyquist symbol, and checkerboard annihilation.

## Main declarations

* `PaperLib.NumericalAnalysis.symmetricDiffComb`, `PaperLib.NumericalAnalysis.diffusionSymbol`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_fourierMode`.
* `PaperLib.NumericalAnalysis.diffusionSymbol_pi`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_twoPeriodic`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_alternating`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_alternating_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_pi_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_pi_neg_of_odd_nonneg`.
* `PaperLib.NumericalAnalysis.IsHEllipticSymbol`,
  `PaperLib.NumericalAnalysis.IsHEllipticSymbol.nyquist_neg`,
  `PaperLib.NumericalAnalysis.IsHEllipticSymbol.nyquist_ne_zero`.
* `PaperLib.NumericalAnalysis.sixthDiffusionWeights`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_sixth_apply`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_sixth_eq_truncatedArsinh`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_sixth_sub_iteratedDeriv_isBigO`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_sixth_pow_eq_iteratedDeriv`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_sixth_pow_leading_error`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_sixth_eq`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_sixth_le`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_sixth_neg_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_sixth_isHElliptic`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_sixth_pi`.
* `PaperLib.NumericalAnalysis.twoDxCentralWeights`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_twoDxCentral`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_twoDxCentral_pi`,
  `PaperLib.NumericalAnalysis.not_isHEllipticSymbol_twoDxCentral`,
  `PaperLib.NumericalAnalysis.symmetricDiffComb_twoDxCentral_alternating`,
  `PaperLib.NumericalAnalysis.diffusionSymbol_twoDxCentral_taylor_isBigO`.

## References

* Amareshwara Sainadh Chamarthi, Sean Bokor, Steven H. Frankel, *On the Importance of
  High-Frequency Damping in High-Order Conservative Finite-Difference Schemes for Viscous
  Fluxes*, arXiv:2204.00393 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set NumericalAnalysis
open scoped Asymptotics Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Symmetric Second-Difference Combinations and Fourier Symbols -/

section SymmetricDiffComb

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Symmetric multi-stencil second-difference combination on `ℤ → V`:
`dx⁻² • ∑ m ∈ Icc 1 M, (D m / m²) • (u (j + m) - 2 • u j + u (j - m))`. -/
noncomputable def symmetricDiffComb (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (u : ℤ → V) (j : ℤ) : V :=
  (dx ^ 2)⁻¹ •
    ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) • (u (j + m) - (2 : ℝ) • u j + u (j - m))

theorem symmetricDiffComb_def (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (u : ℤ → V) :
    symmetricDiffComb M D dx u = fun j ↦ (dx ^ 2)⁻¹ •
      ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) • (u (j + m) - (2 : ℝ) • u j + u (j - m)) := by
  rfl

@[grind =]
theorem symmetricDiffComb_apply (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (u : ℤ → V) (j : ℤ) :
    symmetricDiffComb M D dx u j = (dx ^ 2)⁻¹ •
      ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) • (u (j + m) - (2 : ℝ) • u j + u (j - m)) := by
  rfl

/-- `symmetricDiffComb` vanishes when the step size `dx` is `0`. -/
@[simp, grind =]
theorem symmetricDiffComb_zero_step (M : ℕ) (D : ℕ → ℝ) (u : ℤ → V) (j : ℤ) :
    symmetricDiffComb M D 0 u j = 0 := by
  simp [symmetricDiffComb]

/-- `symmetricDiffComb` vanishes on the identically zero grid function. -/
@[simp, grind =]
theorem symmetricDiffComb_zero (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (j : ℤ) :
    symmetricDiffComb M D dx (0 : ℤ → V) j = 0 := by
  simp [symmetricDiffComb]

/-- `symmetricDiffComb` annihilates every constant grid function. -/
@[simp]
theorem symmetricDiffComb_const (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (c : V) (j : ℤ) :
    symmetricDiffComb M D dx (fun _ ↦ c) j = 0 := by
  simp only [symmetricDiffComb_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro m _
  have h0 : c - (2 : ℝ) • c + c = 0 := by
    rw [two_smul]; abel
  rw [h0, smul_zero]

/-- Additivity of `symmetricDiffComb`. -/
@[simp]
theorem symmetricDiffComb_add (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (u v : ℤ → V) (j : ℤ) :
    symmetricDiffComb M D dx (fun k ↦ u k + v k) j =
      symmetricDiffComb M D dx u j + symmetricDiffComb M D dx v j := by
  simp only [symmetricDiffComb_apply, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [smul_add]
  abel

/-- Subtractivity of `symmetricDiffComb`. -/
@[simp]
theorem symmetricDiffComb_sub (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (u v : ℤ → V) (j : ℤ) :
    symmetricDiffComb M D dx (fun k ↦ u k - v k) j =
      symmetricDiffComb M D dx u j - symmetricDiffComb M D dx v j := by
  simp only [symmetricDiffComb_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [smul_sub]
  abel

/-- Real scalar homogeneity of `symmetricDiffComb`. -/
@[simp]
theorem symmetricDiffComb_smul (M : ℕ) (D : ℕ → ℝ) (dx c : ℝ) (u : ℤ → V) (j : ℤ) :
    symmetricDiffComb M D dx (fun k ↦ c • u k) j = c • symmetricDiffComb M D dx u j := by
  simp only [symmetricDiffComb_apply, Finset.smul_sum, smul_sub, smul_add, smul_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (dx ^ 2)⁻¹ * (D m / (m : ℝ) ^ 2 * c) =
      c * ((dx ^ 2)⁻¹ * (D m / (m : ℝ) ^ 2)) by ring,
    show (dx ^ 2)⁻¹ * (D m / (m : ℝ) ^ 2 * (2 * c)) =
      c * ((dx ^ 2)⁻¹ * (D m / (m : ℝ) ^ 2 * 2)) by ring]

/-- Translation invariance of `symmetricDiffComb`. -/
theorem symmetricDiffComb_shift (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) (u : ℤ → V) (a j : ℤ) :
    symmetricDiffComb M D dx (fun k ↦ u (k + a)) j = symmetricDiffComb M D dx u (j + a) := by
  simp only [symmetricDiffComb_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show j + (m : ℤ) + a = j + a + (m : ℤ) by ring,
    show j - (m : ℤ) + a = j + a - (m : ℤ) by ring]

/-- Stencil locality: `symmetricDiffComb M D dx u j` depends only on `u (j + k)` for `|k| ≤ M`. -/
theorem symmetricDiffComb_congr {M : ℕ} {D : ℕ → ℝ} {dx : ℝ} {u v : ℤ → V} {j : ℤ}
    (huv : ∀ k : ℤ, |k| ≤ M → u (j + k) = v (j + k)) :
    symmetricDiffComb M D dx u j = symmetricDiffComb M D dx v j := by
  simp only [symmetricDiffComb_apply]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hpos : u (j + m) = v (j + m) := huv m (by rw [abs_le]; omega)
  have hctr : u j = v j := by simpa using huv 0 (by simp)
  have hneg : u (j - m) = v (j - m) := by
    simpa [sub_eq_add_neg] using huv (-m) (by rw [abs_le]; omega)
  rw [hpos, hctr, hneg]

end SymmetricDiffComb

section FourierSymbol

/-- Fourier diffusion symbol `-4 * ∑ m ∈ Icc 1 M, (D m / m²) * sin²(m * θ / 2)`. -/
noncomputable def diffusionSymbol (M : ℕ) (D : ℕ → ℝ) (θ : ℝ) : ℝ :=
  -4 * ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) * Real.sin ((m : ℝ) * θ / 2) ^ 2

theorem diffusionSymbol_def (M : ℕ) (D : ℕ → ℝ) :
    diffusionSymbol M D = fun θ ↦
      -4 * ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
  rfl

@[grind =]
theorem diffusionSymbol_apply (M : ℕ) (D : ℕ → ℝ) (θ : ℝ) :
    diffusionSymbol M D θ =
      -4 * ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
  rfl

/-- Vanishing of the Fourier diffusion symbol at zero frequency: `diffusionSymbol M D 0 = 0`. -/
@[simp, grind =]
theorem diffusionSymbol_zero (M : ℕ) (D : ℕ → ℝ) : diffusionSymbol M D 0 = 0 := by
  simp [diffusionSymbol]

/-- Reflection symmetry of the Fourier diffusion symbol: `diffusionSymbol M D (-θ) = ...`. -/
theorem diffusionSymbol_neg (M : ℕ) (D : ℕ → ℝ) (θ : ℝ) :
    diffusionSymbol M D (-θ) = diffusionSymbol M D θ := by
  simp only [diffusionSymbol_apply, mul_neg, neg_div, Real.sin_neg, neg_sq]

/-- Cosine representation of `diffusionSymbol`:
`diffusionSymbol M D θ = -2 * ∑ m ∈ Icc 1 M, (D m / m²) * (1 - cos (m * θ))`. -/
theorem diffusionSymbol_eq_cos (M : ℕ) (D : ℕ → ℝ) (θ : ℝ) :
    diffusionSymbol M D θ =
      -2 * ∑ m ∈ Finset.Icc 1 M, (D m / (m : ℝ) ^ 2) * (1 - Real.cos ((m : ℝ) * θ)) := by
  rw [diffusionSymbol_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcos : Real.cos ((m : ℝ) * θ) = 1 - 2 * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((m : ℝ) * θ / 2)
    rw [show 2 * ((m : ℝ) * θ / 2) = (m : ℝ) * θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * θ / 2)]
  rw [hcos]
  ring

private lemma complex_exp_add_neg_sub_two (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) - 2 =
      ((-4 * Real.sin (x / 2) ^ 2 : ℝ) : ℂ) := by
  have hcos_c : Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) =
      (2 * Real.cos x : ℝ) := by
    have h1 : Complex.exp (Complex.I * (x : ℂ)) = Real.cos x + Real.sin x * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (-(Complex.I * (x : ℂ))) = Real.cos x - Real.sin x * Complex.I := by
      rw [show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, h2]
    push_cast; ring
  have hcos_r : 2 * Real.cos x - 2 = -4 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [hcos_c]
  push_cast
  have hc : ((2 * Real.cos x - 2 : ℝ) : ℂ) = ((-4 * Real.sin (x / 2) ^ 2 : ℝ) : ℂ) :=
    congrArg Complex.ofReal hcos_r
  simpa using hc

/-- Exact action of `symmetricDiffComb` on the complex Fourier mode `k ↦ exp (I * k * θ)`. -/
theorem symmetricDiffComb_fourierMode (M : ℕ) (D : ℕ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (θ : ℝ) (j : ℤ) :
    symmetricDiffComb M D dx (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) j =
      ((diffusionSymbol M D θ : ℂ) / (dx : ℂ) ^ 2) *
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
  have hdx_c : (dx : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hdx)
  rw [symmetricDiffComb_apply, Complex.real_smul]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (D m / (m : ℝ) ^ 2) •
        (Complex.exp (Complex.I * ((j + m : ℤ) : ℂ) * (θ : ℂ)) -
          (2 : ℝ) • Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) +
          Complex.exp (Complex.I * ((j - m : ℤ) : ℂ) * (θ : ℂ))) =
      (((D m / (m : ℝ) ^ 2) * (-4 * Real.sin ((m : ℝ) * θ / 2) ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := fun m _ ↦ by
    rw [Complex.real_smul, Complex.real_smul]
    have hp : Complex.exp (Complex.I * ((j + m : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hm : Complex.exp (Complex.I * ((j - m : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hp, hm]
    have hfac : Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) -
        ((2 : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) +
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
          (Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) +
            Complex.exp (-(Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) - 2) := by
      push_cast
      ring
    rw [hfac, complex_exp_add_neg_sub_two ((m : ℝ) * θ)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hsym_r : ∑ m ∈ Finset.Icc 1 M,
      (D m / (m : ℝ) ^ 2) * (-4 * Real.sin ((m : ℝ) * θ / 2) ^ 2) =
      diffusionSymbol M D θ := by
    rw [diffusionSymbol_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsym_r]
  push_cast
  have hdiv : ((dx : ℂ) ^ 2)⁻¹ * (diffusionSymbol M D θ : ℂ) =
      (diffusionSymbol M D θ : ℂ) / (dx : ℂ) ^ 2 := by
    rw [eq_div_iff hdx_c, mul_right_comm, inv_mul_cancel₀ hdx_c, one_mul]
  rw [← mul_assoc, hdiv]

end FourierSymbol

/-! ### 2. Odd-Even / Two-Periodic Decoupling and $h$-Ellipticity -/

section OddEvenDecoupling

/-- Nyquist evaluation of the Fourier diffusion symbol: only odd stencil offsets contribute at
`θ = π`. -/
theorem diffusionSymbol_pi (M : ℕ) (D : ℕ → ℝ) :
    diffusionSymbol M D Real.pi =
      -4 * ∑ m ∈ Finset.Icc 1 M, if Odd m then D m / (m : ℝ) ^ 2 else 0 := by
  rw [diffusionSymbol_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnot : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    simp only [hnot, ↓reduceIte]
    have hsin : Real.sin (((k + k : ℕ) : ℝ) * Real.pi / 2) = 0 := by
      have harg : ((k + k : ℕ) : ℝ) * Real.pi / 2 = (k : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg]
      exact Real.sin_nat_mul_pi k
    rw [hsin]
    ring
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    have harg : ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2 = (k : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm k 2,
      pow_mul, neg_one_sq, one_pow, mul_one]

/-- Two-periodic decoupling: on any 2-periodic grid function `u (k + 2) = u k`, all even stencil
offsets in `symmetricDiffComb` vanish identically. -/
theorem symmetricDiffComb_twoPeriodic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℕ) (D : ℕ → ℝ) (dx : ℝ) {u : ℤ → V} (hu : ∀ k : ℤ, u (k + 2) = u k) (j : ℤ) :
    symmetricDiffComb M D dx u j =
      (dx ^ 2)⁻¹ • ∑ m ∈ Finset.Icc 1 M,
        if Odd m then (D m / (m : ℝ) ^ 2) • (u (j + m) - (2 : ℝ) • u j + u (j - m)) else 0 := by
  have hu_step : ∀ (r : ℕ) (k : ℤ), u (k + 2 * (r : ℤ)) = u k := fun r k ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show k + 2 * ((r + 1 : ℕ) : ℤ) = (k + 2 * (r : ℤ)) + 2 by push_cast; ring, hu, ih]
  have hu_sub_step : ∀ (r : ℕ) (k : ℤ), u (k - 2 * (r : ℤ)) = u k := fun r k ↦ by
    have := hu_step r (k - 2 * (r : ℤ))
    simpa [sub_add_cancel] using this.symm
  rw [symmetricDiffComb_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
  · simp only [Nat.not_odd_iff_even.mpr ⟨r, rfl⟩, ↓reduceIte]
    have hp : u (j + ((r + r : ℕ) : ℤ)) = u j := by
      rw [show j + ((r + r : ℕ) : ℤ) = j + 2 * (r : ℤ) by push_cast; ring, hu_step]
    have hm : u (j - ((r + r : ℕ) : ℤ)) = u j := by
      rw [show j - ((r + r : ℕ) : ℤ) = j - 2 * (r : ℤ) by push_cast; ring, hu_sub_step]
    rw [hp, hm]
    have h0 : u j - (2 : ℝ) • u j + u j = 0 := by rw [two_smul]; abel
    rw [h0, smul_zero]
  · simp only [hodd, ↓reduceIte]

private lemma neg_one_zpow_add_two (k : ℤ) : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

private lemma neg_one_zpow_odd_bracket {m : ℕ} (hm : Odd m) (j : ℤ) :
    (-1 : ℝ) ^ (j + m) - (2 : ℝ) • (-1 : ℝ) ^ j + (-1 : ℝ) ^ (j - m) = -4 * (-1 : ℝ) ^ j := by
  obtain ⟨r, rfl⟩ := hm
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hp : (-1 : ℝ) ^ (j + ((2 * r + 1 : ℕ) : ℤ)) = -((-1 : ℝ) ^ j) := by
    rw [zpow_add₀ hne, zpow_natCast, Odd.neg_one_pow ⟨r, rfl⟩]
    ring
  have hm' : (-1 : ℝ) ^ (j - ((2 * r + 1 : ℕ) : ℤ)) = -((-1 : ℝ) ^ j) := by
    rw [zpow_sub₀ hne, zpow_natCast, Odd.neg_one_pow ⟨r, rfl⟩]
    ring
  rw [hp, hm', smul_eq_mul]
  ring

/-- Action of `symmetricDiffComb` on the alternating checkerboard mode `k ↦ (-1)^k`. -/
theorem symmetricDiffComb_alternating (M : ℕ) (D : ℕ → ℝ) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) :
    symmetricDiffComb M D dx (fun k : ℤ ↦ (-1 : ℝ) ^ k) j =
      (diffusionSymbol M D Real.pi / dx ^ 2) * (-1 : ℝ) ^ j := by
  rw [symmetricDiffComb_twoPeriodic M D dx neg_one_zpow_add_two j, smul_eq_mul,
    diffusionSymbol_pi]
  have hsum : ∑ m ∈ Finset.Icc 1 M, (if Odd m then (D m / (m : ℝ) ^ 2) •
        ((-1 : ℝ) ^ (j + m) - (2 : ℝ) • (-1 : ℝ) ^ j + (-1 : ℝ) ^ (j - m)) else 0) =
      (-4 * ∑ m ∈ Finset.Icc 1 M, if Odd m then D m / (m : ℝ) ^ 2 else 0) * (-1 : ℝ) ^ j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · rw [smul_eq_mul, neg_one_zpow_odd_bracket hm j]
      ring
    · simp
  rw [hsum]
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  rw [← mul_assoc]
  congr 1
  rw [eq_div_iff hdx2, mul_right_comm, inv_mul_cancel₀ hdx2, one_mul]

/-- Characterization of checkerboard annihilation: `symmetricDiffComb` annihilates `(-1)^k`
everywhere if and only if `diffusionSymbol M D π = 0`. -/
theorem symmetricDiffComb_alternating_eq_zero_iff {M : ℕ} {D : ℕ → ℝ} {dx : ℝ}
    (hdx : dx ≠ 0) :
    (∀ j : ℤ, symmetricDiffComb M D dx (fun k : ℤ ↦ (-1 : ℝ) ^ k) j = 0) ↔
      diffusionSymbol M D Real.pi = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [symmetricDiffComb_alternating M D hdx 0, zpow_zero, mul_one,
      div_eq_zero_iff] at h0
    exact h0.resolve_right (pow_ne_zero 2 hdx)
  · intro hpi j
    rw [symmetricDiffComb_alternating M D hdx j, hpi, zero_div, zero_mul]

/-- Characterization of Nyquist vanishing of `diffusionSymbol` in terms of odd stencil weights. -/
theorem diffusionSymbol_pi_eq_zero_iff (M : ℕ) (D : ℕ → ℝ) :
    diffusionSymbol M D Real.pi = 0 ↔
      ∑ m ∈ Finset.Icc 1 M, (if Odd m then D m / (m : ℝ) ^ 2 else 0) = 0 := by
  rw [diffusionSymbol_pi, mul_eq_zero, or_iff_right (by norm_num)]

/-- Sufficient condition for strict Nyquist damping: nonnegative odd-offset weights with at least
one strictly positive odd-offset weight force `diffusionSymbol M D π < 0`. -/
theorem diffusionSymbol_pi_neg_of_odd_nonneg {M : ℕ} {D : ℕ → ℝ}
    (hnn : ∀ m ∈ Finset.Icc 1 M, Odd m → 0 ≤ D m)
    (hpos : ∃ m ∈ Finset.Icc 1 M, Odd m ∧ 0 < D m) :
    diffusionSymbol M D Real.pi < 0 := by
  rw [diffusionSymbol_pi]
  obtain ⟨m₀, hm₀_mem, hm₀_odd, hm₀_pos⟩ := hpos
  have hterm_nn : ∀ m ∈ Finset.Icc 1 M,
      0 ≤ (if Odd m then D m / (m : ℝ) ^ 2 else 0) := fun m hm ↦ by
    split_ifs with hodd
    · exact div_nonneg (hnn m hm hodd) (sq_nonneg _)
    · exact le_rfl
  have hm₀_pos_term : 0 < if Odd m₀ then D m₀ / (m₀ : ℝ) ^ 2 else 0 := by
    simp only [hm₀_odd, ↓reduceIte]
    have hm₀_ge : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀_mem).1
    positivity
  have hsum_pos : 0 < ∑ m ∈ Finset.Icc 1 M, if Odd m then D m / (m : ℝ) ^ 2 else 0 :=
    lt_of_lt_of_le hm₀_pos_term (Finset.single_le_sum hterm_nn hm₀_mem)
  linarith

/-- High-frequency $h$-ellipticity for an even dissipative real Fourier diffusion symbol `F`:
`F θ < 0` for all `θ ∈ [π / 2, π]` (which by evenness controls the full 1D high-frequency band
`[-π, -π / 2] ∪ [π / 2, π]`). -/
def IsHEllipticSymbol (F : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, F θ < 0

theorem isHEllipticSymbol_def (F : ℝ → ℝ) :
    IsHEllipticSymbol F = ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, F θ < 0 := by
  rfl

theorem isHEllipticSymbol_iff (F : ℝ → ℝ) :
    IsHEllipticSymbol F ↔ ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, F θ < 0 :=
  Iff.rfl

/-- Any $h$-elliptic symbol is strictly negative at the Nyquist frequency `π`. -/
theorem IsHEllipticSymbol.nyquist_neg {F : ℝ → ℝ} (hF : IsHEllipticSymbol F) :
    F Real.pi < 0 :=
  hF Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩

/-- Any $h$-elliptic symbol is nonzero at the Nyquist frequency `π`. -/
theorem IsHEllipticSymbol.nyquist_ne_zero {F : ℝ → ℝ} (hF : IsHEllipticSymbol F) :
    F Real.pi ≠ 0 :=
  hF.nyquist_neg.ne

end OddEvenDecoupling

/-! ### 3. Canonical Sixth-Order 7-Point Diffusion Stencil -/

section SixthOrderStencil

/-- Canonical 6th-order symmetric diffusion weights `(3/2, -3/5, 1/10)` for offsets `m = 1, 2, 3`,
vanishing for other offsets. -/
noncomputable def sixthDiffusionWeights (m : ℕ) : ℝ :=
  if m = 1 then 3 / 2 else if m = 2 then -(3 / 5) else if m = 3 then 1 / 10 else 0

theorem sixthDiffusionWeights_def (m : ℕ) :
    sixthDiffusionWeights m =
      if m = 1 then 3 / 2 else if m = 2 then -(3 / 5) else if m = 3 then 1 / 10 else 0 := by
  rfl

@[simp, grind =]
theorem sixthDiffusionWeights_zero : sixthDiffusionWeights 0 = 0 := by
  norm_num [sixthDiffusionWeights]

@[simp, grind =]
theorem sixthDiffusionWeights_one : sixthDiffusionWeights 1 = 3 / 2 := by
  norm_num [sixthDiffusionWeights]

@[simp, grind =]
theorem sixthDiffusionWeights_two : sixthDiffusionWeights 2 = -(3 / 5) := by
  norm_num [sixthDiffusionWeights]

@[simp, grind =]
theorem sixthDiffusionWeights_three : sixthDiffusionWeights 3 = 1 / 10 := by
  norm_num [sixthDiffusionWeights]

/-- Vanishing of `sixthDiffusionWeights m` for `3 < m`. -/
theorem sixthDiffusionWeights_of_gt {m : ℕ} (hm : 3 < m) : sixthDiffusionWeights m = 0 := by
  simp only [sixthDiffusionWeights]
  split_ifs <;> first | rfl | omega

/-- Explicit 7-point symmetric stencil expansion of `symmetricDiffComb 3 sixthDiffusionWeights`. -/
theorem symmetricDiffComb_sixth_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u : ℤ → V) (j : ℤ) :
    symmetricDiffComb 3 sixthDiffusionWeights dx u j = (dx ^ 2)⁻¹ •
      ((1 / 90 : ℝ) • u (j + 3) - (3 / 20 : ℝ) • u (j + 2) + (3 / 2 : ℝ) • u (j + 1) -
        (49 / 18 : ℝ) • u j + (3 / 2 : ℝ) • u (j - 1) - (3 / 20 : ℝ) • u (j - 2) +
        (1 / 90 : ℝ) • u (j - 3)) := by
  rw [symmetricDiffComb_apply]
  congr 1
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [sixthDiffusionWeights_one, sixthDiffusionWeights_two, sixthDiffusionWeights_three,
    Nat.cast_one, Nat.cast_ofNat]
  norm_num only
  simp only [smul_add, smul_sub, smul_smul]
  norm_num only
  have hc : -((3 : ℝ) • u j) + -((-(3 / 10 : ℝ)) • u j) + -((1 / 45 : ℝ) • u j) =
      -((49 / 18 : ℝ) • u j) := by
    have hcoeff : (-(3 : ℝ) + -(-(3 / 10 : ℝ)) + -(1 / 45 : ℝ)) = -(49 / 18 : ℝ) := by norm_num
    rw [← neg_smul, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul, hcoeff, neg_smul]
  have hreord : (3 / 2 : ℝ) • u (j + 1) - (3 : ℝ) • u j + (3 / 2 : ℝ) • u (j - 1) +
      ((-(3 / 20 : ℝ)) • u (j + 2) - (-(3 / 10 : ℝ)) • u j +
        (-(3 / 20 : ℝ)) • u (j - 2) +
      ((1 / 90 : ℝ) • u (j + 3) - (1 / 45 : ℝ) • u j + (1 / 90 : ℝ) • u (j - 3))) =
      (1 / 90 : ℝ) • u (j + 3) + -((3 / 20 : ℝ) • u (j + 2)) +
        (3 / 2 : ℝ) • u (j + 1) +
        (-((3 : ℝ) • u j) + -((-(3 / 10 : ℝ)) • u j) + -((1 / 45 : ℝ) • u j)) +
        (3 / 2 : ℝ) • u (j - 1) + -((3 / 20 : ℝ) • u (j - 2)) +
        (1 / 90 : ℝ) • u (j - 3) := by
    simp only [neg_smul]; abel
  rw [hreord, hc]
  simp only [← sub_eq_add_neg]

/-- Equivalence between `symmetricDiffComb 3 sixthDiffusionWeights` on a uniform grid
`k ↦ u (x₀ + k * dx)` and the 3-term truncated hyperbolic Laplacian
`truncatedArsinhLaplacian1D 3`. -/
theorem symmetricDiffComb_sixth_eq_truncatedArsinh (u : ℝ → ℝ) (x₀ dx : ℝ) (j : ℤ) :
    symmetricDiffComb 3 sixthDiffusionWeights dx (fun k ↦ u (x₀ + (k : ℝ) * dx)) j =
      truncatedArsinhLaplacian1D 3 dx u (x₀ + (j : ℝ) * dx) := by
  rw [symmetricDiffComb_sixth_apply, truncatedArsinhLaplacian1D_def]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [arsinhHalfSqCoeff_one, arsinhHalfSqCoeff_two, arsinhHalfSqCoeff_three,
    evenCenteredDiff_one, evenCenteredDiff_two, evenCenteredDiff_three,
    smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat, Int.cast_ofNat,
    zpow_neg, zpow_ofNat]
  congr 1
  have hp1 : x₀ + ((j + 1 : ℤ) : ℝ) * dx = x₀ + (j : ℝ) * dx + dx := by push_cast; ring
  have hm1 : x₀ + ((j - 1 : ℤ) : ℝ) * dx = x₀ + (j : ℝ) * dx - dx := by push_cast; ring
  have hp2 : x₀ + ((j + 2 : ℤ) : ℝ) * dx = x₀ + (j : ℝ) * dx + 2 * dx := by push_cast; ring
  have hm2 : x₀ + ((j - 2 : ℤ) : ℝ) * dx = x₀ + (j : ℝ) * dx - 2 * dx := by push_cast; ring
  have hp3 : x₀ + ((j + 3 : ℤ) : ℝ) * dx = x₀ + (j : ℝ) * dx + 3 * dx := by push_cast; ring
  have hm3 : x₀ + ((j - 3 : ℤ) : ℝ) * dx = x₀ + (j : ℝ) * dx - 3 * dx := by push_cast; ring
  rw [hp1, hm1, hp2, hm2, hp3, hm3]
  ring

/-- Sixth-order spatial consistency of `symmetricDiffComb 3 sixthDiffusionWeights` for `C^8`
functions: error is `O(h^6)` as `h → 0`, `h ≠ 0`. -/
theorem symmetricDiffComb_sixth_sub_iteratedDeriv_isBigO {u : ℝ → ℝ}
    (hu : ContDiff ℝ 8 u) (x₀ : ℝ) :
    (fun h : ℝ ↦
      symmetricDiffComb 3 sixthDiffusionWeights h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 -
        iteratedDeriv 2 u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
  have hcons := truncatedArsinhLaplacian1D_sub_deriv2_isBigO (p := 3) (by norm_num) hu x₀
  refine hcons.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  have h0 := symmetricDiffComb_sixth_eq_truncatedArsinh u x₀ h 0
  simpa using h0.symm

/-- Polynomial exactness of `symmetricDiffComb 3 sixthDiffusionWeights` on monomials of degree
`d < 8`. -/
theorem symmetricDiffComb_sixth_pow_eq_iteratedDeriv {d : ℕ} (hd : d < 8) {h : ℝ} (hh : h ≠ 0) :
    symmetricDiffComb 3 sixthDiffusionWeights h (fun k : ℤ ↦ ((k : ℝ) * h) ^ d) 0 =
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) 0 := by
  have h0 := symmetricDiffComb_sixth_eq_truncatedArsinh (fun t : ℝ ↦ t ^ d) 0 h 0
  simp only [zero_add, Int.cast_zero, zero_mul] at h0
  rw [h0]
  exact truncatedArsinhLaplacian1D_pow_eq_iteratedDeriv (p := 3) hd hh

/-- Sharp leading truncation error `72 * h^6` of `symmetricDiffComb 3 sixthDiffusionWeights` on
`t ↦ t^8`. -/
theorem symmetricDiffComb_sixth_pow_leading_error {h : ℝ} (hh : h ≠ 0) :
    symmetricDiffComb 3 sixthDiffusionWeights h (fun k : ℤ ↦ ((k : ℝ) * h) ^ 8) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 8) 0 =
      72 * h ^ 6 := by
  have h0 := symmetricDiffComb_sixth_eq_truncatedArsinh (fun t : ℝ ↦ t ^ 8) 0 h 0
  simp only [zero_add, Int.cast_zero, zero_mul] at h0
  rw [h0]
  have hlead := (truncatedArsinhLaplacian1D_pow_leading_error (p := 3) (by norm_num) hh).1
  rw [hlead]
  norm_num [arsinhHalfSqCoeff_four, Nat.factorial]

private lemma sin_two_mul_sq (x : ℝ) :
    Real.sin (2 * x) ^ 2 = 4 * Real.sin x ^ 2 - 4 * Real.sin x ^ 4 := by
  rw [Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']
  ring

private lemma sin_three_mul_sq (x : ℝ) :
    Real.sin (3 * x) ^ 2 =
      9 * Real.sin x ^ 2 - 24 * Real.sin x ^ 4 + 16 * Real.sin x ^ 6 := by
  rw [Real.sin_three_mul]
  ring

/-- Factored trigonometric representation of the 6th-order Fourier diffusion symbol. -/
theorem diffusionSymbol_sixth_eq (θ : ℝ) :
    diffusionSymbol 3 sixthDiffusionWeights θ =
      -4 * Real.sin (θ / 2) ^ 2 *
        (1 + (1 / 3 : ℝ) * Real.sin (θ / 2) ^ 2 + (8 / 45 : ℝ) * Real.sin (θ / 2) ^ 4) := by
  rw [diffusionSymbol_apply]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [sixthDiffusionWeights_one, sixthDiffusionWeights_two, sixthDiffusionWeights_three,
    Nat.cast_one, Nat.cast_ofNat]
  rw [show (1 : ℝ) * θ / 2 = θ / 2 by ring,
    show (2 : ℝ) * θ / 2 = 2 * (θ / 2) by ring,
    show (3 : ℝ) * θ / 2 = 3 * (θ / 2) by ring,
    sin_two_mul_sq, sin_three_mul_sq]
  ring

/-- The 6th-order Fourier diffusion symbol provides at least as much damping as the standard
3-point Laplacian symbol `-4 * sin²(θ / 2)` at every frequency `θ`. -/
theorem diffusionSymbol_sixth_le (θ : ℝ) :
    diffusionSymbol 3 sixthDiffusionWeights θ ≤ -4 * Real.sin (θ / 2) ^ 2 := by
  rw [diffusionSymbol_sixth_eq]
  have hs : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
  have hpoly : 1 ≤
      1 + (1 / 3 : ℝ) * Real.sin (θ / 2) ^ 2 + (8 / 45 : ℝ) * Real.sin (θ / 2) ^ 4 := by
    have h4 : 0 ≤ Real.sin (θ / 2) ^ 4 := by positivity
    linarith
  nlinarith

/-- Nonpositivity of the 6th-order Fourier diffusion symbol at every frequency `θ`. -/
theorem diffusionSymbol_sixth_nonpos (θ : ℝ) :
    diffusionSymbol 3 sixthDiffusionWeights θ ≤ 0 := by
  have hle := diffusionSymbol_sixth_le θ
  have hs : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
  linarith

/-- Strict negativity of the 6th-order Fourier diffusion symbol on `(0, 2π)`. -/
theorem diffusionSymbol_sixth_neg_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    diffusionSymbol 3 sixthDiffusionWeights θ < 0 := by
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hle := diffusionSymbol_sixth_le θ
  nlinarith [sq_pos_of_pos hsin]

/-- The 6th-order 7-point stencil has an $h$-elliptic Fourier diffusion symbol. -/
theorem diffusionSymbol_sixth_isHElliptic :
    IsHEllipticSymbol (diffusionSymbol 3 sixthDiffusionWeights) := by
  intro θ hθ
  exact diffusionSymbol_sixth_neg_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
    by linarith [Real.pi_pos, hθ.2]⟩

/-- Exact Nyquist damping value `-272 / 45` of the 6th-order Fourier diffusion symbol. -/
theorem diffusionSymbol_sixth_pi :
    diffusionSymbol 3 sixthDiffusionWeights Real.pi = -(272 / 45) := by
  rw [diffusionSymbol_sixth_eq, Real.sin_pi_div_two]
  norm_num

end SixthOrderStencil

/-! ### 4. Two-Grid-Step Central Stencil Sharpness Witness -/

section TwoDxCentralWitness

/-- Stencil weights for the `2 * dx` central second-difference operator: `1` at offset `m = 2`
and `0` elsewhere. -/
def twoDxCentralWeights (m : ℕ) : ℝ :=
  if m = 2 then 1 else 0

theorem twoDxCentralWeights_def (m : ℕ) :
    twoDxCentralWeights m = if m = 2 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem twoDxCentralWeights_two : twoDxCentralWeights 2 = 1 := by
  norm_num [twoDxCentralWeights]

/-- Vanishing of `twoDxCentralWeights m` away from `m = 2`. -/
theorem twoDxCentralWeights_of_ne {m : ℕ} (hm : m ≠ 2) : twoDxCentralWeights m = 0 := by
  simp [twoDxCentralWeights, hm]

/-- Exact Fourier diffusion symbol `-sin² θ` of the `2 * dx` central stencil for `2 ≤ M`. -/
theorem diffusionSymbol_twoDxCentral {M : ℕ} (hM : 2 ≤ M) (θ : ℝ) :
    diffusionSymbol M twoDxCentralWeights θ = -Real.sin θ ^ 2 := by
  rw [diffusionSymbol_apply]
  have h2mem : (2 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by norm_num, hM⟩
  have hsum : ∑ m ∈ Finset.Icc 1 M,
        (twoDxCentralWeights m / (m : ℝ) ^ 2) * Real.sin ((m : ℝ) * θ / 2) ^ 2 =
      (1 / 4 : ℝ) * Real.sin θ ^ 2 := by
    rw [Finset.sum_eq_single 2]
    · simp only [twoDxCentralWeights_two, Nat.cast_ofNat]
      rw [show (2 : ℝ) * θ / 2 = θ by ring]
      norm_num
    · intro m _ hm
      simp [twoDxCentralWeights_of_ne hm]
    · intro habs
      exact absurd h2mem habs
  rw [hsum]
  ring

/-- Vanishing of the `2 * dx` central stencil Fourier symbol at the Nyquist frequency `π`. -/
theorem diffusionSymbol_twoDxCentral_pi (M : ℕ) :
    diffusionSymbol M twoDxCentralWeights Real.pi = 0 := by
  rw [diffusionSymbol_pi]
  have h0 : ∑ m ∈ Finset.Icc 1 M, (if Odd m then twoDxCentralWeights m / (m : ℝ) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with hodd
      · have hne : m ≠ 2 := by
          rintro rfl
          exact (by decide : ¬ Odd 2) hodd
        simp [twoDxCentralWeights_of_ne hne]
      · rfl
  rw [h0, mul_zero]

/-- The `2 * dx` central stencil fails $h$-ellipticity for every truncation order `M`. -/
theorem not_isHEllipticSymbol_twoDxCentral (M : ℕ) :
    ¬ IsHEllipticSymbol (diffusionSymbol M twoDxCentralWeights) := by
  intro hhell
  exact hhell.nyquist_ne_zero (diffusionSymbol_twoDxCentral_pi M)

/-- The `2 * dx` central stencil annihilates the alternating checkerboard mode `(-1)^k`. -/
theorem symmetricDiffComb_twoDxCentral_alternating (M : ℕ) (dx : ℝ) (j : ℤ) :
    symmetricDiffComb M twoDxCentralWeights dx (fun k : ℤ ↦ (-1 : ℝ) ^ k) j = 0 := by
  rw [symmetricDiffComb_apply]
  have h0 : ∑ m ∈ Finset.Icc 1 M, (twoDxCentralWeights m / (m : ℝ) ^ 2) •
      ((-1 : ℝ) ^ (j + m) - (2 : ℝ) • (-1 : ℝ) ^ j + (-1 : ℝ) ^ (j - m)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m = 2
    · subst hm
      rw [show ((-1 : ℝ) ^ (j + (2 : ℕ)) - (2 : ℝ) • (-1 : ℝ) ^ j + (-1 : ℝ) ^ (j - (2 : ℕ))) =
          0 by
        rw [Nat.cast_ofNat, neg_one_zpow_add_two,
          show (-1 : ℝ) ^ (j - 2) = (-1 : ℝ) ^ j by
            have := neg_one_zpow_add_two (j - 2)
            simpa [sub_add_cancel] using this.symm, smul_eq_mul]
        ring, smul_zero]
    · simp [twoDxCentralWeights_of_ne hm]
  rw [h0, smul_zero]

/-- The `2 * dx` central stencil is nevertheless second-order consistent near `θ = 0`:
`diffusionSymbol M twoDxCentralWeights θ + θ² = O(θ⁴)` for `2 ≤ M`. -/
theorem diffusionSymbol_twoDxCentral_taylor_isBigO {M : ℕ} (hM : 2 ≤ M) :
    (fun θ : ℝ ↦ diffusionSymbol M twoDxCentralWeights θ + θ ^ 2) =O[𝓝 0]
      (fun θ : ℝ ↦ θ ^ 4) := by
  have hsin_sub : (fun θ : ℝ ↦ Real.sin θ - θ) =O[𝓝 0] (fun θ : ℝ ↦ θ ^ 3) := by
    have htay : (fun θ : ℝ ↦ Real.sin θ - taylorWithinEval Real.sin 2 univ 0 θ) =O[𝓝 0]
        (fun θ : ℝ ↦ θ ^ 3) := by
      have hlo : (fun θ : ℝ ↦ Real.sin θ - taylorWithinEval Real.sin 3 univ 0 θ) =O[𝓝 0]
          (fun θ : ℝ ↦ θ ^ 3) := by
        simpa using (taylor_isLittleO_univ (x₀ := 0) (n := 3) Real.contDiff_sin).isBigO
      have hterm := (Asymptotics.isBigO_refl (fun θ : ℝ ↦ θ ^ 3) (𝓝 0)).const_mul_left
        (((3 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 3 Real.sin 0)
      refine (hlo.add hterm).congr_left fun θ ↦ ?_
      rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, sub_zero,
        show (2 : ℕ) + 1 = 3 by rfl]
      ring
    refine htay.congr_left fun θ ↦ ?_
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hd1 : deriv Real.sin 0 = 1 := by simp [Real.deriv_sin]
    have hd2 : iteratedDeriv 2 Real.sin 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]; simp
    simp [iteratedDerivWithin_univ, iteratedDeriv_one, hd1, hd2]
  have hsin_add : (fun θ : ℝ ↦ Real.sin θ + θ) =O[𝓝 0] (fun θ ↦ θ) := by
    have hsin_O : (fun θ : ℝ ↦ Real.sin θ) =O[𝓝 0] (fun θ ↦ θ) := by
      simpa using (Real.hasDerivAt_sin 0).differentiableAt.isBigO_sub
    exact hsin_O.add (Asymptotics.isBigO_refl _ _)
  have hsq : (fun θ : ℝ ↦ -Real.sin θ ^ 2 + θ ^ 2) =O[𝓝 0] (fun θ : ℝ ↦ θ ^ 4) := by
    refine ((hsin_sub.mul hsin_add).neg_left).congr (fun θ ↦ by ring) (fun θ ↦ by ring)
  refine hsq.congr_left fun θ ↦ ?_
  rw [diffusionSymbol_twoDxCentral hM θ]

end TwoDxCentralWitness

end PaperLib.NumericalAnalysis
