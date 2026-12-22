module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Wright's Circle Method: Saddle-Point Coefficients and Contour Expansion

This module defines the Wright asymptotic coefficients `Asymptotics.wrightCoeff` and combined
polynomial coefficients `Asymptotics.wrightPolyCoeff`, establishes their algebraic scaling and
nondegeneracy properties, and proves the all-orders saddle-point contour integral expansion
`Asymptotics.isBigO_saddle_integral` for
$$I_j(M) = \int_{-\Delta}^{\Delta} (1 + i u)^{j - 1}
\exp\bigl(M((1 + i u) + (1 + i u)^{-1})\bigr)\,du$$
as $M \to +\infty$ by planar homotopy contour deformation to the unit-circle arc, ODE Taylor
coefficient matching for $g_j(x) = \cos(2j \arcsin x) / \sqrt{1 - x^2}$, and Gaussian moment
evaluation.

## Main declarations

- **Wright coefficients (`Asymptotics`)**: `wrightCoeff`, `wrightCoeff_def`,
  `Gamma_nat_add_half_sub_ne_zero`, `wrightCoeff_zero_A`, `wrightCoeff_zero_right`,
  `wrightCoeff_zero_zero`, `wrightCoeff_scale`, `wrightCoeff_one_zero_zero`,
  `wrightCoeff_one_zero_one`, `wrightPolyCoeff`, `wrightPolyCoeff_def`,
  `wrightPolyCoeff_zero`, `wrightPolyCoeff_zero_A`.
- **Saddle-point asymptotic expansion (`Asymptotics`)**: `isBigO_saddle_integral`.

## References

* Catherine H. Cossaboom, *Hook length biases for self-conjugate partitions and partitions with
  distinct odd parts*, arXiv:2406.18480 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Wright Saddle-Point Coefficients -/

section WrightCoefficients

/-- Coefficient $w_{j, r}(A)$ in Wright's saddle-point asymptotic expansion:
$$w_{j, r}(A) = \frac{(-1 / (4\sqrt{A}))^r (\sqrt{A})^{j - 1/2}}{2\sqrt{\pi}}
\frac{\Gamma(j + 1/2 + r)}{r!\,\Gamma(j + 1/2 - r)}.$$ -/
@[expose] noncomputable def wrightCoeff (A : ℝ) (j r : ℕ) : ℝ :=
  ((-1 / (4 * Real.sqrt A)) ^ r * (Real.sqrt A) ^ ((j : ℝ) - 1 / 2) / (2 * Real.sqrt Real.pi)) *
    Real.Gamma ((j : ℝ) + 1 / 2 + r) / ((r.factorial : ℝ) * Real.Gamma ((j : ℝ) + 1 / 2 - r))

/-- Definitional unfolding of `wrightCoeff`. -/
theorem wrightCoeff_def (A : ℝ) (j r : ℕ) :
    wrightCoeff A j r =
      ((-1 / (4 * Real.sqrt A)) ^ r * (Real.sqrt A) ^ ((j : ℝ) - 1 / 2) /
          (2 * Real.sqrt Real.pi)) *
        Real.Gamma ((j : ℝ) + 1 / 2 + r) /
        ((r.factorial : ℝ) * Real.Gamma ((j : ℝ) + 1 / 2 - r)) :=
  rfl

/-- Half-integer shifted Gamma values $\Gamma(j + 1/2 - r)$ never vanish for
$j, r \in \mathbb{N}$. -/
theorem Gamma_nat_add_half_sub_ne_zero (j r : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2 - r) ≠ 0 := by
  refine Real.Gamma_ne_zero fun m hm ↦ ?_
  have h2 : (2 : ℝ) * ((j : ℝ) + 1 / 2 - r) = (2 : ℝ) * -(m : ℝ) := congrArg (2 * ·) hm
  have hZ : (2 * (j : ℤ) + 1 - 2 * (r : ℤ) : ℤ) = -2 * (m : ℤ) := by
    exact_mod_cast (by linarith : (2 * (j : ℝ) + 1 - 2 * (r : ℝ)) = -2 * (m : ℝ))
  omega

/-- Degeneracy of `wrightCoeff` at $A = 0$ from Mathlib totalized division/power at $0$. -/
@[simp, grind =]
theorem wrightCoeff_zero_A (j r : ℕ) : wrightCoeff 0 j r = 0 := by
  rw [wrightCoeff_def, Real.sqrt_zero, mul_zero, div_zero]
  rcases r with _ | r
  · have hj : (j : ℝ) - 1 / 2 ≠ 0 := fun h ↦ by
      have hZ : (2 * (j : ℤ) - 1 : ℤ) = 0 := by
        exact_mod_cast (by linarith : (2 * (j : ℝ) - 1) = 0)
      omega
    rw [Real.zero_rpow hj, mul_zero, zero_div, zero_mul, zero_div]
  · rw [zero_pow (Nat.succ_ne_zero r), zero_mul, zero_div, zero_mul, zero_div]

/-- At $r = 0$, `wrightCoeff A j 0` simplifies to $(\sqrt{A})^{j - 1/2} / (2\sqrt{\pi})$. -/
@[simp, grind =]
theorem wrightCoeff_zero_right (A : ℝ) (j : ℕ) :
    wrightCoeff A j 0 = (Real.sqrt A) ^ ((j : ℝ) - 1 / 2) / (2 * Real.sqrt Real.pi) := by
  rw [wrightCoeff_def, pow_zero, one_mul, Nat.cast_zero, add_zero, sub_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul]
  have hG : Real.Gamma ((j : ℝ) + 1 / 2) ≠ 0 := by simpa using Gamma_nat_add_half_sub_ne_zero j 0
  rw [mul_div_assoc, div_self hG, mul_one]

/-- At $j = 0$ and $r = 0$, `wrightCoeff A 0 0` simplifies to
$(\sqrt{A})^{-1/2} / (2\sqrt{\pi})$. -/
@[grind =]
theorem wrightCoeff_zero_zero (A : ℝ) :
    wrightCoeff A 0 0 = (Real.sqrt A) ^ (-(1 / 2 : ℝ)) / (2 * Real.sqrt Real.pi) := by
  rw [wrightCoeff_zero_right]; norm_num

/-- Scaling identity relating `wrightCoeff A j r` ($A > 0$) to `wrightCoeff 1 j r`. -/
theorem wrightCoeff_scale {A : ℝ} (hA : 0 < A) (j r : ℕ) :
    wrightCoeff A j r =
      A ^ (((j : ℝ) - 1 / 2 - (r : ℝ)) / 2) * wrightCoeff 1 j r := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [wrightCoeff_def, wrightCoeff_def, Real.sqrt_one, mul_one, Real.one_rpow, mul_one]
  have hpow : (-1 / (4 * Real.sqrt A)) ^ r = (-1 / 4 : ℝ) ^ r * (Real.sqrt A) ^ (-(r : ℝ)) := by
    rw [show (-1 / (4 * Real.sqrt A) : ℝ) = (-1 / 4 : ℝ) * (Real.sqrt A)⁻¹ by ring, mul_pow,
      inv_pow, Real.rpow_neg hsA.le, Real.rpow_natCast]
  have hA_pow : (Real.sqrt A) ^ (-(r : ℝ)) * (Real.sqrt A) ^ ((j : ℝ) - 1 / 2) =
      A ^ (((j : ℝ) - 1 / 2 - (r : ℝ)) / 2) := by
    rw [← Real.rpow_add hsA, Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]; congr 1; ring
  rw [hpow]
  calc ((-1 / 4 : ℝ) ^ r * (Real.sqrt A) ^ (-(r : ℝ)) * (Real.sqrt A) ^ ((j : ℝ) - 1 / 2) /
          (2 * Real.sqrt Real.pi)) * Real.Gamma ((j : ℝ) + 1 / 2 + r) /
          ((r.factorial : ℝ) * Real.Gamma ((j : ℝ) + 1 / 2 - r))
      = ((Real.sqrt A) ^ (-(r : ℝ)) * (Real.sqrt A) ^ ((j : ℝ) - 1 / 2)) *
          (((-1 / 4 : ℝ) ^ r / (2 * Real.sqrt Real.pi)) * Real.Gamma ((j : ℝ) + 1 / 2 + r) /
          ((r.factorial : ℝ) * Real.Gamma ((j : ℝ) + 1 / 2 - r))) := by ring
    _ = _ := by rw [hA_pow]

/-- Exact evaluation $w_{0, 0}(1) = \frac{1}{2\sqrt{\pi}}$. -/
theorem wrightCoeff_one_zero_zero : wrightCoeff 1 0 0 = 1 / (2 * Real.sqrt Real.pi) := by simp

/-- Exact evaluation $w_{0, 1}(1) = \frac{1}{32\sqrt{\pi}}$. -/
theorem wrightCoeff_one_zero_one : wrightCoeff 1 0 1 = 1 / (32 * Real.sqrt Real.pi) := by
  rw [wrightCoeff_def]
  simp only [Real.sqrt_one, mul_one, pow_one, Nat.cast_zero, zero_add, Real.one_rpow,
    Nat.cast_one, Nat.factorial_one, one_mul, zero_sub]
  have hG3 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hG1 : Real.Gamma (1 / 2 : ℝ) = (-1 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) := by
    have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h; linarith
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hGm : Real.Gamma (-(1 / 2 : ℝ)) ≠ 0 := by
    convert Gamma_nat_add_half_sub_ne_zero 0 1 using 2; norm_num
  rw [hG3, hG1]
  field_simp [hGm]; ring

/-- Combined coefficient of $n^{-r/2}$ in Wright's saddle-point asymptotic expansion:
$\sum_{j=0}^{r} a_j w_{j, r - j}(A)$. -/
@[expose] noncomputable def wrightPolyCoeff (A : ℝ) (a : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), a j * (wrightCoeff A j (r - j) : ℂ)

/-- Definitional unfolding of `wrightPolyCoeff`. -/
theorem wrightPolyCoeff_def (A : ℝ) (a : ℕ → ℂ) (r : ℕ) :
    wrightPolyCoeff A a r =
      ∑ j ∈ Finset.range (r + 1), a j * (wrightCoeff A j (r - j) : ℂ) :=
  rfl

/-- Leading combined Wright coefficient at $r = 0$. -/
@[simp, grind =]
theorem wrightPolyCoeff_zero (A : ℝ) (a : ℕ → ℂ) :
    wrightPolyCoeff A a 0 = a 0 * (wrightCoeff A 0 0 : ℂ) := by simp [wrightPolyCoeff_def]

/-- Degeneracy of `wrightPolyCoeff` at $A = 0$. -/
@[simp, grind =]
theorem wrightPolyCoeff_zero_A (a : ℕ → ℂ) (r : ℕ) :
    wrightPolyCoeff 0 a r = 0 := by simp [wrightPolyCoeff_def]

end WrightCoefficients

/-! ### 2. Contour Shift from Segment $1 + i[-\Delta, \Delta]$ to the Unit-Circle Arc -/

section ContourShift

private lemma cos_pos_on_arctan {Δ θ : ℝ} (hθ : θ ∈ Icc (-Real.arctan Δ) (Real.arctan Δ)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.arctan_lt_pi_div_two Δ, hθ.1],
      by linarith [Real.arctan_lt_pi_div_two Δ, hθ.2]⟩

private lemma one_add_tan_mul_I_eq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    1 + (Real.tan θ : ℂ) * Complex.I =
      ((Real.cos θ)⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.tan_eq_sin_div_cos,
    Complex.ofReal_div, mul_add, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hcos)]
  ring

private lemma segment_integral_eq_arctan {Δ : ℝ} (hΔ : 0 < Δ) (j : ℕ) (M : ℝ) :
    (∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
        Complex.exp ((M : ℂ) * ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) =
      ∫ θ in (-Real.arctan Δ)..(Real.arctan Δ),
        ((Real.cos θ ^ 2)⁻¹ : ℝ) •
          ((1 + (Real.tan θ : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
            Complex.exp ((M : ℂ) *
              ((1 + (Real.tan θ : ℂ) * Complex.I) + (1 + (Real.tan θ : ℂ) * Complex.I)⁻¹))) := by
  set α := Real.arctan Δ
  have hα_pos : 0 < α := Real.arctan_pos.mpr hΔ
  have hcont : ContinuousOn Real.tan (uIcc (-α) α) := fun θ hθ ↦ by
    rw [uIcc_of_le (by linarith)] at hθ
    exact (Real.continuousAt_tan.mpr (cos_pos_on_arctan hθ).ne').continuousWithinAt
  have hderiv : ∀ θ ∈ Ioo (min (-α) α) (max (-α) α),
      HasDerivAt Real.tan ((Real.cos θ ^ 2)⁻¹) θ := fun θ hθ ↦ by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hθ
    simpa [inv_pow] using Real.hasDerivAt_tan (cos_pos_on_arctan ⟨hθ.1.le, hθ.2.le⟩).ne'
  have hcomp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun u : ℝ ↦ (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
      Complex.exp ((M : ℂ) * ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))
    hcont hderiv (fun _ _ ↦ by positivity)
  rw [Real.tan_neg, Real.tan_arctan] at hcomp; exact hcomp.symm

private lemma homotopy_shift_identity {Δ : ℝ} (hΔ : 0 < Δ) (j : ℕ) (M : ℝ) :
    let α := Real.arctan Δ
    let Φ : ℂ → ℂ := fun t ↦ t ^ ((j : ℤ) - 1) * Complex.exp ((M : ℂ) * (t + t⁻¹))
    let r : ℝ → ℝ → ℝ := fun s θ ↦ (1 - s) * (Real.cos θ)⁻¹ + s
    let H : ℝ → ℝ → ℂ := fun s θ ↦ (r s θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let Hs : ℝ → ℝ → ℂ := fun _ θ ↦ ((1 - (Real.cos θ)⁻¹ : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I)
    (∫ u in (-Δ)..Δ, Φ (1 + (u : ℂ) * Complex.I)) =
      (∫ θ in (-α)..α, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((2 * M * Real.cos θ : ℝ) : ℂ)) +
        Complex.I * ((∫ s in (0 : ℝ)..1, Φ (H s α) * Hs s α) -
          ∫ s in (0 : ℝ)..1, Φ (H s (-α)) * Hs s (-α)) := by
  intro α Φ r H Hs
  have hα_pos : 0 < α := Real.arctan_pos.mpr hΔ
  have hα_le : -α ≤ α := by linarith
  have hcos_pos : ∀ θ ∈ Icc (-α) α, 0 < Real.cos θ := fun _ hθ ↦ cos_pos_on_arctan hθ
  have hr_ge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-α) α, 1 ≤ r s θ := fun s hs θ hθ ↦ by
    have hinv_ge1 : 1 ≤ (Real.cos θ)⁻¹ := (one_le_inv₀ (hcos_pos θ hθ)).mpr (Real.cos_le_one θ)
    dsimp only [r]; nlinarith [hs.1, hs.2]
  have hH_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-α) α, H s θ ≠ 0 := fun s hs θ hθ ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [hr_ge s hs θ hθ])) (Complex.exp_ne_zero _)
  let Φ' : ℂ → ℂ := fun t ↦
    (((j : ℤ) - 1 : ℂ) * t ^ ((j : ℤ) - 2) +
      (M : ℂ) * (1 - t⁻¹ ^ 2) * t ^ ((j : ℤ) - 1)) * Complex.exp ((M : ℂ) * (t + t⁻¹))
  have hΦ_deriv : ∀ {t : ℂ}, t ≠ 0 → HasDerivAt Φ (Φ' t) t := fun {t} ht ↦ by
    have hz := (hasDerivAt_zpow ((j : ℤ) - 1) t (Or.inl ht)).congr_deriv (by
      rw [show ((j : ℤ) - 1 - 1) = (j : ℤ) - 2 by ring])
    have he := (((hasDerivAt_id t).fun_add (hasDerivAt_inv ht)).const_mul (M : ℂ)).cexp
    refine (hz.fun_mul he).congr_deriv ?_
    dsimp only [Φ']; simp [sub_eq_add_neg, pow_two]; ring
  let Hθ : ℝ → ℝ → ℂ := fun s θ ↦
    (((1 - s) * Real.sin θ / Real.cos θ ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      Complex.I * H s θ
  let Hsθ : ℝ → ℝ → ℂ := fun _ θ ↦
    ((-Real.sin θ / Real.cos θ ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      Complex.I * Hs 0 θ
  have hHs_deriv : ∀ s : ℝ, ∀ θ ∈ Icc (-α) α, HasDerivAt (fun s' : ℝ ↦ H s' θ) (Hs s θ) s :=
    fun s θ _ ↦ by
      have hr_d : HasDerivAt (fun s' : ℝ ↦ r s' θ) (1 - (Real.cos θ)⁻¹) s :=
        ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const
          (Real.cos θ)⁻¹).fun_add (hasDerivAt_id s)).congr_deriv (by ring)
      exact hr_d.ofReal_comp.mul_const _
  have hHθ_deriv : ∀ s : ℝ, ∀ θ ∈ Icc (-α) α, HasDerivAt (fun θ' : ℝ ↦ H s θ') (Hθ s θ) θ :=
    fun s θ hθ ↦ by
      have hinv := (Real.hasDerivAt_cos θ).inv (hcos_pos θ hθ).ne'
      have hr_d : HasDerivAt (fun θ' : ℝ ↦ r s θ')
          ((1 - s) * Real.sin θ / Real.cos θ ^ 2) θ :=
        ((hinv.const_mul (1 - s)).fun_add (hasDerivAt_const θ s)).congr_deriv (by ring)
      have he_d : HasDerivAt (fun θ' : ℝ ↦ Complex.exp ((θ' : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
      refine (hr_d.ofReal_comp.fun_mul he_d).congr_deriv ?_; dsimp only [Hθ, H]; ring
  have hHsθ_s : ∀ s : ℝ, ∀ θ ∈ Icc (-α) α, HasDerivAt (fun s' : ℝ ↦ Hθ s' θ) (Hsθ s θ) s :=
    fun s θ hθ ↦ by
      have h1 : HasDerivAt (fun s' : ℝ ↦ ((1 - s') * Real.sin θ / Real.cos θ ^ 2 : ℝ))
          (-Real.sin θ / Real.cos θ ^ 2) s :=
        ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const
          (Real.sin θ)).div_const (Real.cos θ ^ 2)).congr_deriv (by ring)
      exact (h1.ofReal_comp.mul_const _).fun_add ((hHs_deriv s θ hθ).const_mul Complex.I)
  have hHsθ_θ : ∀ θ ∈ Icc (-α) α, HasDerivAt (fun θ' : ℝ ↦ Hs 0 θ') (Hsθ 0 θ) θ :=
    fun θ hθ ↦ by
      have h1 : HasDerivAt (fun θ' : ℝ ↦ (1 - (Real.cos θ')⁻¹ : ℝ))
          (-Real.sin θ / Real.cos θ ^ 2) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).fun_sub
          ((Real.hasDerivAt_cos θ).inv (hcos_pos θ hθ).ne')).congr_deriv (by ring)
      have he_d : HasDerivAt (fun θ' : ℝ ↦ Complex.exp ((θ' : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
      refine (h1.ofReal_comp.fun_mul he_d).congr_deriv ?_; dsimp only [Hsθ, Hs]; ring
  let F : ℝ → ℝ → ℂ := fun s θ ↦ Φ (H s θ) * Hθ s θ
  let G : ℝ → ℝ → ℂ := fun s θ ↦ Φ (H s θ) * Hs s θ
  let D : ℝ → ℝ → ℂ := fun s θ ↦ Φ' (H s θ) * Hs s θ * Hθ s θ + Φ (H s θ) * Hsθ s θ
  have hFs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-α) α, HasDerivAt (fun s' ↦ F s' θ) (D s θ) s :=
    fun s hs θ hθ ↦ by
      have hΦ := ((hΦ_deriv (hH_ne s hs θ hθ)).comp s (hHs_deriv s θ hθ)).congr_deriv (by rfl)
      change HasDerivAt (fun s' ↦ (Φ ∘ fun u ↦ H u θ) s' * Hθ s' θ) (D s θ) s
      refine (hΦ.fun_mul (hHsθ_s s θ hθ)).congr_deriv ?_
      dsimp only [D, Function.comp_apply]
  have hGθ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-α) α, HasDerivAt (fun θ' ↦ G s θ') (D s θ) θ :=
    fun s hs θ hθ ↦ by
      have hΦ := ((hΦ_deriv (hH_ne s hs θ hθ)).comp θ (hHθ_deriv s θ hθ)).congr_deriv (by rfl)
      change HasDerivAt (fun θ' ↦ (Φ ∘ H s) θ' * Hs 0 θ') (D s θ) θ
      refine (hΦ.fun_mul (hHsθ_θ θ hθ)).congr_deriv ?_
      dsimp only [D, Hsθ, Hs, Function.comp_apply]; ring
  have hcos_nz : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-α) α, Real.cos p.2 ≠ 0 :=
    fun p hp ↦ (hcos_pos p.2 hp.2).ne'
  have he_c : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I))
      (Icc 0 1 ×ˢ Icc (-α) α) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_snd |>.mul
      continuous_const)).continuousOn
  have hH_c : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) :=
    (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.sub continuousOn_fst).mul
      ((Real.continuous_cos.comp continuous_snd).continuousOn.inv₀ hcos_nz)).add
        continuousOn_fst)).mul he_c
  have hHs_c : ContinuousOn (fun p : ℝ × ℝ ↦ Hs p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub
      ((Real.continuous_cos.comp continuous_snd).continuousOn.inv₀ hcos_nz))).mul he_c
  have hHθ_c : ContinuousOn (fun p : ℝ × ℝ ↦ Hθ p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) :=
    ((Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.sub continuousOn_fst).mul
      (Real.continuous_sin.comp continuous_snd).continuousOn).div
      ((Real.continuous_cos.comp continuous_snd).pow 2).continuousOn
        fun p hp ↦ pow_ne_zero 2 (hcos_nz p hp))).mul he_c).add (continuousOn_const.mul hH_c)
  have hHsθ_c : ContinuousOn (fun p : ℝ × ℝ ↦ Hsθ p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (((Real.continuous_sin.comp continuous_snd).continuousOn.neg).div
        ((Real.continuous_cos.comp continuous_snd).pow 2).continuousOn
          fun p hp ↦ pow_ne_zero 2 (hcos_nz p hp))).mul he_c).add (continuousOn_const.mul hHs_c)
  have hinv_c := hH_c.inv₀ fun p hp ↦ hH_ne p.1 hp.1 p.2 hp.2
  have hexp_c := Complex.continuous_exp.comp_continuousOn
    ((continuousOn_const (c := (M : ℂ))).mul (hH_c.add hinv_c))
  have hΦ_c : ContinuousOn (fun p : ℝ × ℝ ↦ Φ (H p.1 p.2)) (Icc 0 1 ×ˢ Icc (-α) α) :=
    (hH_c.zpow₀ _ fun p hp ↦ Or.inl (hH_ne p.1 hp.1 p.2 hp.2)).mul hexp_c
  have hΦ'_c : ContinuousOn (fun p : ℝ × ℝ ↦ Φ' (H p.1 p.2)) (Icc 0 1 ×ˢ Icc (-α) α) :=
    ((continuousOn_const.mul (hH_c.zpow₀ _ fun p hp ↦ Or.inl (hH_ne p.1 hp.1 p.2 hp.2))).add
      ((continuousOn_const.mul (continuousOn_const.sub (hinv_c.pow 2))).mul
        (hH_c.zpow₀ _ fun p hp ↦ Or.inl (hH_ne p.1 hp.1 p.2 hp.2)))).mul hexp_c
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) :=
    ((hΦ'_c.mul hHs_c).mul hHθ_c).add (hΦ_c.mul hHsθ_c)
  have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) := hΦ_c.mul hHθ_c
  have hG_c : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc 0 1 ×ˢ Icc (-α) α) := hΦ_c.mul hHs_c
  have hD_int_prod : Integrable (fun p : ℝ × ℝ ↦ D p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc (-α) α))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hD_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hFub : (∫ s in Ioc (0 : ℝ) 1, ∫ θ in Ioc (-α) α, D s θ) =
      ∫ θ in Ioc (-α) α, ∫ s in Ioc (0 : ℝ) 1, D s θ :=
    (MeasureTheory.integral_prod_symm _ hD_int_prod).symm.trans
      (MeasureTheory.integral_prod _ hD_int_prod) |>.symm
  have hF_diff_int : (∫ θ in Ioc (-α) α, ∫ s in Ioc (0 : ℝ) 1, D s θ) =
      (∫ θ in (-α)..α, F 1 θ) - ∫ θ in (-α)..α, F 0 θ := by
    have h1 : ∀ θ ∈ Icc (-α) α, (∫ s in Ioc (0 : ℝ) 1, D s θ) = F 1 θ - F 0 θ := fun θ hθ ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hFs s (by simpa using hs) θ hθ) ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact (hD_cont.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun s hs ↦ ⟨hs, hθ⟩).integrableOn_compact isCompact_Icc
    rw [← intervalIntegral.integral_of_le hα_le,
      intervalIntegral.integral_congr (fun θ hθ ↦ h1 θ (by simpa [uIcc_of_le hα_le] using hθ))]
    have hF_int : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun θ ↦ F s θ) volume (-α) α :=
      fun s hs ↦ by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hα_le]
        exact (hF_c.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun θ hθ ↦ ⟨hs, hθ⟩).integrableOn_compact isCompact_Icc
    exact intervalIntegral.integral_sub (hF_int 1 (right_mem_Icc.mpr zero_le_one))
      (hF_int 0 (left_mem_Icc.mpr zero_le_one))
  have hG_diff_int : (∫ s in Ioc (0 : ℝ) 1, ∫ θ in Ioc (-α) α, D s θ) =
      (∫ s in (0 : ℝ)..1, G s α) - ∫ s in (0 : ℝ)..1, G s (-α) := by
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, (∫ θ in Ioc (-α) α, D s θ) = G s α - G s (-α) :=
      fun s hs ↦ by
        rw [← intervalIntegral.integral_of_le hα_le]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ hθ ↦ hGθ s hs θ (by simpa [uIcc_of_le hα_le] using hθ)) ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hα_le]
        exact (hD_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun θ hθ ↦ ⟨hs, hθ⟩).integrableOn_compact isCompact_Icc
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_congr (fun s hs ↦ h1 s (by simpa using hs))]
    have hG_int : ∀ θ₀ ∈ Icc (-α) α, IntervalIntegrable (fun s ↦ G s θ₀) volume 0 1 :=
      fun θ₀ hθ₀ ↦ by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact (hG_c.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
          fun s hs ↦ ⟨hs, hθ₀⟩).integrableOn_compact isCompact_Icc
    exact intervalIntegral.integral_sub (hG_int α (right_mem_Icc.mpr hα_le))
      (hG_int (-α) (left_mem_Icc.mpr hα_le))
  have hEq := hF_diff_int.symm.trans (hFub.symm.trans hG_diff_int)
  have hF0_eq : (∫ θ in (-α)..α, F 0 θ) =
      Complex.I * ∫ u in (-Δ)..Δ, Φ (1 + (u : ℂ) * Complex.I) := by
    rw [segment_integral_eq_arctan hΔ j M, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hα_le] at hθ
    have hcos : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    have hH0 : H 0 θ = 1 + (Real.tan θ : ℂ) * Complex.I := by
      dsimp only [H, r]
      rw [sub_zero, one_mul, add_zero, one_add_tan_mul_I_eq hcos, Complex.ofReal_inv]
    have hHθ0 : Hθ 0 θ = Complex.I * ((Real.cos θ ^ 2 : ℝ)⁻¹ : ℂ) := by
      dsimp only [Hθ, H, r]
      rw [sub_zero, one_mul, add_zero, Complex.exp_mul_I]
      push_cast
      have hsc : Complex.sin (θ : ℂ) ^ 2 + Complex.cos (θ : ℂ) ^ 2 = 1 :=
        Complex.sin_sq_add_cos_sq (θ : ℂ)
      have hcos_c : Complex.cos (θ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos
      field_simp [hcos_c]
      linear_combination Complex.I * hsc +
        (Complex.cos (θ : ℂ) * Complex.sin (θ : ℂ)) * Complex.I_sq
    dsimp only [F]; rw [hH0, hHθ0, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]; ring
  have hF1_eq : (∫ θ in (-α)..α, F 1 θ) =
      Complex.I * ∫ θ in (-α)..α, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((2 * M * Real.cos θ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hH1 : H 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by dsimp only [H, r]; simp
    have hHθ1 : Hθ 1 θ = Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [Hθ, H, r]; simp
    have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ ((j : ℤ) - 1) *
        Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← zpow_add_one₀ (Complex.exp_ne_zero _), sub_add_cancel, zpow_natCast,
        ← Complex.exp_natCast_mul]; congr 1; ring
    have hcos_eq : Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        (2 * Real.cos θ : ℝ) := by
      rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      ring
    dsimp only [F, Φ]; rw [hH1, hHθ1]
    have h_reord :
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ ((j : ℤ) - 1) *
            Complex.exp ((M : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) +
              (Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) *
            (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
          Complex.I * ((Complex.exp ((θ : ℂ) * Complex.I)) ^ ((j : ℤ) - 1) *
            Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((M : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) +
              (Complex.exp ((θ : ℂ) * Complex.I))⁻¹))) := by ring
    rw [h_reord, hpow, hcos_eq, ← Complex.ofReal_mul,
      show M * (2 * Real.cos θ) = 2 * M * Real.cos θ by ring]
  have hmulI : Complex.I * ∫ u in (-Δ)..Δ, Φ (1 + (u : ℂ) * Complex.I) =
      Complex.I * (∫ θ in (-α)..α, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((2 * M * Real.cos θ : ℝ) : ℂ)) -
        ((∫ s in (0 : ℝ)..1, G s α) - ∫ s in (0 : ℝ)..1, G s (-α)) := by
    linear_combination -hEq + hF1_eq - hF0_eq
  have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  calc ∫ u in (-Δ)..Δ, Φ (1 + (u : ℂ) * Complex.I)
      = (-Complex.I) * (Complex.I * ∫ u in (-Δ)..Δ, Φ (1 + (u : ℂ) * Complex.I)) := by
          rw [← mul_assoc, hII, one_mul]
    _ = _ := by
          rw [hmulI, mul_sub, ← mul_assoc, hII, one_mul]; dsimp only [G]; ring

private lemma radial_edge_isBigO {Δ : ℝ} (hΔ : 0 < Δ) (j R : ℕ) :
    let α := Real.arctan Δ
    let Φ : ℝ → ℂ → ℂ := fun M t ↦ t ^ ((j : ℤ) - 1) * Complex.exp ((M : ℂ) * (t + t⁻¹))
    let r : ℝ → ℝ → ℝ := fun s θ ↦ (1 - s) * (Real.cos θ)⁻¹ + s
    let H : ℝ → ℝ → ℂ := fun s θ ↦ (r s θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let Hs : ℝ → ℝ → ℂ := fun _ θ ↦ ((1 - (Real.cos θ)⁻¹ : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I)
    (fun M : ℝ ↦ Complex.I * ((∫ s in (0 : ℝ)..1, Φ M (H s α) * Hs s α) -
        ∫ s in (0 : ℝ)..1, Φ M (H s (-α)) * Hs s (-α)))
      =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
  intro α Φ r H Hs
  have hα_pos : 0 < α := Real.arctan_pos.mpr hΔ
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two Δ
  have hcos_pos : 0 < Real.cos α := cos_pos_on_arctan (right_mem_Icc.mpr (by linarith))
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  set c_r : ℝ := (Real.cos α)⁻¹
  have hcr_ge1 : 1 ≤ c_r := (one_le_inv₀ hcos_pos).mpr (Real.cos_le_one α)
  set C₀ : ℝ := max (1 : ℝ) c_r ^ (j + 1) * (c_r - 1)
  have h_edge_bd : ∀ M : ℝ, 0 ≤ M → ∀ θ₀ ∈ ({α, -α} : Set ℝ),
      ‖∫ s in (0 : ℝ)..1, Φ M (H s θ₀) * Hs s θ₀‖ ≤
        C₀ * Real.exp ((2 - Real.sin α ^ 2) * M) := by
    intro M hM θ₀ hθ₀
    have hcos_eq : Real.cos θ₀ = Real.cos α := by
      rcases hθ₀ with rfl | rfl <;> [rfl; exact Real.cos_neg α]
    have hr_mem : ∀ s ∈ Icc (0 : ℝ) 1, r s θ₀ ∈ Icc 1 c_r := fun s hs ↦ by
      dsimp only [r]; rw [hcos_eq]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hnorm_Hs : ∀ s : ℝ, ‖Hs s θ₀‖ = c_r - 1 := fun s ↦ by
      dsimp only [Hs]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, hcos_eq,
        Real.norm_of_nonpos (sub_nonpos.mpr hcr_ge1), neg_sub]
    have h_int_bd : ∀ s ∈ Ioc (0 : ℝ) 1,
        ‖Φ M (H s θ₀) * Hs s θ₀‖ ≤ C₀ * Real.exp ((2 - Real.sin α ^ 2) * M) := fun s hs ↦ by
      have hr_b := hr_mem s (Ioc_subset_Icc_self hs)
      have hr_pos : 0 < r s θ₀ := by linarith [hr_b.1]
      have hH_norm : ‖H s θ₀‖ = r s θ₀ := by
        dsimp only [H]
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hr_pos.le]
      have hpow_le : ‖(H s θ₀) ^ ((j : ℤ) - 1)‖ ≤ max (1 : ℝ) c_r ^ (j + 1) := by
        rw [norm_zpow, hH_norm]
        rcases eq_or_ne j 0 with rfl | hj
        · simp only [Nat.cast_zero, zero_sub, zpow_neg_one]
          exact (inv_le_one_of_one_le₀ hr_b.1).trans (one_le_pow₀ (le_max_left (1 : ℝ) c_r))
        · have hj1 : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
          rw [hj1, zpow_natCast]
          exact (pow_le_pow_left₀ hr_pos.le (hr_b.2.trans (le_max_right _ _)) (j - 1)).trans
            (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      have hre_eq : ((M : ℂ) * (H s θ₀ + (H s θ₀)⁻¹)).re =
          M * ((r s θ₀ + (r s θ₀)⁻¹) * Real.cos α) := by
        have hinv : (H s θ₀)⁻¹ = ((r s θ₀)⁻¹ : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) := by
          dsimp only [H]
          rw [mul_inv, ← Complex.ofReal_inv, ← Complex.exp_neg,
            show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        have hsum : H s θ₀ + (H s θ₀)⁻¹ =
            (((r s θ₀ + (r s θ₀)⁻¹) * Real.cos θ₀ : ℝ) : ℂ) +
              (((r s θ₀ - (r s θ₀)⁻¹) * Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
          dsimp only [H]
          rw [hinv, Complex.exp_mul_I, Complex.exp_mul_I]
          push_cast
          simp only [Complex.cos_neg, Complex.sin_neg]
          ring
        rw [hsum, hcos_eq]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have hsum_le : r s θ₀ + (r s θ₀)⁻¹ ≤ c_r + c_r⁻¹ := by
        have hdiff : (c_r + c_r⁻¹) - (r s θ₀ + (r s θ₀)⁻¹) =
            (c_r - r s θ₀) * (c_r * r s θ₀ - 1) / (c_r * r s θ₀) := by
          field_simp [hr_pos.ne', (by linarith : 0 < c_r).ne']; ring
        have hpos : 0 ≤ (c_r - r s θ₀) * (c_r * r s θ₀ - 1) / (c_r * r s θ₀) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hr_b.2)
            (sub_nonneg.mpr (by nlinarith [hr_b.1, hcr_ge1]))) (by positivity)
        linarith
      have hcos_mul : (r s θ₀ + (r s θ₀)⁻¹) * Real.cos α ≤ 2 - Real.sin α ^ 2 := by
        calc (r s θ₀ + (r s θ₀)⁻¹) * Real.cos α
            ≤ (c_r + c_r⁻¹) * Real.cos α := mul_le_mul_of_nonneg_right hsum_le hcos_pos.le
          _ = 1 + Real.cos α ^ 2 := by
              dsimp only [c_r]; rw [inv_inv]; field_simp [hcos_pos.ne']
          _ = 2 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
      have hexp_le : ‖Complex.exp ((M : ℂ) * (H s θ₀ + (H s θ₀)⁻¹))‖ ≤
          Real.exp ((2 - Real.sin α ^ 2) * M) := by
        rw [Complex.norm_exp, hre_eq]; exact Real.exp_le_exp.mpr (by nlinarith [hM])
      dsimp only [Φ]
      rw [norm_mul, norm_mul, hnorm_Hs s]
      calc ‖(H s θ₀) ^ ((j : ℤ) - 1)‖ * ‖Complex.exp ((M : ℂ) * (H s θ₀ + (H s θ₀)⁻¹))‖ *
            (c_r - 1)
          ≤ max (1 : ℝ) c_r ^ (j + 1) * Real.exp ((2 - Real.sin α ^ 2) * M) * (c_r - 1) := by
              gcongr
        _ = C₀ * Real.exp ((2 - Real.sin α ^ 2) * M) := by dsimp only [C₀]; ring
    have h_n := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      h_int_bd s (by rwa [uIoc_of_le zero_le_one] at hs)
    simpa only [sub_zero, abs_one, mul_one] using h_n
  have hexp_o : (fun M : ℝ ↦ Real.exp (-Real.sin α ^ 2 * M)) =o[Filter.atTop]
      (fun M : ℝ ↦ M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
    simpa only [neg_mul] using
      isLittleO_exp_neg_mul_rpow_atTop (sq_pos_of_pos hsin_pos) (-(1 / 2 : ℝ) - (R : ℝ))
  have h_bd : (fun M : ℝ ↦ Complex.I * ((∫ s in (0 : ℝ)..1, Φ M (H s α) * Hs s α) -
        ∫ s in (0 : ℝ)..1, Φ M (H s (-α)) * Hs s (-α)))
      =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * Real.exp (-Real.sin α ^ 2 * M)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C₀, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    rw [norm_mul, Complex.norm_I, one_mul, Real.norm_of_nonneg (by positivity)]
    have hexp_eq : Real.exp ((2 - Real.sin α ^ 2) * M) =
        Real.exp (2 * M) * Real.exp (-Real.sin α ^ 2 * M) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖(∫ s in (0 : ℝ)..1, Φ M (H s α) * Hs s α) -
            ∫ s in (0 : ℝ)..1, Φ M (H s (-α)) * Hs s (-α)‖
        ≤ ‖∫ s in (0 : ℝ)..1, Φ M (H s α) * Hs s α‖ +
            ‖∫ s in (0 : ℝ)..1, Φ M (H s (-α)) * Hs s (-α)‖ := norm_sub_le _ _
      _ ≤ C₀ * Real.exp ((2 - Real.sin α ^ 2) * M) +
            C₀ * Real.exp ((2 - Real.sin α ^ 2) * M) :=
          add_le_add (h_edge_bd M hM α (Or.inl rfl)) (h_edge_bd M hM (-α) (Or.inr rfl))
      _ = 2 * C₀ * (Real.exp (2 * M) * Real.exp (-Real.sin α ^ 2 * M)) := by rw [hexp_eq]; ring
  exact h_bd.trans ((Asymptotics.isBigO_refl _ Filter.atTop).mul_isLittleO hexp_o).isBigO

end ContourShift

/-! ### 3. Reduction to $g_j(x) = \cos(2 j \arcsin x) / \sqrt{1 - x^2}$ and ODE Taylor Matching -/

section TaylorODE

private noncomputable def gWright (j : ℕ) (x : ℝ) : ℝ :=
  Real.cos (2 * (j : ℝ) * Real.arcsin x) / Real.sqrt (1 - x ^ 2)

private lemma gWright_zero (j : ℕ) : gWright j 0 = 1 := by simp [gWright]

private lemma gWright_neg (j : ℕ) (x : ℝ) : gWright j (-x) = gWright j x := by
  simp [gWright, Real.arcsin_neg]

private lemma arc_integral_eq_gWright {Δ : ℝ} (hΔ : 0 < Δ) (j : ℕ) (M : ℝ) :
    let α := Real.arctan Δ
    let δ := Real.sin (α / 2)
    (∫ θ in (-α)..α, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((2 * M * Real.cos θ : ℝ) : ℂ)) =
      (2 * Real.exp (2 * M) : ℝ) *
        ((∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2) : ℝ) : ℂ) := by
  intro α δ
  have hα_pos : 0 < α := Real.arctan_pos.mpr hΔ
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two Δ
  have hsplit : (∫ θ in (-α)..α, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((2 * M * Real.cos θ : ℝ) : ℂ)) =
      ((∫ θ in (-α)..α, Real.cos ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ) : ℝ) : ℂ) +
        Complex.I *
          ((∫ θ in (-α)..α, Real.sin ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ) : ℝ) : ℂ) := by
    have hre_int : IntervalIntegrable
        (fun θ : ℝ ↦ ((Real.cos ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ) : ℝ) : ℂ))
        volume (-α) α := Continuous.intervalIntegrable (by fun_prop) _ _
    have him_int : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.I *
          ((Real.sin ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ) : ℝ) : ℂ))
        volume (-α) α := Continuous.intervalIntegrable (by fun_prop) _ _
    have hcon : (∫ θ in (-α)..α, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((2 * M * Real.cos θ : ℝ) : ℂ)) =
        ∫ θ in (-α)..α,
          (((Real.cos ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ) : ℝ) : ℂ) +
            Complex.I * ((Real.sin ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ) : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show (j : ℂ) * (θ : ℂ) * Complex.I = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_exp]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]; ring
    rw [hcon, intervalIntegral.integral_add hre_int him_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd : (∫ θ in (-α)..α, Real.sin ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ)) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun θ ↦ Real.sin ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ)) (a := -α) (b := α)
    simp only [neg_neg, mul_neg, Real.sin_neg, Real.cos_neg, neg_mul] at hneg
    rw [intervalIntegral.integral_neg] at hneg; linarith
  rw [hsplit, hodd, Complex.ofReal_zero, mul_zero, add_zero]
  have hcos_half : ∀ θ ∈ Icc (-α) α, 0 < Real.cos (θ / 2) := fun θ hθ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hderiv_sin : ∀ θ ∈ Ioo (min (-α) α) (max (-α) α),
      HasDerivAt (fun θ ↦ Real.sin (θ / 2)) (1 / 2 * Real.cos (θ / 2)) θ := fun θ _ ↦ by
    have h := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
    simpa [Function.comp_def, one_div, mul_comm] using h
  have hnn_sin : ∀ θ ∈ Ioo (min (-α) α) (max (-α) α), 0 ≤ 1 / 2 * Real.cos (θ / 2) :=
    fun θ hθ ↦ by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hθ
      exact mul_nonneg (by norm_num) (hcos_half θ ⟨hθ.1.le, hθ.2.le⟩).le
  have hcomp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun x ↦ gWright j x * Real.exp (-4 * M * x ^ 2)) (by fun_prop) hderiv_sin hnn_sin
  rw [show (-α) / 2 = -(α / 2) by ring, Real.sin_neg] at hcomp
  have h_real_eq : (∫ θ in (-α)..α, Real.cos ((j : ℝ) * θ) * Real.exp (2 * M * Real.cos θ)) =
      (2 * Real.exp (2 * M)) * ∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2) := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hθ
    have hch : 0 < Real.cos (θ / 2) := hcos_half θ hθ
    have harcsin : Real.arcsin (Real.sin (θ / 2)) = θ / 2 :=
      Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])
    have hsqrt : Real.sqrt (1 - Real.sin (θ / 2) ^ 2) = Real.cos (θ / 2) := by
      rw [show 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)], Real.sqrt_sq hch.le]
    have hcos_dbl : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hexp : Real.exp (2 * M * Real.cos θ) =
        Real.exp (2 * M) * Real.exp (-4 * M * Real.sin (θ / 2) ^ 2) := by
      rw [hcos_dbl, ← Real.exp_add]; congr 1; ring
    dsimp only [gWright, Function.comp_def]
    rw [harcsin, hsqrt, hexp, smul_eq_mul, show 2 * (j : ℝ) * (θ / 2) = (j : ℝ) * θ by ring]
    field_simp [hch.ne']
  rw [h_real_eq, Complex.ofReal_mul]

private lemma contDiffAt_gWright (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (gWright j) x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have harc : ContDiffAt ℝ n Real.arcsin x := Real.contDiffAt_arcsin hx.1.ne' hx.2.ne
  have hnum : ContDiffAt ℝ n (fun y ↦ Real.cos (2 * (j : ℝ) * Real.arcsin y)) x :=
    Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul harc)
  have hden : ContDiffAt ℝ n (fun y ↦ Real.sqrt (1 - y ^ 2)) x :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1x.ne'
  exact hnum.div hden (Real.sqrt_pos.mpr h1x).ne'

private lemma contDiffOn_iteratedDeriv_gWright (j k m : ℕ) :
    ContDiffOn ℝ m (iteratedDeriv k (gWright j)) (Ioo (-1 : ℝ) 1) := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Ioo.uniqueDiffOn]
  have hid : ∀ r : ℕ, Set.EqOn (iteratedDerivWithin r (iteratedDeriv k (gWright j)) (Ioo (-1) 1))
      (iteratedDeriv (r + k) (gWright j)) (Ioo (-1) 1) := fun r x hx ↦ by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hcd : ∀ l : ℕ, ContDiffOn ℝ l (gWright j) (Ioo (-1) 1) :=
    fun l x hx ↦ (contDiffAt_gWright j hx l).contDiffWithinAt
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · refine ((hcd (r + k)).continuousOn_iteratedDerivWithin (by exact_mod_cast le_rfl)
      isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦ ?_
    rw [hid r hx, iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
  · refine ((hcd (r + k + 1)).differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_self _) isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦ ?_
    rw [hid r hx, iteratedDerivWithin_of_isOpen isOpen_Ioo hx]

private lemma gWright_first_ode (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * deriv (gWright j) x - x * gWright j x =
      -2 * (j : ℝ) * Real.sin (2 * (j : ℝ) * Real.arcsin x) := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  set s := Real.sqrt (1 - x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x
  have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  have hs_d : HasDerivAt (fun y ↦ Real.sqrt (1 - y ^ 2)) (-x / s) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    exact (hsub.sqrt h1x.ne').congr_deriv (by field_simp [hs_pos.ne']; ring)
  have hg_diff : DifferentiableAt ℝ (gWright j) x :=
    (contDiffAt_gWright j hx 1).differentiableAt (by simp)
  have hL : HasDerivAt (fun y ↦ Real.sqrt (1 - y ^ 2) * gWright j y)
      ((-x / s) * gWright j x + s * deriv (gWright j) x) x :=
    hs_d.fun_mul hg_diff.hasDerivAt
  have hR : HasDerivAt (fun y ↦ Real.cos (2 * (j : ℝ) * Real.arcsin y))
      (-Real.sin (2 * (j : ℝ) * Real.arcsin x) * (2 * (j : ℝ) * (1 / s))) x :=
    ((Real.hasDerivAt_cos _).comp x
      ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul (2 * (j : ℝ)))).congr_deriv
      (by dsimp only [s])
  have hev : (fun y ↦ Real.cos (2 * (j : ℝ) * Real.arcsin y)) =ᶠ[𝓝 x]
      (fun y ↦ Real.sqrt (1 - y ^ 2) * gWright j y) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
      have hy_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
      dsimp only [gWright]; rw [mul_div_cancel₀ _ hy_pos.ne']
  have heq := (hL.congr_of_eventuallyEq hev).unique hR
  calc (1 - x ^ 2) * deriv (gWright j) x - x * gWright j x
      = s * ((-x / s) * gWright j x + s * deriv (gWright j) x) := by
          field_simp [hs_pos.ne']; rw [hs_sq]; ring
    _ = s * (-Real.sin (2 * (j : ℝ) * Real.arcsin x) * (2 * (j : ℝ) * (1 / s))) :=
          congrArg (s * ·) heq
    _ = -2 * (j : ℝ) * Real.sin (2 * (j : ℝ) * Real.arcsin x) := by field_simp [hs_pos.ne']

private lemma gWright_second_ode (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * iteratedDeriv 2 (gWright j) x - 3 * x * deriv (gWright j) x +
        (4 * (j : ℝ) ^ 2 - 1) * gWright j x = 0 := by
  have hg1 : DifferentiableAt ℝ (gWright j) x :=
    (contDiffAt_gWright j hx 1).differentiableAt (by simp)
  have hg2 : DifferentiableAt ℝ (deriv (gWright j)) x := by
    have hcd := (contDiffOn_iteratedDeriv_gWright j 1 1 x hx).differentiableWithinAt (by simp)
    simpa [iteratedDeriv_one] using hcd.differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hL : HasDerivAt (fun y ↦ (1 - y ^ 2) * deriv (gWright j) y - y * gWright j y)
      ((1 - x ^ 2) * iteratedDeriv 2 (gWright j) x - 3 * x * deriv (gWright j) x - gWright j x)
      x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    refine ((hsub.fun_mul hg2.hasDerivAt).fun_sub
        ((hasDerivAt_id x).fun_mul hg1.hasDerivAt)).congr_deriv ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp only [id_eq]; ring
  have hR : HasDerivAt (fun y ↦ -2 * (j : ℝ) * Real.sin (2 * (j : ℝ) * Real.arcsin y))
      (-4 * (j : ℝ) ^ 2 * gWright j x) x := by
    have harc := Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne
    refine (((Real.hasDerivAt_sin _).comp x (harc.const_mul (2 * (j : ℝ)))).const_mul
      (-2 * (j : ℝ))).congr_deriv ?_
    dsimp only [gWright]; ring
  have hev : (fun y ↦ -2 * (j : ℝ) * Real.sin (2 * (j : ℝ) * Real.arcsin y)) =ᶠ[𝓝 x]
      (fun y ↦ (1 - y ^ 2) * deriv (gWright j) y - y * gWright j y) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (gWright_first_ode j hy).symm
  have heq := (hL.congr_of_eventuallyEq hev).unique hR
  linarith

private lemma iteratedDeriv_one_sub_sq_zero (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ 1 - x ^ 2) 0 =
      if k = 0 then 1 else if k = 2 then -2 else 0 := by
  have h1 : deriv (fun x : ℝ ↦ 1 - x ^ 2) = fun x ↦ -2 * x := by
    ext x
    exact (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)).deriv
  rcases k with _ | _ | _ | k
  · simp
  · rw [iteratedDeriv_one, h1]; simp
  · rw [iteratedDeriv_succ', iteratedDeriv_one, h1]; simp
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', h1]
    have h2 : deriv (fun x : ℝ ↦ -2 * x) = fun _ ↦ -2 := by ext x; simp
    have h3 : deriv (fun _ : ℝ ↦ (-2 : ℝ)) = fun _ ↦ 0 := by ext x; simp
    rw [h2, h3, iteratedDeriv_fun_const_zero]; simp

private lemma iteratedDeriv_three_mul_id_zero (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ 3 * x) 0 = if k = 1 then 3 else 0 := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; split_ifs <;> ring

private lemma iteratedDeriv_gWright_add (k m j : ℕ) :
    iteratedDeriv m (iteratedDeriv k (gWright j)) 0 = iteratedDeriv (m + k) (gWright j) 0 := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

private lemma iteratedDeriv_gWright_zero_odd (j r : ℕ) :
    iteratedDeriv (2 * r + 1) (gWright j) 0 = 0 := by
  have hev : (fun x ↦ gWright j (-x)) = gWright j := funext (gWright_neg j)
  have h := iteratedDeriv_comp_neg (2 * r + 1) (gWright j) 0
  rw [hev, neg_zero, Odd.neg_one_pow ⟨r, rfl⟩, smul_eq_mul] at h; linarith

private lemma choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases m with _ | m'
  · simp
  · rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m'))
    rw [Nat.mul_comm m' (m' + 1)] at h2
    have h2' : (2 : ℝ) * (((m' + 1) * m' / 2 : ℕ) : ℝ) =
        ((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) - 1) := by
      have : (2 : ℝ) * (((m' + 1) * m' / 2 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m' : ℝ) := by
        exact_mod_cast h2
      rw [this]; push_cast; ring
    linarith

private lemma iteratedDeriv_gWright_zero_succ_two (j m : ℕ) :
    iteratedDeriv (m + 2) (gWright j) 0 =
      ((m + 1 : ℝ) ^ 2 - 4 * (j : ℝ) ^ 2) * iteratedDeriv m (gWright j) 0 := by
  have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev : (fun x : ℝ ↦ (1 - x ^ 2) * iteratedDeriv 2 (gWright j) x -
        3 * x * deriv (gWright j) x + (4 * (j : ℝ) ^ 2 - 1) * gWright j x) =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0mem) fun x hx ↦ gWright_second_ode j hx
  have h0 : iteratedDeriv m (fun x : ℝ ↦ (1 - x ^ 2) * iteratedDeriv 2 (gWright j) x -
      3 * x * deriv (gWright j) x + (4 * (j : ℝ) ^ 2 - 1) * gWright j x) 0 = 0 := by
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_zero]
  have hg_cd : ∀ k : ℕ, ContDiffAt ℝ m (iteratedDeriv k (gWright j)) 0 := fun k ↦
    (contDiffOn_iteratedDeriv_gWright j k m 0 h0mem).contDiffAt (isOpen_Ioo.mem_nhds h0mem)
  have hp_cd : ContDiffAt ℝ m (fun x : ℝ ↦ 1 - x ^ 2) 0 := by fun_prop
  have hq_cd : ContDiffAt ℝ m (fun x : ℝ ↦ 3 * x) 0 := by fun_prop
  have hA_cd := hp_cd.mul (hg_cd 2)
  have hB_cd : ContDiffAt ℝ m (fun x : ℝ ↦ 3 * x * deriv (gWright j) x) 0 := by
    simpa only [← iteratedDeriv_one] using hq_cd.mul (hg_cd 1)
  have hC_cd : ContDiffAt ℝ m (fun x : ℝ ↦ (4 * (j : ℝ) ^ 2 - 1) * gWright j x) 0 :=
    contDiffAt_const.mul (hg_cd 0)
  rw [iteratedDeriv_fun_add (hA_cd.sub hB_cd) hC_cd, iteratedDeriv_fun_sub hA_cd hB_cd,
    iteratedDeriv_fun_mul hp_cd (hg_cd 2),
    show (fun x ↦ 3 * x * deriv (gWright j) x) =
      (fun x ↦ (3 * x) * iteratedDeriv 1 (gWright j) x) by simp [iteratedDeriv_one],
    iteratedDeriv_fun_mul hq_cd (hg_cd 1), iteratedDeriv_const_mul_field] at h0
  have hsum1 : (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ 1 - x ^ 2) 0 *
          iteratedDeriv (m - i) (iteratedDeriv 2 (gWright j)) 0) =
      iteratedDeriv (m + 2) (gWright j) 0 -
        (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv m (gWright j) 0 := by
    have hsplit : ∀ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ 1 - x ^ 2) 0 *
            iteratedDeriv (m - i) (iteratedDeriv 2 (gWright j)) 0 =
          (if i = 0 then iteratedDeriv (m + 2) (gWright j) 0 else 0) +
            (if i = 2 then -(m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv m (gWright j) 0 else 0) := by
      intro i hi
      rw [iteratedDeriv_one_sub_sq_zero, iteratedDeriv_gWright_add]
      rcases i with _ | _ | _ | i'
      · simp
      · simp
      · have hle : 2 ≤ m := by have := Finset.mem_range.mp hi; omega
        rw [choose_two_cast, show m - 2 + 2 = m by omega]; simp
      · simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
    split_ifs with hm2
    · ring
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp
  have hsum2 : (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ 3 * x) 0 *
          iteratedDeriv (m - i) (iteratedDeriv 1 (gWright j)) 0) =
      3 * (m : ℝ) * iteratedDeriv m (gWright j) 0 := by
    have hsplit : ∀ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ 3 * x) 0 *
            iteratedDeriv (m - i) (iteratedDeriv 1 (gWright j)) 0 =
          if i = 1 then 3 * (m : ℝ) * iteratedDeriv m (gWright j) 0 else 0 := by
      intro i hi
      rw [iteratedDeriv_three_mul_id_zero, iteratedDeriv_gWright_add]
      rcases i with _ | _ | i'
      · simp
      · have hle : 1 ≤ m := by have := Finset.mem_range.mp hi; omega
        rw [show m - (0 + 1) + 1 = m by omega, Nat.choose_one_right]
        simp only [↓reduceIte]; ring
      · simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    split_ifs with hm1
    · rfl
    · have hm0 : m = 0 := by omega
      subst hm0; simp
  rw [hsum1, hsum2] at h0; linarith

private noncomputable def taylorCoeffG (j r : ℕ) : ℝ :=
  iteratedDeriv (2 * r) (gWright j) 0 / ((2 * r).factorial : ℝ)

private lemma taylorCoeffG_zero (j : ℕ) : taylorCoeffG j 0 = 1 := by
  simp [taylorCoeffG, gWright_zero]

private lemma taylorCoeffG_succ (j r : ℕ) :
    taylorCoeffG j (r + 1) =
      (((2 * (r : ℝ) + 1) ^ 2 - 4 * (j : ℝ) ^ 2) / ((2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1))) *
        taylorCoeffG j r := by
  dsimp only [taylorCoeffG]
  rw [show 2 * (r + 1) = 2 * r + 2 by omega, iteratedDeriv_gWright_zero_succ_two,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (2 * r))).ne']; ring

private lemma taylorCoeffG_mul_gamma_eq (j r : ℕ) :
    2 * taylorCoeffG j r * (4 : ℝ) ^ (-(r : ℝ) - 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) =
      2 * Real.pi * wrightCoeff 1 j r := by
  induction r with
  | zero =>
    rw [taylorCoeffG_zero, Nat.cast_zero, neg_zero, zero_sub, zero_add,
      Real.Gamma_one_half_eq, wrightCoeff_zero_right, Real.sqrt_one, Real.one_rpow]
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h4]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [hpi.ne']; rw [Real.sq_sqrt Real.pi_pos.le]
  | succ r ih =>
    have h4_succ : (4 : ℝ) ^ (-((r + 1 : ℕ) : ℝ) - 1 / 2) =
        (1 / 4 : ℝ) * (4 : ℝ) ^ (-(r : ℝ) - 1 / 2) := by
      rw [Nat.cast_succ, show -((r : ℝ) + 1) - 1 / 2 = (-(r : ℝ) - 1 / 2) + (-1 : ℝ) by ring,
        Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
    have hGr : Real.Gamma (((r + 1 : ℕ) : ℝ) + 1 / 2) =
        ((r : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) := by
      rw [Nat.cast_succ, show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    have hG_num : Real.Gamma ((j : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) =
        ((j : ℝ) + 1 / 2 + (r : ℝ)) * Real.Gamma ((j : ℝ) + 1 / 2 + (r : ℝ)) := by
      rw [Nat.cast_succ, show (j : ℝ) + 1 / 2 + ((r : ℝ) + 1) = ((j : ℝ) + 1 / 2 + (r : ℝ)) + 1
        by ring]
      exact Real.Gamma_add_one (by positivity)
    have hGne2 := Gamma_nat_add_half_sub_ne_zero j (r + 1)
    have hsub_eq : (j : ℝ) + 1 / 2 - ((r + 1 : ℕ) : ℝ) = (j : ℝ) - 1 / 2 - (r : ℝ) := by
      push_cast; ring
    have hjr_ne : (j : ℝ) - 1 / 2 - (r : ℝ) ≠ 0 := fun h0 ↦ by
      have hZ : (2 * (j : ℤ) - 1 - 2 * (r : ℤ) : ℤ) = 0 := by
        exact_mod_cast (by linarith : 2 * (j : ℝ) - 1 - 2 * (r : ℝ) = 0)
      omega
    have hG_den : Real.Gamma ((j : ℝ) + 1 / 2 - (r : ℝ)) =
        ((j : ℝ) - 1 / 2 - (r : ℝ)) * Real.Gamma ((j : ℝ) - 1 / 2 - (r : ℝ)) := by
      have h := Real.Gamma_add_one (s := (j : ℝ) - 1 / 2 - (r : ℝ)) hjr_ne
      rwa [show (j : ℝ) - 1 / 2 - (r : ℝ) + 1 = (j : ℝ) + 1 / 2 - (r : ℝ) by ring] at h
    have hGne2' : Real.Gamma ((j : ℝ) - 1 / 2 - (r : ℝ)) ≠ 0 := hsub_eq ▸ hGne2
    have hw_step : wrightCoeff 1 j (r + 1) =
        (((2 * (r : ℝ) + 1) ^ 2 - 4 * (j : ℝ) ^ 2) / (16 * ((r : ℝ) + 1))) *
          wrightCoeff 1 j r := by
      rw [wrightCoeff_def, wrightCoeff_def, Real.sqrt_one, mul_one, Real.one_rpow, mul_one,
        pow_succ, hG_num, hsub_eq, hG_den, Nat.factorial_succ]
      set d := (j : ℝ) - 1 / 2 - (r : ℝ)
      have hd_ne : d ≠ 0 := hjr_ne
      set g_den := Real.Gamma ((j : ℝ) - 1 / 2 - (r : ℝ))
      have hg_ne : g_den ≠ 0 := hGne2'
      have hrf : ((r.factorial : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      push_cast
      field_simp [hg_ne, hd_ne, hrf, hpi]
      dsimp only [d]; ring
    rw [taylorCoeffG_succ, h4_succ, hGr, hw_step]
    have h1 : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((r : ℝ) + 1) ≠ 0 := by positivity
    calc 2 * ((((2 * (r : ℝ) + 1) ^ 2 - 4 * (j : ℝ) ^ 2) /
            ((2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1))) * taylorCoeffG j r) *
          ((1 / 4 : ℝ) * (4 : ℝ) ^ (-(r : ℝ) - 1 / 2)) *
          (((r : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2))
        = (((2 * (r : ℝ) + 1) ^ 2 - 4 * (j : ℝ) ^ 2) / (16 * ((r : ℝ) + 1))) *
            (2 * taylorCoeffG j r * (4 : ℝ) ^ (-(r : ℝ) - 1 / 2) *
              Real.Gamma ((r : ℝ) + 1 / 2)) := by
            field_simp [h1, h2]; ring
      _ = _ := by rw [ih]; ring

end TaylorODE

/-! ### 4. Gaussian Moment Integrals and Remainder Bounds -/

section GaussianMoments

private lemma pow_two_mul_eq_abs_rpow (y : ℝ) (r : ℕ) :
    y ^ (2 * r) * Real.exp (-y ^ 2) = |y| ^ (2 * (r : ℝ)) * Real.exp (-|y| ^ (2 : ℝ)) := by
  rw [show (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    Real.rpow_two, sq_abs, pow_mul, pow_mul, sq_abs]

private lemma integral_pow_even_mul_exp_neg_four_mul_sq {M : ℝ} (hM : 0 < M) (r : ℕ) :
    (∫ x : ℝ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) =
      (4 * M) ^ (-(r : ℝ) - 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) := by
  let s : ℝ := Real.sqrt (4 * M)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 4 * M := Real.sq_sqrt (by positivity)
  have hgamma := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := 2) (q := 2 * (r : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  simp_rw [← pow_two_mul_eq_abs_rpow] at hgamma
  rw [show (2 : ℝ) / 2 * Real.Gamma ((2 * (r : ℝ) + 1) / 2) = Real.Gamma ((r : ℝ) + 1 / 2) by
    ring_nf] at hgamma
  have hscale : (∫ x : ℝ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) =
      s ^ (-(2 * (r : ℝ) + 1)) * ∫ y : ℝ, y ^ (2 * r) * Real.exp (-y ^ 2) := by
    have h_eq : (fun x : ℝ ↦ x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) =
        fun x : ℝ ↦ s ^ (-(2 * (r : ℝ))) * ((s * x) ^ (2 * r) * Real.exp (-(s * x) ^ 2)) := by
      ext x
      rw [show (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hs.le,
        Real.rpow_natCast, mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hs.ne'),
        show (s * x) ^ 2 = s ^ 2 * x ^ 2 by ring, hs2]
      congr 2; ring
    rw [h_eq, MeasureTheory.integral_const_mul]
    have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ y ^ (2 * r) * Real.exp (-y ^ 2)) s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, ← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring_nf
  rw [hscale, hgamma, show s = (4 * M) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
    ← Real.rpow_mul (by positivity)]
  congr 2; ring

private lemma integrable_pow_even_mul_exp_neg_four_mul_sq {M : ℝ} (hM : 0 < M) (r : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) := by
  have h := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := 2) (q := 2 * (r : ℝ))
    (by norm_num)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  simp_rw [← pow_two_mul_eq_abs_rpow] at h
  have hs : 0 < Real.sqrt (4 * M) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (4 * M) ^ 2 = 4 * M := Real.sq_sqrt (by positivity)
  have h4 : (fun x : ℝ ↦ x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) =
      fun x : ℝ ↦ (4 * M) ^ (-(r : ℝ)) *
        ((Real.sqrt (4 * M) * x) ^ (2 * r) * Real.exp (-(Real.sqrt (4 * M) * x) ^ 2)) := by
    ext x
    rw [mul_pow, pow_mul (Real.sqrt (4 * M)) 2 r, hs2, ← mul_assoc,
      ← Real.rpow_natCast (4 * M) r, Real.rpow_neg (by positivity),
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (by positivity) _).ne',
      show (Real.sqrt (4 * M) * x) ^ 2 = Real.sqrt (4 * M) ^ 2 * x ^ 2 by ring, hs2]
    congr 2; ring
  rw [h4]; exact (h.comp_mul_left' hs.ne').const_mul _

private lemma tail_integral_isBigO {δ : ℝ} (hδ : 0 < δ) (r R : ℕ) :
    (fun M : ℝ ↦ ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2))
      =O[Filter.atTop] (fun M : ℝ ↦ M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
  have hI₀_int : Integrable (fun x : ℝ ↦ x ^ (2 * r) * Real.exp (-2 * x ^ 2)) := by
    have h := integrable_pow_even_mul_exp_neg_four_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) r
    simpa only [show ∀ x : ℝ, -4 * (1 / 2 : ℝ) * x ^ 2 = -2 * x ^ 2 by intro x; ring] using h
  set I₀ : ℝ := ∫ x : ℝ, x ^ (2 * r) * Real.exp (-2 * x ^ 2)
  have h_bd : ∀ M : ℝ, 1 ≤ M →
      ‖∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)‖ ≤
        I₀ * Real.exp (-2 * δ ^ 2 * M) := fun M hM ↦ by
    have hM_pos : 0 < M := by linarith
    have hint_M : IntegrableOn (fun x : ℝ ↦ x ^ (2 * r) * Real.exp (-4 * M * x ^ 2))
        (Icc (-δ) δ)ᶜ :=
      (integrable_pow_even_mul_exp_neg_four_mul_sq hM_pos r).integrableOn
    have h_nn : 0 ≤ ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2) :=
      setIntegral_nonneg isClosed_Icc.measurableSet.compl fun x _ ↦
        mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg h_nn]
    calc ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)
        ≤ ∫ x in (Icc (-δ) δ)ᶜ,
            Real.exp (-2 * δ ^ 2 * M) * (x ^ (2 * r) * Real.exp (-2 * x ^ 2)) := by
          refine setIntegral_mono_on hint_M (hI₀_int.const_mul _).integrableOn
            isClosed_Icc.measurableSet.compl fun x hx ↦ ?_
          rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
          have hx_sq : δ ^ 2 ≤ x ^ 2 := by rcases hx with h | h <;> nlinarith
          have hexp : Real.exp (-4 * M * x ^ 2) ≤
              Real.exp (-2 * δ ^ 2 * M) * Real.exp (-2 * x ^ 2) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h1 : -2 * M * x ^ 2 ≤ -2 * δ ^ 2 * M := by nlinarith
            have h2 : -2 * M * x ^ 2 ≤ -2 * x ^ 2 := by nlinarith [sq_nonneg x]
            linarith
          calc x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)
              ≤ x ^ (2 * r) * (Real.exp (-2 * δ ^ 2 * M) * Real.exp (-2 * x ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp (by rw [pow_mul]; positivity)
            _ = _ := by ring
      _ ≤ ∫ x : ℝ, Real.exp (-2 * δ ^ 2 * M) * (x ^ (2 * r) * Real.exp (-2 * x ^ 2)) :=
          setIntegral_le_integral (hI₀_int.const_mul _)
            (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le))
      _ = I₀ * Real.exp (-2 * δ ^ 2 * M) := by rw [MeasureTheory.integral_const_mul, mul_comm]
  have hexp_o : (fun M : ℝ ↦ Real.exp (-2 * δ ^ 2 * M)) =o[Filter.atTop]
      (fun M : ℝ ↦ M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
    simpa only [neg_mul] using
      isLittleO_exp_neg_mul_rpow_atTop (by positivity : 0 < 2 * δ ^ 2) (-(1 / 2 : ℝ) - (R : ℝ))
  have h1 : (fun M : ℝ ↦ ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2))
      =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (-2 * δ ^ 2 * M)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨max I₀ 0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (h_bd M hM).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  exact h1.trans hexp_o.isBigO

private lemma taylor_sum_even_eq (j n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (2 * (n + 1)),
        x ^ k * ((k.factorial : ℝ)⁻¹ * iteratedDeriv k (gWright j) 0)) =
      ∑ r ∈ Finset.range (n + 1), taylorCoeffG j r * x ^ (2 * r) := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ, iteratedDeriv_gWright_zero_odd j 0, taylorCoeffG]
  | succ n ih =>
    rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1)]
    simp only [iteratedDeriv_gWright_zero_odd j (n + 1), mul_zero, add_zero, taylorCoeffG]
    ring

private lemma gWright_taylor_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (j R : ℕ) :
    ∃ C ≥ 0, ∀ x ∈ Icc (-δ) δ,
      |gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)| ≤ C * x ^ (2 * R) := by
  have hsub : Icc (-δ) δ ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases R with _ | R'
  · have hcont : ContinuousOn (gWright j) (Icc (-δ) δ) := fun x hx ↦
      (contDiffAt_gWright j (hsub hx) 0).continuousAt.continuousWithinAt
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max C₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero, mul_one]
    rw [← Real.norm_eq_abs]
    exact (hC₀ x hx).trans (le_max_left _ _)
  · set m : ℕ := 2 * (R' + 1)
    have hcont_d : ContinuousOn (iteratedDeriv m (gWright j)) (Icc (-δ) δ) :=
      (contDiffOn_iteratedDeriv_gWright j m 0).continuousOn.mono hsub
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    refine ⟨max C₀ 0 / (m.factorial : ℝ), div_nonneg (le_max_right _ _) (by positivity),
        fun x hx ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [gWright_zero]
      rw [Finset.sum_range_succ' _ R', Nat.mul_zero, pow_zero, mul_one, taylorCoeffG_zero]
      have h0_sum : ∑ k ∈ Finset.range R', taylorCoeffG j (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (by omega), mul_zero]
      rw [h0_sum, zero_add, sub_self, abs_zero]; positivity
    · have huIcc_sub : uIcc 0 x ⊆ Icc (-δ) δ := fun y hy ↦ by
        rw [mem_uIcc] at hy
        rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcd_uIcc : ContDiffOn ℝ ((2 * R' + 1) + 1) (gWright j) (uIcc 0 x) :=
        fun y hy ↦ (contDiffAt_gWright j (hsub (huIcc_sub hy)) _).contDiffWithinAt
      obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx0.symm hcd_uIcc
      have hx'_Icc : x' ∈ Icc (-δ) δ := huIcc_sub (uIoo_subset_uIcc_self hx')
      have htaylor_eq : taylorWithinEval (gWright j) (2 * R' + 1) (uIcc 0 x) 0 x =
          ∑ r ∈ Finset.range (R' + 1), taylorCoeffG j r * x ^ (2 * r) := by
        rw [taylor_within_apply]
        have hu_uIcc : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) := uniqueDiffOn_uIcc hx0.symm
        have hid : ∀ k ∈ Finset.range (2 * R' + 2),
            iteratedDerivWithin k (gWright j) (uIcc 0 x) 0 = iteratedDeriv k (gWright j) 0 :=
          fun k _ ↦ iteratedDerivWithin_eq_iteratedDeriv hu_uIcc
            ((contDiffAt_gWright j ⟨by norm_num, by norm_num⟩ ⊤).of_le le_top) left_mem_uIcc
        rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [hid k hk, sub_zero, smul_eq_mul, mul_comm ((k.factorial : ℝ)⁻¹), mul_assoc]]
        simpa only [show 2 * R' + 1 + 1 = 2 * (R' + 1) by omega] using taylor_sum_even_eq j R' x
      rw [htaylor_eq, show (2 * R' + 1 + 1) = m by omega] at hrem
      rw [hrem, sub_zero, abs_div, abs_mul, Nat.abs_cast, abs_pow,
        show |x| ^ m = x ^ m by rw [show m = 2 * (R' + 1) by rfl, pow_mul, sq_abs, ← pow_mul]]
      have hb := (hC₀ x' hx'_Icc).trans (le_max_left C₀ 0)
      rw [Real.norm_eq_abs] at hb
      calc |iteratedDeriv m (gWright j) x'| * x ^ m / (m.factorial : ℝ)
          ≤ max C₀ 0 * x ^ m / (m.factorial : ℝ) := by
            gcongr; rw [show m = 2 * (R' + 1) by rfl, pow_mul]; positivity
        _ = (max C₀ 0 / (m.factorial : ℝ)) * x ^ (2 * (R' + 1)) := by ring

end GaussianMoments

/-! ### 5. Main Saddle-Point Asymptotic Theorem -/

section SaddleMain

private lemma isBigO_finset_sum {ι α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → F}
    (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **All-orders saddle-point asymptotic expansion** for the normalized major-arc integral:
for every $\Delta > 0$ and $j, R \in \mathbb{N}$,
$$\int_{-\Delta}^{\Delta} (1 + i u)^{j - 1}
\exp\bigl(M((1 + i u) + (1 + i u)^{-1})\bigr)\,du =
\mathrm{e}^{2M} \sum_{r = 0}^{R - 1} 2\pi w_{j, r}(1) M^{-1/2 - r} +
O\bigl(\mathrm{e}^{2M} M^{-1/2 - R}\bigr) \qquad (M \to +\infty).$$ -/
theorem isBigO_saddle_integral {Δ : ℝ} (hΔ : 0 < Δ) (j R : ℕ) :
    (fun M : ℝ ↦
      (∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
        Complex.exp (M * ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
      Complex.exp (2 * (M : ℂ)) *
        ∑ r ∈ Finset.range R,
          ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
            ((M ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ))
    =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
  set α := Real.arctan Δ
  set δ := Real.sin (α / 2)
  have hα_pos : 0 < α := Real.arctan_pos.mpr hΔ
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two Δ
  have hδ0 : 0 < δ := Real.sin_pos_of_pos_of_lt_pi (half_pos hα_pos) (by linarith [Real.pi_pos])
  have hδ1 : δ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_refl _) (by linarith)
  have h_shift : (fun M : ℝ ↦
      (∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
        Complex.exp (M * ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
      (2 * Real.exp (2 * M) : ℝ) *
        ((∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2) : ℝ) : ℂ))
      =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
    refine (radial_edge_isBigO hΔ j R).congr' (Eventually.of_forall fun M ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    have hs := homotopy_shift_identity hΔ j M
    dsimp only at hs ⊢
    rw [hs, arc_integral_eq_gWright hΔ j M]; ring
  have h_real_diff : (fun M : ℝ ↦
      (2 * Real.exp (2 * M)) * (∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2)) -
        Real.exp (2 * M) *
          ∑ r ∈ Finset.range R, (2 * Real.pi * wrightCoeff 1 j r) * M ^ (-(1 / 2 : ℝ) - (r : ℝ)))
      =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
    obtain ⟨C_t, hC_t_nn, h_tay⟩ := gWright_taylor_bound hδ0 hδ1 j R
    have hsub : Icc (-δ) δ ⊆ Ioo (-1 : ℝ) 1 :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hgc : ContinuousOn (gWright j) (Icc (-δ) δ) := fun x hx ↦
      (contDiffAt_gWright j (hsub hx) 0).continuousAt.continuousWithinAt
    have h_rem_bd : (fun M : ℝ ↦ 2 * Real.exp (2 * M) *
          ∫ x in (-δ)..δ, (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
            Real.exp (-4 * M * x ^ 2))
        =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
      set K_R : ℝ := 2 * C_t * (4 : ℝ) ^ (-(R : ℝ) - 1 / 2) * Real.Gamma ((R : ℝ) + 1 / 2)
      rw [Asymptotics.isBigO_iff]; refine ⟨K_R, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hg_int : IntervalIntegrable
          (fun x ↦ (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
            Real.exp (-4 * M * x ^ 2)) volume (-δ) δ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        exact ((hgc.sub (by fun_prop)).mul (by fun_prop)).integrableOn_compact isCompact_Icc
      have h_le_int :
          ‖∫ x in (-δ)..δ, (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
              Real.exp (-4 * M * x ^ 2)‖ ≤
            C_t * ∫ x : ℝ, x ^ (2 * R) * Real.exp (-4 * M * x ^ 2) := by
        calc ‖∫ x in (-δ)..δ, (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
                Real.exp (-4 * M * x ^ 2)‖
            ≤ ∫ x in (-δ)..δ,
                ‖(gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
                  Real.exp (-4 * M * x ^ 2)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ x in (-δ)..δ, C_t * (x ^ (2 * R) * Real.exp (-4 * M * x ^ 2)) := by
              refine intervalIntegral.integral_mono_on (by linarith) hg_int.norm
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul_of_nonneg_right (h_tay x hx) (Real.exp_pos _).le).trans_eq (by ring)
          _ = C_t * ∫ x in Ioc (-δ) δ, x ^ (2 * R) * Real.exp (-4 * M * x ^ 2) := by
              rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_const_mul]
          _ ≤ C_t * ∫ x : ℝ, x ^ (2 * R) * Real.exp (-4 * M * x ^ 2) :=
              mul_le_mul_of_nonneg_left (setIntegral_le_integral
                (integrable_pow_even_mul_exp_neg_four_mul_sq hM R)
                (ae_of_all _ fun x ↦ mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le))
                hC_t_nn
      rw [integral_pow_even_mul_exp_neg_four_mul_sq hM R, Real.mul_rpow (by norm_num) hM.le]
        at h_le_int
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hM _)).le]
      calc 2 * Real.exp (2 * M) *
            ‖∫ x in (-δ)..δ,
                (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
                  Real.exp (-4 * M * x ^ 2)‖
          ≤ 2 * Real.exp (2 * M) * (C_t * ((4 : ℝ) ^ (-(R : ℝ) - 1 / 2) *
              M ^ (-(R : ℝ) - 1 / 2) * Real.Gamma ((R : ℝ) + 1 / 2))) := by gcongr
        _ = K_R * (Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
            dsimp only [K_R]; rw [show (-(1 / 2 : ℝ) - (R : ℝ)) = -(R : ℝ) - 1 / 2 by ring]; ring
    have h_tail_sum : (fun M : ℝ ↦ Real.exp (2 * M) * ∑ r ∈ Finset.range R,
          2 * taylorCoeffG j r * ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2))
        =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
      simpa only [Finset.mul_sum] using isBigO_finset_sum fun r _ ↦
        (Asymptotics.isBigO_refl _ Filter.atTop).mul
          ((tail_integral_isBigO hδ0 r R).const_mul_left (2 * taylorCoeffG j r))
    have h_split_eq : ∀ M : ℝ, 0 < M →
        (2 * Real.exp (2 * M)) * (∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2)) -
          Real.exp (2 * M) *
            ∑ r ∈ Finset.range R, (2 * Real.pi * wrightCoeff 1 j r) * M ^ (-(1 / 2 : ℝ) - (r : ℝ)) =
          2 * Real.exp (2 * M) *
            (∫ x in (-δ)..δ, (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
              Real.exp (-4 * M * x ^ 2)) -
          Real.exp (2 * M) * ∑ r ∈ Finset.range R,
            2 * taylorCoeffG j r *
              ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2) := by
      intro M hM
      have hg_int : IntervalIntegrable (fun x ↦ gWright j x * Real.exp (-4 * M * x ^ 2))
          volume (-δ) δ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        exact (hgc.mul (by fun_prop)).integrableOn_compact isCompact_Icc
      have hp_int : IntervalIntegrable
          (fun x ↦ (∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
            Real.exp (-4 * M * x ^ 2)) volume (-δ) δ :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have h_lin : (∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2)) -
            (∫ x in (-δ)..δ, (∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
              Real.exp (-4 * M * x ^ 2)) =
          ∫ x in (-δ)..δ, (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
            Real.exp (-4 * M * x ^ 2) := by
        rw [← intervalIntegral.integral_sub hg_int hp_int]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      have h_sum_int :
          (∫ x in (-δ)..δ, (∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
              Real.exp (-4 * M * x ^ 2)) =
            ∑ r ∈ Finset.range R, taylorCoeffG j r *
              ((4 : ℝ) ^ (-(r : ℝ) - 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) *
                  M ^ (-(1 / 2 : ℝ) - (r : ℝ)) -
                ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) := by
        simp_rw [Finset.sum_mul]
        rw [intervalIntegral.integral_finsetSum fun r _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hm : (fun x : ℝ ↦ taylorCoeffG j r * x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) =
            fun x : ℝ ↦ taylorCoeffG j r * (x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) :=
          funext fun _ ↦ mul_assoc _ _ _
        rw [hm, intervalIntegral.integral_const_mul]; congr 1
        have hsplit_int := integral_add_compl (s := Icc (-δ) δ) isClosed_Icc.measurableSet
          (integrable_pow_even_mul_exp_neg_four_mul_sq hM r)
        have hIcc_eq_Ioc : (∫ x in Icc (-δ) δ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) =
            ∫ x in (-δ)..δ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
        rw [hIcc_eq_Ioc, integral_pow_even_mul_exp_neg_four_mul_sq hM r,
          Real.mul_rpow (by norm_num) hM.le,
          show M ^ (-(r : ℝ) - 1 / 2) = M ^ (-(1 / 2 : ℝ) - (r : ℝ)) by congr 1; ring]
          at hsplit_int
        linarith
      have h_sum_int2 :
          (∫ x in (-δ)..δ, (∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
              Real.exp (-4 * M * x ^ 2)) =
            (∑ r ∈ Finset.range R, taylorCoeffG j r *
                ((4 : ℝ) ^ (-(r : ℝ) - 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) *
                  M ^ (-(1 / 2 : ℝ) - (r : ℝ)))) -
              (∑ r ∈ Finset.range R, taylorCoeffG j r *
                ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2)) := by
        rw [h_sum_int]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h_poly_eq :
          2 * (∑ r ∈ Finset.range R, taylorCoeffG j r *
              ((4 : ℝ) ^ (-(r : ℝ) - 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) *
                  M ^ (-(1 / 2 : ℝ) - (r : ℝ)))) =
            ∑ r ∈ Finset.range R, (2 * Real.pi * wrightCoeff 1 j r) *
              M ^ (-(1 / 2 : ℝ) - (r : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← taylorCoeffG_mul_gamma_eq j r]; ring
      have h_main : (∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2)) =
          (∫ x in (-δ)..δ, (gWright j x - ∑ r ∈ Finset.range R, taylorCoeffG j r * x ^ (2 * r)) *
              Real.exp (-4 * M * x ^ 2)) +
            ((∑ r ∈ Finset.range R, taylorCoeffG j r *
                ((4 : ℝ) ^ (-(r : ℝ) - 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) *
                  M ^ (-(1 / 2 : ℝ) - (r : ℝ)))) -
              (∑ r ∈ Finset.range R, taylorCoeffG j r *
                ∫ x in (Icc (-δ) δ)ᶜ, x ^ (2 * r) * Real.exp (-4 * M * x ^ 2))) := by
        linarith [h_lin, h_sum_int2]
      have h_alg : ∀ A B C D : ℝ,
          (2 * Real.exp (2 * M)) * (A + (B - C)) - Real.exp (2 * M) * D =
            2 * Real.exp (2 * M) * A + Real.exp (2 * M) * (2 * B - D) -
              Real.exp (2 * M) * (2 * C) :=
        fun _ _ _ _ ↦ by ring
      rw [h_main, h_alg, h_poly_eq, sub_self, mul_zero, add_zero, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun r _ ↦ by ring
    exact (h_rem_bd.sub h_tail_sum).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ (h_split_eq M hM).symm)
      (Eventually.of_forall fun _ ↦ rfl)
  have h_complex_diff : (fun M : ℝ ↦
      ((2 * Real.exp (2 * M) : ℝ) : ℂ) *
          ((∫ x in (-δ)..δ, gWright j x * Real.exp (-4 * M * x ^ 2) : ℝ) : ℂ) -
        Complex.exp (2 * (M : ℂ)) *
          ∑ r ∈ Finset.range R,
            ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
              ((M ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ))
      =O[Filter.atTop] (fun M : ℝ ↦ Real.exp (2 * M) * M ^ (-(1 / 2 : ℝ) - (R : ℝ))) := by
    refine (h_real_diff.norm_left.congr_left fun M ↦ ?_).of_norm_left
    rw [← Complex.norm_real]
    congr 1
    push_cast
    rfl
  exact (h_shift.add h_complex_diff).congr' (Eventually.of_forall fun M ↦ by ring)
    (Eventually.of_forall fun _ ↦ rfl)

end SaddleMain

end Asymptotics
