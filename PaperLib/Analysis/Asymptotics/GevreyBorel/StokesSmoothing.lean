module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Dingle's Stokes Lines, Berry's Smoothing Integral, and Hyperterminant Matching

This module develops reusable analytic infrastructure for Dingle's Stokes lines and higher-order
Stokes lines, Hankel branch-cut jump integrals, Berry's Gaussian--sinc error-function smoothing of
Stokes discontinuities, Legendre duplication matching ratios, and hyperterminant double-to-single
integral reductions.

## Main declarations

- `Asymptotics.stokesLine`, `Asymptotics.relativeStokesLine`,
  `Asymptotics.higherOrderStokesLine`: Dingle's Stokes line $\{\chi \in [0, \infty)\}$, relative
  Stokes line, and higher-order Stokes line $\{(\chi_2 - \chi_1) / \chi_1 \in [0, \infty)\}$,
  together with `_def`/`mem_*_iff` API, ray characterizations
  (`Asymptotics.mem_stokesLine_iff_exists_nonneg`,
  `Asymptotics.mem_higherOrderStokesLine_iff_stokesLine_div`,
  `Asymptotics.mem_higherOrderStokesLine_iff_exists_nonneg`), intersection-crossing theorems
  (`Asymptotics.mem_higherOrderStokesLine_of_eq`,
  `Asymptotics.mem_stokesLine_and_higherOrderStokesLine_of_intersection`), and explicit witnesses.
- `Asymptotics.integral_branchCut_hankel_jump`,
  `Asymptotics.integral_branchCut_hankel_jump_half`: Hankel branch-cut jump integral evaluating
  the Stokes multiplier via Euler's reflection formula, and its $\alpha = 1 / 2$ specialization.
- `Asymptotics.integrable_exp_neg_mul_sq_mul_sin_div`,
  `Asymptotics.integral_exp_neg_mul_sq_mul_cos`,
  `Asymptotics.integral_exp_neg_mul_sq_mul_sin_div`,
  `Asymptotics.integral_exp_neg_mul_sq_mul_sin_div_eq_pi_mul_erf`,
  `Asymptotics.tendsto_integral_berrySmoothing_pos`,
  `Asymptotics.tendsto_integral_berrySmoothing_neg`,
  `Asymptotics.integral_berrySmoothing_zero`: Berry's Gaussian--sinc smoothing integral, exact
  identification with `TauCeti.Real.erf`, and step-function limits as the scaling parameter tends
  to $+\infty$.
- `Asymptotics.gamma_duplication_ratio`, `Asymptotics.tendsto_gamma_duplication_ratio_nat`,
  `Asymptotics.integral_hyperterminant_double_eq_single`,
  `Asymptotics.integral_hyperterminant_double_eq_single_neg`: Legendre duplication matching ratio
  and Fubini variable-change reduction for two-parameter hyperterminant integrals.

## References

* Josh Shelton, Samuel Crew, Philippe H. Trinh, *Exponential asymptotics and higher-order Stokes
  phenomenon in singularly perturbed ODEs*, arXiv:2303.07866 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### Dingle's Stokes Lines, Relative Stokes Lines, and Higher-Order Stokes Lines -/

section StokesLines

/-- Dingle's Stokes line for a complex singulant $\chi : \mathbb{C} \to \mathbb{C}$:
the locus $\{z \in \mathbb{C} \mid \mathrm{Im}(\chi(z)) = 0 \text{ and }
0 \le \mathrm{Re}(\chi(z))\}$. -/
def stokesLine (χ : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | (χ z).im = 0 ∧ 0 ≤ (χ z).re}

/-- Definitional unfolding of `stokesLine`. -/
lemma stokesLine_def :
    stokesLine = fun χ : ℂ → ℂ ↦ {z : ℂ | (χ z).im = 0 ∧ 0 ≤ (χ z).re} := rfl

/-- Membership characterization for `stokesLine χ`. -/
@[simp, grind =]
lemma mem_stokesLine_iff {χ : ℂ → ℂ} {z : ℂ} :
    z ∈ stokesLine χ ↔ (χ z).im = 0 ∧ 0 ≤ (χ z).re := Iff.rfl

/-- Dingle's relative Stokes line between two complex singulants $\chi_1, \chi_2 :
\mathbb{C} \to \mathbb{C}$, defined as `stokesLine (fun z ↦ χ₂ z - χ₁ z)`. -/
def relativeStokesLine (χ₁ χ₂ : ℂ → ℂ) : Set ℂ :=
  stokesLine (fun z ↦ χ₂ z - χ₁ z)

/-- Definitional unfolding of `relativeStokesLine`. -/
lemma relativeStokesLine_def :
    relativeStokesLine = fun χ₁ χ₂ : ℂ → ℂ ↦ stokesLine (fun z ↦ χ₂ z - χ₁ z) := rfl

/-- Membership characterization for `relativeStokesLine χ₁ χ₂` in `simp`-normal form. -/
@[simp, grind =]
lemma mem_relativeStokesLine_iff {χ₁ χ₂ : ℂ → ℂ} {z : ℂ} :
    z ∈ relativeStokesLine χ₁ χ₂ ↔ (χ₂ z).im = (χ₁ z).im ∧ (χ₁ z).re ≤ (χ₂ z).re := by
  simp [relativeStokesLine, sub_eq_zero, sub_nonneg]

/-- Higher-order Stokes line (HOSL) for two complex singulants $\chi_1, \chi_2 :
\mathbb{C} \to \mathbb{C}$, defined as $\{z \in \mathbb{C} \mid \chi_1(z) \ne 0 \text{ and }
(\chi_2(z) - \chi_1(z)) / \chi_1(z) \in [0, \infty)\}$. -/
def higherOrderStokesLine (χ₁ χ₂ : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | χ₁ z ≠ 0 ∧ ((χ₂ z - χ₁ z) / χ₁ z).im = 0 ∧ 0 ≤ ((χ₂ z - χ₁ z) / χ₁ z).re}

/-- Definitional unfolding of `higherOrderStokesLine`. -/
lemma higherOrderStokesLine_def :
    higherOrderStokesLine = fun χ₁ χ₂ : ℂ → ℂ ↦
      {z : ℂ | χ₁ z ≠ 0 ∧ ((χ₂ z - χ₁ z) / χ₁ z).im = 0 ∧
        0 ≤ ((χ₂ z - χ₁ z) / χ₁ z).re} := rfl

/-- Membership characterization for `higherOrderStokesLine χ₁ χ₂`. -/
@[simp, grind =]
lemma mem_higherOrderStokesLine_iff {χ₁ χ₂ : ℂ → ℂ} {z : ℂ} :
    z ∈ higherOrderStokesLine χ₁ χ₂ ↔
      χ₁ z ≠ 0 ∧ ((χ₂ z - χ₁ z) / χ₁ z).im = 0 ∧ 0 ≤ ((χ₂ z - χ₁ z) / χ₁ z).re := Iff.rfl

/-- Ray characterization of `stokesLine χ`: $z \in \mathrm{stokesLine}(\chi)$ if and only if
$\chi(z)$ is a nonnegative real number. -/
theorem mem_stokesLine_iff_exists_nonneg {χ : ℂ → ℂ} {z : ℂ} :
    z ∈ stokesLine χ ↔ ∃ t : ℝ, 0 ≤ t ∧ χ z = (t : ℂ) := by
  constructor
  · rintro ⟨him, hre⟩
    exact ⟨(χ z).re, hre, Complex.ext rfl (by simpa using him)⟩
  · rintro ⟨t, ht, h⟩
    rw [mem_stokesLine_iff, h]
    simp [ht]

/-- Characterization of `higherOrderStokesLine` as nonvanishing of $\chi_1(z)$ together with
membership in the Stokes line of the ratio $(\chi_2 - \chi_1) / \chi_1$. -/
theorem mem_higherOrderStokesLine_iff_stokesLine_div {χ₁ χ₂ : ℂ → ℂ} {z : ℂ} :
    z ∈ higherOrderStokesLine χ₁ χ₂ ↔
      χ₁ z ≠ 0 ∧ z ∈ stokesLine (fun w ↦ (χ₂ w - χ₁ w) / χ₁ w) :=
  Iff.rfl

/-- Ray characterization of `higherOrderStokesLine`: $z \in \mathrm{higherOrderStokesLine}(\chi_1,
\chi_2)$ if and only if $\chi_1(z) \ne 0$ and $\chi_2(z) = (1 + t)\chi_1(z)$ for some real
$t \ge 0$. -/
theorem mem_higherOrderStokesLine_iff_exists_nonneg {χ₁ χ₂ : ℂ → ℂ} {z : ℂ} :
    z ∈ higherOrderStokesLine χ₁ χ₂ ↔
      χ₁ z ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ χ₂ z = ((1 + t : ℝ) : ℂ) * χ₁ z := by
  rw [mem_higherOrderStokesLine_iff_stokesLine_div, mem_stokesLine_iff_exists_nonneg]
  refine and_congr_right fun h1 ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have hmul := congrArg (· * χ₁ z) h
    rw [div_mul_cancel₀ _ h1] at hmul
    rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, ← hmul]
    ring
  · intro h
    rw [h, Complex.ofReal_add, Complex.ofReal_one]
    have : (1 + (t : ℂ)) * χ₁ z - χ₁ z = (t : ℂ) * χ₁ z := by ring
    rw [this, mul_div_cancel_right₀ _ h1]

/-- At a singulant crossing $\chi_1(z) = \chi_2(z)$ with $\chi_1(z) \ne 0$, the point $z$ lies on
both `higherOrderStokesLine χ₁ χ₂` and `relativeStokesLine χ₁ χ₂`. -/
theorem mem_higherOrderStokesLine_of_eq {χ₁ χ₂ : ℂ → ℂ} {z : ℂ}
    (h1 : χ₁ z ≠ 0) (heq : χ₁ z = χ₂ z) :
    z ∈ higherOrderStokesLine χ₁ χ₂ ∧ z ∈ relativeStokesLine χ₁ χ₂ := by
  refine ⟨?_, ?_⟩
  · rw [mem_higherOrderStokesLine_iff, ← heq, sub_self, zero_div]
    exact ⟨h1, by simp, by simp⟩
  · simp [heq]

/-- If $z$ lies on both `stokesLine χ₁` and `relativeStokesLine χ₁ χ₂`, then $z$ lies on
`stokesLine χ₂`; if moreover $\chi_1(z) \ne 0$, then $z$ also lies on
`higherOrderStokesLine χ₁ χ₂`. -/
theorem mem_stokesLine_and_higherOrderStokesLine_of_intersection {χ₁ χ₂ : ℂ → ℂ} {z : ℂ}
    (h1 : z ∈ stokesLine χ₁) (hrel : z ∈ relativeStokesLine χ₁ χ₂) :
    z ∈ stokesLine χ₂ ∧ (χ₁ z ≠ 0 → z ∈ higherOrderStokesLine χ₁ χ₂) := by
  rw [mem_stokesLine_iff] at h1
  rw [mem_relativeStokesLine_iff] at hrel
  refine ⟨⟨hrel.1.trans h1.1, h1.2.trans hrel.2⟩, fun hz1 ↦ ?_⟩
  rw [mem_higherOrderStokesLine_iff_exists_nonneg]
  refine ⟨hz1, ?_⟩
  obtain ⟨t₁, ht₁, hχ₁⟩ := mem_stokesLine_iff_exists_nonneg.mp ⟨h1.1, h1.2⟩
  have ht₁_pos : 0 < t₁ := by
    rcases lt_or_eq_of_le ht₁ with hpos | rfl
    · exact hpos
    · exfalso; exact hz1 (by simpa using hχ₁)
  set t₂ : ℝ := (χ₂ z).re
  have hχ₂ : χ₂ z = (t₂ : ℂ) := Complex.ext rfl (by simpa using hrel.1.trans h1.1)
  have ht₁₂ : t₁ ≤ t₂ := by
    have hre₁ : t₁ = (χ₁ z).re := by rw [hχ₁]; simp
    simpa [t₂, hre₁] using hrel.2
  refine ⟨(t₂ - t₁) / t₁, div_nonneg (sub_nonneg.mpr ht₁₂) ht₁_pos.le, ?_⟩
  rw [hχ₂, hχ₁]
  have hreal_eq : t₂ = (1 + (t₂ - t₁) / t₁) * t₁ := by field_simp [ht₁_pos.ne']; ring
  exact_mod_cast hreal_eq

/-- Positive and negative witnesses showing `stokesLine`, `relativeStokesLine`, and
`higherOrderStokesLine` are neither empty nor universal on $\mathbb{C}$. -/
theorem exists_mem_and_notMem_stokesLines :
    (∃ z : ℂ, z ∈ stokesLine id) ∧ (∃ z : ℂ, z ∉ stokesLine id) ∧
    (∃ z : ℂ, z ∈ relativeStokesLine id (fun w ↦ 2 * w)) ∧
    (∃ z : ℂ, z ∉ relativeStokesLine id (fun w ↦ 2 * w)) ∧
    (∃ z : ℂ, z ∈ higherOrderStokesLine id (fun w ↦ 2 * w)) ∧
    (∃ z : ℂ, z ∉ higherOrderStokesLine id (fun w ↦ 2 * w)) := by
  refine ⟨⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨Complex.I, ?_⟩, ⟨0, ?_⟩⟩
  · simp
  · simp

end StokesLines

/-! ### Hankel Branch-Cut Jump Integral and Stokes Multiplier -/

section BranchCutHankel

/-- **Hankel branch-cut jump integral and Stokes multiplier.** For $0 < \alpha < 1$,
$\varepsilon > 0$, and $\chi \in \mathbb{C}$, integrating the branch-cut discontinuity
$(\mathrm{e}^{-\mathrm{i}\pi\alpha} - \mathrm{e}^{\mathrm{i}\pi\alpha}) u^{-\alpha}
\mathrm{e}^{-(\chi + u)/\varepsilon}$ along $(0, \infty)$ evaluates to
$-2\pi \mathrm{i} / (\Gamma(\alpha) \varepsilon^{\alpha}) \cdot \mathrm{e}^{-\chi/\varepsilon}$
via Euler's reflection formula. -/
theorem integral_branchCut_hankel_jump {α ε : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε : 0 < ε) (χ : ℂ) :
    ((ε : ℂ)⁻¹ * ∫ u in Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * Real.pi * α) - Complex.exp (Complex.I * Real.pi * α)) *
          ((u : ℂ) ^ (-α : ℂ)) * Complex.exp (-((χ + (u : ℂ)) / (ε : ℂ)))) =
      -(2 * Real.pi * Complex.I) / ((Real.Gamma α : ℂ) * ((ε : ℂ) ^ (α : ℂ))) *
        Complex.exp (-(χ / (ε : ℂ))) := by
  set cJump : ℂ :=
    (Complex.exp (-Complex.I * Real.pi * α) - Complex.exp (Complex.I * Real.pi * α)) *
      Complex.exp (-(χ / (ε : ℂ)))
  have hint_eq :
      (∫ u in Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * Real.pi * α) - Complex.exp (Complex.I * Real.pi * α)) *
          ((u : ℂ) ^ (-α : ℂ)) * Complex.exp (-((χ + (u : ℂ)) / (ε : ℂ)))) =
        cJump * ((∫ u in Ioi (0 : ℝ), u ^ ((1 - α) - 1) * Real.exp (-(ε⁻¹ * u)) : ℝ) : ℂ) := by
    have hfun : EqOn
        (fun u : ℝ ↦
          (Complex.exp (-Complex.I * Real.pi * α) - Complex.exp (Complex.I * Real.pi * α)) *
            ((u : ℂ) ^ (-α : ℂ)) * Complex.exp (-((χ + (u : ℂ)) / (ε : ℂ))))
        (fun u : ℝ ↦ cJump * ((u ^ ((1 - α) - 1) * Real.exp (-(ε⁻¹ * u)) : ℝ) : ℂ))
        (Ioi (0 : ℝ)) := by
      intro u (hu : 0 < u)
      dsimp only
      have hpow : (u : ℂ) ^ (-α : ℂ) = ((u ^ ((1 - α) - 1) : ℝ) : ℂ) := by
        rw [show (-α : ℂ) = (((1 - α) - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow hu.le]
      have hexp :
          Complex.exp (-((χ + (u : ℂ)) / (ε : ℂ))) =
            Complex.exp (-(χ / (ε : ℂ))) * ((Real.exp (-(ε⁻¹ * u)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hpow, hexp]
      simp only [cJump, Complex.ofReal_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
    congr 1
    exact integral_ofReal
  have hreal :
      ∫ u in Ioi (0 : ℝ), u ^ ((1 - α) - 1) * Real.exp (-(ε⁻¹ * u)) =
        ε ^ (1 - α) * Real.Gamma (1 - α) := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (inv_pos.mpr hε), one_div, inv_inv]
  have hsin_eq :
      Complex.exp (-Complex.I * Real.pi * α) - Complex.exp (Complex.I * Real.pi * α) =
        -2 * Complex.I * ((Real.sin (Real.pi * α) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
    have h1 : -Complex.I * (Real.pi : ℂ) * (α : ℂ) = -((Real.pi : ℂ) * (α : ℂ)) * Complex.I := by
      ring
    have h2 : Complex.I * (Real.pi : ℂ) * (α : ℂ) = (Real.pi : ℂ) * (α : ℂ) * Complex.I := by
      ring
    rw [h1, h2]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    set E₁ := Complex.exp (-((Real.pi : ℂ) * (α : ℂ)) * Complex.I)
    set E₂ := Complex.exp ((Real.pi : ℂ) * (α : ℂ) * Complex.I)
    linear_combination (E₁ - E₂) * hI
  have hrefl : Real.sin (Real.pi * α) * Real.Gamma (1 - α) = Real.pi / Real.Gamma α := by
    have hsin_pos : 0 < Real.sin (Real.pi * α) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα₀) (by nlinarith [Real.pi_pos])
    have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
    have hr := (Real.Gamma_mul_Gamma_one_sub α).symm
    rw [div_eq_iff hsin_pos.ne'] at hr
    rw [eq_div_iff hG_pos.ne']
    linarith
  have hpow_eps : (ε : ℂ)⁻¹ * ((ε ^ (1 - α) : ℝ) : ℂ) = ((ε : ℂ) ^ (α : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_cpow hε.le,
      ← Complex.ofReal_inv]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add hε, ← Real.rpow_neg hε.le]
    congr 1
    ring
  have hG_ne : (Real.Gamma α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα₀).ne'
  have heps_pow_ne : (ε : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cpow hε.le]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hε α).ne'
  rw [hint_eq, hreal]
  calc
    (ε : ℂ)⁻¹ * (cJump * ((ε ^ (1 - α) * Real.Gamma (1 - α) : ℝ) : ℂ))
        = (-2 * Complex.I) *
            (((Real.sin (Real.pi * α) * Real.Gamma (1 - α) : ℝ) : ℂ)) *
            ((ε : ℂ)⁻¹ * ((ε ^ (1 - α) : ℝ) : ℂ)) *
            Complex.exp (-(χ / (ε : ℂ))) := by
          simp only [cJump]
          rw [hsin_eq]
          push_cast
          ring
    _ = (-2 * Complex.I) * ((Real.pi : ℂ) / (Real.Gamma α : ℂ)) * ((ε : ℂ) ^ (α : ℂ))⁻¹ *
          Complex.exp (-(χ / (ε : ℂ))) := by
        rw [hrefl, Complex.ofReal_div, hpow_eps]
    _ = -(2 * Real.pi * Complex.I) / ((Real.Gamma α : ℂ) * ((ε : ℂ) ^ (α : ℂ))) *
          Complex.exp (-(χ / (ε : ℂ))) := by
        field_simp [hG_ne, heps_pow_ne]

/-- Specialization of `integral_branchCut_hankel_jump` at $\alpha = 1 / 2$, simplifying
$\Gamma(1 / 2) = \sqrt{\pi}$ and $\varepsilon^{1 / 2} = \sqrt{\varepsilon}$. -/
theorem integral_branchCut_hankel_jump_half {ε : ℝ} (hε : 0 < ε) (χ : ℂ) :
    ((ε : ℂ)⁻¹ * ∫ u in Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * Real.pi * (1 / 2 : ℝ)) -
            Complex.exp (Complex.I * Real.pi * (1 / 2 : ℝ))) *
          ((u : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * Complex.exp (-((χ + (u : ℂ)) / (ε : ℂ)))) =
      -(2 * (Real.sqrt Real.pi : ℂ) * Complex.I) / (Real.sqrt ε : ℂ) *
        Complex.exp (-(χ / (ε : ℂ))) := by
  have h := integral_branchCut_hankel_jump (α := 1 / 2) (by norm_num) (by norm_num) hε χ
  have hsqrt_eps : (ε : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt ε : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hε.le]
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_eps_ne : (Real.sqrt ε : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  have hpi_sq : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [show (-(1 / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) by norm_num]
  rw [h, Real.Gamma_one_half_eq, hsqrt_eps, hpi_sq]
  field_simp [hsqrt_pi_ne, hsqrt_eps_ne]

end BranchCutHankel

/-! ### Berry's Gaussian--Sinc Smoothing Integral and Error-Function Transition -/

section BerrySmoothing

/-- Integrability of the Gaussian-damped sinc integrand $x \mapsto e^{-a x^2} \sin(b x) / x$
on $\mathbb{R}$ for every $a > 0$ and $b \in \mathbb{R}$. -/
theorem integrable_exp_neg_mul_sq_mul_sin_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * (Real.sin (b * x) / x)) := by
  refine ((integrable_exp_neg_mul_sq ha).const_mul |b|).mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (b * x) / x| ≤ |b| := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx), ← abs_mul]
        exact Real.abs_sin_le_abs
    calc
      Real.exp (-a * x ^ 2) * |Real.sin (b * x) / x|
          ≤ Real.exp (-a * x ^ 2) * |b| := mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
      _ = |b| * Real.exp (-a * x ^ 2) := mul_comm _ _

/-- Cosine Gaussian Fourier integral: for $a > 0$ and $b \in \mathbb{R}$,
$\int_{\mathbb{R}} e^{-a x^2} \cos(b x)\,dx = \sqrt{\pi / a}\, e^{-b^2 / (4 a)}$. -/
theorem integral_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (b * x)) =
      Real.sqrt (Real.pi / a) * Real.exp (-b ^ 2 / (4 * a)) := by
  have hF := fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha) (b : ℂ)
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    refine (integrable_cexp_quadratic (b := (a : ℂ)) (by simpa using ha)
      (Complex.I * (b : ℂ)) 0).congr ?_
    filter_upwards with x
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre :
      (∫ x : ℝ, (Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re) =
        (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(b : ℂ) ^ 2 / (4 * (a : ℂ)))).re := by
    have h1 : RCLike.re (∫ x : ℝ, Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) =
        (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(b : ℂ) ^ 2 / (4 * (a : ℂ)))).re := by
      simpa using congrArg Complex.re hF
    rwa [← integral_re hint] at h1
  have hleft :
      (fun x : ℝ ↦ (Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re) =
        fun x : ℝ ↦ Real.exp (-a * x ^ 2) * Real.cos (b * x) := by
    ext x
    have hmul : Complex.I * (b : ℂ) * (x : ℂ) = ((b * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp_a : Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) = ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    rw [hmul, hexp_a, mul_comm _ ((Real.exp (-a * x ^ 2) : ℝ) : ℂ), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hright :
      (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(b : ℂ) ^ 2 / (4 * (a : ℂ)))).re =
        Real.sqrt (Real.pi / a) * Real.exp (-b ^ 2 / (4 * a)) := by
    have hpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
      push_cast
      rfl
    have hexp_b :
        Complex.exp (-(b : ℂ) ^ 2 / (4 * (a : ℂ))) = ((Real.exp (-b ^ 2 / (4 * a)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    rw [hpow, hexp_b, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hleft, hright] at hre
  exact hre

/-- **Berry's Gaussian--sinc smoothing integral** (standard normal integral form): for $a > 0$
and $b \in \mathbb{R}$,
$\int_{\mathbb{R}} e^{-a x^2} \frac{\sin(b x)}{x}\,dx =
\sqrt{2\pi} \int_0^{b / \sqrt{2 a}} e^{-t^2 / 2}\,dt$. -/
theorem integral_exp_neg_mul_sq_mul_sin_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Real.exp (-a * x ^ 2) * (Real.sin (b * x) / x)) =
      Real.sqrt (2 * Real.pi) * ∫ t in (0 : ℝ)..(b / Real.sqrt (2 * a)), Real.exp (-t ^ 2 / 2) := by
  let F : ℝ → ℝ := fun y ↦ ∫ x : ℝ, Real.exp (-a * x ^ 2) * (Real.sin (y * x) / x)
  let G : ℝ → ℝ := fun y ↦
    Real.sqrt (2 * Real.pi) * ∫ t in (0 : ℝ)..(y / Real.sqrt (2 * a)), Real.exp (-t ^ 2 / 2)
  have hderivF : ∀ y : ℝ,
      HasDerivAt F (Real.sqrt (Real.pi / a) * Real.exp (-y ^ 2 / (4 * a))) y := by
    intro y
    have hF_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y x : ℝ ↦ Real.exp (-a * x ^ 2) * (Real.sin (y * x) / x))
      (F' := fun y x : ℝ ↦ Real.exp (-a * x ^ 2) * Real.cos (y * x))
      (bound := fun x : ℝ ↦ Real.exp (-a * x ^ 2))
      (univ_mem)
      (Eventually.of_forall fun z ↦
        (integrable_exp_neg_mul_sq_mul_sin_div ha z).aestronglyMeasurable)
      (integrable_exp_neg_mul_sq_mul_sin_div ha y)
      ((Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun x z _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      (integrable_exp_neg_mul_sq ha)
      (by
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x (hx : x ≠ 0) z _
        have hsin : HasDerivAt (fun w : ℝ ↦ Real.sin (w * x) / x) (Real.cos (z * x)) z := by
          have h1 : HasDerivAt (fun w : ℝ ↦ w * x) x z := by
            simpa using (hasDerivAt_id z).mul_const x
          have h2 := (h1.sin).div_const x
          rwa [mul_div_cancel_right₀ _ hx] at h2
        exact hsin.const_mul (Real.exp (-a * x ^ 2)))
    rw [integral_exp_neg_mul_sq_mul_cos ha y] at hF_dom
    exact hF_dom.2
  have hderivG : ∀ y : ℝ,
      HasDerivAt G (Real.sqrt (Real.pi / a) * Real.exp (-y ^ 2 / (4 * a))) y := by
    intro y
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by fun_prop
    have hintG : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 2))
        (Real.exp (-(y / Real.sqrt (2 * a)) ^ 2 / 2)) (y / Real.sqrt (2 * a)) :=
      (hcont.integral_hasStrictDerivAt 0 (y / Real.sqrt (2 * a))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℝ ↦ w / Real.sqrt (2 * a)) (Real.sqrt (2 * a))⁻¹ y := by
      simpa using (hasDerivAt_id y).div_const (Real.sqrt (2 * a))
    have hcomp := (hintG.comp y hlin).const_mul (Real.sqrt (2 * Real.pi))
    have hsqrt_eq :
        Real.sqrt (2 * Real.pi) *
            (Real.exp (-(y / Real.sqrt (2 * a)) ^ 2 / 2) * (Real.sqrt (2 * a))⁻¹) =
          Real.sqrt (Real.pi / a) * Real.exp (-y ^ 2 / (4 * a)) := by
      have h2a : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
      have hexp :
          -(y / Real.sqrt (2 * a)) ^ 2 / 2 = -y ^ 2 / (4 * a) := by
        rw [div_pow, h2a]
        field_simp [ha.ne']
        ring
      have hsqrt_div :
          Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * a))⁻¹ = Real.sqrt (Real.pi / a) := by
        rw [← div_eq_mul_inv, ← Real.sqrt_div (by positivity),
          mul_div_mul_left Real.pi a two_ne_zero]
      rw [hexp, mul_left_comm, hsqrt_div, mul_comm]
    rwa [hsqrt_eq] at hcomp
  have hconst : (F - G) b = (F - G) 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ ((hderivF y).sub (hderivG y)).differentiableAt)
      (fun y ↦ by rw [((hderivF y).sub (hderivG y)).deriv, sub_self]) b 0
  have h0 : F 0 - G 0 = 0 := by simp [F, G]
  simp only [Pi.sub_apply] at hconst
  linarith

/-- **Berry's Gaussian--sinc smoothing integral** in terms of the Gauss error function:
for $a > 0$ and $b \in \mathbb{R}$,
$\int_{\mathbb{R}} e^{-a x^2} \frac{\sin(b x)}{x}\,dx =
\pi \, \mathrm{erf}\!\left(\frac{b}{2\sqrt{a}}\right)$. -/
theorem integral_exp_neg_mul_sq_mul_sin_div_eq_pi_mul_erf {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Real.exp (-a * x ^ 2) * (Real.sin (b * x) / x)) =
      Real.pi * TauCeti.Real.erf (b / (2 * Real.sqrt a)) := by
  rw [integral_exp_neg_mul_sq_mul_sin_div ha b, TauCeti.Real.erf_def]
  have hsub :
      ∫ t in (0 : ℝ)..(b / Real.sqrt (2 * a)), Real.exp (-t ^ 2 / 2) =
        Real.sqrt 2 * ∫ s in (0 : ℝ)..(b / (2 * Real.sqrt a)), Real.exp (-s ^ 2) := by
    have hc : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hcomp := intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ Real.exp (-s ^ 2))
      (a := (0 : ℝ)) (b := b / Real.sqrt (2 * a)) (inv_ne_zero hc)
    have hlim : (Real.sqrt 2)⁻¹ * (b / Real.sqrt (2 * a)) = b / (2 * Real.sqrt a) := by
      have h2a : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a := Real.sqrt_mul zero_le_two a
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [h2a]
      field_simp [hc, (Real.sqrt_pos.mpr ha).ne']
      rw [hsq2, mul_comm]
    have hint_eq :
        (fun t : ℝ ↦ Real.exp (-((Real.sqrt 2)⁻¹ * t) ^ 2)) =
          fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) := by
      ext t
      congr 1
      rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [mul_zero, hlim, hint_eq, smul_eq_mul, inv_inv] at hcomp
    exact hcomp
  rw [hsub]
  have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt 2 = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul zero_le_two, mul_assoc, mul_comm (Real.sqrt Real.pi), ← mul_assoc,
      ← Real.sqrt_mul zero_le_two, Real.sqrt_mul_self zero_le_two]
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [← mul_assoc, hpi]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hpi_sq, mul_comm]

/-- Helper limit for Berry's smoothing scale parameter $s \to +\infty$. -/
private lemma tendsto_mul_sqrt_half_atTop {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℝ ↦ (c * δ * s) / (2 * Real.sqrt (c * s / 2))) atTop atTop := by
  have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt (c * s / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_id.const_mul_atTop hc).atTop_div_const zero_lt_two)
  have hev : (fun s : ℝ ↦ (c * δ * s) / (2 * Real.sqrt (c * s / 2))) =ᶠ[atTop]
      fun s : ℝ ↦ δ * Real.sqrt (c * s / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hpos : 0 < c * s / 2 := by positivity
    have hsq : Real.sqrt (c * s / 2) ^ 2 = c * s / 2 :=
      Real.sq_sqrt hpos.le
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    nlinarith [hsq]
  exact (hsqrt.const_mul_atTop hδ).congr' hev.symm

/-- **Berry smoothing limit (positive Stokes side)**: for $c > 0$ and $\delta > 0$,
$\int_{\mathbb{R}} e^{-(c s / 2) x^2} \frac{\sin(c \delta s x)}{x}\,dx \to \pi$ as
$s \to +\infty$. -/
theorem tendsto_integral_berrySmoothing_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun s : ℝ ↦ ∫ x : ℝ, Real.exp (-(c * s / 2) * x ^ 2) * (Real.sin (c * δ * s * x) / x))
      atTop (𝓝 Real.pi) := by
  have hev : (fun s : ℝ ↦ ∫ x : ℝ, Real.exp (-(c * s / 2) * x ^ 2) *
      (Real.sin (c * δ * s * x) / x)) =ᶠ[atTop]
      fun s : ℝ ↦ Real.pi * TauCeti.Real.erf ((c * δ * s) / (2 * Real.sqrt (c * s / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact integral_exp_neg_mul_sq_mul_sin_div_eq_pi_mul_erf (by positivity) (c * δ * s)
  have hlim : Tendsto
      (fun s : ℝ ↦ Real.pi * TauCeti.Real.erf ((c * δ * s) / (2 * Real.sqrt (c * s / 2))))
      atTop (𝓝 (Real.pi * 1)) :=
    (TauCeti.Real.tendsto_erf_atTop.comp (tendsto_mul_sqrt_half_atTop hc hδ)).const_mul Real.pi
  rw [mul_one] at hlim
  exact hlim.congr' hev.symm

/-- **Berry smoothing limit (negative Stokes side)**: for $c > 0$ and $\delta < 0$,
$\int_{\mathbb{R}} e^{-(c s / 2) x^2} \frac{\sin(c \delta s x)}{x}\,dx \to -\pi$ as
$s \to +\infty$. -/
theorem tendsto_integral_berrySmoothing_neg {c δ : ℝ} (hc : 0 < c) (hδ : δ < 0) :
    Tendsto (fun s : ℝ ↦ ∫ x : ℝ, Real.exp (-(c * s / 2) * x ^ 2) * (Real.sin (c * δ * s * x) / x))
      atTop (𝓝 (-Real.pi)) := by
  have hneg : 0 < -δ := neg_pos.mpr hδ
  have hev : (fun s : ℝ ↦ ∫ x : ℝ, Real.exp (-(c * s / 2) * x ^ 2) *
      (Real.sin (c * δ * s * x) / x)) =ᶠ[atTop]
      fun s : ℝ ↦ -∫ x : ℝ, Real.exp (-(c * s / 2) * x ^ 2) *
        (Real.sin (c * (-δ) * s * x) / x) := by
    filter_upwards with s
    rw [← integral_neg]
    congr 1 with x
    have harg : c * δ * s * x = -(c * (-δ) * s * x) := by ring
    rw [harg, Real.sin_neg, neg_div]
    ring
  simpa using (tendsto_integral_berrySmoothing_pos hc hneg).neg.congr' hev.symm

/-- **Berry smoothing midpoint value**: at $\delta = 0$, the Gaussian--sinc smoothing integral
vanishes identically for every $c, s \in \mathbb{R}$. -/
theorem integral_berrySmoothing_zero (c s : ℝ) :
    (∫ x : ℝ, Real.exp (-(c * s / 2) * x ^ 2) * (Real.sin (c * 0 * s * x) / x)) = 0 := by
  simp

end BerrySmoothing

/-! ### Legendre Duplication Matching Identity and Hyperterminant Variable Change -/

section Hyperterminant

/-- **Legendre duplication matching ratio**: for every $x > 0$,
$\frac{\Gamma(2 x)}{2^{2 x - 1 / 2} \Gamma(x) \Gamma(x + 1 / 2)} = \frac{1}{\sqrt{2\pi}}$. -/
theorem gamma_duplication_ratio {x : ℝ} (hx : 0 < x) :
    Real.Gamma (2 * x) / (2 ^ (2 * x - 1 / 2) * Real.Gamma x * Real.Gamma (x + 1 / 2)) =
      1 / Real.sqrt (2 * Real.pi) := by
  have hdup := Real.Gamma_mul_Gamma_add_half x
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxh : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2pow_eq : (2 : ℝ) ^ (1 - 2 * x) = Real.sqrt 2 * (2 ^ (2 * x - 1 / 2))⁻¹ := by
    rw [← Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [h2pow_eq] at hdup
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2p_ne : (2 : ℝ) ^ (2 * x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hdenom : 2 ^ (2 * x - 1 / 2) * Real.Gamma x * Real.Gamma (x + 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2p_ne hGx.ne') hGxh.ne'
  rw [Real.sqrt_mul zero_le_two, div_eq_div_iff hdenom (mul_ne_zero hsqrt2_ne hsqrtpi_ne)]
  calc
    Real.Gamma (2 * x) * (Real.sqrt 2 * Real.sqrt Real.pi)
        = (Real.Gamma (2 * x) * (Real.sqrt 2 * (2 ^ (2 * x - 1 / 2))⁻¹) * Real.sqrt Real.pi) *
            2 ^ (2 * x - 1 / 2) := by
          field_simp [h2p_ne]
    _ = (Real.Gamma x * Real.Gamma (x + 1 / 2)) * 2 ^ (2 * x - 1 / 2) := by rw [← hdup]
    _ = 1 * (2 ^ (2 * x - 1 / 2) * Real.Gamma x * Real.Gamma (x + 1 / 2)) := by ring

/-- Asymptotic constancy along $\mathbb{N}$ of the Legendre duplication matching ratio. -/
theorem tendsto_gamma_duplication_ratio_nat :
    Tendsto (fun n : ℕ ↦
      Real.Gamma (2 * (n : ℝ)) /
        (2 ^ (2 * (n : ℝ) - 1 / 2) * Real.Gamma (n : ℝ) * Real.Gamma ((n : ℝ) + 1 / 2)))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  have hev : (fun n : ℕ ↦
      Real.Gamma (2 * (n : ℝ)) /
        (2 ^ (2 * (n : ℝ) - 1 / 2) * Real.Gamma (n : ℝ) * Real.Gamma ((n : ℝ) + 1 / 2))) =ᶠ[atTop]
      fun _ ↦ 1 / Real.sqrt (2 * Real.pi) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact gamma_duplication_ratio (by positivity : (0 : ℝ) < (n : ℝ))
  exact tendsto_const_nhds.congr' hev.symm

/-- Uniform lower bound on `‖1 - (u : ℂ) / lam‖` for `u ≥ 0` whenever `lam ≠ 0` and
`lam.im ≠ 0 ∨ lam.re ≤ 0`. -/
private lemma exists_pos_le_norm_one_sub_div {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam : lam.im ≠ 0 ∨ lam.re ≤ 0) :
    ∃ c > 0, ∀ u : ℝ, 0 ≤ u → c ≤ ‖1 - (u : ℂ) / lam‖ := by
  by_cases him : lam.im ≠ 0
  · refine ⟨|lam.im| / ‖lam‖, div_pos (abs_pos.mpr him) (norm_pos_iff.mpr hlam0), fun u _ ↦ ?_⟩
    have h1 : 1 - (u : ℂ) / lam = (lam - (u : ℂ)) / lam := by field_simp [hlam0]
    rw [h1, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg lam)
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (lam - (u : ℂ))
  · push Not at him
    have hre : lam.re < 0 := by
      rcases hlam with him' | hre'
      · exact absurd him him'
      · refine lt_of_le_of_ne hre' fun h0 ↦ hlam0 (Complex.ext h0 him)
    refine ⟨(-lam.re) / ‖lam‖, div_pos (neg_pos.mpr hre) (norm_pos_iff.mpr hlam0), fun u hu ↦ ?_⟩
    have h1 : 1 - (u : ℂ) / lam = (lam - (u : ℂ)) / lam := by field_simp [hlam0]
    rw [h1, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg lam)
    calc
      -lam.re ≤ u - lam.re := by linarith
      _ ≤ |lam.re - u| := by rw [abs_sub_comm]; exact le_abs_self _
      _ = |(lam - (u : ℂ)).re| := by simp
      _ ≤ ‖lam - (u : ℂ)‖ := Complex.abs_re_le_norm _

/-- Integrability of `u ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))` on `Ioi 0` for `a > 0`, `b > 0`. -/
private lemma integrableOn_rpow_mul_one_add_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) (Ioc 0 1) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (by linarith) (a := 0) (b := 1)).1
    refine hbase.mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have h1u : (1 : ℝ) ≤ 1 + u := by linarith
      have hpow : (1 + u) ^ (-(a + b)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1u (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) hpow
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) (Ioi 1) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (-b - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hbase.mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have h1u : u ≤ 1 + u := by linarith
      have hpow : (1 + u) ^ (-(a + b)) ≤ u ^ (-(a + b)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1u (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        u ^ (a - 1) * (1 + u) ^ (-(a + b))
            ≤ u ^ (a - 1) * u ^ (-(a + b)) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith) _)
        _ = u ^ (-b - 1) := by
            rw [← Real.rpow_add (by linarith)]
            congr 1
            ring
  simpa [Ioc_union_Ioi_eq_Ioi zero_le_one] using h1.union h2

/-- **Hyperterminant double-to-single integral reduction.** For $a, b > 0$ and
$\lambda \in \mathbb{C} \setminus (0, \infty)$ (that is, $\lambda \ne 0$ and either
$\mathrm{Im}(\lambda) \ne 0$ or $\mathrm{Re}(\lambda) \le 0$), the two-parameter hyperterminant
double integral over $(0, \infty)^2$ reduces via $w = t u$ and Fubini's theorem to
\[
  \int_0^\infty \int_0^\infty w^{a-1} t^{b-1} \mathrm{e}^{-(w+t)}
    \left(1 - \frac{w}{\lambda t}\right)^{-1} \mathrm{d}w\,\mathrm{d}t
  = \Gamma(a + b) \int_0^\infty \frac{u^{a-1}}{(1 + u)^{a + b}(1 - u / \lambda)}\,\mathrm{d}u.
\] -/
theorem integral_hyperterminant_double_eq_single {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam : lam.im ≠ 0 ∨ lam.re ≤ 0) :
    (∫ t in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ),
        ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
          Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (lam * (t : ℂ)))⁻¹) =
      (Real.Gamma (a + b) : ℂ) *
        ∫ u in Ioi (0 : ℝ),
          ((u : ℂ) ^ (a - 1 : ℂ)) /
            (((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) * (1 - (u : ℂ) / lam)) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_norm_one_sub_div hlam0 hlam
  let H : ℝ → ℝ → ℂ := fun t u ↦
    ((t ^ (a + b - 1) * u ^ (a - 1) * Real.exp (-((1 + u) * t)) : ℝ) : ℂ) *
      (1 - (u : ℂ) / lam)⁻¹
  have hinner :
      (∫ t in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ),
          ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
            Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (lam * (t : ℂ)))⁻¹) =
        ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), H t u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsub := integral_comp_mul_left_Ioi (fun w : ℝ ↦
      ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
        Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (lam * (t : ℂ)))⁻¹) 0 ht
    rw [mul_zero] at hsub
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hmul_eq :
        (t : ℂ) * ∫ u in Ioi (0 : ℝ),
          (((t * u : ℝ) : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
            Complex.exp (-(((t * u : ℝ) : ℂ) + (t : ℂ))) *
            (1 - ((t * u : ℝ) : ℂ) / (lam * (t : ℂ)))⁻¹ =
          ∫ u in Ioi (0 : ℝ), H t u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hpa : (((t * u : ℝ) : ℂ) ^ (a - 1 : ℂ)) = ((t ^ (a - 1) * u ^ (a - 1) : ℝ) : ℂ) := by
        rw [show (a - 1 : ℂ) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (mul_pos ht hu).le, Real.mul_rpow ht.le hu.le]
      have hpb : ((t : ℂ) ^ (b - 1 : ℂ)) = ((t ^ (b - 1) : ℝ) : ℂ) := by
        rw [show (b - 1 : ℂ) = ((b - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht.le]
      have hexp : Complex.exp (-(((t * u : ℝ) : ℂ) + (t : ℂ))) =
          ((Real.exp (-((1 + u) * t)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      have hfrac : ((t * u : ℝ) : ℂ) / (lam * (t : ℂ)) = (u : ℂ) / lam := by
        push_cast
        field_simp [htC, hlam0]
      have hpow_t : t * (t ^ (a - 1) * t ^ (b - 1)) = t ^ (a + b - 1) := by
        calc
          t * (t ^ (a - 1) * t ^ (b - 1))
              = t ^ (1 : ℝ) * t ^ ((a - 1) + (b - 1)) := by
                rw [Real.rpow_one, Real.rpow_add ht (a - 1) (b - 1)]
          _ = t ^ (1 + ((a - 1) + (b - 1))) := (Real.rpow_add ht 1 ((a - 1) + (b - 1))).symm
          _ = t ^ (a + b - 1) := by congr 1; ring
      rw [hpa, hpb, hexp, hfrac]
      simp only [H, Complex.ofReal_mul]
      calc
        (t : ℂ) *
            (((t ^ (a - 1) : ℝ) : ℂ) * ((u ^ (a - 1) : ℝ) : ℂ) * ((t ^ (b - 1) : ℝ) : ℂ) *
              ((Real.exp (-((1 + u) * t)) : ℝ) : ℂ) * (1 - (u : ℂ) / lam)⁻¹)
          = ((((t * (t ^ (a - 1) * t ^ (b - 1))) * u ^ (a - 1) *
              Real.exp (-((1 + u) * t)) : ℝ) : ℂ)) * (1 - (u : ℂ) / lam)⁻¹ := by
            push_cast; ring
        _ = (((t ^ (a + b - 1) * u ^ (a - 1) * Real.exp (-((1 + u) * t)) : ℝ) : ℂ)) *
              (1 - (u : ℂ) / lam)⁻¹ := by rw [hpow_t]
        _ = _ := by simp only [Complex.ofReal_mul]
    have hsub' :
        (t : ℝ)⁻¹ • ∫ w in Ioi (0 : ℝ),
          ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
            Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (lam * (t : ℂ)))⁻¹ =
          ∫ u in Ioi (0 : ℝ),
            (((t * u : ℝ) : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
              Complex.exp (-(((t * u : ℝ) : ℂ) + (t : ℂ))) *
              (1 - ((t * u : ℝ) : ℂ) / (lam * (t : ℂ)))⁻¹ := hsub.symm
    rw [Complex.real_smul, Complex.ofReal_inv] at hsub'
    calc
      ∫ w in Ioi (0 : ℝ),
          ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
            Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (lam * (t : ℂ)))⁻¹
        = (t : ℂ) * ((t : ℂ)⁻¹ * ∫ w in Ioi (0 : ℝ),
            ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
              Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (lam * (t : ℂ)))⁻¹) := by
          rw [mul_inv_cancel_left₀ htC]
      _ = ∫ u in Ioi (0 : ℝ), H t u := by
          rw [hsub', hmul_eq]
  have hH_int : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hsm : StronglyMeasurable (Function.uncurry H) := by
      refine Measurable.stronglyMeasurable ?_
      change Measurable fun p : ℝ × ℝ ↦ H p.1 p.2
      fun_prop
    have hmeas : AEStronglyMeasurable (Function.uncurry H)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hsm.aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    have hbound_norm : ∀ (t u : ℝ), 0 < t → 0 < u →
        ‖H t u‖ ≤ c⁻¹ * u ^ (a - 1) * (t ^ (a + b - 1) * Real.exp (-((1 + u) * t))) := by
      intro t u ht hu
      have hpos : 0 ≤ t ^ (a + b - 1) * u ^ (a - 1) * Real.exp (-((1 + u) * t)) := by positivity
      have hc' : ‖(1 - (u : ℂ) / lam)⁻¹‖ ≤ c⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hc_pos (hc_le u hu.le)
      simp only [H, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
      calc
        t ^ (a + b - 1) * u ^ (a - 1) * Real.exp (-((1 + u) * t)) * ‖(1 - (u : ℂ) / lam)⁻¹‖
            ≤ t ^ (a + b - 1) * u ^ (a - 1) * Real.exp (-((1 + u) * t)) * c⁻¹ :=
              mul_le_mul_of_nonneg_left hc' hpos
        _ = c⁻¹ * u ^ (a - 1) * (t ^ (a + b - 1) * Real.exp (-((1 + u) * t))) := by ring
    have hbase_t : ∀ u : ℝ, 0 < u →
        IntegrableOn (fun t : ℝ ↦ t ^ (a + b - 1) * Real.exp (-((1 + u) * t))) (Ioi 0) := by
      intro u hu
      refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a + b - 1) (by linarith)
        one_pos (by linarith : 0 < 1 + u)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Real.rpow_one, neg_mul]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      refine ((hbase_t u hu).const_mul (c⁻¹ * u ^ (a - 1))).mono' ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact hbound_norm t u ht hu
    · have hbase_u : IntegrableOn
          (fun u : ℝ ↦ c⁻¹ * Real.Gamma (a + b) * (u ^ (a - 1) * (1 + u) ^ (-(a + b)))) (Ioi 0) :=
        (integrableOn_rpow_mul_one_add_rpow ha hb).const_mul _
      refine hbase_u.mono' ?_ ?_
      · exact (hsm.norm.integral_prod_left'
          (μ := volume.restrict (Ioi (0 : ℝ)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc
          ∫ t in Ioi (0 : ℝ), ‖H t u‖
              ≤ ∫ t in Ioi (0 : ℝ), c⁻¹ * u ^ (a - 1) *
                  (t ^ (a + b - 1) * Real.exp (-((1 + u) * t))) := by
                refine setIntegral_mono_on ?_ ((hbase_t u hu).const_mul _) measurableSet_Ioi
                  fun t ht ↦ hbound_norm t u ht hu
                refine ((hbase_t u hu).const_mul (c⁻¹ * u ^ (a - 1))).mono' ?_ ?_
                · exact (Measurable.aestronglyMeasurable (by fun_prop)).norm
                · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
                  rw [norm_norm]
                  exact hbound_norm t u ht hu
          _ = c⁻¹ * u ^ (a - 1) * ((1 / (1 + u)) ^ (a + b) * Real.Gamma (a + b)) := by
                rw [integral_const_mul,
                  Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by linarith : 0 < 1 + u)]
          _ = c⁻¹ * Real.Gamma (a + b) * (u ^ (a - 1) * (1 + u) ^ (-(a + b))) := by
                rw [one_div, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
                ring
  rw [hinner, integral_integral_swap hH_int]
  have houter :
      (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H t u) =
        (Real.Gamma (a + b) : ℂ) *
          ∫ u in Ioi (0 : ℝ),
            ((u : ℂ) ^ (a - 1 : ℂ)) /
              (((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) * (1 - (u : ℂ) / lam)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hfactor :
        (∫ t in Ioi (0 : ℝ), H t u) =
          (((u ^ (a - 1) : ℝ) : ℂ) * (1 - (u : ℂ) / lam)⁻¹) *
            ((∫ t in Ioi (0 : ℝ), t ^ (a + b - 1) * Real.exp (-((1 + u) * t)) : ℝ) : ℂ) := by
      have hfun : EqOn (fun t : ℝ ↦ H t u)
          (fun t : ℝ ↦ (((u ^ (a - 1) : ℝ) : ℂ) * (1 - (u : ℂ) / lam)⁻¹) *
            ((t ^ (a + b - 1) * Real.exp (-((1 + u) * t)) : ℝ) : ℂ))
          (Ioi (0 : ℝ)) := by
        intro t _
        simp only [H, Complex.ofReal_mul]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
      congr 1
      exact integral_ofReal
    rw [hfactor,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by linarith : 0 < 1 + u),
      one_div, Real.inv_rpow (by linarith)]
    have hpow_u : ((u ^ (a - 1) : ℝ) : ℂ) = (u : ℂ) ^ (a - 1 : ℂ) := by
      rw [show (a - 1 : ℂ) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hu.le]
    have hpow_1u : (((1 + u) ^ (a + b) : ℝ) : ℂ) = ((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) := by
      rw [show (a + b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (by linarith)]
    have h1u_ne : ((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) ≠ 0 := by
      rw [← hpow_1u]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith) _).ne'
    have h1lam_ne : 1 - (u : ℂ) / lam ≠ 0 := by
      intro h0
      have := hc_le u hu.le
      rw [h0, norm_zero] at this
      linarith
    rw [Complex.ofReal_mul, Complex.ofReal_inv, hpow_u, hpow_1u]
    field_simp [h1u_ne, h1lam_ne]
  exact houter

/-- Real-scaled hyperterminant reduction on the negative real Stokes ray $\lambda = -r$
($r > 0$), obtained from `integral_hyperterminant_double_eq_single` via $u = r s$. -/
theorem integral_hyperterminant_double_eq_single_neg {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ),
        w ^ (a - 1) * t ^ (b - 1) * Real.exp (-(w + t)) * (1 + w / (r * t))⁻¹) =
      Real.Gamma (a + b) * r ^ a *
        ∫ s in Ioi (0 : ℝ), s ^ (a - 1) / ((1 + r * s) ^ (a + b) * (1 + s)) := by
  have hlam0 : (-(r : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
  have hlam : (-(r : ℂ)).im ≠ 0 ∨ (-(r : ℂ)).re ≤ 0 := Or.inr (by simp [hr.le])
  have hC := integral_hyperterminant_double_eq_single ha hb hlam0 hlam
  have hLHS :
      ((∫ t in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ),
          w ^ (a - 1) * t ^ (b - 1) * Real.exp (-(w + t)) * (1 + w / (r * t))⁻¹ : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ),
          ((w : ℂ) ^ (a - 1 : ℂ)) * ((t : ℂ) ^ (b - 1 : ℂ)) *
            Complex.exp (-((w : ℂ) + (t : ℂ))) * (1 - (w : ℂ) / (-(r : ℂ) * (t : ℂ)))⁻¹ := by
    trans ∫ t in Ioi (0 : ℝ),
        ((∫ w in Ioi (0 : ℝ),
          w ^ (a - 1) * t ^ (b - 1) * Real.exp (-(w + t)) * (1 + w / (r * t))⁻¹ : ℝ) : ℂ)
    · exact integral_ofReal.symm
    · refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      trans ∫ w in Ioi (0 : ℝ),
          ((w ^ (a - 1) * t ^ (b - 1) * Real.exp (-(w + t)) * (1 + w / (r * t))⁻¹ : ℝ) : ℂ)
      · exact integral_ofReal.symm
      · refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
        have hpw : ((w ^ (a - 1) : ℝ) : ℂ) = (w : ℂ) ^ (a - 1 : ℂ) := by
          rw [show (a - 1 : ℂ) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_cpow hw.le]
        have hpt : ((t ^ (b - 1) : ℝ) : ℂ) = (t : ℂ) ^ (b - 1 : ℂ) := by
          rw [show (b - 1 : ℂ) = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_cpow ht.le]
        have hexp : ((Real.exp (-(w + t)) : ℝ) : ℂ) = Complex.exp (-((w : ℂ) + (t : ℂ))) := by
          rw [Complex.ofReal_exp]; push_cast; rfl
        have hfrac :
            (((1 + w / (r * t))⁻¹ : ℝ) : ℂ) = (1 - (w : ℂ) / (-(r : ℂ) * (t : ℂ)))⁻¹ := by
          rw [Complex.ofReal_inv]
          congr 1; push_cast; ring
        simp only [Complex.ofReal_mul, hpw, hpt, hexp, hfrac]
  have hRHS :
      (Real.Gamma (a + b) : ℂ) *
          ∫ u in Ioi (0 : ℝ),
            ((u : ℂ) ^ (a - 1 : ℂ)) /
              (((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) * (1 - (u : ℂ) / -(r : ℂ))) =
        ((Real.Gamma (a + b) * r ^ a *
          ∫ s in Ioi (0 : ℝ), s ^ (a - 1) / ((1 + r * s) ^ (a + b) * (1 + s)) : ℝ) : ℂ) := by
    have hreal_u :
        ∫ u in Ioi (0 : ℝ),
          ((u : ℂ) ^ (a - 1 : ℂ)) /
            (((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) * (1 - (u : ℂ) / -(r : ℂ))) =
          ((∫ u in Ioi (0 : ℝ), u ^ (a - 1) / ((1 + u) ^ (a + b) * (1 + u / r)) : ℝ) : ℂ) := by
      symm
      trans ∫ u in Ioi (0 : ℝ),
          ((u ^ (a - 1) / ((1 + u) ^ (a + b) * (1 + u / r)) : ℝ) : ℂ)
      · exact integral_ofReal.symm
      · refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        have hpu : (u : ℂ) ^ (a - 1 : ℂ) = ((u ^ (a - 1) : ℝ) : ℂ) := by
          rw [show (a - 1 : ℂ) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_cpow hu.le]
        have hp1u : ((1 + u : ℝ) : ℂ) ^ (a + b : ℂ) = (((1 + u) ^ (a + b) : ℝ) : ℂ) := by
          rw [show (a + b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_cpow (by linarith)]
        have hfrac : 1 - (u : ℂ) / -(r : ℂ) = ((1 + u / r : ℝ) : ℂ) := by
          push_cast; ring
        rw [hpu, hp1u, hfrac, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    have hsub := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (a - 1) / ((1 + u) ^ (a + b) * (1 + u / r))) 0 hr
    rw [mul_zero] at hsub
    have hr_mul :
        ∫ u in Ioi (0 : ℝ), u ^ (a - 1) / ((1 + u) ^ (a + b) * (1 + u / r)) =
          r ^ a * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) / ((1 + r * s) ^ (a + b) * (1 + s)) := by
      calc
        ∫ u in Ioi (0 : ℝ), u ^ (a - 1) / ((1 + u) ^ (a + b) * (1 + u / r))
            = r * ∫ s in Ioi (0 : ℝ),
                (r * s) ^ (a - 1) / ((1 + r * s) ^ (a + b) * (1 + r * s / r)) := by
              rw [hsub, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
        _ = r * ∫ s in Ioi (0 : ℝ),
              r ^ (a - 1) * (s ^ (a - 1) / ((1 + r * s) ^ (a + b) * (1 + s))) := by
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
              rw [Real.mul_rpow hr.le hs.le, mul_div_cancel_left₀ _ hr.ne']
              ring
        _ = r ^ a * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) / ((1 + r * s) ^ (a + b) * (1 + s)) := by
              rw [integral_const_mul, ← mul_assoc, ← Real.rpow_one_add' hr.le
                (by linarith : (1 : ℝ) + (a - 1) ≠ 0)]
              ring_nf
    rw [hreal_u, hr_mul]
    push_cast
    ring
  rw [← Complex.ofReal_inj]
  exact hLHS.trans (hC.trans hRHS)

end Hyperterminant

end Asymptotics
