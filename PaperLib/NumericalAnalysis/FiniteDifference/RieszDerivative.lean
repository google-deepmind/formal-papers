module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Sided Riesz Fractional Derivative on Compact Intervals

Develops the two-sided Riesz fractional derivative on $[a, b]$ in normed and Banach spaces over
$\mathbb{R}$, built upon the higher-order left- and right-sided Riemann–Liouville fractional
derivatives of `PaperLib.Analysis.SpecialFunctions.FractionalDerivative`:

- Riesz normalization constant $C_\alpha = -(2 \cos(\pi \alpha / 2))^{-1}$ and interval-restricted
  two-sided Riesz fractional derivative
  $(\mathcal{R}_{a, b}^\alpha f)(x) =
  C_\alpha \bigl((D_{a^+}^{\lceil\alpha\rceil, \alpha} f)(x) +
  (D_{b^-}^{\lceil\alpha\rceil, \alpha} f)(x)\bigr)$ for $x \in (a, b)$ (vanishing outside
  $(a, b)$), with full algebraic, locality, and reflection symmetry API;
- right-sided shifted power rules, two-sided shifted and natural power evaluations,
  constant-function evaluation, and the concrete midpoint witness
  $(\mathcal{R}_{0, 1}^{1/2} (t \mapsto t(1 - t)))(1 / 2) = -2 / (3\sqrt{\pi})$;
- Fourier multiplier symbol $-|\xi|^\alpha$ for $C^2$ functions compactly supported in $(a, b)$,
  both for the globally supported two-sided operator on $\mathbb{R}$ and with explicit exterior
  fractional-tail boundary terms for the interval-restricted operator $\mathcal{R}_{a, b}^\alpha$.

## Main declarations

- `MeasureTheory.rieszConstant`, `MeasureTheory.rieszDeriv`: Riesz normalization constant and
  two-sided Riesz fractional derivative on $(a, b)$.
- `MeasureTheory.rieszDeriv_zero_fun`, `MeasureTheory.rieszDeriv_neg`,
  `MeasureTheory.rieszDeriv_smul`, `MeasureTheory.rieszDeriv_add`, `MeasureTheory.rieszDeriv_sub`,
  `MeasureTheory.rieszDeriv_sum`, `MeasureTheory.rieszDeriv_congr`,
  `MeasureTheory.rieszDeriv_comp_sub`: linearity, locality, and reflection symmetry on $[a, b]$.
- `MeasureTheory.rieszDeriv_sub_rpow`, `MeasureTheory.rieszDeriv_rpow_sub`,
  `MeasureTheory.rieszDeriv_sub_pow`, `MeasureTheory.rieszDeriv_pow_sub`,
  `MeasureTheory.rieszDeriv_const`, `MeasureTheory.rieszDeriv_quadratic_midpoint`: power,
  polynomial, constant, and midpoint quadratic evaluations.
- `MeasureTheory.fourierIntegral_riesz_twoSided`, `MeasureTheory.fourierIntegral_rieszDeriv`:
  Fourier multiplier symbol $-|\xi|^\alpha$ on $\mathbb{R}$ and interval-restricted identity.

## References

* Pui Ho Lam, Hing Cheung So, Cheung Fat Chan, *Arbitrary order of convergence for Riesz
  fractional derivative via central difference method*, arXiv:2108.03772 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### Riesz Normalization Constant and Two-Sided Riesz Fractional Derivative -/

section Defs

/-- Riesz fractional derivative normalization constant
$C_\alpha = -(2 \cos(\pi \alpha / 2))^{-1}$. -/
noncomputable def rieszConstant (α : ℝ) : ℝ := -(2 * Real.cos (Real.pi * α / 2))⁻¹

/-- Definitional unfolding of `MeasureTheory.rieszConstant`. -/
lemma rieszConstant_def (α : ℝ) : rieszConstant α = -(2 * Real.cos (Real.pi * α / 2))⁻¹ := by
  rw [rieszConstant]

/-- For $0 < \alpha < 1$, the Riesz normalization constant is strictly negative. -/
theorem rieszConstant_neg_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    rieszConstant α < 0 := by
  rw [rieszConstant_def]
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))

/-- For $1 < \alpha < 2$, the Riesz normalization constant is strictly positive. -/
theorem rieszConstant_pos_of_one_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    0 < rieszConstant α := by
  rw [rieszConstant_def]
  have hcos : Real.cos (Real.pi * α / 2) < 0 := by
    have h := Real.cos_pos_of_mem_Ioo (x := Real.pi * α / 2 - Real.pi)
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rwa [Real.cos_sub_pi, neg_pos] at h
  exact neg_pos.mpr (inv_lt_zero.mpr (by linarith))

/-- For $\alpha \in (0, 2) \setminus \{1\}$, the Riesz normalization constant is nonzero. -/
theorem rieszConstant_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hα2 : α < 2) :
    rieszConstant α ≠ 0 := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact (rieszConstant_neg_of_lt_one hα0 hlt).ne
  · exact (rieszConstant_pos_of_one_lt hgt hα2).ne'

/-- Cancellation identity $2 \cos(\pi \alpha / 2)\,C_\alpha = -1$ for
$\alpha \in (0, 2) \setminus \{1\}$. -/
theorem two_mul_cos_mul_rieszConstant {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hα2 : α < 2) :
    2 * Real.cos (Real.pi * α / 2) * rieszConstant α = -1 := by
  have hne : 2 * Real.cos (Real.pi * α / 2) ≠ 0 := fun h0 ↦
    rieszConstant_ne_zero hα0 hα1 hα2 (by rw [rieszConstant_def, h0, inv_zero, neg_zero])
  rw [rieszConstant_def, mul_neg, mul_inv_cancel₀ hne]

/-- At $\alpha = 1$, totalized division gives `rieszConstant 1 = 0`. -/
@[simp, grind =] theorem rieszConstant_one : rieszConstant 1 = 0 := by
  rw [rieszConstant_def, mul_one, Real.cos_pi_div_two, mul_zero, inv_zero, neg_zero]

/-- At $\alpha = 1 / 2$, $C_{1/2} = -(\sqrt{2})^{-1}$. -/
theorem rieszConstant_half : rieszConstant (1 / 2) = -(Real.sqrt 2)⁻¹ := by
  rw [rieszConstant_def, show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  congr 1; ring

/-- At $\alpha = 3 / 2$, $C_{3/2} = (\sqrt{2})^{-1}$. -/
theorem rieszConstant_three_halves : rieszConstant (3 / 2) = (Real.sqrt 2)⁻¹ := by
  rw [rieszConstant_def, show Real.pi * (3 / 2) / 2 = Real.pi / 4 + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_pi_div_four,
    show 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 by ring, inv_neg, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided Riesz fractional derivative of order $\alpha$ on $(a, b)$:
$(\mathcal{R}_{a, b}^\alpha f)(x) =
C_\alpha \bigl((D_{a^+}^{\lceil\alpha\rceil, \alpha} f)(x) +
(D_{b^-}^{\lceil\alpha\rceil, \alpha} f)(x)\bigr)$ for $x \in (a, b)$, and $0$ outside $(a, b)$. -/
noncomputable def rieszDeriv (a b α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if x ∈ Set.Ioo a b then
    rieszConstant α •
      (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x)
  else 0

/-- Definitional unfolding of `MeasureTheory.rieszDeriv`. -/
lemma rieszDeriv_def (a b α : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszDeriv a b α f x = if x ∈ Set.Ioo a b then rieszConstant α •
      (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x) else 0 := by rw [rieszDeriv]

/-- Outside `Set.Ioo a b`, `rieszDeriv a b α f x = 0`. -/
@[simp, grind =] theorem rieszDeriv_of_notMem_Ioo {a b α x : ℝ} (hx : x ∉ Set.Ioo a b)
    (f : ℝ → E) : rieszDeriv a b α f x = 0 := by simp [rieszDeriv_def, hx]

/-- Whenever $x \le a$, `rieszDeriv a b α f x = 0`. -/
theorem rieszDeriv_of_le_left {a b α x : ℝ} (hx : x ≤ a) (f : ℝ → E) :
    rieszDeriv a b α f x = 0 := rieszDeriv_of_notMem_Ioo (fun h ↦ hx.not_gt h.1) f

/-- Whenever $b \le x$, `rieszDeriv a b α f x = 0`. -/
theorem rieszDeriv_of_right_le {a b α x : ℝ} (hx : b ≤ x) (f : ℝ → E) :
    rieszDeriv a b α f x = 0 := rieszDeriv_of_notMem_Ioo (fun h ↦ hx.not_gt h.2) f

/-- At the left endpoint $x = a$, `rieszDeriv a b α f a = 0`. -/
theorem rieszDeriv_left (a b α : ℝ) (f : ℝ → E) :
    rieszDeriv a b α f a = 0 := rieszDeriv_of_le_left le_rfl f

/-- At the right endpoint $x = b$, `rieszDeriv a b α f b = 0`. -/
theorem rieszDeriv_right (a b α : ℝ) (f : ℝ → E) :
    rieszDeriv a b α f b = 0 := rieszDeriv_of_right_le le_rfl f

/-- For $x \in (a, b)$, `rieszDeriv` unfolds to the $C_\alpha$-scaled sum of left- and
right-sided Riemann–Liouville derivatives of ceiling $\lceil \alpha \rceil$. -/
@[simp] theorem rieszDeriv_apply_of_mem_Ioo {a b α x : ℝ} (hx : x ∈ Set.Ioo a b) (f : ℝ → E) :
    rieszDeriv a b α f x = rieszConstant α •
      (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x) := by simp [rieszDeriv_def, hx]

end Defs

/-! ### Linearity, Locality, and Reflection Symmetry -/

section LinearitySymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `rieszDeriv` maps the zero function to `0`. -/
@[simp, grind =] theorem rieszDeriv_zero_fun (a b α x : ℝ) :
    rieszDeriv a b α (0 : ℝ → E) x = 0 := by by_cases hx : x ∈ Ioo a b <;> simp [hx]

/-- `rieszDeriv` commutes with negation. -/
@[simp, grind =] theorem rieszDeriv_neg (a b α : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszDeriv a b α (-f) x = -rieszDeriv a b α f x := by
  by_cases hx : x ∈ Ioo a b <;> simp [hx, add_comm]

/-- `rieszDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem rieszDeriv_smul (a b α c : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszDeriv a b α (c • f) x = c • rieszDeriv a b α f x := by
  by_cases hx : x ∈ Ioo a b <;> simp [hx, smul_add, smul_comm (rieszConstant α) c]

private lemma riemannLiouvilleDerivRightOrder_add {n : ℕ} {ν b x : ℝ} {f g : ℝ → E}
    (hf_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((n : ℝ) - ν) b f y)
    (hg_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((n : ℝ) - ν) b g y)
    (hf_cd : ContDiffAt ℝ n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f) x)
    (hg_cd : ContDiffAt ℝ n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b g) x) :
    riemannLiouvilleDerivRightOrder n ν b (f + g) x =
      riemannLiouvilleDerivRightOrder n ν b f x + riemannLiouvilleDerivRightOrder n ν b g x := by
  simp only [riemannLiouvilleDerivRightOrder_def]
  rw [(by filter_upwards [hf_int, hg_int] with y h1 h2 using
      riemannLiouvilleIntegralRight_add h1 h2 :
      riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (f + g) =ᶠ[𝓝 x]
        riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f +
          riemannLiouvilleIntegralRight ((n : ℝ) - ν) b g).iteratedDeriv_eq n,
    iteratedDeriv_add hf_cd hg_cd, smul_add]

private lemma riemannLiouvilleDerivRightOrder_sub {n : ℕ} {ν b x : ℝ} {f g : ℝ → E}
    (hf_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((n : ℝ) - ν) b f y)
    (hg_int : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((n : ℝ) - ν) b g y)
    (hf_cd : ContDiffAt ℝ n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f) x)
    (hg_cd : ContDiffAt ℝ n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b g) x) :
    riemannLiouvilleDerivRightOrder n ν b (f - g) x =
      riemannLiouvilleDerivRightOrder n ν b f x - riemannLiouvilleDerivRightOrder n ν b g x := by
  simp only [riemannLiouvilleDerivRightOrder_def]
  rw [(by filter_upwards [hf_int, hg_int] with y h1 h2 using
      riemannLiouvilleIntegralRight_sub h1 h2 :
      riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (f - g) =ᶠ[𝓝 x]
        riemannLiouvilleIntegralRight ((n : ℝ) - ν) b f -
          riemannLiouvilleIntegralRight ((n : ℝ) - ν) b g).iteratedDeriv_eq n,
    iteratedDeriv_sub hf_cd hg_cd, smul_sub]

private lemma riemannLiouvilleDerivRightOrder_sum {ι : Type*} (s : Finset ι) {n : ℕ} {ν b x : ℝ}
    {f : ι → ℝ → E}
    (hint : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((n : ℝ) - ν) b (f i) y)
    (hcd : ∀ i ∈ s, ContDiffAt ℝ n (riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (f i)) x) :
    riemannLiouvilleDerivRightOrder n ν b (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, riemannLiouvilleDerivRightOrder n ν b (f i) x := by
  simp only [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν 0 b _ x]
  refine riemannLiouvilleDerivOrder_sum s (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hnhds : Tendsto (fun u : ℝ ↦ 0 + b - u) (𝓝 (0 + b - x)) (𝓝 x) := by
      simpa using (tendsto_const_nhds.sub tendsto_id : Tendsto (fun u : ℝ ↦ 0 + b - u)
        (𝓝 (0 + b - x)) (𝓝 (0 + b - (0 + b - x))))
    filter_upwards [hnhds.eventually (hint i hi)] with u hu
    rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub ((n : ℝ) - ν) 0 b (f i) (0 + b - u)]
      at hu
    simpa [sub_sub_cancel] using hu
  · have heq : riemannLiouvilleIntegral ((n : ℝ) - ν) 0 (fun u ↦ f i (0 + b - u)) =
        fun u ↦ riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (f i) (0 + b - u) := by
      ext u
      rw [riemannLiouvilleIntegralRight_eq_left_comp_sub ((n : ℝ) - ν) 0 b (f i) (0 + b - u)]
      simp [sub_sub_cancel]
    rw [heq]
    exact ContDiffAt.comp (0 + b - x) (by simpa [sub_sub_cancel] using hcd i hi)
      ((contDiffAt_const (c := (0 : ℝ) + b)).sub contDiffAt_id)

/-- Additivity of `rieszDeriv` under local left- and right-sided Riemann–Liouville
integrability and $C^{\lceil\alpha\rceil}$-regularity. -/
theorem rieszDeriv_add {a b α x : ℝ} {f g : ℝ → E}
    (hf_int_left : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((Nat.ceil α : ℝ) - α) a f y)
    (hg_int_left : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((Nat.ceil α : ℝ) - α) a g y)
    (hf_cd_left : ContDiffAt ℝ (Nat.ceil α) (riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a f) x)
    (hg_cd_left : ContDiffAt ℝ (Nat.ceil α) (riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a g) x)
    (hf_int_right : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((Nat.ceil α : ℝ) - α) b f y)
    (hg_int_right : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((Nat.ceil α : ℝ) - α) b g y)
    (hf_cd_right : ContDiffAt ℝ (Nat.ceil α)
      (riemannLiouvilleIntegralRight ((Nat.ceil α : ℝ) - α) b f) x)
    (hg_cd_right : ContDiffAt ℝ (Nat.ceil α)
      (riemannLiouvilleIntegralRight ((Nat.ceil α : ℝ) - α) b g) x) :
    rieszDeriv a b α (f + g) x = rieszDeriv a b α f x + rieszDeriv a b α g x := by
  by_cases hx : x ∈ Ioo a b
  · simp only [rieszDeriv_apply_of_mem_Ioo hx]
    rw [riemannLiouvilleDerivOrder_add hf_int_left hg_int_left hf_cd_left hg_cd_left,
      riemannLiouvilleDerivRightOrder_add hf_int_right hg_int_right hf_cd_right hg_cd_right,
      ← smul_add]; congr 1; abel
  · simp [hx]

/-- Subtractivity of `rieszDeriv` under local left- and right-sided Riemann–Liouville
integrability and $C^{\lceil\alpha\rceil}$-regularity. -/
theorem rieszDeriv_sub {a b α x : ℝ} {f g : ℝ → E}
    (hf_int_left : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((Nat.ceil α : ℝ) - α) a f y)
    (hg_int_left : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable ((Nat.ceil α : ℝ) - α) a g y)
    (hf_cd_left : ContDiffAt ℝ (Nat.ceil α) (riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a f) x)
    (hg_cd_left : ContDiffAt ℝ (Nat.ceil α) (riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a g) x)
    (hf_int_right : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((Nat.ceil α : ℝ) - α) b f y)
    (hg_int_right : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight ((Nat.ceil α : ℝ) - α) b g y)
    (hf_cd_right : ContDiffAt ℝ (Nat.ceil α)
      (riemannLiouvilleIntegralRight ((Nat.ceil α : ℝ) - α) b f) x)
    (hg_cd_right : ContDiffAt ℝ (Nat.ceil α)
      (riemannLiouvilleIntegralRight ((Nat.ceil α : ℝ) - α) b g) x) :
    rieszDeriv a b α (f - g) x = rieszDeriv a b α f x - rieszDeriv a b α g x := by
  by_cases hx : x ∈ Ioo a b
  · simp only [rieszDeriv_apply_of_mem_Ioo hx]
    rw [riemannLiouvilleDerivOrder_sub hf_int_left hg_int_left hf_cd_left hg_cd_left,
      riemannLiouvilleDerivRightOrder_sub hf_int_right hg_int_right hf_cd_right hg_cd_right,
      ← smul_sub]; congr 1; abel
  · simp [hx]

/-- Finite-sum linearity of `rieszDeriv` under local left- and right-sided Riemann–Liouville
integrability and $C^{\lceil\alpha\rceil}$-regularity of each summand. -/
theorem rieszDeriv_sum {ι : Type*} (s : Finset ι) {a b α x : ℝ} {f : ι → ℝ → E}
    (hint_left : ∀ i ∈ s, ∀ᶠ y in 𝓝 x,
      RiemannLiouvilleIntegrable ((Nat.ceil α : ℝ) - α) a (f i) y)
    (hcd_left : ∀ i ∈ s, ContDiffAt ℝ (Nat.ceil α)
      (riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a (f i)) x)
    (hint_right : ∀ i ∈ s, ∀ᶠ y in 𝓝 x,
      RiemannLiouvilleIntegrableRight ((Nat.ceil α : ℝ) - α) b (f i) y)
    (hcd_right : ∀ i ∈ s, ContDiffAt ℝ (Nat.ceil α)
      (riemannLiouvilleIntegralRight ((Nat.ceil α : ℝ) - α) b (f i)) x) :
    rieszDeriv a b α (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, rieszDeriv a b α (f i) x := by
  by_cases hx : x ∈ Ioo a b
  · simp only [rieszDeriv_apply_of_mem_Ioo hx]
    rw [riemannLiouvilleDerivOrder_sum s hint_left hcd_left,
      riemannLiouvilleDerivRightOrder_sum s hint_right hcd_right,
      ← Finset.sum_add_distrib, Finset.smul_sum]
  · simp [hx]

/-- Locality of `rieszDeriv` on `Set.Ioo a b`. -/
theorem rieszDeriv_congr {a b α x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a b)) :
    rieszDeriv a b α f x = rieszDeriv a b α g x := by
  by_cases hx : x ∈ Ioo a b
  · simp only [rieszDeriv_apply_of_mem_Ioo hx]
    rw [riemannLiouvilleDerivOrder_congr hx h, riemannLiouvilleDerivRightOrder_congr hx h]
  · simp [hx]

/-- Reflection symmetry of `rieszDeriv` on $[a, b]$ under $s \mapsto a + b - s$. -/
theorem rieszDeriv_comp_sub (a b α : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszDeriv a b α (fun s ↦ f (a + b - s)) x = rieszDeriv a b α f (a + b - x) := by
  have hmem : x ∈ Ioo a b ↔ a + b - x ∈ Ioo a b :=
    ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  by_cases hx : x ∈ Ioo a b
  · simp only [rieszDeriv_apply_of_mem_Ioo hx, rieszDeriv_apply_of_mem_Ioo (hmem.mp hx)]
    rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α a b
        (fun s ↦ f (a + b - s)) x,
      riemannLiouvilleDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α a b f (a + b - x),
      show (fun u ↦ f (a + b - (a + b - u))) = f from funext fun u ↦ by ring,
      show a + b - (a + b - x) = x by ring, add_comm]
  · rw [rieszDeriv_of_notMem_Ioo hx, rieszDeriv_of_notMem_Ioo fun h ↦ hx (hmem.mpr h)]

/-- For functions symmetric on $(a, b)$ under $s \mapsto a + b - s$, `rieszDeriv` reduces to
left-sided Riemann–Liouville derivatives at $x$ and $a + b - x$. -/
theorem rieszDeriv_eq_of_comp_sub_eq {a b α x : ℝ} {f : ℝ → E} (hx : x ∈ Ioo a b)
    (hsym : ∀ s ∈ Ioo a b, f (a + b - s) = f s) :
    rieszDeriv a b α f x = rieszConstant α •
      (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
        riemannLiouvilleDerivOrder (Nat.ceil α) α a f (a + b - x)) := by
  rw [rieszDeriv_apply_of_mem_Ioo hx,
    riemannLiouvilleDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α a b f x,
    riemannLiouvilleDerivOrder_congr ⟨by linarith [hx.2], by linarith [hx.1]⟩ hsym]

end LinearitySymmetry

/-! ### Power, Polynomial, Constant, and Midpoint Quadratic Evaluations -/

section PowerRules

private lemma nat_ceil_eq_one_or_two {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    (Nat.ceil α = 1 ∧ α < 1) ∨ (Nat.ceil α = 2 ∧ 1 < α) := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact Or.inl
      ⟨(Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hα0, by simpa using hlt.le⟩, hlt⟩
  · exact Or.inr
      ⟨(Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hgt, by simpa using hα2.le⟩, hgt⟩

private lemma nat_ceil_bounds {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    1 ≤ Nat.ceil α ∧ Nat.ceil α ≤ 2 ∧ (Nat.ceil α : ℝ) - 1 < α ∧ α < (Nat.ceil α : ℝ) := by
  rcases nat_ceil_eq_one_or_two hα0 hα2 hα1 with ⟨h1, hlt⟩ | ⟨h2, hgt⟩
  · rw [h1]; norm_num; exact ⟨hα0, hlt⟩
  · rw [h2]; norm_num; exact ⟨hgt, hα2⟩

/-- **Power rule for arbitrary-order right-sided Riemann–Liouville fractional derivatives**:
for $x < b$, $\beta > -1$, $\nu < n$, and $\beta + 1 - \nu \notin -\mathbb{N}$,
$(D_{b^-}^{n, \nu} (t \mapsto (b - t)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \nu)} (b - x)^{\beta - \nu}$. -/
theorem riemannLiouvilleDerivRightOrder_rpow_sub {n : ℕ} {ν β b x : ℝ}
    (hxb : x < b) (hβ : -1 < β) (hν : ν < (n : ℝ))
    (hGamma : ∀ k : ℕ, β + 1 - ν ≠ -(k : ℝ)) :
    riemannLiouvilleDerivRightOrder n ν b (fun t : ℝ ↦ (b - t) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - ν) * (b - x) ^ (β - ν) := by
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν (x - 1) b (fun t : ℝ ↦ (b - t) ^ β) x,
    show (fun s : ℝ ↦ (b - (x - 1 + b - s)) ^ β) = fun s : ℝ ↦ (s - (x - 1)) ^ β from
      funext fun s ↦ by congr 1; ring,
    riemannLiouvilleDerivOrder_sub_rpow (by linarith) hβ hν hGamma]
  congr 2; ring

/-- Convenience right-sided power rule when $\beta + 1 - \nu > 0$. -/
theorem riemannLiouvilleDerivRightOrder_rpow_sub_of_pos {n : ℕ} {ν β b x : ℝ}
    (hxb : x < b) (hβ : -1 < β) (hν : ν < (n : ℝ)) (hpos : 0 < β + 1 - ν) :
    riemannLiouvilleDerivRightOrder n ν b (fun t : ℝ ↦ (b - t) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - ν) * (b - x) ^ (β - ν) :=
  riemannLiouvilleDerivRightOrder_rpow_sub hxb hβ hν fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Power rule for right-sided Riemann–Liouville derivatives of monomials
$t \mapsto (b - t)^k$ when $n - 1 < \nu < n$ and $x < b$. -/
theorem riemannLiouvilleDerivRightOrder_pow_sub {n : ℕ} (k : ℕ) {ν b x : ℝ}
    (hxb : x < b) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ)) :
    riemannLiouvilleDerivRightOrder n ν b (fun t : ℝ ↦ (b - t) ^ k) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - ν) * (b - x) ^ ((k : ℝ) - ν) := by
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν (x - 1) b (fun t : ℝ ↦ (b - t) ^ k) x,
    show (fun s : ℝ ↦ (b - (x - 1 + b - s)) ^ k) = fun s : ℝ ↦ (s - (x - 1)) ^ k from
      funext fun s ↦ by congr 1; ring,
    riemannLiouvilleDerivOrder_sub_pow k (by linarith) hν_lo hν_hi]
  congr 2; ring

/-- Evaluation of `rieszDeriv` on a left-anchored shifted power $t \mapsto (t - a)^\beta$ for
$x \in (a, b)$, $\alpha \in (0, 2) \setminus \{1\}$, $\beta > -1$, and $\beta + 1 - \alpha > 0$. -/
theorem rieszDeriv_sub_rpow {a b α β x : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hx : x ∈ Ioo a b)
    (hβ : -1 < β) (hpos : 0 < β + 1 - α) :
    rieszDeriv a b α (fun t : ℝ ↦ (t - a) ^ β) x =
      rieszConstant α * (Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (x - a) ^ (β - α) +
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b (fun t : ℝ ↦ (t - a) ^ β) x) := by
  obtain ⟨_, _, _, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  rw [rieszDeriv_apply_of_mem_Ioo hx, smul_eq_mul,
    riemannLiouvilleDerivOrder_sub_rpow_of_pos hx.1 hβ hα_hi hpos]

/-- Evaluation of `rieszDeriv` on a right-anchored shifted power $t \mapsto (b - t)^\beta$ for
$x \in (a, b)$, $\alpha \in (0, 2) \setminus \{1\}$, $\beta > -1$, and $\beta + 1 - \alpha > 0$. -/
theorem rieszDeriv_rpow_sub {a b α β x : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hx : x ∈ Ioo a b)
    (hβ : -1 < β) (hpos : 0 < β + 1 - α) :
    rieszDeriv a b α (fun t : ℝ ↦ (b - t) ^ β) x =
      rieszConstant α * (riemannLiouvilleDerivOrder (Nat.ceil α) α a (fun t : ℝ ↦ (b - t) ^ β) x +
        Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (b - x) ^ (β - α)) := by
  obtain ⟨_, _, _, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  rw [rieszDeriv_apply_of_mem_Ioo hx, smul_eq_mul,
    riemannLiouvilleDerivRightOrder_rpow_sub_of_pos hx.2 hβ hα_hi hpos]

private lemma contDiffAt_riemannLiouvilleIntegralRight_pow_sub {m : ℕ} (j : ℕ) {γ b x : ℝ}
    (hγ : 0 < γ) (hxb : x < b) :
    ContDiffAt ℝ m (riemannLiouvilleIntegralRight γ b (fun t : ℝ ↦ (b - t) ^ j)) x := by
  have heq : riemannLiouvilleIntegralRight γ b (fun t : ℝ ↦ (b - t) ^ j) =
      fun y ↦ riemannLiouvilleIntegral γ 0 (fun s : ℝ ↦ (s - 0) ^ (j : ℝ)) (b - y) := by
    ext y
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub γ 0 b _ y, zero_add]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [Real.rpow_natCast]; congr 1; ring
  rw [heq]
  exact ContDiffAt.comp x
    (contDiffAt_riemannLiouvilleIntegral_sub_rpow hγ
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) (sub_pos.mpr hxb))
    (contDiffAt_const.sub contDiffAt_id)

private lemma riemannLiouvilleDerivRightOrder_sub_pow_eq_sum {n : ℕ} (k : ℕ) {ν a b x : ℝ}
    (hx : x ∈ Ioo a b) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ)) :
    riemannLiouvilleDerivRightOrder n ν b (fun t : ℝ ↦ (t - a) ^ k) x =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j) *
          ((j.factorial : ℝ) / Real.Gamma ((j : ℝ) + 1 - ν)) * (b - x) ^ ((j : ℝ) - ν) := by
  have hγ : 0 < (n : ℝ) - ν := sub_pos.mpr hν_hi
  have hbin : (fun t : ℝ ↦ (t - a) ^ k) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j)) • (b - t) ^ j := by
    ext t; rw [show t - a = -(b - t) + (b - a) by ring, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_pow, smul_eq_mul]; ring
  rw [hbin, riemannLiouvilleDerivRightOrder_sum (Finset.range (k + 1))
    (fun j _ ↦ Eventually.of_forall fun y ↦ by
      rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub ((n : ℝ) - ν) 0 b _ y]
      exact ContinuousOn.riemannLiouvilleIntegrable hγ (by fun_prop))
    (fun j _ ↦ by
      have hsmul : (fun y : ℝ ↦
          ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j)) •
            riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (fun t : ℝ ↦ (b - t) ^ j) y) =
          riemannLiouvilleIntegralRight ((n : ℝ) - ν) b
            (fun t : ℝ ↦ ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j)) •
              (b - t) ^ j) :=
        funext fun y ↦ (riemannLiouvilleIntegralRight_smul _ _ _ _ y).symm
      rw [← hsmul]
      exact (contDiffAt_riemannLiouvilleIntegralRight_pow_sub j hγ hx.2).const_smul _)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change riemannLiouvilleDerivRightOrder n ν b
      (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j)) •
        fun t : ℝ ↦ (b - t) ^ j) x = _
    rw [riemannLiouvilleDerivRightOrder_smul,
      riemannLiouvilleDerivRightOrder_pow_sub j hx.2 hν_lo hν_hi, smul_eq_mul]; ring

/-- Closed-form evaluation of `rieszDeriv` on a left-anchored monomial $t \mapsto (t - a)^k$
($k \in \mathbb{N}$) for $x \in (a, b)$ and $\alpha \in (0, 2) \setminus \{1\}$. -/
theorem rieszDeriv_sub_pow (k : ℕ) {a b α x : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hx : x ∈ Ioo a b) :
    rieszDeriv a b α (fun t : ℝ ↦ (t - a) ^ k) x =
      rieszConstant α *
        ((k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * (x - a) ^ ((k : ℝ) - α) +
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j) *
              ((j.factorial : ℝ) / Real.Gamma ((j : ℝ) + 1 - α)) * (b - x) ^ ((j : ℝ) - α)) := by
  obtain ⟨_, _, hα_lo, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  rw [rieszDeriv_apply_of_mem_Ioo hx, smul_eq_mul,
    riemannLiouvilleDerivOrder_sub_pow k hx.1 hα_lo hα_hi,
    riemannLiouvilleDerivRightOrder_sub_pow_eq_sum k hx hα_lo hα_hi]

/-- Closed-form evaluation of `rieszDeriv` on a right-anchored monomial $t \mapsto (b - t)^k$
($k \in \mathbb{N}$) for $x \in (a, b)$ and $\alpha \in (0, 2) \setminus \{1\}$. -/
theorem rieszDeriv_pow_sub (k : ℕ) {a b α x : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hx : x ∈ Ioo a b) :
    rieszDeriv a b α (fun t : ℝ ↦ (b - t) ^ k) x =
      rieszConstant α *
        ((∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (b - a) ^ (k - j) *
              ((j.factorial : ℝ) / Real.Gamma ((j : ℝ) + 1 - α)) * (x - a) ^ ((j : ℝ) - α)) +
          (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * (b - x) ^ ((k : ℝ) - α)) := by
  rw [show (fun t : ℝ ↦ (b - t) ^ k) = fun t : ℝ ↦ ((a + b - t) - a) ^ k from
      funext fun t ↦ by congr 1; ring,
    rieszDeriv_comp_sub a b α (fun s : ℝ ↦ (s - a) ^ k) x,
    rieszDeriv_sub_pow k hα0 hα2 hα1 ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    show a + b - x - a = b - x by ring, show b - (a + b - x) = x - a by ring]
  ring

/-- Constant-function evaluation of `rieszDeriv` on $(a, b)$ in any Banach space $E$. -/
theorem rieszDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b α x : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hx : x ∈ Ioo a b) (c : E) :
    rieszDeriv a b α (fun _ : ℝ ↦ c) x =
      (rieszConstant α / Real.Gamma (1 - α) * ((x - a) ^ (-α) + (b - x) ^ (-α))) • c := by
  obtain ⟨_, _, hα_lo, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  have hγ : 0 < (Nat.ceil α : ℝ) - α := sub_pos.mpr hα_hi
  have hL_const : ∀ y : ℝ, a < y →
      riemannLiouvilleDerivOrder (Nat.ceil α) α a (fun _ : ℝ ↦ c) y =
        ((y - a) ^ (-α) / Real.Gamma (1 - α)) • c := by
    intro y hay
    rw [riemannLiouvilleDerivOrder_def]
    have hev : riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a (fun _ : ℝ ↦ c) =ᶠ[𝓝 y]
        fun z ↦ (riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a (fun _ : ℝ ↦ (1 : ℝ)) z) •
          c := by
      filter_upwards [Ioi_mem_nhds hay] with z hz
      rw [riemannLiouvilleIntegral_const hγ (mem_Ioi.mp hz).le,
        riemannLiouvilleIntegral_const hγ (mem_Ioi.mp hz).le, smul_eq_mul, mul_one]
    rw [hev.iteratedDeriv_eq (Nat.ceil α),
      iteratedDeriv_smul_const (contDiffAt_riemannLiouvilleIntegral_sub_rpow (m := Nat.ceil α)
        hγ (by norm_num : (-1 : ℝ) < 0) hay |>.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hay] with z _; simp)),
      ← riemannLiouvilleDerivOrder_def,
      show (fun _ : ℝ ↦ (1 : ℝ)) = fun t : ℝ ↦ (t - a) ^ (0 : ℕ) from funext fun _ ↦ by simp,
      riemannLiouvilleDerivOrder_sub_pow 0 hay hα_lo hα_hi]
    simp [div_eq_inv_mul]
  rw [rieszDeriv_apply_of_mem_Ioo hx,
    riemannLiouvilleDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α a b (fun _ : ℝ ↦ c) x,
    hL_const x hx.1, hL_const (a + b - x) (by linarith [hx.2]),
    show a + b - x - a = b - x by ring, ← add_smul, smul_smul]
  congr 1; ring

/-- Concrete intended-domain witness: for $u(t) = t(1 - t)$ on $(0, 1)$ and $\alpha = 1 / 2$,
$(\mathcal{R}_{0, 1}^{1/2} u)(1 / 2) = -\frac{2}{3\sqrt{\pi}} < 0$. -/
theorem rieszDeriv_quadratic_midpoint :
    rieszDeriv 0 1 (1 / 2) (fun t : ℝ ↦ t * (1 - t)) (1 / 2) =
      -2 / (3 * Real.sqrt Real.pi) := by
  have hceil : Nat.ceil (1 / 2 : ℝ) = 1 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hγ : (0 : ℝ) < (1 : ℕ) - (1 / 2 : ℝ) := by norm_num
  have h1_eq : (fun t : ℝ ↦ t) = fun t : ℝ ↦ (t - 0) ^ (1 : ℝ) := funext fun t ↦ by simp
  have h2_eq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (t - 0) ^ (2 : ℝ) := funext fun t ↦ by simp
  have hsub := riemannLiouvilleDerivOrder_sub (n := 1) (ν := 1 / 2) (a := 0) (x := 1 / 2)
    (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t ^ 2)
    (Eventually.of_forall fun y ↦ by
      rw [h1_eq]; exact riemannLiouvilleIntegrable_sub_rpow hγ (by norm_num) 0 y)
    (Eventually.of_forall fun y ↦ by
      rw [h2_eq]; exact riemannLiouvilleIntegrable_sub_rpow hγ (by norm_num) 0 y)
    (by
      rw [h1_eq]
      exact contDiffAt_riemannLiouvilleIntegral_sub_rpow hγ (by norm_num) (by norm_num))
    (by
      rw [h2_eq]
      exact contDiffAt_riemannLiouvilleIntegral_sub_rpow hγ (by norm_num) (by norm_num))
  have hG12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := by
    have hmul := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, div_one] at hmul
    exact ((Real.sqrt_eq_iff_mul_self_eq Real.pi_pos.le
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le).mpr hmul.symm).symm
  rw [rieszDeriv_eq_of_comp_sub_eq ⟨by norm_num, by norm_num⟩ (fun s _ ↦ by ring),
    show (0 : ℝ) + 1 - 1 / 2 = 1 / 2 by norm_num, smul_eq_mul, hceil,
    show (fun t : ℝ ↦ t * (1 - t)) = (fun t : ℝ ↦ t) - (fun t : ℝ ↦ t ^ 2) from
      funext fun t ↦ by simp only [Pi.sub_apply]; ring,
    hsub,
    show (fun t : ℝ ↦ t) = fun t : ℝ ↦ (t - 0) ^ (1 : ℕ) from funext fun t ↦ by simp,
    show (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (t - 0) ^ (2 : ℕ) from funext fun t ↦ by simp,
    riemannLiouvilleDerivOrder_sub_pow 1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num),
    riemannLiouvilleDerivOrder_sub_pow 2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num),
    rieszConstant_half]
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  have hG32 : Real.Gamma (1 + 1 - 1 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (1 : ℝ) + 1 - 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), hG12]
  have hG52 : Real.Gamma (2 + 1 - 1 / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) + 1 - 1 / 2 = (1 / 2 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), hG12]; ring
  have hr12 : (1 / 2 : ℝ) ^ ((1 : ℝ) - 1 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have hr32 : (1 / 2 : ℝ) ^ ((2 : ℝ) - 1 / 2) = 1 / 2 * (Real.sqrt 2)⁻¹ := by
    rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
      one_div (Real.sqrt 2)]
  rw [hG32, hG52, hr12, hr32]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq2_ne, hpi_ne]
  nlinarith [hsq2]

end PowerRules

/-! ### Fourier Multiplier Symbol $-|\xi|^\alpha$ -/

section FourierMultiplier

private lemma norm_cexp_neg_I_mul_mul (ξ x : ℝ) :
    ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
  have hre : (-Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integrableOn_rpow_mul_exp_neg_Ioi {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ ↦ u ^ (γ - 1) * Real.exp (-(ε * u))) (Ioi 0) :=
  Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hγ hε le_rfl

private lemma iteratedDeriv_eq_zero_of_notMem_Ioo {m k : ℕ} {a b x : ℝ} {f : ℝ → ℂ}
    (hk : k ≤ m) (hx : x ∉ Ioo a b) (hf_cd : ContDiff ℝ m f)
    (hf_supp : Function.support f ⊆ Ioo a b) :
    iteratedDeriv k f x = 0 := by
  have hcont : Continuous (iteratedDeriv k f) :=
    hf_cd.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hvan_lt : ∀ t < a, iteratedDeriv k f t = 0 := by
    intro t ht
    have hev : f =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      by_contra hne; exact (hf_supp (Function.mem_support.mpr hne)).1.not_gt hu
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  have hvan_gt : ∀ t > b, iteratedDeriv k f t = 0 := by
    intro t ht
    have hev : f =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      by_contra hne; exact (hf_supp (Function.mem_support.mpr hne)).2.not_gt hu
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hle | hge
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hvan_lt x hlt
    · exact tendsto_nhds_unique hcont.continuousWithinAt (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht using
          (hvan_lt t (mem_Iio.mp ht)).symm))
  · rcases lt_or_eq_of_le hge with hgt | rfl
    · exact hvan_gt x hgt
    · exact tendsto_nhds_unique hcont.continuousWithinAt (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht using
          (hvan_gt t (mem_Ioi.mp ht)).symm))

private lemma eq_zero_of_support_subset_Ioo {a b x : ℝ} (hx : x ∉ Ioo a b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) : f x = 0 := by
  simpa using iteratedDeriv_eq_zero_of_notMem_Ioo (m := 2) (k := 0) (by omega) hx hf_cd hf_supp

private lemma deriv_eq_zero_of_support_subset_Ioo {a b x : ℝ} (hx : x ∉ Ioo a b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    deriv f x = 0 := by
  simpa [iteratedDeriv_one] using
    iteratedDeriv_eq_zero_of_notMem_Ioo (m := 2) (k := 1) (by omega) hx hf_cd hf_supp

private lemma intervalIntegral_exp_mul_deriv_eq_of_zero {a b : ℝ} {c : ℂ} {h h' : ℝ → ℂ}
    (hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t) (hh'_cont : Continuous h')
    (ha : h a = 0) (hb : h b = 0) :
    ∫ t in a..b, Complex.exp (-c * (t : ℂ)) * h' t =
      c * ∫ t in a..b, Complex.exp (-c * (t : ℂ)) * h t := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (-c * (t : ℂ))
  let φ' : ℝ → ℂ := fun t ↦ -c * Complex.exp (-c * (t : ℂ))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c) :
      HasDerivAt (fun s : ℝ ↦ -c * (s : ℂ)) (-c) t)).cexp using 1; dsimp only [φ', φ]; ring
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hφ_deriv t) (fun t _ ↦ hh_deriv t)
    (Continuous.intervalIntegrable (by fun_prop) a b) (hh'_cont.intervalIntegrable a b)]
  dsimp only [φ, φ']
  rw [ha, hb, mul_zero, mul_zero, sub_self, zero_sub]
  simp_rw [neg_mul, intervalIntegral.integral_neg, neg_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma intervalIntegral_exp_mul_iteratedDeriv_eq
    {α a b : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (c : ℂ)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    ∫ t in a..b, Complex.exp (-c * (t : ℂ)) * iteratedDeriv (Nat.ceil α) f t =
      c ^ Nat.ceil α * ∫ t in a..b, Complex.exp (-c * (t : ℂ)) * f t := by
  have ha0 := eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl a h.1) hf_cd hf_supp
  have hb0 := eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl b h.2) hf_cd hf_supp
  rcases nat_ceil_eq_one_or_two hα0 hα2 hα1 with ⟨h1, _⟩ | ⟨h2, _⟩
  · rw [h1, pow_one]; simp_rw [iteratedDeriv_one]
    exact intervalIntegral_exp_mul_deriv_eq_of_zero
      (fun t ↦ (hf_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (by simpa [iteratedDeriv_one] using hf_cd.continuous_iteratedDeriv 1 (by norm_num)) ha0 hb0
  · rw [h2, pow_two]
    have ha1 := deriv_eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl a h.1) hf_cd hf_supp
    have hb1 := deriv_eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl b h.2) hf_cd hf_supp
    rw [intervalIntegral_exp_mul_deriv_eq_of_zero (h := deriv f) (h' := iteratedDeriv 2 f)
        (fun t ↦ by
          rw [← iteratedDeriv_one]
          simpa [iteratedDeriv_succ] using
            ((hf_cd.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt).hasDerivAt)
        (hf_cd.continuous_iteratedDeriv 2 le_rfl) ha1 hb1,
      intervalIntegral_exp_mul_deriv_eq_of_zero (h := f) (h' := deriv f)
        (fun t ↦ (hf_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
        (by simpa [iteratedDeriv_one] using hf_cd.continuous_iteratedDeriv 1 (by norm_num)) ha0 hb0,
      mul_assoc]

private lemma norm_riemannLiouvilleIntegral_iteratedDeriv_le_of_gt
    {α a b : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, b + 1 < x →
      ‖riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a
        (iteratedDeriv (Nat.ceil α) f) x‖ ≤ C * (x - b) ^ (-1 - α) := by
  obtain ⟨_, hm2, _, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  set m : ℕ := Nat.ceil α
  set γ : ℝ := (m : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα_hi
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cd.continuous.continuousOn (s := Icc a b))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a (left_mem_Icc.mpr hab.le))
  have ha0 := eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl a h.1) hf_cd hf_supp
  have hb0 := eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl b h.2) hf_cd hf_supp
  have hrew : ∀ x : ℝ, b + 1 < x →
      riemannLiouvilleIntegral γ a (iteratedDeriv m f) x =
        ((Real.Gamma γ)⁻¹ : ℂ) *
          ∫ t in a..b, (((x - t) ^ (γ - 1) : ℝ) : ℂ) * iteratedDeriv m f t := by
    intro x hbx
    have hint_m : Continuous (iteratedDeriv m f) :=
      hf_cd.continuous_iteratedDeriv m (by exact_mod_cast hm2)
    have hint_ab : IntervalIntegrable
        (fun t : ℝ ↦ ((x - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m f t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      exact (((continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (by dsimp; linarith [ht.2])).div_const (Real.Gamma γ)).smul
        hint_m.continuousOn |>.integrableOn_Icc
    have hint_bx : IntervalIntegrable
        (fun t : ℝ ↦ ((x - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m f t) volume b x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      rw [iteratedDeriv_eq_zero_of_notMem_Ioo hm2 (fun h ↦ ht.1.not_gt h.2) hf_cd hf_supp,
        smul_zero]
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ x),
      ← intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bx]
    have hzero : ∫ t in b..x, ((x - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m f t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : b ≤ x)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [iteratedDeriv_eq_zero_of_notMem_Ioo hm2 (fun h ↦ ht.1.not_gt h.2) hf_cd hf_supp,
        smul_zero]
    rw [hzero, add_zero,
      show (fun t : ℝ ↦ ((x - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m f t) =
        fun t : ℝ ↦ ((Real.Gamma γ)⁻¹ : ℂ) *
          ((((x - t) ^ (γ - 1) : ℝ) : ℂ) * iteratedDeriv m f t) from
        funext fun t ↦ by rw [Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv]; ring,
      intervalIntegral.integral_const_mul]
  have hibp_step : ∀ (x : ℝ) (_ : b + 1 < x) (p : ℝ) (h h' : ℝ → ℂ),
      (∀ t : ℝ, HasDerivAt h (h' t) t) → Continuous h' → h a = 0 → h b = 0 →
      ∫ t in a..b, (((x - t) ^ p : ℝ) : ℂ) * h' t =
        ((p : ℝ) : ℂ) * ∫ t in a..b, (((x - t) ^ (p - 1) : ℝ) : ℂ) * h t := by
    intro x hbx p h h' hh_d hh'_c ha_h hb_h
    let u : ℝ → ℂ := fun t ↦ (((x - t) ^ p : ℝ) : ℂ)
    let u' : ℝ → ℂ := fun t ↦ ((-p * (x - t) ^ (p - 1) : ℝ) : ℂ)
    have hu_d : ∀ t : ℝ, t < x → HasDerivAt u (u' t) t := fun t htx ↦ by
      have hd0 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      exact (by convert hd0.rpow_const (p := p) (Or.inl (sub_pos.mpr htx).ne') using 1; ring :
        HasDerivAt (fun s : ℝ ↦ (x - s) ^ p) (-p * (x - t) ^ (p - 1)) t).ofReal_comp
    have hu_c : ContinuousOn u (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl (by
          dsimp; linarith [ht.2]))
    have hu'_i : IntervalIntegrable u' volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl (by
          dsimp; linarith [ht.2])))).integrableOn_Icc
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_c
      (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
      (fun t ht ↦ hu_d t (by rw [min_eq_left hab.le, max_eq_right hab.le] at ht; linarith [ht.2]))
      (fun t _ ↦ hh_d t) hu'_i (hh'_c.intervalIntegrable a b),
      ha_h, hb_h, mul_zero, mul_zero, sub_self, zero_sub,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [u']; push_cast; ring
  have hint_bound : ∀ (x : ℝ) (_ : b + 1 < x) (q : ℝ), q = -1 - α →
      ‖∫ t in a..b, (((x - t) ^ q : ℝ) : ℂ) * f t‖ ≤ M * (x - b) ^ (-1 - α) * (b - a) := by
    intro x hbx q hq
    rw [intervalIntegral.integral_of_le hab.le]
    have hcont_q : ContinuousOn (fun t : ℝ ↦ (((x - t) ^ q : ℝ) : ℂ) * f t) (Icc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub
        continuousOn_id).rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.2]))).mul
        hf_cd.continuous.continuousOn
    calc ‖∫ t in Ioc a b, (((x - t) ^ q : ℝ) : ℂ) * f t‖
        ≤ ∫ t in Ioc a b, ‖(((x - t) ^ q : ℝ) : ℂ) * f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc a b, M * (x - b) ^ (-1 - α) := by
          refine setIntegral_mono_on
            (hcont_q.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
            (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _), hq]
          have hpow_le : (x - t) ^ (-1 - α) ≤ (x - b) ^ (-1 - α) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) (by linarith)
          calc (x - t) ^ (-1 - α) * ‖f t‖
              ≤ (x - b) ^ (-1 - α) * M :=
                mul_le_mul hpow_le (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
                  (Real.rpow_nonneg (by linarith) _)
            _ = M * (x - b) ^ (-1 - α) := by ring
      _ = M * (x - b) ^ (-1 - α) * (b - a) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
  rcases nat_ceil_eq_one_or_two hα0 hα2 hα1 with ⟨h1, _⟩ | ⟨h2, _⟩
  · refine ⟨(Real.Gamma γ)⁻¹ * |γ - 1| * M * (b - a), by positivity, fun x hbx ↦ ?_⟩
    have hm_eq : m = 1 := h1
    rw [hrew x hbx, hm_eq]; simp_rw [iteratedDeriv_one]
    rw [hibp_step x hbx (γ - 1) f (deriv f)
      (fun t ↦ (hf_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (by simpa [iteratedDeriv_one] using hf_cd.continuous_iteratedDeriv 1 (by norm_num)) ha0 hb0]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le, Real.norm_eq_abs]
    have hb1 := hint_bound x hbx (γ - 1 - 1) (by dsimp [γ]; rw [hm_eq]; push_cast; ring)
    calc (Real.Gamma γ)⁻¹ * (|γ - 1| * ‖∫ t in a..b, (((x - t) ^ (γ - 1 - 1) : ℝ) : ℂ) * f t‖)
        ≤ (Real.Gamma γ)⁻¹ * (|γ - 1| * (M * (x - b) ^ (-1 - α) * (b - a))) := by gcongr
      _ = (Real.Gamma γ)⁻¹ * |γ - 1| * M * (b - a) * (x - b) ^ (-1 - α) := by ring
  · refine ⟨(Real.Gamma γ)⁻¹ * |γ - 1| * |γ - 2| * M * (b - a), by positivity, fun x hbx ↦ ?_⟩
    have hm_eq : m = 2 := h2
    have ha1 := deriv_eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl a h.1) hf_cd hf_supp
    have hb1 := deriv_eq_zero_of_support_subset_Ioo (fun h ↦ lt_irrefl b h.2) hf_cd hf_supp
    rw [hrew x hbx, hm_eq,
      hibp_step x hbx (γ - 1) (deriv f) (iteratedDeriv 2 f)
        (fun t ↦ by rw [← iteratedDeriv_one]; simpa [iteratedDeriv_succ] using
          ((hf_cd.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt).hasDerivAt)
        (hf_cd.continuous_iteratedDeriv 2 le_rfl) ha1 hb1,
      hibp_step x hbx (γ - 1 - 1) f (deriv f)
        (fun t ↦ (hf_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
        (by simpa [iteratedDeriv_one] using hf_cd.continuous_iteratedDeriv 1 (by norm_num)) ha0 hb0,
      show γ - 1 - 1 = γ - 2 by ring]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le, Real.norm_eq_abs]
    have hb2 := hint_bound x hbx (γ - 2 - 1) (by dsimp [γ]; rw [hm_eq]; push_cast; ring)
    calc (Real.Gamma γ)⁻¹ * (|γ - 1| * (|γ - 2| *
          ‖∫ t in a..b, (((x - t) ^ (γ - 2 - 1) : ℝ) : ℂ) * f t‖))
        ≤ (Real.Gamma γ)⁻¹ * (|γ - 1| * (|γ - 2| * (M * (x - b) ^ (-1 - α) * (b - a)))) := by
          gcongr
      _ = (Real.Gamma γ)⁻¹ * |γ - 1| * |γ - 2| * M * (b - a) * (x - b) ^ (-1 - α) := by ring

private lemma riemannLiouvilleDerivOrder_ae_eq_integral
    {α a b : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    riemannLiouvilleDerivOrder (Nat.ceil α) α a f =ᵐ[volume]
      riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a (iteratedDeriv (Nat.ceil α) f) := by
  obtain ⟨hm1, hm2, hα_lo, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ a} = 0)] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [riemannLiouvilleIntegral_of_le hlt.le, riemannLiouvilleDerivOrder_def,
      (show riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a f =ᶠ[𝓝 x] 0 from by
        filter_upwards [Iio_mem_nhds hlt] with y hy using
          riemannLiouvilleIntegral_of_le (mem_Iio.mp hy).le f).iteratedDeriv_eq (Nat.ceil α),
      iteratedDeriv_const_zero]
  · rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero hm1 hα_lo hα_hi
        hgt (hf_cd.of_le (by exact_mod_cast hm2)) fun k hk ↦
          iteratedDeriv_eq_zero_of_notMem_Ioo (le_of_lt (hk.trans_le hm2))
            (fun h ↦ lt_irrefl a h.1) hf_cd hf_supp, caputoDerivOrder_def]

private lemma integrable_riemannLiouvilleDerivOrder_of_support_subset_Ioo
    {α a b : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    Integrable (riemannLiouvilleDerivOrder (Nat.ceil α) α a f) := by
  refine (Integrable.congr ?_
    (riemannLiouvilleDerivOrder_ae_eq_integral hα0 hα2 hα1 hf_cd hf_supp).symm)
  obtain ⟨_, hm2, _, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  set m : ℕ := Nat.ceil α
  set γ : ℝ := (m : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα_hi
  have hg_cont : Continuous (iteratedDeriv m f) :=
    hf_cd.continuous_iteratedDeriv m (by exact_mod_cast hm2)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := a), integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun x hx ↦ (riemannLiouvilleIntegral_of_le hx _).symm)
    measurableSet_Iic, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : a ≤ b + 1), integrableOn_union]
  refine ⟨((continuousOn_riemannLiouvilleIntegral hγ (by linarith)
    hg_cont.continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
  obtain ⟨C, _, hbound⟩ :=
    norm_riemannLiouvilleIntegral_iteratedDeriv_le_of_gt hα0 hα2 hα1 hab hf_cd hf_supp
  have hdom : IntegrableOn (fun x : ℝ ↦ C * (x - b) ^ (-1 - α)) (Ioi (b + 1)) := by
    have hdom' : IntegrableOn (fun x : ℝ ↦ C * (x + -b) ^ (-1 - α)) (Ioi (b + 1)) :=
      (integrableOn_add_rpow_Ioi_of_lt (a := -1 - α) (c := b + 1) (m := -b)
        (by linarith) (by linarith)).const_mul C
    simpa only [sub_eq_add_neg] using hdom'
  refine hdom.mono' (ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hbound x hx)
  exact ((continuousOn_riemannLiouvilleIntegral hγ (by linarith [mem_Ioi.mp hx] : a ≤ x + 1)
    hg_cont.continuousOn).continuousAt
      (Icc_mem_nhds (by linarith [mem_Ioi.mp hx]) (by linarith))).continuousWithinAt

private lemma abel_damped_fubini
    {ε γ a b ξ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_supp : ∀ t ∉ Ioo a b, g t = 0) :
    ∫ x : ℝ, ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * riemannLiouvilleIntegral γ a g x =
      ((Real.Gamma γ)⁻¹ : ℂ) *
        (∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g t) *
        (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ - 1 : ℝ) : ℂ) *
          Complex.exp (-((ε : ℂ) + Complex.I * (ξ : ℂ)) * (u : ℂ))) := by
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  let F : ℝ × ℝ → ℂ := fun p ↦
    if p.2 < p.1 then
      ((Real.exp (-ε * (p.1 - a)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (p.1 : ℂ)) *
        (((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ : ℝ) : ℂ) * g p.2
    else 0
  have hinner_x : ∀ x ∈ Ioi a,
      ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * riemannLiouvilleIntegral γ a g x =
      ∫ t in Ioo a b, F (x, t) := by
    intro x hx
    rw [max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le), riemannLiouvilleIntegral_def,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht_ab : t ∈ Ioo a b
    · rw [indicator_of_mem ht_ab]
      by_cases htx : t < x
      · rw [indicator_of_mem (show t ∈ Ioo a x from ⟨ht_ab.1, htx⟩)]
        dsimp only [F]; simp only [htx, ↓reduceIte, Complex.real_smul]; ring
      · rw [indicator_of_notMem (fun (h : t ∈ Ioo a x) ↦ htx h.2)]
        dsimp only [F]; simp only [htx, ↓reduceIte]
    · rw [indicator_of_notMem ht_ab]
      by_cases ht_ax : t ∈ Ioo a x
      · rw [indicator_of_mem ht_ax, hg_supp t ht_ab, smul_zero, mul_zero]
      · rw [indicator_of_notMem ht_ax]
  have hshift_Ioi : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
      (t : ℝ) (φ : ℝ → F'), ∫ x in Ioi t, φ (x - t) = ∫ u in Ioi (0 : ℝ), φ u := by
    intro F' _ _ t φ
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ t]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.mpr (by linarith)), indicator_of_mem (mem_Ioi.mpr hu),
        add_sub_cancel_right]
    · rw [indicator_of_notMem (fun h ↦ hu (by linarith [mem_Ioi.mp h])),
        indicator_of_notMem (fun h ↦ hu (mem_Ioi.mp h))]
  have hF_fiber : ∀ t ∈ Ioo a b, ∫ x in Ioi a, F (x, t) =
      ((Real.Gamma γ)⁻¹ : ℂ) * ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g t *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ - 1 : ℝ) : ℂ) *
          Complex.exp (-((ε : ℂ) + Complex.I * (ξ : ℂ)) * (u : ℂ)) := by
    intro t ht; rw [← integral_indicator measurableSet_Ioi]
    have hrew_t : ∫ x : ℝ, (Ioi a).indicator (fun y ↦ F (y, t)) x =
        ∫ x in Ioi t,
          (((Real.Gamma γ)⁻¹ : ℂ) * ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g t) *
          (((x - t : ℝ) : ℂ) ^ ((γ - 1 : ℝ) : ℂ) *
            Complex.exp (-((ε : ℂ) + Complex.I * (ξ : ℂ)) * ((x - t : ℝ) : ℂ))) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxt : t < x
      · rw [indicator_of_mem (mem_Ioi.mpr (ht.1.trans hxt)), indicator_of_mem (mem_Ioi.mpr hxt)]
        dsimp only [F]; simp only [hxt, ↓reduceIte]
        rw [← Complex.ofReal_cpow (sub_nonneg.mpr hxt.le) (γ - 1)]
        have hexp_split : ((Real.exp (-ε * (x - a)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) =
            ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) *
              Complex.exp (-((ε : ℂ) + Complex.I * (ξ : ℂ)) * ((x - t : ℝ) : ℂ)) := by
          rw [show -ε * (x - a) = -ε * (t - a) + -ε * (x - t) by ring, Real.exp_add,
            Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
          simp only [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp_split, Complex.ofReal_div, div_eq_mul_inv]; ring
      · rw [indicator_of_notMem (fun h ↦ hxt (mem_Ioi.mp h))]
        by_cases hxa : a < x
        · rw [indicator_of_mem (mem_Ioi.mpr hxa)]; dsimp only [F]; simp only [hxt, ↓reduceIte]
        · rw [indicator_of_notMem (fun h ↦ hxa (mem_Ioi.mp h))]
    rw [hrew_t, integral_const_mul,
      hshift_Ioi t (fun u : ℝ ↦ (u : ℂ) ^ ((γ - 1 : ℝ) : ℂ) *
        Complex.exp (-((ε : ℂ) + Complex.I * (ξ : ℂ)) * (u : ℂ)))]
  have hF_norm : ∀ t ∈ Ioo a b, ∀ x : ℝ,
      ‖F (x, t)‖ = if t < x then
        (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
          ((x - t) ^ (γ - 1) * Real.exp (-(ε * (x - t))))
      else 0 := by
    intro t _ x; dsimp only [F]; split_ifs with hxt
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hxt.le) _) hG.le),
        norm_cexp_neg_I_mul_mul, mul_one,
        show -ε * (x - a) = -ε * (t - a) + -(ε * (x - t)) by ring, Real.exp_add, div_eq_mul_inv]
      ring
    · simp
  have hF_prod : Integrable (Function.uncurry fun x t ↦ F (x, t))
      ((volume.restrict (Ioi a)).prod (volume.restrict (Ioo a b))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x t ↦ F (x, t))
        ((volume.restrict (Ioi a)).prod (volume.restrict (Ioo a b))) :=
      Measurable.aestronglyMeasurable
        (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          ((((Complex.measurable_ofReal.comp ((Real.measurable_exp.comp
            (measurable_const.mul (measurable_fst.sub measurable_const))))).mul
            (Complex.measurable_exp.comp (measurable_const.mul
              (Complex.measurable_ofReal.comp measurable_fst)))).mul
            (Complex.measurable_ofReal.comp (((measurable_fst.sub measurable_snd).pow_const
              (γ - 1)).div_const _))).mul (hg_cont.measurable.comp measurable_snd))
          measurable_const)
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hdom_x : IntegrableOn (fun x : ℝ ↦
          if t < x then (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
            ((x - t) ^ (γ - 1) * Real.exp (-(ε * (x - t)))) else 0) (Ioi a) := by
        have h1 : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦
            (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
              (y ^ (γ - 1) * Real.exp (-(ε * y)))) u) :=
          (integrable_indicator_iff measurableSet_Ioi).mpr
            ((integrableOn_rpow_mul_exp_neg_Ioi hγ hε).const_mul _)
        have h2 : Integrable (fun x : ℝ ↦ (Ioi t).indicator (fun y : ℝ ↦
            (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
              ((y - t) ^ (γ - 1) * Real.exp (-(ε * (y - t))))) x) := by
          have h1' : Integrable (fun u : ℝ ↦ (Ioi t).indicator (fun y : ℝ ↦
              (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
                ((y - t) ^ (γ - 1) * Real.exp (-(ε * (y - t))))) (u + t)) := by
            refine h1.congr (Eventually.of_forall fun u ↦ ?_)
            dsimp only
            by_cases hu : 0 < u
            · rw [indicator_of_mem (mem_Ioi.mpr hu),
                indicator_of_mem (mem_Ioi.mpr (by linarith : t < u + t)), add_sub_cancel_right]
            · rw [indicator_of_notMem (fun h ↦ hu (mem_Ioi.mp h)),
                indicator_of_notMem (fun h ↦ hu (by linarith [mem_Ioi.mp h]))]
          exact ((measurePreserving_add_right volume t).integrable_comp_emb
            (MeasurableEquiv.addRight t).measurableEmbedding).mp h1'
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine h2.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hxt : t < x
        · rw [indicator_of_mem (mem_Ioi.mpr hxt),
            indicator_of_mem (mem_Ioi.mpr (ht.1.trans hxt))]; simp only [hxt, ↓reduceIte]
        · rw [indicator_of_notMem (fun h ↦ hxt (mem_Ioi.mp h))]
          by_cases hxa : a < x
          · rw [indicator_of_mem (mem_Ioi.mpr hxa)]; simp only [hxt, ↓reduceIte]
          · rw [indicator_of_notMem (fun h ↦ hxa (mem_Ioi.mp h))]
      have hmeas_x : AEStronglyMeasurable (fun x : ℝ ↦ F (x, t)) (volume.restrict (Ioi a)) :=
        Measurable.aestronglyMeasurable
          (Measurable.ite (measurableSet_lt measurable_const measurable_id)
            ((((Complex.measurable_ofReal.comp ((Real.measurable_exp.comp
              (measurable_const.mul (measurable_id.sub measurable_const))))).mul
              (Complex.measurable_exp.comp (measurable_const.mul
                (Complex.measurable_ofReal.comp measurable_id)))).mul
              (Complex.measurable_ofReal.comp (((measurable_id.sub measurable_const).pow_const
                (γ - 1)).div_const _))).mul (hg_cont.measurable.comp measurable_const))
            measurable_const)
      refine hdom_x.mono' hmeas_x ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact (hF_norm t ht x).le
    · have hbound_t : IntegrableOn (fun t : ℝ ↦
          (ε : ℝ) ^ (-γ) * Real.exp (-ε * (t - a)) * ‖g t‖) (Ioo a b) :=
        (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
      refine hbound_t.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      symm; dsimp only [Function.uncurry]
      rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hF_norm t ht x]
      have heq_x : (∫ x in Ioi a, if t < x then
            (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
              ((x - t) ^ (γ - 1) * Real.exp (-(ε * (x - t)))) else 0) =
          ∫ x in Ioi t, (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
            ((x - t) ^ (γ - 1) * Real.exp (-(ε * (x - t)))) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxt : t < x
        · rw [indicator_of_mem (mem_Ioi.mpr (ht.1.trans hxt)),
            indicator_of_mem (mem_Ioi.mpr hxt)]; simp only [hxt, ↓reduceIte]
        · rw [indicator_of_notMem (fun h ↦ hxt (mem_Ioi.mp h))]
          by_cases hxa : a < x
          · rw [indicator_of_mem (mem_Ioi.mpr hxa)]; simp only [hxt, ↓reduceIte]
          · rw [indicator_of_notMem (fun h ↦ hxa (mem_Ioi.mp h))]
      rw [heq_x, hshift_Ioi t (fun u : ℝ ↦ (Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖ *
        (u ^ (γ - 1) * Real.exp (-(ε * u)))),
        integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hε,
        show ((Real.Gamma γ)⁻¹ * Real.exp (-ε * (t - a)) * ‖g t‖) *
          ((1 / ε) ^ γ * Real.Gamma γ) = ((Real.Gamma γ)⁻¹ * Real.Gamma γ) *
          ((1 / ε) ^ γ * Real.exp (-ε * (t - a)) * ‖g t‖) by ring,
        inv_mul_cancel₀ hG.ne', one_mul, one_div, Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  have hzero_on_Iic : ∀ x ∈ Iic a, ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * riemannLiouvilleIntegral γ a g x = 0 :=
    fun x hx ↦ by rw [riemannLiouvilleIntegral_of_le hx, mul_zero]
  have hint_all : Integrable (fun x : ℝ ↦ ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * riemannLiouvilleIntegral γ a g x) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := a)]
    exact (IntegrableOn.congr_fun integrableOn_zero
        (fun x hx ↦ (hzero_on_Iic x hx).symm) measurableSet_Iic).union
      (IntegrableOn.congr_fun hF_prod.integral_prod_left
        (fun x hx ↦ (hinner_x x hx).symm) measurableSet_Ioi)
  rw [← integral_add_compl measurableSet_Iic hint_all,
    setIntegral_eq_zero_of_forall_eq_zero hzero_on_Iic, zero_add, compl_Iic,
    setIntegral_congr_fun measurableSet_Ioi hinner_x, integral_integral_swap hF_prod,
    setIntegral_congr_fun measurableSet_Ioo hF_fiber, integral_mul_const,
    show (∫ t in Ioo a b, ((Real.Gamma γ)⁻¹ : ℂ) * ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g t) =
      ((Real.Gamma γ)⁻¹ : ℂ) * ∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g t by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring]

private lemma ofReal_mul_cpow_ofReal_of_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (a : ℝ) :
    ((r : ℂ) * w) ^ (a : ℂ) = ((r ^ a : ℝ) : ℂ) * w ^ (a : ℂ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hw), Complex.log_ofReal_mul hr hw,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hw,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr]

private lemma tendsto_add_I_mul_cpow_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (ξ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((ε : ℂ) + Complex.I * (ξ : ℂ)) ^ (α : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2) *
        ((|ξ| ^ α : ℝ) : ℂ))) := by
  have hlim_nz : ξ ≠ 0 → Tendsto (fun ε : ℝ ↦ ((ε : ℂ) + Complex.I * (ξ : ℂ)) ^ (α : ℂ)) (𝓝[>] 0)
      (𝓝 ((Complex.I * (ξ : ℂ)) ^ (α : ℂ))) := by
    intro hξ
    set w : ℂ := Complex.I * (ξ : ℂ)
    have hw_ne : w ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
    have hw_slit : w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [w, hξ]))
    have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (Complex.log z * (α : ℂ))) w :=
      Complex.continuous_exp.continuousAt.comp
        (((Complex.differentiableAt_log hw_slit).continuousAt).mul continuousAt_const)
    have ht_arg : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + w) (𝓝[>] 0) (𝓝 w) := by
      simpa using ((Continuous.continuousAt (x := (0 : ℝ))
        (by fun_prop : Continuous (fun ε : ℝ ↦ (ε : ℂ) + w))).tendsto).mono_left
          nhdsWithin_le_nhds
    have hlim_exp := hcont.tendsto.comp ht_arg
    rw [← Complex.cpow_def_of_ne_zero hw_ne] at hlim_exp
    refine hlim_exp.congr' ?_
    filter_upwards [ht_arg.eventually_ne hw_ne] with ε hε_ne
    exact (Complex.cpow_def_of_ne_zero hε_ne (α : ℂ)).symm
  rcases lt_trichotomy ξ 0 with hξ_neg | rfl | hξ_pos
  · convert hlim_nz hξ_neg.ne using 2
    rw [show Complex.I * (ξ : ℂ) = ((-ξ : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      ofReal_mul_cpow_ofReal_of_pos (by linarith) (neg_ne_zero.mpr Complex.I_ne_zero) α,
      abs_of_neg hξ_neg, Real.sign_of_neg hξ_neg,
      Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    push_cast; rw [mul_comm (((-ξ) ^ α : ℝ) : ℂ)]; congr 1; congr 1; ring
  · simp only [Complex.ofReal_zero, mul_zero, add_zero, abs_zero, Real.zero_rpow hα0.ne',
      Real.sign_zero]
    have h0 : Tendsto (fun ε : ℝ ↦ ((ε ^ α : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (((0 : ℝ) ^ α : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).rpow_const (Or.inr hα0.le))
    rw [Real.zero_rpow hα0.ne', Complex.ofReal_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Complex.ofReal_cpow hε.le α
  · convert hlim_nz hξ_pos.ne' using 2
    rw [mul_comm Complex.I (ξ : ℂ),
      ofReal_mul_cpow_ofReal_of_pos hξ_pos Complex.I_ne_zero α,
      abs_of_pos hξ_pos, Real.sign_of_pos hξ_pos,
      Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
    push_cast; rw [mul_comm ((ξ ^ α : ℝ) : ℂ)]; congr 1; congr 1; ring

private lemma tendsto_ofReal_exp_neg_mul_one (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((Real.exp (-ε * c) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((Continuous.continuousAt (x := (0 : ℝ))
    (by fun_prop : Continuous (fun ε : ℝ ↦ ((Real.exp (-ε * c) : ℝ) : ℂ)))).tendsto).mono_left
      nhdsWithin_le_nhds

/-- **Fourier transform of the left-sided Riemann–Liouville derivative**: for
$\alpha \in (0, 2) \setminus \{1\}$, $a < b$, $\xi \in \mathbb{R}$, and $f \in C^2(\mathbb{R})$
with $\mathrm{supp}(f) \subseteq (a, b)$,
$\int_{\mathbb{R}} e^{-i\xi x} (D_{a^+}^{\lceil\alpha\rceil, \alpha} f)(x)\,\mathrm{d}x =
e^{i \pi \alpha\,\mathrm{sgn}(\xi) / 2} |\xi|^\alpha \widehat{f}(\xi)$. -/
theorem fourierIntegral_riemannLiouvilleDerivOrder_of_support_subset_Ioo
    {α a b ξ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        riemannLiouvilleDerivOrder (Nat.ceil α) α a f x =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2) *
        ((|ξ| ^ α : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x := by
  obtain ⟨_, hm2, _, hα_hi⟩ := nat_ceil_bounds hα0 hα2 hα1
  set m : ℕ := Nat.ceil α
  set γ : ℝ := (m : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα_hi
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hint_rl := integrable_riemannLiouvilleDerivOrder_of_support_subset_Ioo
    hα0 hα2 hα1 hab hf_cd hf_supp
  have hlim_lhs :
      Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivOrder m α a f x)
        (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
          riemannLiouvilleDerivOrder m α a f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖riemannLiouvilleDerivOrder m α a f x‖) ?_ ?_ hint_rl.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hint_rl.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with x
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_cexp_neg_I_mul_mul, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (x - a) 0]))
    · filter_upwards with x
      simpa using
        ((tendsto_ofReal_exp_neg_mul_one (max (x - a) 0)).mul tendsto_const_nhds).mul_const
          (riemannLiouvilleDerivOrder m α a f x)
  have heval_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x : ℝ, ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivOrder m α a f x) =
        ((ε : ℂ) + Complex.I * (ξ : ℂ)) ^ (α : ℂ) *
          ∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * f t := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hae_eq : (fun x : ℝ ↦ ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivOrder m α a f x) =ᵐ[volume]
        (fun x : ℝ ↦ ((Real.exp (-ε * max (x - a) 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleIntegral γ a (iteratedDeriv m f) x) := by
      filter_upwards [riemannLiouvilleDerivOrder_ae_eq_integral hα0 hα2 hα1 hf_cd hf_supp] with x hx
      rw [hx]
    rw [integral_congr_ae hae_eq,
      abel_damped_fubini hε hγ (hf_cd.continuous_iteratedDeriv m (by exact_mod_cast hm2))
        fun t ht ↦ iteratedDeriv_eq_zero_of_notMem_Ioo hm2 ht hf_cd hf_supp]
    set z : ℂ := (ε : ℂ) + Complex.I * (ξ : ℂ)
    have hz_re : 0 < z.re := by simp [z, hε]
    have hgamma_int := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) (s := (γ : ℂ))
      (z := z) one_pos (by simp [hγ]) hz_re
    simp only [Complex.ofReal_one, inv_one, one_mul, div_one, Complex.cpow_one] at hgamma_int
    have hgamma_int' : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ - 1 : ℝ) : ℂ) *
        Complex.exp (-z * (u : ℂ))) = Complex.Gamma (γ : ℂ) * z ^ (-(γ : ℂ)) := by
      rw [← hgamma_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      push_cast; congr 2; ring
    rw [hgamma_int', Complex.Gamma_ofReal γ]
    have hibp_eq : (∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * iteratedDeriv m f t) =
        z ^ m * ∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * f t := by
      have hfactor : ∀ (h : ℝ → ℂ),
          (∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * h t) =
          ((Real.exp (ε * a) : ℝ) : ℂ) *
            ∫ t in a..b, Complex.exp (-z * (t : ℂ)) * h t := by
        intro h
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [show -ε * (t - a) = ε * a + -ε * t by ring, Real.exp_add, Complex.ofReal_mul,
          Complex.ofReal_exp, Complex.ofReal_exp, ← mul_assoc]
        simp only [← Complex.exp_add]; congr 2; push_cast; ring
      rw [hfactor (iteratedDeriv m f), hfactor f,
        intervalIntegral_exp_mul_iteratedDeriv_eq hα0 hα2 hα1 z hf_cd hf_supp]; ring
    rw [hibp_eq]
    have hne_z : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
    have hcpow : z ^ (m : ℂ) * z ^ (-(γ : ℂ)) = z ^ (α : ℂ) := by
      rw [← Complex.cpow_add _ _ hne_z]; congr 1; dsimp [γ]; push_cast; ring
    rw [Complex.cpow_natCast] at hcpow
    have hlin_z : ∀ (I : ℂ), ((Real.Gamma γ)⁻¹ : ℂ) * (z ^ m * I) *
        (((Real.Gamma γ : ℝ) : ℂ) * z ^ (-(γ : ℂ))) =
        (((Real.Gamma γ)⁻¹ : ℂ) * ((Real.Gamma γ : ℝ) : ℂ)) *
          (z ^ m * z ^ (-(γ : ℂ))) * I := fun _ ↦ by ring
    rw [hlin_z, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hG.ne',
      Complex.ofReal_one, hcpow, one_mul]
  have hlim_int_f :
      Tendsto (fun ε : ℝ ↦ ∫ t in Ioo a b, ((Real.exp (-ε * (t - a)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * f t)
        (𝓝[>] 0) (𝓝 (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x)) := by
    rw [show (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x) =
        ∫ t in Ioo a b, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * f t from by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only; by_cases ht : t ∈ Ioo a b
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, eq_zero_of_support_subset_Ioo ht hf_cd hf_supp, mul_zero]]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖) ?_ ?_
      ((hf_cd.continuous.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_cexp_neg_I_mul_mul, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      simpa using ((tendsto_ofReal_exp_neg_mul_one (t - a)).mul tendsto_const_nhds).mul_const (f t)
  exact tendsto_nhds_unique (hlim_lhs.congr' heval_eps)
    ((tendsto_add_I_mul_cpow_nhdsGT_zero hα0 ξ).mul hlim_int_f)

private lemma support_comp_sub_subset_Ioo {a b : ℝ} {f : ℝ → ℂ}
    (hf_supp : Function.support f ⊆ Ioo a b) :
    Function.support (fun s : ℝ ↦ f (a + b - s)) ⊆ Ioo a b := by
  intro s hs; have hmem := hf_supp (Function.mem_support.mpr hs)
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

private lemma integrable_riemannLiouvilleDerivRightOrder_of_support_subset_Ioo
    {α a b : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    Integrable (riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f) := by
  rw [show riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f =
      fun x ↦ riemannLiouvilleDerivOrder (Nat.ceil α) α a (fun s ↦ f (a + b - s)) (a + b - x) from
    funext (riemannLiouvilleDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α a b f)]
  exact ((integrable_riemannLiouvilleDerivOrder_of_support_subset_Ioo hα0 hα2 hα1 hab
    (hf_cd.comp (contDiff_const.sub contDiff_id))
    (support_comp_sub_subset_Ioo hf_supp)).comp_sub_left (a + b))

/-- **Fourier transform of the right-sided Riemann–Liouville derivative**: for
$\alpha \in (0, 2) \setminus \{1\}$, $a < b$, $\xi \in \mathbb{R}$, and $f \in C^2(\mathbb{R})$
with $\mathrm{supp}(f) \subseteq (a, b)$,
$\int_{\mathbb{R}} e^{-i\xi x} (D_{b^-}^{\lceil\alpha\rceil, \alpha} f)(x)\,\mathrm{d}x =
e^{-i \pi \alpha\,\mathrm{sgn}(\xi) / 2} |\xi|^\alpha \widehat{f}(\xi)$. -/
theorem fourierIntegral_riemannLiouvilleDerivRightOrder_of_support_subset_Ioo
    {α a b ξ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x =
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2) *
        ((|ξ| ^ α : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x := by
  let f_ref : ℝ → ℂ := fun s ↦ f (a + b - s)
  have hsub1 : (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x) =
      Complex.exp (-Complex.I * (ξ : ℂ) * ((a + b : ℝ) : ℂ)) *
        ∫ y : ℝ, Complex.exp (-Complex.I * ((-ξ : ℝ) : ℂ) * (y : ℂ)) *
          riemannLiouvilleDerivOrder (Nat.ceil α) α a f_ref y := by
    rw [← integral_const_mul, ← integral_sub_left_eq_self (μ := volume) _ (a + b)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α a b f _,
      show a + b - (a + b - x) = x by ring, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsub2 : Complex.exp (-Complex.I * (ξ : ℂ) * ((a + b : ℝ) : ℂ)) *
        (∫ y : ℝ, Complex.exp (-Complex.I * ((-ξ : ℝ) : ℂ) * (y : ℂ)) * f_ref y) =
      ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x := by
    rw [← integral_const_mul, ← integral_sub_left_eq_self (μ := volume) _ (a + b)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f_ref]; rw [← mul_assoc, ← Complex.exp_add, show a + b - (a + b - x) = x by ring]
    congr 2; push_cast; ring
  rw [hsub1, fourierIntegral_riemannLiouvilleDerivOrder_of_support_subset_Ioo (f := f_ref)
      hα0 hα2 hα1 hab (hf_cd.comp (contDiff_const.sub contDiff_id))
      (support_comp_sub_subset_Ioo hf_supp),
    abs_neg, Real.sign_neg, ← mul_assoc, mul_comm (Complex.exp (-Complex.I * (ξ : ℂ) * _)),
    mul_assoc _ (Complex.exp (-Complex.I * (ξ : ℂ) * _)), hsub2]
  push_cast; congr 3; ring

private lemma integrable_cexp_neg_I_mul_of_integrable (ξ : ℝ) {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * g x) := by
  refine hg.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]

/-- **Fourier multiplier symbol $-|\xi|^\alpha$ on $\mathbb{R}$**: for
$\alpha \in (0, 2) \setminus \{1\}$, $a < b$, $\xi \in \mathbb{R}$, and $f \in C^2(\mathbb{R})$
with $\mathrm{supp}(f) \subseteq (a, b)$, the two-sided Riesz operator satisfies
$\int_{\mathbb{R}} e^{-i\xi x} C_\alpha \bigl((D_{a^+}^{\lceil\alpha\rceil, \alpha} f)(x) +
(D_{b^-}^{\lceil\alpha\rceil, \alpha} f)(x)\bigr)\,\mathrm{d}x =
-|\xi|^\alpha \int_{\mathbb{R}} e^{-i\xi x} f(x)\,\mathrm{d}x$. -/
theorem fourierIntegral_riesz_twoSided
    {α a b ξ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (rieszConstant α •
          (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
            riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x)) =
      -((|ξ| ^ α : ℝ) : ℂ) * ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x := by
  have hint_L := integrable_riemannLiouvilleDerivOrder_of_support_subset_Ioo
    hα0 hα2 hα1 hab hf_cd hf_supp
  have hint_R := integrable_riemannLiouvilleDerivRightOrder_of_support_subset_Ioo
    hα0 hα2 hα1 hab hf_cd hf_supp
  rw [show (fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (rieszConstant α •
          (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
            riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x))) =
      fun x : ℝ ↦ ((rieszConstant α : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x) from
      funext fun x ↦ by rw [Complex.real_smul]; ring,
    integral_const_mul,
    integral_add (integrable_cexp_neg_I_mul_of_integrable ξ hint_L)
      (integrable_cexp_neg_I_mul_of_integrable ξ hint_R),
    fourierIntegral_riemannLiouvilleDerivOrder_of_support_subset_Ioo
      hα0 hα2 hα1 hab hf_cd hf_supp,
    fourierIntegral_riemannLiouvilleDerivRightOrder_of_support_subset_Ioo
      hα0 hα2 hα1 hab hf_cd hf_supp]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow hα0.ne']
  · have hcos_sum :
        Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2) +
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2) =
        ((2 * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) := by
      have hcos_eq : Real.cos (Real.pi * α * Real.sign ξ / 2) = Real.cos (Real.pi * α / 2) := by
        rcases lt_or_gt_of_ne hξ with hneg | hpos
        · rw [Real.sign_of_neg hneg, show Real.pi * α * (-1) / 2 = -(Real.pi * α / 2) by ring,
            Real.cos_neg]
        · rw [Real.sign_of_pos hpos, mul_one]
      rw [← hcos_eq, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
        show Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2 =
          ((Real.pi * α * Real.sign ξ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -Complex.I * (Real.pi : ℂ) * (α : ℂ) * (Real.sign ξ : ℂ) / 2 =
          -((Real.pi * α * Real.sign ξ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      field_simp
    have hlin : ∀ (e1 e2 I : ℂ),
        ((rieszConstant α : ℝ) : ℂ) * (e1 * ((|ξ| ^ α : ℝ) : ℂ) * I +
          e2 * ((|ξ| ^ α : ℝ) : ℂ) * I) =
        ((rieszConstant α : ℝ) : ℂ) * (e1 + e2) * ((|ξ| ^ α : ℝ) : ℂ) * I := fun _ _ _ ↦ by ring
    rw [hlin, hcos_sum, ← Complex.ofReal_mul,
      show (rieszConstant α * (2 * Real.cos (Real.pi * α / 2))) =
        2 * Real.cos (Real.pi * α / 2) * rieszConstant α by ring,
      two_mul_cos_mul_rieszConstant hα0 hα1 hα2, Complex.ofReal_neg, Complex.ofReal_one]; ring

/-- **Fourier transform of the interval-restricted Riesz fractional derivative**: for
$\alpha \in (0, 2) \setminus \{1\}$, $a < b$, $\xi \in \mathbb{R}$, and $f \in C^2(\mathbb{R})$
with $\mathrm{supp}(f) \subseteq (a, b)$,
$\int_{\mathbb{R}} e^{-i\xi x} (\mathcal{R}_{a, b}^\alpha f)(x)\,\mathrm{d}x =
-|\xi|^\alpha \widehat{f}(\xi) - C_\alpha \Bigl(
\int_b^\infty e^{-i\xi x} (D_{a^+}^{\lceil\alpha\rceil, \alpha} f)(x)\,\mathrm{d}x +
\int_{-\infty}^a e^{-i\xi x} (D_{b^-}^{\lceil\alpha\rceil, \alpha} f)(x)\,\mathrm{d}x\Bigr)$. -/
theorem fourierIntegral_rieszDeriv
    {α a b ξ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hab : a < b)
    {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (hf_supp : Function.support f ⊆ Ioo a b) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * rieszDeriv a b α f x =
      -((|ξ| ^ α : ℝ) : ℂ) * (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x) -
        ((rieszConstant α : ℝ) : ℂ) *
          ((∫ x in Set.Ioi b, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
              riemannLiouvilleDerivOrder (Nat.ceil α) α a f x) +
            (∫ x in Set.Iio a, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
              riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x)) := by
  have hint_L := integrable_riemannLiouvilleDerivOrder_of_support_subset_Ioo
    hα0 hα2 hα1 hab hf_cd hf_supp
  have hint_R := integrable_riemannLiouvilleDerivRightOrder_of_support_subset_Ioo
    hα0 hα2 hα1 hab hf_cd hf_supp
  let G : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
    (rieszConstant α • (riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
      riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x))
  have hG_int : Integrable G := by
    rw [show G = fun x : ℝ ↦ ((rieszConstant α : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivOrder (Nat.ceil α) α a f x +
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
            riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x) from
      funext fun x ↦ by dsimp only [G]; rw [Complex.real_smul]; ring]
    exact ((integrable_cexp_neg_I_mul_of_integrable ξ hint_L).add
      (integrable_cexp_neg_I_mul_of_integrable ξ hint_R)).const_mul _
  have hsplit_main : ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * rieszDeriv a b α f x =
      ∫ x in Ioo a b, G x := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx, rieszDeriv_apply_of_mem_Ioo hx]
    · rw [indicator_of_notMem hx, rieszDeriv_of_notMem_Ioo hx, mul_zero]
  have hG_split : (∫ x in Ioo a b, G x) + (∫ x in (Ioo a b)ᶜ, G x) =
      -((|ξ| ^ α : ℝ) : ℂ) * ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x := by
    rw [integral_add_compl measurableSet_Ioo hG_int]
    exact fourierIntegral_riesz_twoSided hα0 hα2 hα1 hab hf_cd hf_supp
  have hcompl : (Ioo a b)ᶜ = Iic a ∪ Ici b := by
    ext x; simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici]; constructor
    · intro h; by_cases hxa : x ≤ a
      · exact Or.inl hxa
      · exact Or.inr (le_of_not_gt fun hxb ↦ h ⟨lt_of_not_ge hxa, hxb⟩)
    · rintro (hxa | hxb) ⟨h1, h2⟩ <;> linarith
  rw [hsplit_main, eq_sub_of_add_eq hG_split, hcompl,
    setIntegral_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
      linarith [mem_Iic.mp h1, mem_Ici.mp h2]) measurableSet_Ici
      hG_int.integrableOn hG_int.integrableOn,
    integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi]
  have hIio : ∫ x in Iio a, G x = ((rieszConstant α : ℝ) : ℂ) * ∫ x in Iio a,
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    have hL0 : riemannLiouvilleDerivOrder (Nat.ceil α) α a f x = 0 := by
      rw [riemannLiouvilleDerivOrder_def, (show riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a f
        =ᶠ[𝓝 x] 0 from by filter_upwards [Iio_mem_nhds (mem_Iio.mp hx)] with y hy using
          riemannLiouvilleIntegral_of_le (mem_Iio.mp hy).le f).iteratedDeriv_eq _,
        iteratedDeriv_const_zero]
    dsimp only [G]; rw [hL0, zero_add, Complex.real_smul]; ring
  have hIoi : ∫ x in Ioi b, G x = ((rieszConstant α : ℝ) : ℂ) * ∫ x in Ioi b,
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
        riemannLiouvilleDerivOrder (Nat.ceil α) α a f x := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hR0 : riemannLiouvilleDerivRightOrder (Nat.ceil α) α b f x = 0 := by
      rw [riemannLiouvilleDerivRightOrder_def, (show riemannLiouvilleIntegralRight
        ((Nat.ceil α : ℝ) - α) b f =ᶠ[𝓝 x] 0 from by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with y hy using
            riemannLiouvilleIntegralRight_of_le (mem_Ioi.mp hy).le f).iteratedDeriv_eq _,
        iteratedDeriv_const_zero, smul_zero]
    dsimp only [G]; rw [hR0, add_zero, Complex.real_smul]; ring
  rw [hIio, hIoi]; ring

end FourierMultiplier

end MeasureTheory
