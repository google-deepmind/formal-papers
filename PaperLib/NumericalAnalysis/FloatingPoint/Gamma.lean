module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higham Gamma Bounds and Square-Root Perturbation Estimates

This module extends the floating-point rounding-error framework in
`PaperLib.NumericalAnalysis.FloatingPoint.Basic` with Higham's error constant
$\gamma_x = x u / (1 - x u)$, signed relative-error product predicates `IsThetaProd`,
Higham's Lemma 3.1 product bound, composition rules for $\gamma_x$, and exact square-root
perturbation identities and bounds following Pereira–Lotfi–Langou (2022) and Higham (2002).

## Main declarations

- `FloatingPoint.highamGamma`, `FloatingPoint.highamGamma_def`,
  `FloatingPoint.highamGamma_zero`, `FloatingPoint.highamGamma_nonneg`,
  `FloatingPoint.highamGamma_pos`, `FloatingPoint.highamGamma_mono`,
  `FloatingPoint.highamGamma_add_le`.
- `FloatingPoint.IsThetaProd`, `FloatingPoint.isThetaProd_def`,
  `FloatingPoint.isThetaProd_iff`, `FloatingPoint.isThetaProd_zero`,
  `FloatingPoint.isThetaProd_of_abs_le`, `FloatingPoint.isThetaProd_inv_of_abs_le`,
  `FloatingPoint.IsThetaProd.mul`, `FloatingPoint.IsThetaProd.div`,
  `FloatingPoint.IsThetaProd.inv`, `FloatingPoint.IsThetaProd.abs_le_highamGamma`
  (Higham Lemma 3.1).
- `FloatingPoint.sqrtGammaPlusAlpha`, `FloatingPoint.sqrtGammaPlusAlpha_mem_Ioo`,
  `FloatingPoint.sqrt_one_add_highamGamma`: exact identity
  $\sqrt{1 + \gamma_x} = 1 + \gamma_{\bar{\alpha}(x) x}$ with $\bar{\alpha}(x) \in (1/2, 1)$.
- `FloatingPoint.sqrtGammaMinusAlpha`, `FloatingPoint.sqrtGammaMinusAlpha_mem_Ioo`,
  `FloatingPoint.sqrt_one_sub_highamGamma`: exact identity
  $\sqrt{1 - \gamma_x} = 1 - \gamma_{\alpha(x) x}$ with $\alpha(x) \in (1/2, 1)$.
- `FloatingPoint.sqrtGammaPlusAlpha_le_sqrtGammaMinusAlpha`,
  `FloatingPoint.abs_sqrt_one_add_sub_one_le_highamGamma`,
  `FloatingPoint.abs_sqrt_one_add_sub_one_le_highamGamma_half_succ`,
  `FloatingPoint.abs_sqrt_one_add_sub_one_le_highamGamma_of_abs_le`: sharp and integer-index
  square-root rounding-error bounds for $\sqrt{1 + \theta_n}$.

## References

* Weslley da Silva Pereira, Ali Lotfi, Julien Langou, *Numerical analysis of Givens rotation*,
  arXiv:2211.04010 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Higham's gamma constant -/

section HighamGamma

/-- Higham's rounding-error accumulation constant `γ_x(u) = (x * u) / (1 - x * u)`. -/
@[expose] noncomputable def highamGamma (u x : ℝ) : ℝ := gammaReal x u

/-- Definitional expansion of `FloatingPoint.highamGamma`. -/
theorem highamGamma_def (u x : ℝ) : highamGamma u x = x * u / (1 - x * u) := by rfl

/-- `highamGamma u 0 = 0`. -/
@[simp, grind =] theorem highamGamma_zero (u : ℝ) : highamGamma u 0 = 0 := gammaReal_zero_left u

/-- `highamGamma 0 x = 0`. -/
@[simp, grind =] theorem highamGamma_zero_left (x : ℝ) : highamGamma 0 x = 0 :=
  gammaReal_zero_right x

/-- `highamGamma u x` is nonnegative whenever `0 ≤ x * u` and `x * u < 1`. -/
theorem highamGamma_nonneg {u x : ℝ} (h0 : 0 ≤ x * u) (h1 : x * u < 1) :
    0 ≤ highamGamma u x := by
  rw [highamGamma_def]
  exact div_nonneg h0 (by linarith)

/-- `highamGamma u x` is strictly positive whenever `0 < x * u` and `x * u < 1`. -/
theorem highamGamma_pos {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u < 1) :
    0 < highamGamma u x := by
  rw [highamGamma_def]
  exact div_pos h0 (by linarith)

/-- `highamGamma u x < 1` whenever `x * u < 1 / 2`. -/
theorem highamGamma_lt_one {u x : ℝ} (h1 : x * u < 1 / 2) :
    highamGamma u x < 1 := by
  rw [highamGamma_def, div_lt_one (by linarith)]
  linarith

/-- `highamGamma u x ≤ 1` whenever `x * u ≤ 1 / 2`. -/
theorem highamGamma_le_one {u x : ℝ} (h1 : x * u ≤ 1 / 2) :
    highamGamma u x ≤ 1 := by
  rw [highamGamma_def, div_le_one (by linarith)]
  linarith

/-- Identity `1 + highamGamma u x = 1 / (1 - x * u)` whenever `x * u ≠ 1`. -/
theorem one_add_highamGamma {u x : ℝ} (h1 : x * u ≠ 1) :
    1 + highamGamma u x = 1 / (1 - x * u) := one_add_gammaReal h1

/-- Identity `1 - highamGamma u x = (1 - 2 * x * u) / (1 - x * u)` whenever `x * u ≠ 1`. -/
theorem one_sub_highamGamma {u x : ℝ} (h1 : x * u ≠ 1) :
    1 - highamGamma u x = (1 - 2 * (x * u)) / (1 - x * u) := by
  rw [highamGamma_def]
  have hd : 1 - x * u ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp [hd]
  ring

/-- Monotonicity of `highamGamma u` in `x` on `(-∞, 1/u)` when `0 ≤ u`. -/
theorem highamGamma_mono {u x y : ℝ} (hu : 0 ≤ u) (hxy : x ≤ y) (hy : y * u < 1) :
    highamGamma u x ≤ highamGamma u y := by
  have hx : x * u < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxy hu) hy
  rw [highamGamma_def, highamGamma_def, div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul : x * u ≤ y * u := mul_le_mul_of_nonneg_right hxy hu
  nlinarith

/-- Strict monotonicity of `highamGamma u` in `x` when `0 < u`. -/
theorem highamGamma_strictMono {u x y : ℝ} (hu : 0 < u) (hxy : x < y) (hy : y * u < 1) :
    highamGamma u x < highamGamma u y := by
  have hmul : x * u < y * u := mul_lt_mul_of_pos_right hxy hu
  rw [highamGamma_def, highamGamma_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Higham's gamma composition inequality:
`highamGamma u x + highamGamma u y + highamGamma u x * highamGamma u y ≤ highamGamma u (x + y)`. -/
theorem highamGamma_add_le {u x y : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (x + y) * u < 1) :
    highamGamma u x + highamGamma u y + highamGamma u x * highamGamma u y ≤
      highamGamma u (x + y) := gammaReal_add_mul_le hx hy hu hxy

/-- Product form of Higham's gamma composition inequality:
`(1 + highamGamma u x) * (1 + highamGamma u y) ≤ 1 + highamGamma u (x + y)`. -/
theorem one_add_highamGamma_mul_le {u x y : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (x + y) * u < 1) :
    (1 + highamGamma u x) * (1 + highamGamma u y) ≤ 1 + highamGamma u (x + y) := by
  linarith [highamGamma_add_le hu hx hy hxy]

/-- Lower product form of Higham's gamma composition inequality:
`1 - highamGamma u (x + y) ≤ (1 - highamGamma u x) * (1 - highamGamma u y)`. -/
theorem one_sub_highamGamma_le_mul {u x y : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (x + y) * u < 1) :
    1 - highamGamma u (x + y) ≤ (1 - highamGamma u x) * (1 - highamGamma u y) := by
  have hxu : x * u < 1 := by nlinarith
  have hyu : y * u < 1 := by nlinarith
  have hgx : 0 ≤ highamGamma u x := highamGamma_nonneg (by positivity) hxu
  have hgy : 0 ≤ highamGamma u y := highamGamma_nonneg (by positivity) hyu
  have hadd := highamGamma_add_le hu hx hy hxy
  nlinarith

end HighamGamma

/-! ### Signed relative-error products and Higham Lemma 3.1 -/

section ThetaProd

/-- Higham's signed relative-error product predicate: `θ` is realized as
`1 + θ = ∏ i : Fin n, (1 + δ i) ^ (if ρ i then (1 : ℤ) else -1)` with `|δ i| ≤ u`
and `1 + δ i > 0` (automatic when `u < 1`). -/
def IsThetaProd (u : ℝ) (n : ℕ) (θ : ℝ) : Prop :=
  ∃ (δ : Fin n → ℝ) (ρ : Fin n → Bool),
    (∀ i, |δ i| ≤ u) ∧
      1 + θ = ∏ i : Fin n, if ρ i then 1 + δ i else (1 + δ i)⁻¹

/-- Definitional expansion of `FloatingPoint.IsThetaProd`. -/
theorem isThetaProd_def (u : ℝ) (n : ℕ) (θ : ℝ) :
    IsThetaProd u n θ =
      (∃ (δ : Fin n → ℝ) (ρ : Fin n → Bool),
        (∀ i, |δ i| ≤ u) ∧
          1 + θ = ∏ i : Fin n, if ρ i then 1 + δ i else (1 + δ i)⁻¹) := by rfl

/-- Characterization of `FloatingPoint.IsThetaProd`. -/
theorem isThetaProd_iff (u : ℝ) (n : ℕ) (θ : ℝ) :
    IsThetaProd u n θ ↔
      ∃ (δ : Fin n → ℝ) (ρ : Fin n → Bool),
        (∀ i, |δ i| ≤ u) ∧
          1 + θ = ∏ i : Fin n, if ρ i then 1 + δ i else (1 + δ i)⁻¹ := by rfl

/-- Zero error is a `0`-factor signed relative-error product. -/
theorem isThetaProd_zero (u : ℝ) : IsThetaProd u 0 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- A single relative error `|δ| ≤ u` satisfies `IsThetaProd u 1 δ`. -/
theorem isThetaProd_of_abs_le {u δ : ℝ} (hδ : |δ| ≤ u) : IsThetaProd u 1 δ :=
  ⟨fun _ ↦ δ, fun _ ↦ true, fun _ ↦ hδ, by simp⟩

/-- A single reciprocal relative error `(1 + δ)⁻¹ - 1` with `|δ| ≤ u` satisfies
`IsThetaProd u 1 ((1 + δ)⁻¹ - 1)`. -/
theorem isThetaProd_inv_of_abs_le {u δ : ℝ} (hδ : |δ| ≤ u) :
    IsThetaProd u 1 ((1 + δ)⁻¹ - 1) :=
  ⟨fun _ ↦ δ, fun _ ↦ false, fun _ ↦ hδ, by simp⟩

/-- Monotonicity of `IsThetaProd` in the operation count when `0 ≤ u`. -/
theorem IsThetaProd.mono {u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) {θ : ℝ}
    (h : IsThetaProd u m θ) : IsThetaProd u n θ := by
  rcases h with ⟨δ, ρ, hδ, heq⟩
  refine ⟨fun i ↦ if hi : i.val < m then δ ⟨i.val, hi⟩ else 0,
    fun i ↦ if hi : i.val < m then ρ ⟨i.val, hi⟩ else true, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hδ ⟨i.val, hi⟩
    · simpa using hu
  · rw [heq]
    have hsplit : ∏ i : Fin n, (if (if hi : i.val < m then ρ ⟨i.val, hi⟩ else true) then
        1 + (if hi : i.val < m then δ ⟨i.val, hi⟩ else 0)
      else (1 + (if hi : i.val < m then δ ⟨i.val, hi⟩ else 0))⁻¹) =
        ∏ i : Fin m, if ρ i then 1 + δ i else (1 + δ i)⁻¹ := by
      have hcast : ∀ i : Fin n,
          (if (if hi : i.val < m then ρ ⟨i.val, hi⟩ else true) then
            1 + (if hi : i.val < m then δ ⟨i.val, hi⟩ else 0)
          else (1 + (if hi : i.val < m then δ ⟨i.val, hi⟩ else 0))⁻¹) =
          if hi : i.val < m then
            (if ρ ⟨i.val, hi⟩ then 1 + δ ⟨i.val, hi⟩ else (1 + δ ⟨i.val, hi⟩)⁻¹)
          else 1 := by
        intro i
        split_ifs <;> simp
      simp_rw [hcast]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < m)]
      have h2 : ∏ x ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < m),
          (if hi : x.val < m then
            (if ρ ⟨x.val, hi⟩ then 1 + δ ⟨x.val, hi⟩ else (1 + δ ⟨x.val, hi⟩)⁻¹)
          else 1) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hnot : ¬x.val < m := (Finset.mem_filter.mp hx).2
        simp [hnot]
      rw [h2, mul_one]
      refine Finset.prod_bij (fun (i : Fin n) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.mk.injEq] using h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          j.isLt⟩,
          rfl⟩)
        (fun i hi ↦ ?_)
      have hlt : i.val < m := (Finset.mem_filter.mp hi).2
      simp [hlt]
    exact hsplit.symm

/-- Inversion closure of `IsThetaProd`: `(1 + θ)⁻¹ = 1 + ((1 + θ)⁻¹ - 1)` is again an `n`-factor
signed relative-error product. -/
theorem IsThetaProd.inv {u : ℝ} {n : ℕ} {θ : ℝ} (h : IsThetaProd u n θ) :
    IsThetaProd u n ((1 + θ)⁻¹ - 1) := by
  rcases h with ⟨δ, ρ, hδ, heq⟩
  refine ⟨δ, fun i ↦ !(ρ i), hδ, ?_⟩
  rw [add_sub_cancel, heq, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hρ : ρ i <;> simp [hρ]

/-- Product closure of `IsThetaProd`: `(1 + θ₁) * (1 + θ₂) = 1 + (θ₁ + θ₂ + θ₁ * θ₂)` is an
`(m + n)`-factor signed relative-error product. -/
theorem IsThetaProd.mul {u : ℝ} {m n : ℕ} {θ₁ θ₂ : ℝ}
    (h₁ : IsThetaProd u m θ₁) (h₂ : IsThetaProd u n θ₂) :
    IsThetaProd u (m + n) ((1 + θ₁) * (1 + θ₂) - 1) := by
  rcases h₁ with ⟨δ₁, ρ₁, hδ₁, heq₁⟩
  rcases h₂ with ⟨δ₂, ρ₂, hδ₂, heq₂⟩
  refine ⟨Fin.append δ₁ δ₂, Fin.append ρ₁ ρ₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [Fin.append_left] using hδ₁ j
    · simpa [Fin.append_right] using hδ₂ j
  · rw [add_sub_cancel, heq₁, heq₂, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.append_right]

/-- Quotient closure of `IsThetaProd`: `(1 + θ₁) / (1 + θ₂)` is an `(m + n)`-factor
signed relative-error product. -/
theorem IsThetaProd.div {u : ℝ} {m n : ℕ} {θ₁ θ₂ : ℝ}
    (h₁ : IsThetaProd u m θ₁) (h₂ : IsThetaProd u n θ₂) :
    IsThetaProd u (m + n) ((1 + θ₁) / (1 + θ₂) - 1) := by
  have h := h₁.mul h₂.inv
  simpa [div_eq_mul_inv] using h

/-- Positivity of `1 + θ` whenever `IsThetaProd u n θ` and `u < 1`. -/
theorem IsThetaProd.one_add_pos {u : ℝ} (hu : u < 1) {n : ℕ} {θ : ℝ}
    (h : IsThetaProd u n θ) : 0 < 1 + θ := by
  rcases h with ⟨δ, ρ, hδ, heq⟩
  rw [heq]
  refine Finset.prod_pos fun i _ ↦ ?_
  have h1 : 0 < 1 + δ i := by linarith [(abs_le.mp (hδ i)).1]
  cases ρ i
  · exact inv_pos.mpr h1
  · exact h1

/-- **Higham's Lemma 3.1**: if `1 + θ = ∏_{i=1}^n (1 + δ_i)^{±1}` with `|δ_i| ≤ u`, `0 ≤ u`, and
`n * u < 1`, then `|θ| ≤ γ_n(u) = n * u / (1 - n * u)`. -/
theorem IsThetaProd.abs_le_highamGamma {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hnu : (n : ℝ) * u < 1)
    {θ : ℝ} (h : IsThetaProd u n θ) :
    |θ| ≤ highamGamma u n := by
  rcases h with ⟨δ, ρ, hδ, heq⟩
  have hθ : θ = ∏ i : Fin n, (if ρ i then 1 + δ i else (1 + δ i)⁻¹) - 1 := by linarith
  rw [hθ, highamGamma, ← gammaConst_eq_gammaReal]
  simpa using abs_prod_one_add_signed_sub_one_le_gammaConst Finset.univ δ ρ hu
    (by simpa using hnu) (fun i _ ↦ hδ i)

/-- For any `u > 0`, there exists a nonzero single-factor signed relative-error product. -/
theorem exists_isThetaProd_ne_zero {u : ℝ} (hu : 0 < u) :
    ∃ θ : ℝ, θ ≠ 0 ∧ IsThetaProd u 1 θ :=
  ⟨u, hu.ne', isThetaProd_of_abs_le (by rw [abs_of_pos hu])⟩

end ThetaProd

/-! ### Square-root estimates for `1 ± γ_x` and `1 + θ_n` -/

section SqrtGamma

/-- Exact scaling factor `bar_α(x) = (1 - √(1 - x u)) / (x u)` in the identity
`√(1 + γ_x) = 1 + γ_{bar_α x}`. -/
noncomputable def sqrtGammaPlusAlpha (u x : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - x * u)) / (x * u)

/-- Definitional expansion of `FloatingPoint.sqrtGammaPlusAlpha`. -/
theorem sqrtGammaPlusAlpha_def (u x : ℝ) :
    sqrtGammaPlusAlpha u x = (1 - Real.sqrt (1 - x * u)) / (x * u) := by rfl

/-- Exact scaling factor `α(x) = (1 - √(1 - x u (3 - 2 x u))) / (x u (3 - 2 x u))` in the identity
`√(1 - γ_x) = 1 - γ_{α x}`. -/
noncomputable def sqrtGammaMinusAlpha (u x : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - x * u * (3 - 2 * (x * u)))) / (x * u * (3 - 2 * (x * u)))

/-- Definitional expansion of `FloatingPoint.sqrtGammaMinusAlpha`. -/
theorem sqrtGammaMinusAlpha_def (u x : ℝ) :
    sqrtGammaMinusAlpha u x =
      (1 - Real.sqrt (1 - x * u * (3 - 2 * (x * u)))) / (x * u * (3 - 2 * (x * u))) := by rfl

/-- Rationalized formula `sqrtGammaPlusAlpha u x = 1 / (1 + √(1 - x u))` for `0 < x u < 1`. -/
theorem sqrtGammaPlusAlpha_eq_inv {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u < 1) :
    sqrtGammaPlusAlpha u x = 1 / (1 + Real.sqrt (1 - x * u)) := by
  rw [sqrtGammaPlusAlpha_def]
  have hsq : Real.sqrt (1 - x * u) ^ 2 = 1 - x * u := Real.sq_sqrt (by linarith)
  have hpos : 0 < 1 + Real.sqrt (1 - x * u) := by positivity
  rw [div_eq_div_iff h0.ne' hpos.ne']
  nlinarith

/-- Bounds `1 / 2 < sqrtGammaPlusAlpha u x < 1` for `0 < x * u < 1`. -/
theorem sqrtGammaPlusAlpha_mem_Ioo {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u < 1) :
    1 / 2 < sqrtGammaPlusAlpha u x ∧ sqrtGammaPlusAlpha u x < 1 := by
  rw [sqrtGammaPlusAlpha_eq_inv h0 h1]
  have hs0 : 0 < Real.sqrt (1 - x * u) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : Real.sqrt (1 - x * u) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- **Exact square-root identity for `1 + γ_x`**: for `0 < x * u < 1`,
`√(1 + γ_x(u)) = 1 + γ_{bar_α(x) * x}(u)`. -/
theorem sqrt_one_add_highamGamma {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u < 1) :
    Real.sqrt (1 + highamGamma u x) = 1 + highamGamma u (sqrtGammaPlusAlpha u x * x) := by
  have hα := sqrtGammaPlusAlpha_mem_Ioo h0 h1
  set y : ℝ := sqrtGammaPlusAlpha u x * x
  have hyu : y * u = 1 - Real.sqrt (1 - x * u) := by
    have : y * u = sqrtGammaPlusAlpha u x * (x * u) := by ring
    rw [this, sqrtGammaPlusAlpha_def, div_mul_cancel₀ _ h0.ne']
  have hyu_lt : y * u < 1 := by
    rw [hyu]
    linarith [Real.sqrt_pos.mpr (show 0 < 1 - x * u by linarith)]
  have hyu_pos : 0 < y * u := by
    rw [hyu]
    have : Real.sqrt (1 - x * u) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    linarith
  have h1y_nonneg : 0 ≤ 1 + highamGamma u y := by
    linarith [highamGamma_nonneg hyu_pos.le hyu_lt]
  have h1x_nonneg : 0 ≤ 1 + highamGamma u x := by
    linarith [highamGamma_nonneg h0.le h1]
  have hsq : (1 + highamGamma u y) ^ 2 = 1 + highamGamma u x := by
    rw [one_add_highamGamma hyu_lt.ne, one_add_highamGamma h1.ne, hyu]
    have hsub : 1 - (1 - Real.sqrt (1 - x * u)) = Real.sqrt (1 - x * u) := by ring
    rw [hsub, div_pow, one_pow, Real.sq_sqrt (by linarith)]
  rw [← hsq, Real.sqrt_sq h1y_nonneg]

/-- Auxiliary factorization `1 - w * (3 - 2 * w) = (1 - w) * (1 - 2 * w)`. -/
private lemma one_sub_three_sub_two_eq (w : ℝ) :
    1 - w * (3 - 2 * w) = (1 - w) * (1 - 2 * w) := by ring

/-- Rationalized formula `sqrtGammaMinusAlpha u x = 1 / (1 + √((1 - x u)(1 - 2 x u)))`
for `0 < x * u ≤ 1 / 2`. -/
theorem sqrtGammaMinusAlpha_eq_inv {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u ≤ 1 / 2) :
    sqrtGammaMinusAlpha u x = 1 / (1 + Real.sqrt (1 - x * u * (3 - 2 * (x * u)))) := by
  rw [sqrtGammaMinusAlpha_def]
  set w : ℝ := x * u
  have hw3 : 0 < w * (3 - 2 * w) := by nlinarith
  have hrad : 0 ≤ 1 - w * (3 - 2 * w) := by
    rw [one_sub_three_sub_two_eq]; nlinarith
  have hsq : Real.sqrt (1 - w * (3 - 2 * w)) ^ 2 = 1 - w * (3 - 2 * w) := Real.sq_sqrt hrad
  have hpos : 0 < 1 + Real.sqrt (1 - w * (3 - 2 * w)) := by positivity
  rw [div_eq_div_iff hw3.ne' hpos.ne']
  nlinarith

/-- Bounds `1 / 2 < sqrtGammaMinusAlpha u x < 1` for `0 < x * u < 1 / 2`. -/
theorem sqrtGammaMinusAlpha_mem_Ioo {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u < 1 / 2) :
    1 / 2 < sqrtGammaMinusAlpha u x ∧ sqrtGammaMinusAlpha u x < 1 := by
  rw [sqrtGammaMinusAlpha_eq_inv h0 h1.le]
  have hrad_pos : 0 < 1 - x * u * (3 - 2 * (x * u)) := by
    rw [one_sub_three_sub_two_eq]; nlinarith
  have hrad_lt : 1 - x * u * (3 - 2 * (x * u)) < 1 := by nlinarith
  have hs0 : 0 < Real.sqrt (1 - x * u * (3 - 2 * (x * u))) := Real.sqrt_pos.mpr hrad_pos
  have hs1 : Real.sqrt (1 - x * u * (3 - 2 * (x * u))) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hrad_lt
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- Boundary value: at `x * u = 1 / 2`, `sqrtGammaMinusAlpha u x = 1`. -/
theorem sqrtGammaMinusAlpha_eq_one_of_eq_half {u x : ℝ} (h : x * u = 1 / 2) :
    sqrtGammaMinusAlpha u x = 1 := by
  rw [sqrtGammaMinusAlpha_def, h]
  norm_num

/-- **Exact square-root identity for `1 - γ_x`**: for `0 < x * u ≤ 1 / 2`,
`√(1 - γ_x(u)) = 1 - γ_{α(x) * x}(u)`. -/
theorem sqrt_one_sub_highamGamma {u x : ℝ} (h0 : 0 < x * u) (h1 : x * u ≤ 1 / 2) :
    Real.sqrt (1 - highamGamma u x) = 1 - highamGamma u (sqrtGammaMinusAlpha u x * x) := by
  set w : ℝ := x * u
  set y : ℝ := sqrtGammaMinusAlpha u x * x
  have hrad : 0 ≤ 1 - w * (3 - 2 * w) := by
    rw [one_sub_three_sub_two_eq]; nlinarith
  have hα_pos : 0 < sqrtGammaMinusAlpha u x := by
    rw [sqrtGammaMinusAlpha_eq_inv h0 h1]; positivity
  have hα_le : sqrtGammaMinusAlpha u x ≤ 1 := by
    rw [sqrtGammaMinusAlpha_eq_inv h0 h1, div_le_one (by positivity)]
    linarith [Real.sqrt_nonneg (1 - w * (3 - 2 * w))]
  have hyu_le_half : y * u ≤ 1 / 2 := by
    have : y * u = sqrtGammaMinusAlpha u x * w := by ring
    rw [this]; nlinarith
  have hyu_lt : y * u < 1 := by linarith
  have h1y_nonneg : 0 ≤ 1 - highamGamma u y := by
    linarith [highamGamma_le_one hyu_le_half]
  have hw3_ne : w * (3 - 2 * w) ≠ 0 := by nlinarith
  have hquad : 2 * (y * u) - w - (y * u) ^ 2 * (3 - 2 * w) = 0 := by
    have hyu_eq : y * u = (1 - Real.sqrt (1 - w * (3 - 2 * w))) / (3 - 2 * w) := by
      have hmul : y * u = sqrtGammaMinusAlpha u x * w := by ring
      have h32 : 3 - 2 * w ≠ 0 := by linarith
      rw [hmul, sqrtGammaMinusAlpha_def]
      change (1 - Real.sqrt (1 - w * (3 - 2 * w))) / (w * (3 - 2 * w)) * w =
        (1 - Real.sqrt (1 - w * (3 - 2 * w))) / (3 - 2 * w)
      field_simp [h0.ne', h32]
    have h32 : 3 - 2 * w ≠ 0 := by linarith
    have hsq : Real.sqrt (1 - w * (3 - 2 * w)) ^ 2 = 1 - w * (3 - 2 * w) := Real.sq_sqrt hrad
    rw [hyu_eq]
    field_simp [h32]
    nlinarith
  have hsq : (1 - highamGamma u y) ^ 2 = 1 - highamGamma u x := by
    have hdy : 1 - y * u ≠ 0 := by linarith
    have hdx : 1 - w ≠ 0 := by linarith
    rw [highamGamma_def, highamGamma_def]
    change (1 - y * u / (1 - y * u)) ^ 2 = 1 - w / (1 - w)
    field_simp [hdy, hdx]
    nlinarith
  rw [← hsq, Real.sqrt_sq h1y_nonneg]

/-- Comparison `bar_α(x) ≤ α(x)` for `0 < x * u ≤ 1 / 2`. -/
theorem sqrtGammaPlusAlpha_le_sqrtGammaMinusAlpha {u x : ℝ} (h0 : 0 < x * u)
    (h1 : x * u ≤ 1 / 2) :
    sqrtGammaPlusAlpha u x ≤ sqrtGammaMinusAlpha u x := by
  have h1' : x * u < 1 := by linarith
  rw [sqrtGammaPlusAlpha_eq_inv h0 h1', sqrtGammaMinusAlpha_eq_inv h0 h1]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : 1 - x * u * (3 - 2 * (x * u)) ≤ 1 - x * u := by nlinarith
  linarith [Real.sqrt_le_sqrt hle]

/-- **Sharp square-root rounding-error bound**: if `0 < u`, `n * u ≤ 1 / 2`, `n > 0`, and
`1 + θ = √(1 + θ_n)` with `IsThetaProd u n θ_n`, then `|θ| ≤ γ_{α(n) * n}(u)` (and if `n = 0` or
`u = 0`, `θ = 0`). -/
theorem abs_sqrt_one_add_sub_one_le_highamGamma {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (hnu : (n : ℝ) * u ≤ 1 / 2) {θ θn : ℝ} (hθn : IsThetaProd u n θn)
    (hθ : 1 + θ = Real.sqrt (1 + θn)) :
    |θ| ≤ highamGamma u (sqrtGammaMinusAlpha u n * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 < (n : ℝ) * u := mul_pos hn_pos hu
  have h1 : (n : ℝ) * u < 1 := by linarith
  have hbound : |θn| ≤ highamGamma u n := hθn.abs_le_highamGamma hu.le h1
  have habs := abs_le.mp hbound
  have hlo : Real.sqrt (1 - highamGamma u n) ≤ 1 + θ := by
    rw [hθ]; exact Real.sqrt_le_sqrt (by linarith)
  have hhi : 1 + θ ≤ Real.sqrt (1 + highamGamma u n) := by
    rw [hθ]; exact Real.sqrt_le_sqrt (by linarith)
  rw [sqrt_one_sub_highamGamma h0 hnu] at hlo
  rw [sqrt_one_add_highamGamma h0 h1] at hhi
  have hα_le := sqrtGammaPlusAlpha_le_sqrtGammaMinusAlpha h0 hnu
  have hα_le_one : sqrtGammaMinusAlpha u n ≤ 1 := by
    rw [sqrtGammaMinusAlpha_eq_inv h0 hnu, div_le_one (by positivity)]
    linarith [Real.sqrt_nonneg (1 - (n : ℝ) * u * (3 - 2 * ((n : ℝ) * u)))]
  have hmono : highamGamma u (sqrtGammaPlusAlpha u n * n) ≤
      highamGamma u (sqrtGammaMinusAlpha u n * n) := by
    refine highamGamma_mono hu.le (mul_le_mul_of_nonneg_right hα_le hn_pos.le) ?_
    nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Polynomial criterion characterizing `α(x) * x ≤ k` for real `k`:
if `0 < u`, `0 < x * u ≤ 1 / 2`, and `(3 - 2 x u) * k^2 * u ≤ 2 k - x`, then
`α(x) * x ≤ k`. -/
theorem sqrtGammaMinusAlpha_mul_le_of_quad {u x k : ℝ} (hu : 0 < u) (h0 : 0 < x * u)
    (h1 : x * u ≤ 1 / 2)
    (hquad : (3 - 2 * (x * u)) * k ^ 2 * u ≤ 2 * k - x) :
    sqrtGammaMinusAlpha u x * x ≤ k := by
  have hx : 0 < x := pos_of_mul_pos_left h0 hu.le
  have h32 : 0 < 3 - 2 * (x * u) := by linarith
  have hdisc : 0 ≤ 1 - x * u * (3 - 2 * (x * u)) := by
    rw [one_sub_three_sub_two_eq]; nlinarith
  have hgoal : 1 - Real.sqrt (1 - x * u * (3 - 2 * (x * u))) ≤
      k * u * (3 - 2 * (x * u)) := by
    by_cases hneg : 1 - k * u * (3 - 2 * (x * u)) ≤ 0
    · linarith [Real.sqrt_nonneg (1 - x * u * (3 - 2 * (x * u)))]
    · push Not at hneg
      have hsq : (1 - k * u * (3 - 2 * (x * u))) ^ 2 ≤
          1 - x * u * (3 - 2 * (x * u)) := by
        have hmul : (3 - 2 * (x * u)) * k ^ 2 * u ^ 2 ≤ (2 * k - x) * u := by
          have := mul_le_mul_of_nonneg_right hquad hu.le
          linarith
        nlinarith
      have hle := Real.le_sqrt_of_sq_le hsq
      linarith
  rw [sqrtGammaMinusAlpha_def]
  have hmul_eq : (1 - Real.sqrt (1 - x * u * (3 - 2 * (x * u)))) /
      (x * u * (3 - 2 * (x * u))) * x =
      (1 - Real.sqrt (1 - x * u * (3 - 2 * (x * u)))) / (u * (3 - 2 * (x * u))) := by
    field_simp [hx.ne', hu.ne', h32.ne']
  rw [hmul_eq, div_le_iff₀ (mul_pos hu h32)]
  linarith

/-- **Integer-index square-root rounding-error bound**: let `k = n / 2 + 1`. If `0 ≤ u`,
`n * u ≤ 1 / 2`, `k * u < 1`, and
`(3 - 2 * n * u) * (k : ℝ)^2 * u ≤ 2 + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ)` (equivalently
`≤ 2 * k - n`), then for every `1 + θ = √(1 + θ_n)` with `IsThetaProd u n θ_n`, we have
`|θ| ≤ γ_{⌊n/2⌋ + 1}(u)`. -/
theorem abs_sqrt_one_add_sub_one_le_highamGamma_half_succ {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hku : ((n / 2 + 1 : ℕ) : ℝ) * u < 1)
    (hcond : (3 - 2 * (n : ℝ) * u) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
      (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ))
    {θ θn : ℝ} (hθn : IsThetaProd u n θn) (hθ : 1 + θ = Real.sqrt (1 + θn)) :
    |θ| ≤ highamGamma u (n / 2 + 1 : ℕ) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rcases hθn with ⟨δ, ρ, hδ, heq⟩
    have hδ0 : ∀ i, δ i = 0 := fun i ↦ abs_nonpos_iff.mp (hδ i)
    have hθn0 : 1 + θn = 1 := by
      rw [heq]; refine Finset.prod_eq_one fun i _ ↦ ?_
      cases ρ i <;> simp [hδ0 i]
    rw [hθn0, Real.sqrt_one] at hθ
    have hθ0 : θ = 0 := by linarith
    simp [hθ0]
  · cases n with
    | zero =>
      rcases hθn with ⟨_, _, _, heq⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at heq
      rw [heq, Real.sqrt_one] at hθ
      have hθ0 : θ = 0 := by linarith
      rw [hθ0, abs_zero]
      exact highamGamma_nonneg (by positivity) (by simpa using hku)
    | succ m =>
      set n := m + 1
      have hn_pos : 0 < n := Nat.succ_pos m
      have h0 : 0 < (n : ℝ) * u := mul_pos (Nat.cast_pos.mpr hn_pos) hu_pos
      have h2k : (2 : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) - (n : ℝ) =
          (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ) := by
        have hnat : (n / 2 : ℕ) + (n + 1) / 2 = n := by omega
        have hcast : ((n / 2 : ℕ) : ℝ) + (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hnat
        push_cast
        linarith
      have hquad : (3 - 2 * ((n : ℝ) * u)) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
          2 * ((n / 2 + 1 : ℕ) : ℝ) - (n : ℝ) := by
        linarith
      have hα_le := sqrtGammaMinusAlpha_mul_le_of_quad hu_pos h0 hnu hquad
      have hsharp := abs_sqrt_one_add_sub_one_le_highamGamma hu_pos hn_pos hnu hθn hθ
      exact le_trans hsharp (highamGamma_mono hu_pos.le hα_le hku)

/-- Alternative form of the integer-index square-root rounding-error bound for any `|θn| ≤ γ_n(u)`
(not only products `IsThetaProd`), yielding `|√(1 + θn) - 1| ≤ γ_{⌊n/2⌋ + 1}(u)`. -/
theorem abs_sqrt_one_add_sub_one_le_highamGamma_of_abs_le {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hku : ((n / 2 + 1 : ℕ) : ℝ) * u < 1)
    (hcond : (3 - 2 * (n : ℝ) * u) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
      (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ))
    {θn : ℝ} (hθn : |θn| ≤ highamGamma u n) :
    |Real.sqrt (1 + θn) - 1| ≤ highamGamma u (n / 2 + 1 : ℕ) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [highamGamma_zero_left] at hθn ⊢
    have h0 : θn = 0 := abs_nonpos_iff.mp hθn
    simp [h0]
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, highamGamma_zero] at hθn
      have h0 : θn = 0 := abs_nonpos_iff.mp hθn
      simp only [h0, add_zero, Real.sqrt_one, sub_self, abs_zero]
      exact highamGamma_nonneg (by positivity) (by simpa using hku)
    | succ m =>
      set n := m + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h0 : 0 < (n : ℝ) * u := mul_pos hn_pos hu_pos
      have h1 : (n : ℝ) * u < 1 := by linarith
      have habs := abs_le.mp hθn
      have hlo : Real.sqrt (1 - highamGamma u n) ≤ Real.sqrt (1 + θn) :=
        Real.sqrt_le_sqrt (by linarith)
      have hhi : Real.sqrt (1 + θn) ≤ Real.sqrt (1 + highamGamma u n) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [sqrt_one_sub_highamGamma h0 hnu] at hlo
      rw [sqrt_one_add_highamGamma h0 h1] at hhi
      have hα_le_minus := sqrtGammaPlusAlpha_le_sqrtGammaMinusAlpha h0 hnu
      have h2k : (2 : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) - (n : ℝ) =
          (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ) := by
        have hnat : (n / 2 : ℕ) + (n + 1) / 2 = n := by omega
        have hcast : ((n / 2 : ℕ) : ℝ) + (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hnat
        push_cast; linarith
      have hquad : (3 - 2 * ((n : ℝ) * u)) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
          2 * ((n / 2 + 1 : ℕ) : ℝ) - (n : ℝ) := by linarith
      have hα_le := sqrtGammaMinusAlpha_mul_le_of_quad hu_pos h0 hnu hquad
      have hmono1 : highamGamma u (sqrtGammaPlusAlpha u n * n) ≤
          highamGamma u (n / 2 + 1 : ℕ) :=
        highamGamma_mono hu_pos.le
          (le_trans (mul_le_mul_of_nonneg_right hα_le_minus hn_pos.le) hα_le) hku
      have hmono2 : highamGamma u (sqrtGammaMinusAlpha u n * n) ≤
          highamGamma u (n / 2 + 1 : ℕ) :=
        highamGamma_mono hu_pos.le hα_le hku
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

end SqrtGamma

end FloatingPoint
