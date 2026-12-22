/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DiscreteHardySpace.Basic
public import PaperLib.Analysis.DiscreteHarmonic.Maximal

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Discrete Riesz Potentials and Fractional Maximal Operators on `ℤ^n`

Foundational infrastructure (under standard Lean axioms) for discrete fractional integration on
the integer lattice `ℤ^n` (`Fin n → ℤ`):

1. **Discrete Riesz kernel and potential `I_α`**: kernel `MeasureTheory.discreteRieszKernel`,
   extended potential `MeasureTheory.discreteRieszPotentialENorm`, conditional `ℂ`-valued series
   `MeasureTheory.discreteRieszPotential`, algebraic API, Hölder summability on `ℓ^p(ℤ^n)` for
   `1 < p < n / α`, and termwise convergence from `ℓ^p(ℤ^n)` approximations
   (`MeasureTheory.discreteRieszPotential_tsum_of_tendsto_eLpNorm`).
2. **Discrete fractional maximal operator `M_α`**: extended and real-valued operators
   `MeasureTheory.discreteFractionalMaximalENorm` and `MeasureTheory.discreteFractionalMaximal`,
   order-`0` identification with `discreteCubeMaximalENorm`, Hedberg-type pointwise domination by
   the Hardy–Littlewood maximal operator
   (`MeasureTheory.discreteFractionalMaximalENorm_le_cubeMaximal`), and `ℓ^p(ℤ^n) → ℓ^q(ℤ^n)`
   boundedness (`MeasureTheory.discreteFractionalMaximal_lp_lq_bound`,
   `MeasureTheory.eLpNorm_discreteFractionalMaximal_le`).
3. **1D unit Riesz operator `J_γ` on `ℤ`**: kernel `MeasureTheory.discreteUnitRieszKernel`,
   operator `MeasureTheory.discreteUnitRieszOpENorm`, and `ℓ^p(ℤ) → ℓ^q(ℤ)` boundedness
   (`MeasureTheory.discreteUnitRieszOp_lp_lq_bound`) proved via step-function embedding into `ℝ`
   and the continuous Hardy–Littlewood–Sobolev inequality
   (`TauCeti.exists_eLpNorm_rieszPotential_le`).
4. **Main `ℓ^p(ℤ^n) → ℓ^q(ℤ^n)` discrete Riesz potential theorem**: pointwise coordinate-product
   domination (`MeasureTheory.discreteRieszKernel_le_prod_discreteUnitRieszKernel`), tensor-product
   iteration via Minkowski's integral inequality (`TauCeti.lintegral_Lp_lintegral_le`), and strong
   `(p, q)` boundedness (`MeasureTheory.discreteRieszPotential_lp_lq_bound`,
   `MeasureTheory.eLpNorm_discreteRieszPotential_le`), together with endpoint sharpness witnesses.

## Main declarations

* `MeasureTheory.discreteRieszKernel`, `MeasureTheory.discreteRieszKernel_def`,
  `MeasureTheory.discreteRieszKernel_zero`, `MeasureTheory.discreteRieszKernel_neg`,
  `MeasureTheory.discreteRieszKernel_nonneg`.
* `MeasureTheory.discreteRieszPotentialENorm`, `MeasureTheory.discreteRieszPotentialENorm_def`,
  `MeasureTheory.discreteRieszPotentialENorm_single`, `MeasureTheory.discreteRieszPotential`,
  `MeasureTheory.discreteRieszPotential_def`, `MeasureTheory.enorm_discreteRieszPotential_le`,
  `MeasureTheory.discreteRieszPotential_add`, `MeasureTheory.discreteRieszPotential_single_apply`,
  `MeasureTheory.discreteRieszPotential_lp_abs_summable`,
  `MeasureTheory.discreteRieszPotential_summable`,
  `MeasureTheory.discreteRieszPotential_tsum_of_tendsto_eLpNorm`.
* `MeasureTheory.discreteFractionalMaximalENorm`, `MeasureTheory.discreteFractionalMaximal`,
  `MeasureTheory.discreteFractionalMaximal_nonneg`,
  `MeasureTheory.discreteFractionalMaximalENorm_zero_order`,
  `MeasureTheory.discreteFractionalMaximal_single`,
  `MeasureTheory.discreteFractionalMaximalENorm_le_cubeMaximal`,
  `MeasureTheory.discreteFractionalMaximal_lp_lq_bound`,
  `MeasureTheory.eLpNorm_discreteFractionalMaximal_le`.
* `MeasureTheory.discreteUnitRieszKernel`, `MeasureTheory.discreteUnitRieszOpENorm`,
  `MeasureTheory.discreteUnitRieszOp_lp_lq_bound`.
* `MeasureTheory.discreteRieszKernel_le_prod_discreteUnitRieszKernel`,
  `MeasureTheory.discreteRieszPotential_lp_lq_bound`,
  `MeasureTheory.eLpNorm_discreteRieszPotential_le`,
  `MeasureTheory.not_eLpNorm_discreteRieszPotentialENorm_single_one_lt_top`,
  `MeasureTheory.discreteFractionalMaximalENorm_gt_dim_single`.

## References

* Pablo Rocha, *A note about the discrete Riesz potential on $\mathbb{Z}^n$*, arXiv:2407.15262
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Discrete Riesz Kernel and Potential `I_α` on `ℤ^n` -/

section DiscreteRieszPotential

/-- Discrete Riesz kernel of order `α` on `ℤ^n`: `|k|^{α - n}` for `k ≠ 0` and `0` at `k = 0`. -/
noncomputable def discreteRieszKernel (n : ℕ) (α : ℝ) (k : Fin n → ℤ) : ℝ :=
  if k = 0 then 0 else latticeNorm k ^ (α - (n : ℝ))

/-- Unfolding formula for `discreteRieszKernel`. -/
theorem discreteRieszKernel_def (n : ℕ) (α : ℝ) (k : Fin n → ℤ) :
    discreteRieszKernel n α k = if k = 0 then 0 else latticeNorm k ^ (α - (n : ℝ)) := rfl

@[simp]
theorem discreteRieszKernel_zero (n : ℕ) (α : ℝ) : discreteRieszKernel n α 0 = 0 := by
  simp [discreteRieszKernel_def]

@[simp]
theorem discreteRieszKernel_neg (n : ℕ) (α : ℝ) (k : Fin n → ℤ) :
    discreteRieszKernel n α (-k) = discreteRieszKernel n α k := by
  simp [discreteRieszKernel_def, neg_eq_zero]

/-- Nonnegativity of `discreteRieszKernel` for all `n : ℕ`, `α : ℝ`, and `k : Fin n → ℤ`. -/
theorem discreteRieszKernel_nonneg (n : ℕ) (α : ℝ) (k : Fin n → ℤ) :
    0 ≤ discreteRieszKernel n α k := by
  rw [discreteRieszKernel_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (latticeNorm_nonneg k) _

/-- Extended `ℝ≥0∞`-valued discrete Riesz potential of order `α` on `ℤ^n`:
`∑_{i ∈ ℤ^n} |i - j|^{α - n} |b(i)|` (omitting `i = j`). -/
noncomputable def discreteRieszPotentialENorm {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ≥0∞ :=
  ∑' i : Fin n → ℤ, ENNReal.ofReal (discreteRieszKernel n α (i - j)) * ‖b i‖ₑ

/-- Unfolding formula for `discreteRieszPotentialENorm`. -/
theorem discreteRieszPotentialENorm_def {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteRieszPotentialENorm α b j =
      ∑' i : Fin n → ℤ, ENNReal.ofReal (discreteRieszKernel n α (i - j)) * ‖b i‖ₑ := rfl

@[simp]
theorem discreteRieszPotentialENorm_zero {n : ℕ} (α : ℝ) (j : Fin n → ℤ) :
    discreteRieszPotentialENorm α (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discreteRieszPotentialENorm_def]

@[simp]
theorem discreteRieszPotentialENorm_smul {n : ℕ} (α : ℝ) (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteRieszPotentialENorm α (c • b) j = ‖c‖ₑ * discreteRieszPotentialENorm α b j := by
  simp only [discreteRieszPotentialENorm_def, Pi.smul_apply, smul_eq_mul, eNorm_mul,
    mul_left_comm _ ‖c‖ₑ, ENNReal.tsum_mul_left]

/-- Subadditivity of `discreteRieszPotentialENorm`. -/
theorem discreteRieszPotentialENorm_add_le {n : ℕ} (α : ℝ) (b₁ b₂ : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteRieszPotentialENorm α (b₁ + b₂) j ≤
      discreteRieszPotentialENorm α b₁ j + discreteRieszPotentialENorm α b₂ j := by
  simp only [discreteRieszPotentialENorm_def, ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  calc
    ENNReal.ofReal (discreteRieszKernel n α (i - j)) * ‖(b₁ + b₂) i‖ₑ
      ≤ ENNReal.ofReal (discreteRieszKernel n α (i - j)) * (‖b₁ i‖ₑ + ‖b₂ i‖ₑ) := by
        gcongr
        exact eNorm_add_le (b₁ i) (b₂ i)
    _ = ENNReal.ofReal (discreteRieszKernel n α (i - j)) * ‖b₁ i‖ₑ +
          ENNReal.ofReal (discreteRieszKernel n α (i - j)) * ‖b₂ i‖ₑ := mul_add _ _ _

/-- Point-mass evaluation of `discreteRieszPotentialENorm` at a Kronecker delta `δ_{i₀}`. -/
@[simp]
theorem discreteRieszPotentialENorm_single {n : ℕ} (α : ℝ) (i₀ j : Fin n → ℤ) :
    discreteRieszPotentialENorm α (fun i ↦ if i = i₀ then (1 : ℂ) else 0) j =
      ENNReal.ofReal (discreteRieszKernel n α (i₀ - j)) := by
  rw [discreteRieszPotentialENorm_def, tsum_eq_single i₀ fun i hi ↦ by simp [hi]]
  simp

/-- Conditional `ℂ`-valued discrete Riesz potential
`(I_α b)(j) = ∑_{i ≠ j} |i - j|^{α - n} b(i)`. -/
noncomputable def discreteRieszPotential {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℂ :=
  ∑' i : Fin n → ℤ, (discreteRieszKernel n α (i - j) : ℂ) * b i

/-- Unfolding formula for `discreteRieszPotential`. -/
theorem discreteRieszPotential_def {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteRieszPotential α b j =
      ∑' i : Fin n → ℤ, (discreteRieszKernel n α (i - j) : ℂ) * b i := rfl

@[simp]
theorem discreteRieszPotential_zero {n : ℕ} (α : ℝ) (j : Fin n → ℤ) :
    discreteRieszPotential α (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discreteRieszPotential_def]

@[simp]
theorem discreteRieszPotential_smul {n : ℕ} (α : ℝ) (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteRieszPotential α (c • b) j = c * discreteRieszPotential α b j := by
  simp only [discreteRieszPotential_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    tsum_mul_left]

/-- Pointwise domination of `‖(I_α b)(j)‖ₑ` by `discreteRieszPotentialENorm α b j`. -/
theorem enorm_discreteRieszPotential_le {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    ‖discreteRieszPotential α b j‖ₑ ≤ discreteRieszPotentialENorm α b j := by
  rw [discreteRieszPotential_def, discreteRieszPotentialENorm_def]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i ↦ ?_)
  rw [eNorm_mul, ← ofReal_norm ((discreteRieszKernel n α (i - j) : ℂ)), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (discreteRieszKernel_nonneg n α (i - j))]

/-- Additivity of `discreteRieszPotential` under series summability. -/
theorem discreteRieszPotential_add {n : ℕ} {α : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ} {j : Fin n → ℤ}
    (hb₁ : Summable fun i : Fin n → ℤ ↦ (discreteRieszKernel n α (i - j) : ℂ) * b₁ i)
    (hb₂ : Summable fun i : Fin n → ℤ ↦ (discreteRieszKernel n α (i - j) : ℂ) * b₂ i) :
    discreteRieszPotential α (b₁ + b₂) j =
      discreteRieszPotential α b₁ j + discreteRieszPotential α b₂ j := by
  simp only [discreteRieszPotential_def, Pi.add_apply, mul_add]
  exact hb₁.tsum_add hb₂

/-- Positive benchmark: evaluating `discreteRieszPotential` on a Kronecker delta `δ_{i₀}` recovers
the discrete Riesz kernel `discreteRieszKernel n α (i₀ - j)`. -/
@[simp]
theorem discreteRieszPotential_single_apply {n : ℕ} (α : ℝ) (i₀ j : Fin n → ℤ) :
    discreteRieszPotential α (fun i ↦ if i = i₀ then (1 : ℂ) else 0) j =
      (discreteRieszKernel n α (i₀ - j) : ℂ) := by
  rw [discreteRieszPotential_def, tsum_eq_single i₀ fun i hi ↦ by simp [hi]]
  simp

/-- Degenerate benchmark: in dimension `0`, `discreteRieszPotential` vanishes identically. -/
theorem discreteRieszPotential_zero_dim (α : ℝ) (b : (Fin 0 → ℤ) → ℂ) (j : Fin 0 → ℤ) :
    discreteRieszPotential α b j = 0 := by
  rw [discreteRieszPotential_def, tsum_fintype, Finset.sum_eq_zero]
  intro i _
  rw [Subsingleton.elim (i - j) 0, discreteRieszKernel_zero]
  simp

private lemma discreteRieszKernel_holder_const_lt_top {n : ℕ} (hn : 1 ≤ n) {α p : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α) :
    (∑' k : Fin n → ℤ, ENNReal.ofReal (discreteRieszKernel n α k) ^ p.conjExponent) ^
        (1 / p.conjExponent) <
      ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have hq_pos : 0 < p.conjExponent := hpq.symm.pos
  have hαp : α * p < (n : ℝ) := by linarith [(lt_div_iff₀ hα₀).mp hpα]
  have h2 : α / (n : ℝ) < p⁻¹ := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hn_pos hp_pos]
    linarith
  have h1 : p⁻¹ + (p.conjExponent)⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have h_inv : (p.conjExponent)⁻¹ < ((n : ℝ) - α) / (n : ℝ) := by
    rw [sub_div, div_self hn_pos.ne']
    linarith
  have hdiv_pos : 0 < ((n : ℝ) - α) / (n : ℝ) := div_pos (sub_pos.mpr hαn) hn_pos
  have hinv2 : (n : ℝ) / ((n : ℝ) - α) < p.conjExponent := by
    have hlt := (inv_lt_inv₀ hdiv_pos (inv_pos.mpr hq_pos)).mpr h_inv
    rwa [inv_div, inv_inv] at hlt
  have hmul : (n : ℝ) < ((n : ℝ) - α) * p.conjExponent := by
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hαn)).mp hinv2
  set ε : ℝ := ((n : ℝ) - α) * p.conjExponent - (n : ℝ)
  have hε : 0 < ε := sub_pos.mpr hmul
  have heq : ∀ k : Fin n → ℤ,
      ENNReal.ofReal (discreteRieszKernel n α k) ^ p.conjExponent =
        if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (latticeNorm k ^ (-(n + ε : ℝ))) := by
    intro k
    by_cases hk : k = 0
    · simp [hk, ENNReal.zero_rpow_of_pos hq_pos]
    · simp only [hk, ↓reduceIte, discreteRieszKernel_def]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) _) hq_pos.le,
        ← Real.rpow_mul (latticeNorm_nonneg k)]
      congr 2
      ring
  simp_rw [heq]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le)
    (tsum_inv_latticeNorm_rpow_lt_top n hε).ne

private lemma discreteRieszPotentialENorm_le_holder {n : ℕ} {α p : ℝ} (hp₁ : 1 < p)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteRieszPotentialENorm α b j ≤
      (∑' k : Fin n → ℤ, ENNReal.ofReal (discreteRieszKernel n α k) ^ p.conjExponent) ^
          (1 / p.conjExponent) *
        eLpNorm b (ENNReal.ofReal p) Measure.count := by
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  rw [discreteRieszPotentialENorm_def]
  refine (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hpq.symm).trans_eq ?_
  congr 1
  · congr 1
    exact (Equiv.subRight j).tsum_eq
      (fun k ↦ ENNReal.ofReal (discreteRieszKernel n α k) ^ p.conjExponent)
  · exact (eLpNorm_ofReal_count_eq_tsum (zero_lt_one.trans hp₁) b).symm

/-- Finiteness of `discreteRieszPotentialENorm α b j` for every `b ∈ ℓ^p(ℤ^n)` with
`1 < p < n / α`. -/
theorem discreteRieszPotentialENorm_lt_top {n : ℕ} (hn : 1 ≤ n) {α p : ℝ} (hα₀ : 0 < α)
    (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α) {b : (Fin n → ℤ) → ℂ}
    (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤) (j : Fin n → ℤ) :
    discreteRieszPotentialENorm α b j < ⊤ :=
  (discreteRieszPotentialENorm_le_holder hp₁ b j).trans_lt
    (ENNReal.mul_lt_top (discreteRieszKernel_holder_const_lt_top hn hα₀ hαn hp₁ hpα) hb)

/-- Absolute summability of the discrete Riesz potential series for every `b ∈ ℓ^p(ℤ^n)` with
`1 < p < n / α`. -/
theorem discreteRieszPotential_lp_abs_summable {n : ℕ} (hn : 1 ≤ n) {α p : ℝ} (hα₀ : 0 < α)
    (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α) {b : (Fin n → ℤ) → ℂ}
    (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤) (j : Fin n → ℤ) :
    Summable fun i : Fin n → ℤ ↦ ‖(discreteRieszKernel n α (i - j) : ℂ) * b i‖ := by
  have hlt := discreteRieszPotentialENorm_lt_top hn hα₀ hαn hp₁ hpα hb j
  refine summable_of_sum_le (c := (discreteRieszPotentialENorm α b j).toReal)
    (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  have hsum_le :
      ENNReal.ofReal (∑ i ∈ s, ‖(discreteRieszKernel n α (i - j) : ℂ) * b i‖) ≤
        discreteRieszPotentialENorm α b j := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), discreteRieszPotentialENorm_def]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (sum_le_tsum s)
    rw [ofReal_norm, eNorm_mul, ← ofReal_norm (discreteRieszKernel n α (i - j) : ℂ),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (discreteRieszKernel_nonneg n α (i - j))]
  have htr := ENNReal.toReal_mono hlt.ne hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at htr

/-- Summability of the `ℂ`-valued discrete Riesz potential series for every `b ∈ ℓ^p(ℤ^n)` with
`1 < p < n / α`. -/
theorem discreteRieszPotential_summable {n : ℕ} (hn : 1 ≤ n) {α p : ℝ} (hα₀ : 0 < α)
    (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α) {b : (Fin n → ℤ) → ℂ}
    (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤) (j : Fin n → ℤ) :
    Summable fun i : Fin n → ℤ ↦ (discreteRieszKernel n α (i - j) : ℂ) * b i :=
  (discreteRieszPotential_lp_abs_summable hn hα₀ hαn hp₁ hpα hb j).of_norm

/-- Continuity of `b ↦ discreteRieszPotential α b j` under `ℓ^p(ℤ^n)` convergence for
`1 < p < n / α`. -/
theorem discreteRieszPotential_tendsto_of_tendsto_eLpNorm {n : ℕ} (hn : 1 ≤ n) {α p : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    {b : (Fin n → ℤ) → ℂ} {f : ℕ → (Fin n → ℤ) → ℂ}
    (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤)
    (hf_fin : ∀ N : ℕ, eLpNorm (f N) (ENNReal.ofReal p) Measure.count < ⊤)
    (hf : Filter.Tendsto (fun N ↦ eLpNorm (b - f N) (ENNReal.ofReal p) Measure.count)
      Filter.atTop (𝓝 0))
    (j : Fin n → ℤ) :
    Filter.Tendsto (fun N ↦ discreteRieszPotential α (f N) j) Filter.atTop
      (𝓝 (discreteRieszPotential α b j)) := by
  let K : ℝ≥0∞ :=
    (∑' k : Fin n → ℤ, ENNReal.ofReal (discreteRieszKernel n α k) ^ p.conjExponent) ^
      (1 / p.conjExponent)
  have hK_lt : K < ⊤ := discreteRieszKernel_holder_const_lt_top hn hα₀ hαn hp₁ hpα
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp₁.le
  have hdiff_fin : ∀ N : ℕ, eLpNorm (b - f N) (ENNReal.ofReal p) Measure.count < ⊤ := fun N ↦
    (eLpNorm_sub_le hp_ge).trans_lt (ENNReal.add_lt_top.mpr ⟨hb, hf_fin N⟩)
  have henorm : Filter.Tendsto
      (fun N ↦ ‖discreteRieszPotential α (f N) j - discreteRieszPotential α b j‖ₑ)
      Filter.atTop (𝓝 0) := by
    have hKmul : Filter.Tendsto
        (fun N ↦ K * eLpNorm (b - f N) (ENNReal.ofReal p) Measure.count) Filter.atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hf (Or.inr hK_lt.ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKmul (fun _ ↦ bot_le)
      fun N ↦ ?_
    have hb_eq : b = (b - f N) + f N := (sub_add_cancel b (f N)).symm
    have hadd : discreteRieszPotential α b j =
        discreteRieszPotential α (b - f N) j + discreteRieszPotential α (f N) j := by
      conv_lhs => rw [hb_eq]
      exact discreteRieszPotential_add
        (discreteRieszPotential_summable hn hα₀ hαn hp₁ hpα (hdiff_fin N) j)
        (discreteRieszPotential_summable hn hα₀ hαn hp₁ hpα (hf_fin N) j)
    have hsub : discreteRieszPotential α (f N) j - discreteRieszPotential α b j =
        -discreteRieszPotential α (b - f N) j := by
      rw [hadd]
      ring
    rw [hsub, eNorm_neg]
    exact (enorm_discreteRieszPotential_le α (b - f N) j).trans
      (discreteRieszPotentialENorm_le_holder hp₁ (b - f N) j)
  have hreal : Filter.Tendsto
      (fun N ↦ ‖discreteRieszPotential α (f N) j - discreteRieszPotential α b j‖)
      Filter.atTop (𝓝 0) := by
    have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp henorm
    simpa [Function.comp_def] using htr
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hreal

/-- Termwise evaluation of `discreteRieszPotential α b j` for an `ℓ^p(ℤ^n)`-convergent series
`∑_k c_k g_k → b` (`1 < p < n / α`) whose summands lie in `ℓ^p(ℤ^n)`. -/
theorem discreteRieszPotential_tsum_of_tendsto_eLpNorm {n : ℕ} (hn : 1 ≤ n) {α p : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    {b : (Fin n → ℤ) → ℂ} {c : ℕ → ℂ} {g : ℕ → (Fin n → ℤ) → ℂ}
    (hg : ∀ k : ℕ, eLpNorm (g k) (ENNReal.ofReal p) Measure.count < ⊤)
    (hf : Filter.Tendsto
      (fun N ↦ eLpNorm (b - ∑ k ∈ Finset.range N, c k • g k) (ENNReal.ofReal p) Measure.count)
      Filter.atTop (𝓝 0))
    (j : Fin n → ℤ) :
    Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, c k * discreteRieszPotential α (g k) j)
      Filter.atTop (𝓝 (discreteRieszPotential α b j)) := by
  let f : ℕ → (Fin n → ℤ) → ℂ := fun N ↦ ∑ k ∈ Finset.range N, c k • g k
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp₁.le
  have hf_fin : ∀ N : ℕ, eLpNorm (f N) (ENNReal.ofReal p) Measure.count < ⊤ := fun N ↦ by
    refine (eLpNorm_sum_le hp_ge).trans_lt ?_
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    rw [eLpNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top (hg k)
  obtain ⟨N₀, hN₀⟩ := (hf.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hb_fin : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤ := by
    have hb_eq : b = (b - f N₀) + f N₀ := (sub_add_cancel b (f N₀)).symm
    rw [hb_eq]
    exact (eLpNorm_add_le hp_ge).trans_lt (ENNReal.add_lt_top.mpr ⟨hN₀, hf_fin N₀⟩)
  have hlin : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, c k * discreteRieszPotential α (g k) j =
        discreteRieszPotential α (f N) j := fun N ↦ by
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← discreteRieszPotential_smul α (c N) (g N) j]
      have hterm_fin : eLpNorm (c N • g N) (ENNReal.ofReal p) Measure.count < ⊤ := by
        rw [eLpNorm_const_smul]
        exact ENNReal.mul_lt_top eNorm_lt_top (hg N)
      rw [← discreteRieszPotential_add
        (discreteRieszPotential_summable hn hα₀ hαn hp₁ hpα (hf_fin N) j)
        (discreteRieszPotential_summable hn hα₀ hαn hp₁ hpα hterm_fin j)]
      simp [f, Finset.sum_range_succ]
  simp_rw [hlin]
  exact discreteRieszPotential_tendsto_of_tendsto_eLpNorm hn hα₀ hαn hp₁ hpα hb_fin hf_fin hf j

end DiscreteRieszPotential

/-! ### 2. Discrete Fractional Maximal Operator `M_α` on `ℤ^n` -/

section DiscreteFractionalMaximal

/-- Extended `ℝ≥0∞`-valued discrete fractional maximal operator on `ℤ^n`:
`M_α b(j) = sup_{m ∈ ℕ} (#Q_{j,m})^{α/n - 1} ∑_{i ∈ Q_{j,m}} |b(i)|`. -/
noncomputable def discreteFractionalMaximalENorm {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ≥0∞ :=
  ⨆ m : ℕ, (((discreteSymmCube j m).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
    ∑ i ∈ discreteSymmCube j m, ‖b i‖ₑ

/-- Unfolding formula for `discreteFractionalMaximalENorm`. -/
theorem discreteFractionalMaximalENorm_def {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm α b j =
      ⨆ m : ℕ, (((discreteSymmCube j m).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
        ∑ i ∈ discreteSymmCube j m, ‖b i‖ₑ := rfl

/-- Real-valued discrete fractional maximal operator
`(discreteFractionalMaximalENorm α b j).toReal`. -/
noncomputable def discreteFractionalMaximal {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ :=
  (discreteFractionalMaximalENorm α b j).toReal

/-- Unfolding formula for `discreteFractionalMaximal`. -/
theorem discreteFractionalMaximal_def {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteFractionalMaximal α b j = (discreteFractionalMaximalENorm α b j).toReal := rfl

@[simp]
theorem discreteFractionalMaximalENorm_zero {n : ℕ} (α : ℝ) (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm α (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discreteFractionalMaximalENorm_def]

@[simp]
theorem discreteFractionalMaximal_zero {n : ℕ} (α : ℝ) (j : Fin n → ℤ) :
    discreteFractionalMaximal α (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discreteFractionalMaximal_def]

@[simp]
theorem discreteFractionalMaximalENorm_smul {n : ℕ} (α : ℝ) (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm α (c • b) j =
      ‖c‖ₑ * discreteFractionalMaximalENorm α b j := by
  simp only [discreteFractionalMaximalENorm_def, Pi.smul_apply, smul_eq_mul, eNorm_mul,
    ← Finset.mul_sum, mul_left_comm _ ‖c‖ₑ, ENNReal.mul_iSup]

/-- Subadditivity of `discreteFractionalMaximalENorm`. -/
theorem discreteFractionalMaximalENorm_add_le {n : ℕ} (α : ℝ) (b₁ b₂ : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm α (b₁ + b₂) j ≤
      discreteFractionalMaximalENorm α b₁ j + discreteFractionalMaximalENorm α b₂ j := by
  refine iSup_le fun m ↦ ?_
  set Q := discreteSymmCube j m
  set w : ℝ≥0∞ := ((Q.card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹
  calc
    w * ∑ i ∈ Q, ‖(b₁ + b₂) i‖ₑ ≤ w * ∑ i ∈ Q, (‖b₁ i‖ₑ + ‖b₂ i‖ₑ) := by
      gcongr with i
      exact eNorm_add_le (b₁ i) (b₂ i)
    _ = w * ∑ i ∈ Q, ‖b₁ i‖ₑ + w * ∑ i ∈ Q, ‖b₂ i‖ₑ := by
      rw [Finset.sum_add_distrib, mul_add]
    _ ≤ discreteFractionalMaximalENorm α b₁ j + discreteFractionalMaximalENorm α b₂ j :=
      add_le_add
        (le_iSup (fun r ↦ (((discreteSymmCube j r).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
          ∑ i ∈ discreteSymmCube j r, ‖b₁ i‖ₑ) m)
        (le_iSup (fun r ↦ (((discreteSymmCube j r).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
          ∑ i ∈ discreteSymmCube j r, ‖b₂ i‖ₑ) m)

/-- At order `α = 0`, `discreteFractionalMaximalENorm` coincides with the discrete Hardy–Littlewood
maximal operator `discreteCubeMaximalENorm`. -/
theorem discreteFractionalMaximalENorm_zero_order {n : ℕ}
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm 0 b j = discreteCubeMaximalENorm (fun i ↦ ‖b i‖) j := by
  rw [discreteFractionalMaximalENorm_def, discreteCubeMaximalENorm_def]
  refine iSup_congr fun m ↦ ?_
  set Q := discreteSymmCube j m
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := by
    exact_mod_cast (discreteSymmCube_nonempty j m).card_pos
  have hsum_nn : 0 ≤ ∑ k ∈ Q, |‖b k‖| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [zero_div, sub_zero, ENNReal.rpow_one, div_eq_mul_inv,
    ENNReal.ofReal_mul hsum_nn,
    ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), mul_comm ((Q.card : ℝ≥0∞)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _), ofReal_norm]

/-- Positive benchmark: for `n ≥ 1` and `α ≤ n`, the discrete fractional maximal operator of the
point mass `δ₀` at `0` evaluates to `1`. -/
theorem discreteFractionalMaximal_single {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hαn : α ≤ n) :
    discreteFractionalMaximal α (fun i : Fin n → ℤ ↦ if i = 0 then (1 : ℂ) else 0) 0 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : 0 ≤ 1 - α / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact hαn
  let d0 : (Fin n → ℤ) → ℂ := fun i ↦ if i = 0 then 1 else 0
  have henorm : discreteFractionalMaximalENorm α d0 0 = 1 := by
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · have hsum : ∑ i ∈ discreteSymmCube (0 : Fin n → ℤ) m, ‖d0 i‖ₑ = 1 := by
        rw [Finset.sum_eq_single (0 : Fin n → ℤ)]
        · simp [d0]
        · intro i _ hi
          simp [d0, hi]
        · intro h0
          exact False.elim (h0 (self_mem_discreteSymmCube 0 m))
      have hcard1 : (1 : ℝ≥0∞) ≤ ((discreteSymmCube (0 : Fin n → ℤ) m).card : ℝ≥0∞) := by
        exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty (0 : Fin n → ℤ) m).card_pos
      have hpow1 : (1 : ℝ≥0∞) ≤
          ((discreteSymmCube (0 : Fin n → ℤ) m).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)) := by
        rcases hexp.eq_or_lt with h0 | hpos
        · rw [← h0, ENNReal.rpow_zero]
        · exact ENNReal.one_le_rpow hcard1 hpos
      rw [hsum, mul_one]
      exact ENNReal.inv_le_one.mpr hpow1
    · refine le_trans ?_ (le_iSup (fun m ↦
        (((discreteSymmCube (0 : Fin n → ℤ) m).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
          ∑ i ∈ discreteSymmCube (0 : Fin n → ℤ) m, ‖d0 i‖ₑ) 0)
      simp [d0]
  rw [discreteFractionalMaximal_def, henorm, ENNReal.toReal_one]

/-- Hedberg-type pointwise domination of the discrete fractional maximal operator `M_α` by the
discrete Hardy–Littlewood maximal operator `M` and the `ℓ^p` norm: for `1 ≤ n`, `0 < α < n`,
`0 < p < n / α`, and `q⁻¹ = p⁻¹ - α / n`,
`M_α b(j) ≤ [M(|b|^{(p/q)(n/(n-α))})(j)]^{(n-α)/n} * (∑_i |b(i)|^p)^{α/n}`. -/
theorem discreteFractionalMaximalENorm_le_cubeMaximal {n : ℕ} (hn : 1 ≤ n)
    {α p q : ℝ} (hα₀ : 0 < α) (hαn : α < n) (hp₀ : 0 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm α b j ≤
      discreteCubeMaximalENorm (fun i ↦ ‖b i‖ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α)))) j ^
          (((n : ℝ) - α) / (n : ℝ)) *
        (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (α / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnα_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hαp : α * p < (n : ℝ) := by linarith [(lt_div_iff₀ hα₀).mp hpα]
  have hq_inv_pos : 0 < q⁻¹ := by
    rw [hpq, sub_pos, inv_eq_one_div, div_lt_div_iff₀ hn_pos hp₀]
    linarith
  have hq_pos : 0 < q := inv_pos.mp hq_inv_pos
  have hr₁_pos : 0 < (n : ℝ) / ((n : ℝ) - α) := div_pos hn_pos hnα_pos
  have hr₂_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα₀
  have hconj : ((n : ℝ) / ((n : ℝ) - α)).HolderConjugate ((n : ℝ) / α) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hnα_pos).mpr (by linarith), ?_⟩
    field_simp [hn_pos.ne']
    ring
  have hθ₁ : 1 - α / (n : ℝ) = ((n : ℝ) - α) / (n : ℝ) := by field_simp [hn_pos.ne']
  have hr_exp : (p / q) * ((n : ℝ) / ((n : ℝ) - α)) ≥ 0 := by positivity
  have hp_split : p / q + p * α / (n : ℝ) = 1 := by
    have hpq' := congrArg (p * ·) hpq
    rw [mul_sub, mul_inv_cancel₀ hp₀.ne'] at hpq'
    linarith [show p * q⁻¹ = p / q from div_eq_mul_inv p q,
      show p * (α / (n : ℝ)) = p * α / (n : ℝ) from mul_div_assoc' p α (n : ℝ)]
  have hpq_pos : 0 < p / q := div_pos hp₀ hq_pos
  have hpa_pos : 0 < p * α / (n : ℝ) := by positivity
  rw [discreteFractionalMaximalENorm_def]
  refine iSup_le fun m ↦ ?_
  set Q := discreteSymmCube j m
  have hsum_eq : ∑ i ∈ Q, ‖b i‖ₑ =
      ∑ i ∈ Q, ‖b i‖ₑ ^ (p / q) * ‖b i‖ₑ ^ (p * α / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_add_of_nonneg _ _ hpq_pos.le hpa_pos.le, hp_split, ENNReal.rpow_one]
  have hholder := ENNReal.inner_le_Lp_mul_Lq Q
    (fun i ↦ ‖b i‖ₑ ^ (p / q)) (fun i ↦ ‖b i‖ₑ ^ (p * α / (n : ℝ))) hconj
  rw [one_div_div, one_div_div] at hholder
  have hpow1 : ∀ i, (‖b i‖ₑ ^ (p / q)) ^ ((n : ℝ) / ((n : ℝ) - α)) =
      ‖b i‖ₑ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α))) := fun i ↦ by
    rw [← ENNReal.rpow_mul]
  have hpow2 : ∀ i, (‖b i‖ₑ ^ (p * α / (n : ℝ))) ^ ((n : ℝ) / α) = ‖b i‖ₑ ^ p := fun i ↦ by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp [hα₀.ne', hn_pos.ne']
  simp_rw [hpow1, hpow2] at hholder
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := by
    exact_mod_cast (discreteSymmCube_nonempty j m).card_pos
  have hweight : ((Q.card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ =
      ((Q.card : ℝ≥0∞)⁻¹) ^ (((n : ℝ) - α) / (n : ℝ)) := by
    rw [hθ₁, ENNReal.inv_rpow]
  have hmax_term :
      (Q.card : ℝ≥0∞)⁻¹ * ∑ i ∈ Q, ‖b i‖ₑ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α))) ≤
        discreteCubeMaximalENorm (fun i ↦ ‖b i‖ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α)))) j := by
    refine le_trans (le_of_eq ?_) (ofReal_cubeAvg_le_discreteCubeMaximalENorm
      (fun i ↦ ‖b i‖ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α)))) j m)
    have hsum_nn : 0 ≤ ∑ k ∈ Q, |‖b k‖ ^ (p / q * ((n : ℝ) / ((n : ℝ) - α)))| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    change _ = ENNReal.ofReal ((∑ k ∈ Q, |‖b k‖ ^ (p / q * ((n : ℝ) / ((n : ℝ) - α)))|) /
      (Q.card : ℝ))
    rw [div_eq_mul_inv _ (Q.card : ℝ), ENNReal.ofReal_mul hsum_nn,
      ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), mul_comm _ (Q.card : ℝ≥0∞)⁻¹]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_exp, ofReal_norm]
  calc
    (((Q.card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹) * ∑ i ∈ Q, ‖b i‖ₑ
      = ((Q.card : ℝ≥0∞)⁻¹) ^ (((n : ℝ) - α) / (n : ℝ)) *
          ∑ i ∈ Q, ‖b i‖ₑ ^ (p / q) * ‖b i‖ₑ ^ (p * α / (n : ℝ)) := by
        rw [hweight, hsum_eq]
    _ ≤ ((Q.card : ℝ≥0∞)⁻¹) ^ (((n : ℝ) - α) / (n : ℝ)) *
          ((∑ i ∈ Q, ‖b i‖ₑ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α)))) ^ (((n : ℝ) - α) / (n : ℝ)) *
            (∑ i ∈ Q, ‖b i‖ₑ ^ p) ^ (α / (n : ℝ))) :=
        mul_le_mul_right hholder _
    _ = ((Q.card : ℝ≥0∞)⁻¹ *
          ∑ i ∈ Q, ‖b i‖ₑ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α)))) ^ (((n : ℝ) - α) / (n : ℝ)) *
          (∑ i ∈ Q, ‖b i‖ₑ ^ p) ^ (α / (n : ℝ)) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ ≤ discreteCubeMaximalENorm (fun i ↦ ‖b i‖ ^ ((p / q) * ((n : ℝ) / ((n : ℝ) - α)))) j ^
            (((n : ℝ) - α) / (n : ℝ)) *
          (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (α / (n : ℝ)) := by
        gcongr
        exact sum_le_tsum Q

/-- Strong-type `(p, q)` boundedness of `discreteFractionalMaximalENorm` on `ℤ^n` for `1 ≤ n`,
`0 < α < n`, `1 < p < n / α`, and `q⁻¹ = p⁻¹ - α / n`. -/
theorem discreteFractionalMaximal_lp_lq_bound {n : ℕ} (hn : 1 ≤ n) {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > 0, ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteFractionalMaximalENorm α b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnα_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hαp : α * p < (n : ℝ) := by linarith [(lt_div_iff₀ hα₀).mp hpα]
  have hq_inv_pos : 0 < q⁻¹ := by
    rw [hpq, sub_pos, inv_eq_one_div, div_lt_div_iff₀ hn_pos hp₀]
    linarith
  have hq_pos : 0 < q := inv_pos.mp hq_inv_pos
  set r : ℝ := (p / q) * ((n : ℝ) / ((n : ℝ) - α))
  set s : ℝ := q * (((n : ℝ) - α) / (n : ℝ))
  have hr_pos : 0 < r := by positivity
  have hs_pos : 0 < s := by positivity
  have hs_gt1 : 1 < s := by
    have hinv_s : s⁻¹ < 1 := by
      have hp_inv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp₁
      calc
        s⁻¹ = ((n : ℝ) / ((n : ℝ) - α)) * q⁻¹ := by
          dsimp only [s]; rw [mul_inv, inv_div, mul_comm]
        _ = ((n : ℝ) / ((n : ℝ) - α)) * (p⁻¹ - α / (n : ℝ)) := by rw [hpq]
        _ < ((n : ℝ) / ((n : ℝ) - α)) * (1 - α / (n : ℝ)) := by gcongr
        _ = 1 := by field_simp [hn_pos.ne', hnα_pos.ne']
    have hlt := one_lt_inv₀ (inv_pos.mpr hs_pos) |>.mpr hinv_s
    rwa [inv_inv] at hlt
  obtain ⟨C₀, hC₀_pos, hmax⟩ := discreteCubeMaximal_lp_bound (d := n) hs_gt1
  refine ⟨C₀ ^ (((n : ℝ) - α) / (n : ℝ)), Real.rpow_pos_of_pos hC₀_pos _, fun b ↦ ?_⟩
  let x : (Fin n → ℤ) → ℝ := fun i ↦ ‖b i‖ ^ r
  have hrs : r * s = p := by
    dsimp only [r, s]
    field_simp [hq_pos.ne', hn_pos.ne', hnα_pos.ne']
  have hmax_s := ENNReal.rpow_le_rpow (hmax x) hs_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hmax_s
  have hx_sum : (∑' i : Fin n → ℤ, ENNReal.ofReal |x i| ^ s) =
      ∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p := by
    refine tsum_congr fun i ↦ ?_
    simp only [x]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs_pos.le,
      ← Real.rpow_mul (norm_nonneg _), hrs,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, ofReal_norm]
  rw [hx_sum] at hmax_s
  have hpoint : ∀ j : Fin n → ℤ,
      discreteFractionalMaximalENorm α b j ^ q ≤
        discreteCubeMaximalENorm x j ^ s *
          (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q * (α / (n : ℝ))) := fun j ↦ by
    have hpt := ENNReal.rpow_le_rpow
      (discreteFractionalMaximalENorm_le_cubeMaximal hn hα₀ hαn hp₀ hpα hpq b j) hq_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpt
    simpa [s, x, mul_comm q] using hpt
  have hq_exp : 1 + q * (α / (n : ℝ)) = q / p := by
    have h1 := congrArg (q * ·) hpq
    rw [mul_inv_cancel₀ hq_pos.ne', mul_sub] at h1
    linarith [show q * p⁻¹ = q / p from div_eq_mul_inv q p]
  have hsum_q :
      ∑' j : Fin n → ℤ, discreteFractionalMaximalENorm α b j ^ q ≤
        (ENNReal.ofReal C₀ ^ s) * (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q / p) := by
    calc
      ∑' j : Fin n → ℤ, discreteFractionalMaximalENorm α b j ^ q
        ≤ ∑' j : Fin n → ℤ, discreteCubeMaximalENorm x j ^ s *
            (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q * (α / (n : ℝ))) := tsum_le_tsum hpoint
      _ = (∑' j : Fin n → ℤ, discreteCubeMaximalENorm x j ^ s) *
            (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q * (α / (n : ℝ))) := ENNReal.tsum_mul_right
      _ ≤ (ENNReal.ofReal C₀ ^ s * ∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) *
            (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q * (α / (n : ℝ))) := by
          gcongr
      _ = ENNReal.ofReal C₀ ^ s *
            ((∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (1 : ℝ) *
              (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q * (α / (n : ℝ)))) := by
          rw [ENNReal.rpow_one, mul_assoc]
      _ = ENNReal.ofReal C₀ ^ s * (∑' i : Fin n → ℤ, ‖b i‖ₑ ^ p) ^ (q / p) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity), hq_exp]
  have hfinal := ENNReal.rpow_le_rpow hsum_q (one_div_nonneg.mpr hq_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul,
    show s * (1 / q) = ((n : ℝ) - α) / (n : ℝ) by dsimp only [s]; field_simp [hq_pos.ne'],
    ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le (by positivity),
    show (q / p) * (1 / q) = 1 / p by field_simp [hq_pos.ne']] at hfinal
  rwa [eLpNorm_ofReal_count_eq_tsum hq_pos, eLpNorm_ofReal_count_eq_tsum hp₀,
    show (fun j : Fin n → ℤ ↦ ‖discreteFractionalMaximalENorm α b j‖ₑ ^ q) =
      fun j : Fin n → ℤ ↦ discreteFractionalMaximalENorm α b j ^ q by simp]

/-- Nonnegativity of `discreteFractionalMaximal`. -/
theorem discreteFractionalMaximal_nonneg {n : ℕ} (α : ℝ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    0 ≤ discreteFractionalMaximal α b j := ENNReal.toReal_nonneg

/-- Strong-type `(p, q)` boundedness of the real-valued `discreteFractionalMaximal` on `ℤ^n`
for `1 ≤ n`, `0 < α < n`, `1 < p < n / α`, and `q⁻¹ = p⁻¹ - α / n`. -/
theorem eLpNorm_discreteFractionalMaximal_le {n : ℕ} (hn : 1 ≤ n) {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > 0, ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteFractionalMaximal α b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  obtain ⟨C, hC_pos, hbound⟩ := discreteFractionalMaximal_lp_lq_bound hn hα₀ hαn hp₁ hpα hpq
  refine ⟨C, hC_pos, fun b ↦ ?_⟩
  refine (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun j ↦ ?_).trans
    (hbound b)
  rw [eNorm_eq_self, Real.eNorm_of_nonneg (discreteFractionalMaximal_nonneg α b j),
    discreteFractionalMaximal_def]
  exact ENNReal.ofReal_toReal_le

end DiscreteFractionalMaximal

/-! ### 3. 1D Unit Riesz Operator `J_γ` on `ℤ` -/

section DiscreteUnitRieszOp

/-- 1D unit-regularized Riesz kernel `(max 1 |k|^{1 - γ})⁻¹` on `ℤ`. -/
noncomputable def discreteUnitRieszKernel (γ : ℝ) (k : ℤ) : ℝ :=
  (max (1 : ℝ) (|(k : ℝ)| ^ (1 - γ)))⁻¹

/-- Unfolding formula for `discreteUnitRieszKernel`. -/
theorem discreteUnitRieszKernel_def (γ : ℝ) (k : ℤ) :
    discreteUnitRieszKernel γ k = (max (1 : ℝ) (|(k : ℝ)| ^ (1 - γ)))⁻¹ := rfl

@[simp]
theorem discreteUnitRieszKernel_zero (γ : ℝ) : discreteUnitRieszKernel γ 0 = 1 := by
  rw [discreteUnitRieszKernel_def]
  simp only [Int.cast_zero, abs_zero]
  by_cases h : 1 - γ = 0
  · simp [h]
  · simp [Real.zero_rpow h]

@[simp]
theorem discreteUnitRieszKernel_neg (γ : ℝ) (k : ℤ) :
    discreteUnitRieszKernel γ (-k) = discreteUnitRieszKernel γ k := by
  simp [discreteUnitRieszKernel_def]

/-- Positivity of `discreteUnitRieszKernel` for all `γ : ℝ` and `k : ℤ`. -/
theorem discreteUnitRieszKernel_pos (γ : ℝ) (k : ℤ) : 0 < discreteUnitRieszKernel γ k := by
  rw [discreteUnitRieszKernel_def]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Nonnegativity of `discreteUnitRieszKernel` for all `γ : ℝ` and `k : ℤ`. -/
theorem discreteUnitRieszKernel_nonneg (γ : ℝ) (k : ℤ) : 0 ≤ discreteUnitRieszKernel γ k :=
  (discreteUnitRieszKernel_pos γ k).le

/-- Uniform pointwise bound `discreteUnitRieszKernel γ k ≤ 1`. -/
theorem discreteUnitRieszKernel_le_one (γ : ℝ) (k : ℤ) : discreteUnitRieszKernel γ k ≤ 1 := by
  rw [discreteUnitRieszKernel_def]
  exact inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Extended `ℝ≥0∞`-valued 1D unit-regularized Riesz operator `J_γ` on `ℤ`:
`J_γ b(j) = ∑_{i ∈ ℤ} (max 1 |i - j|^{1 - γ})⁻¹ |b(i)|`. -/
noncomputable def discreteUnitRieszOpENorm (γ : ℝ) (b : ℤ → ℂ) (j : ℤ) : ℝ≥0∞ :=
  ∑' i : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * ‖b i‖ₑ

/-- Unfolding formula for `discreteUnitRieszOpENorm`. -/
theorem discreteUnitRieszOpENorm_def (γ : ℝ) (b : ℤ → ℂ) (j : ℤ) :
    discreteUnitRieszOpENorm γ b j =
      ∑' i : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * ‖b i‖ₑ := rfl

@[simp]
theorem discreteUnitRieszOpENorm_zero (γ : ℝ) (j : ℤ) :
    discreteUnitRieszOpENorm γ (0 : ℤ → ℂ) j = 0 := by
  simp [discreteUnitRieszOpENorm_def]

@[simp]
theorem discreteUnitRieszOpENorm_smul (γ : ℝ) (c : ℂ) (b : ℤ → ℂ) (j : ℤ) :
    discreteUnitRieszOpENorm γ (c • b) j = ‖c‖ₑ * discreteUnitRieszOpENorm γ b j := by
  simp only [discreteUnitRieszOpENorm_def, Pi.smul_apply, smul_eq_mul, eNorm_mul,
    mul_left_comm _ ‖c‖ₑ, ENNReal.tsum_mul_left]

/-- Subadditivity of `discreteUnitRieszOpENorm`. -/
theorem discreteUnitRieszOpENorm_add_le (γ : ℝ) (b₁ b₂ : ℤ → ℂ) (j : ℤ) :
    discreteUnitRieszOpENorm γ (b₁ + b₂) j ≤
      discreteUnitRieszOpENorm γ b₁ j + discreteUnitRieszOpENorm γ b₂ j := by
  simp only [discreteUnitRieszOpENorm_def, ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  calc
    ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * ‖(b₁ + b₂) i‖ₑ
      ≤ ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * (‖b₁ i‖ₑ + ‖b₂ i‖ₑ) := by
        gcongr
        exact eNorm_add_le (b₁ i) (b₂ i)
    _ = ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * ‖b₁ i‖ₑ +
          ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * ‖b₂ i‖ₑ := mul_add _ _ _

private lemma volume_Ico_intCast (i : ℤ) :
    volume (Set.Ico (i : ℝ) ((i : ℝ) + 1)) = 1 := by
  rw [Real.volume_Ico]
  simp

private lemma kernel_lower_on_unit_cubes {γ : ℝ} (hγ₁ : γ < 1) {i j : ℤ}
    {x y : ℝ} (hx : x ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1))
    (hy : y ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1)) :
    ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) ≤
      ‖x - y‖ₑ ^ (γ - 1) := by
  have hneg : γ - 1 < 0 := sub_neg.mpr hγ₁
  have hpow_le_one : (2 : ℝ) ^ (γ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hneg.le
  by_cases hij : i = j
  · subst hij
    have hker : discreteUnitRieszKernel γ (i - i) = 1 := by simp
    rw [hker, ENNReal.ofReal_one, mul_one]
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hneg]
      exact le_top
    · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      have hle1 : |x - y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hpow : (2 : ℝ) ^ (γ - 1) ≤ |x - y| ^ (γ - 1) :=
        hpow_le_one.trans ((Real.one_rpow (γ - 1)).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos hpos hle1 hneg.le))
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hpos]
      exact ENNReal.ofReal_le_ofReal hpow
  · have hxy : x ≠ y := fun h ↦ by
      subst h
      have h1 : (i : ℝ) < (j : ℝ) + 1 := hy.1.trans_lt hx.2
      have h2 : (j : ℝ) < (i : ℝ) + 1 := hx.1.trans_lt hy.2
      have h1' : i < j + 1 := by exact_mod_cast h1
      have h2' : j < i + 1 := by exact_mod_cast h2
      omega
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hdiff_abs : |((i - j : ℤ) : ℝ)| ≥ 1 := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    have hle_dist : |x - y| ≤ 2 * |((i - j : ℤ) : ℝ)| := by
      have h1 : x - y = (x - (j : ℝ)) - (y - (i : ℝ)) - ((i - j : ℤ) : ℝ) := by
        push_cast
        ring
      have h2 : |(x - (j : ℝ)) - (y - (i : ℝ))| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      calc
        |x - y| = |((x - (j : ℝ)) - (y - (i : ℝ))) - ((i - j : ℤ) : ℝ)| := by rw [h1]
        _ ≤ |(x - (j : ℝ)) - (y - (i : ℝ))| + |((i - j : ℤ) : ℝ)| := abs_sub _ _
        _ ≤ 1 + |((i - j : ℤ) : ℝ)| := by linarith
        _ ≤ |((i - j : ℤ) : ℝ)| + |((i - j : ℤ) : ℝ)| := by linarith
        _ = 2 * |((i - j : ℤ) : ℝ)| := by ring
    have hpow : (2 * |((i - j : ℤ) : ℝ)|) ^ (γ - 1) ≤ |x - y| ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hpos hle_dist hneg.le
    have hker_eq : discreteUnitRieszKernel γ (i - j) = |((i - j : ℤ) : ℝ)| ^ (γ - 1) := by
      rw [discreteUnitRieszKernel_def]
      have hge1 : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| ^ (1 - γ) :=
        Real.one_le_rpow hdiff_abs (sub_pos.mpr hγ₁).le
      rw [max_eq_right hge1, ← Real.rpow_neg (abs_nonneg _), neg_sub]
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), hker_eq,
      ← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hpow

/-- Strong-type `(p, q)` boundedness of the 1D unit Riesz operator `discreteUnitRieszOpENorm` on
`ℤ`, for `0 < γ < 1`, `1 < p < γ⁻¹`, and `q⁻¹ = p⁻¹ - γ`. Proved via step-function embedding into
`ℝ` and `TauCeti.exists_eLpNorm_rieszPotential_le`. -/
theorem discreteUnitRieszOp_lp_lq_bound {γ p q : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) (hpq : q⁻¹ = p⁻¹ - γ) :
    ∃ C > 0, ∀ b : ℤ → ℂ,
      eLpNorm (discreteUnitRieszOpENorm γ b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hγp : γ * p < 1 := by
    calc
      γ * p < γ * γ⁻¹ := mul_lt_mul_of_pos_left hpγ hγ₀
      _ = 1 := mul_inv_cancel₀ hγ₀.ne'
  have hq_inv_pos : 0 < q⁻¹ := by
    rw [hpq, sub_pos, inv_eq_one_div, lt_div_iff₀ hp₀]
    simpa [mul_comm] using hγp
  have hq_pos : 0 < q := inv_pos.mp hq_inv_pos
  let p₀ : ℝ≥0 := ⟨p, hp₀.le⟩
  let q₀ : ℝ≥0 := ⟨q, hq_pos.le⟩
  have hp₀_gt : 1 < p₀ := by exact_mod_cast hp₁
  have hpq₀ : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - γ / Module.finrank ℝ ℝ := by
    rw [Module.finrank_self ℝ, Nat.cast_one, div_one]
    exact hpq
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℂ)
    volume hγ₀ hp₀_gt hpq₀
  let C : ℝ := (2 : ℝ) ^ (1 - γ) * ((C₀ : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun b ↦ ?_⟩
  let F : ℝ → ℂ := fun x ↦ b ⌊x⌋
  have hF_meas : Measurable F := (measurable_of_countable b).comp Int.measurable_floor
  let I : ℤ → Set ℝ := fun i ↦ Set.Ico (i : ℝ) ((i : ℝ) + 1)
  have hI_meas : ∀ i : ℤ, MeasurableSet (I i) := fun _ ↦ measurableSet_Ico
  have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro x hx hy
    have h1 : i < j + 1 := by exact_mod_cast hx.1.trans_lt hy.2
    have h2 : j < i + 1 := by exact_mod_cast hy.1.trans_lt hx.2
    omega
  have hI_univ : ⋃ i : ℤ, I i = Set.univ := iUnion_Ico_intCast ℝ
  have hF_on : ∀ i : ℤ, ∀ x ∈ I i, F x = b i := fun i x hx ↦ by
    simp only [F, Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩]
  have hF_norm : eLpNorm F p₀ volume = eLpNorm b (ENNReal.ofReal p) Measure.count := by
    have hp₀_ne_zero : (p₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt (by exact_mod_cast hp₀))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀_ne_zero ENNReal.coe_ne_top
      hF_meas.aestronglyMeasurable, eLpNorm_ofReal_count_eq_tsum hp₀]
    congr 1
    simp only [ENNReal.coe_toReal]
    calc
      ∫⁻ x : ℝ, ‖F x‖ₑ ^ p ∂volume
        = ∫⁻ x in ⋃ i : ℤ, I i, ‖F x‖ₑ ^ p ∂volume := by rw [hI_univ, setLIntegral_univ]
      _ = ∑' i : ℤ, ∫⁻ x in I i, ‖F x‖ₑ ^ p ∂volume := lintegral_iUnion hI_meas hI_disj _
      _ = ∑' i : ℤ, ∫⁻ _ in I i, ‖b i‖ₑ ^ p ∂volume := by
          refine tsum_congr fun i ↦ setLIntegral_congr_fun (hI_meas i) fun x hx ↦ ?_
          rw [hF_on i x hx]
      _ = ∑' i : ℤ, ‖b i‖ₑ ^ p := by
          refine tsum_congr fun i ↦ ?_
          rw [setLIntegral_const, volume_Ico_intCast, mul_one]
  have hpt : ∀ j : ℤ, ∀ x ∈ I j,
      ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * discreteUnitRieszOpENorm γ b j ≤
        TauCeti.rieszPotential volume γ F x := fun j x hx ↦ by
    rw [TauCeti.rieszPotential_def, ← setLIntegral_univ, ← hI_univ,
      lintegral_iUnion hI_meas hI_disj, discreteUnitRieszOpENorm_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * (ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) *
          ‖b i‖ₑ)
        = ∫⁻ _ in I i, ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) *
            ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * ‖b i‖ₑ ∂volume := by
          rw [setLIntegral_const, volume_Ico_intCast, mul_one, mul_assoc]
      _ ≤ ∫⁻ y in I i, ‖x - y‖ₑ ^ (γ - (Module.finrank ℝ ℝ : ℝ)) * ‖F y‖ₑ ∂volume := by
          refine setLIntegral_mono' (hI_meas i) fun y hy ↦ ?_
          rw [Module.finrank_self ℝ, Nat.cast_one, hF_on i y hy]
          gcongr
          exact kernel_lower_on_unit_cubes hγ₁ hx hy
  have hq_int :
      ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) ^ q * ∑' j : ℤ, discreteUnitRieszOpENorm γ b j ^ q ≤
        ∫⁻ x : ℝ, TauCeti.rieszPotential volume γ F x ^ q ∂volume := by
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) ^ q * ∑' j : ℤ, discreteUnitRieszOpENorm γ b j ^ q
        = ∑' j : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * discreteUnitRieszOpENorm γ b j) ^ q := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      _ = ∑' j : ℤ, ∫⁻ _ in I j,
            (ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * discreteUnitRieszOpENorm γ b j) ^ q ∂volume := by
          refine tsum_congr fun j ↦ ?_
          rw [setLIntegral_const, volume_Ico_intCast, mul_one]
      _ ≤ ∑' j : ℤ, ∫⁻ x in I j, TauCeti.rieszPotential volume γ F x ^ q ∂volume := by
          refine tsum_le_tsum fun j ↦ setLIntegral_mono' (hI_meas j) fun x hx ↦ ?_
          exact ENNReal.rpow_le_rpow (hpt j x hx) hq_pos.le
      _ = ∫⁻ x : ℝ, TauCeti.rieszPotential volume γ F x ^ q ∂volume := by
          rw [← lintegral_iUnion hI_meas hI_disj, hI_univ, setLIntegral_univ]
  have hriesz_meas : AEMeasurable (TauCeti.rieszPotential volume γ F) volume :=
    TauCeti.aemeasurable_rieszPotential hF_meas.eNorm.aemeasurable
  have hq₀_ne_zero : (q₀ : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (ne_of_gt (by exact_mod_cast hq_pos))
  have hrpow_q := ENNReal.rpow_le_rpow hq_int (one_div_nonneg.mpr hq_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hrpow_q
  have hRHS_eq :
      (∫⁻ x : ℝ, TauCeti.rieszPotential volume γ F x ^ q ∂volume) ^ (1 / q) =
        eLpNorm (TauCeti.rieszPotential volume γ F) q₀ volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀_ne_zero ENNReal.coe_ne_top
      hriesz_meas.aestronglyMeasurable]
    simp only [ENNReal.coe_toReal, one_div, eNorm_eq_self]
    rfl
  have hLHS_eq :
      eLpNorm (discreteUnitRieszOpENorm γ b) (ENNReal.ofReal q) Measure.count =
        (∑' j : ℤ, ‖discreteUnitRieszOpENorm γ b j‖ₑ ^ q) ^ (1 / q) :=
    eLpNorm_ofReal_count_eq_tsum hq_pos _
  have hnorm_op :
      ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) *
          eLpNorm (discreteUnitRieszOpENorm γ b) (ENNReal.ofReal q) Measure.count ≤
        (C₀ : ℝ≥0∞) * eLpNorm b (ENNReal.ofReal p) Measure.count := by
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) *
          eLpNorm (discreteUnitRieszOpENorm γ b) (ENNReal.ofReal q) Measure.count
        = ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) *
            (∑' j : ℤ, discreteUnitRieszOpENorm γ b j ^ q) ^ (1 / q) := by
          rw [hLHS_eq]
          simp only [eNorm_eq_self]
      _ ≤ (∫⁻ x : ℝ, TauCeti.rieszPotential volume γ F x ^ q ∂volume) ^ (1 / q) := hrpow_q
      _ = eLpNorm (TauCeti.rieszPotential volume γ F) q₀ volume := hRHS_eq
      _ ≤ (C₀ : ℝ≥0∞) * eLpNorm F p₀ volume := hC₀ F
      _ = (C₀ : ℝ≥0∞) * eLpNorm b (ENNReal.ofReal p) Measure.count := by rw [hF_norm]
  have h2_mul :
      ENNReal.ofReal ((2 : ℝ) ^ (1 - γ)) * ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 - γ) + (γ - 1) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have hmul := mul_le_mul_right hnorm_op (ENNReal.ofReal ((2 : ℝ) ^ (1 - γ)))
  rw [← mul_assoc, h2_mul, one_mul, ← mul_assoc] at hmul
  refine hmul.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [C]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

private lemma discreteUnitRieszOpENNReal_lp_lq_bound {γ p q : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) (hpq : q⁻¹ = p⁻¹ - γ) :
    ∃ C > 0, ∀ f : ℤ → ℝ≥0∞,
      (∑' j : ℤ,
          (∑' i : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * f i) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * (∑' i : ℤ, f i ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, hbound⟩ := discreteUnitRieszOp_lp_lq_bound hγ₀ hγ₁ hp₁ hpγ hpq
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hγp : γ * p < 1 := by
    calc
      γ * p < γ * γ⁻¹ := mul_lt_mul_of_pos_left hpγ hγ₀
      _ = 1 := mul_inv_cancel₀ hγ₀.ne'
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, lt_div_iff₀ hp₀]
    simpa [mul_comm] using hγp)
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  by_cases htop : ∃ i₀ : ℤ, f i₀ = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hsum_top : (∑' i : ℤ, f i ^ p) ^ (1 / p) = ⊤ := by
      have hterm : f i₀ ^ p = ⊤ := by rw [hi₀, ENNReal.top_rpow_of_pos hp₀]
      have hle := le_tsum (fun i ↦ f i ^ p) i₀
      rw [hterm, top_le_iff] at hle
      rw [hle, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp₀)]
    rw [hsum_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  · push Not at htop
    let b : ℤ → ℂ := fun i ↦ ((f i).toReal : ℂ)
    have hb_enorm : ∀ i : ℤ, ‖b i‖ₑ = f i := fun i ↦ by
      simp only [b, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i)]
    have h1 := hbound b
    rw [eLpNorm_ofReal_count_eq_tsum hq_pos, eLpNorm_ofReal_count_eq_tsum hp₀] at h1
    simp_rw [eNorm_eq_self, discreteUnitRieszOpENorm_def, hb_enorm] at h1
    exact h1

end DiscreteUnitRieszOp

/-! ### 4. Main `ℓ^p(ℤ^n) → ℓ^q(ℤ^n)` Discrete Riesz Potential Theorem -/

section MainRieszBound

/-- Pointwise dominance of the `n`-dimensional discrete Riesz kernel `discreteRieszKernel n α k` by
the coordinate product of `1`-dimensional kernels `discreteUnitRieszKernel (α / n) (k l)` for
`1 ≤ n` and `0 ≤ α ≤ n`. -/
theorem discreteRieszKernel_le_prod_discreteUnitRieszKernel {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hαn : α ≤ n) (k : Fin n → ℤ) :
    discreteRieszKernel n α k ≤ ∏ l : Fin n, discreteUnitRieszKernel (α / (n : ℝ)) (k l) := by
  by_cases hk : k = 0
  · subst hk
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_nonneg : 0 ≤ 1 - α / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact hαn
  have hnorm1 : 1 ≤ latticeNorm k := one_le_latticeNorm_of_ne_zero hk
  have hnorm_pos : 0 < latticeNorm k := lt_of_lt_of_le zero_lt_one hnorm1
  have hfac : ∀ l : Fin n,
      max (1 : ℝ) (|(k l : ℝ)| ^ (1 - α / (n : ℝ))) ≤ latticeNorm k ^ (1 - α / (n : ℝ)) :=
    fun l ↦ max_le (Real.one_le_rpow hnorm1 hexp_nonneg)
      (Real.rpow_le_rpow (abs_nonneg _) (abs_coord_le_latticeNorm k l) hexp_nonneg)
  have hprod_le :
      ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ (1 - α / (n : ℝ))) ≤
        latticeNorm k ^ ((n : ℝ) - α) := by
    calc
      ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ (1 - α / (n : ℝ)))
        ≤ ∏ _l : Fin n, latticeNorm k ^ (1 - α / (n : ℝ)) := by
          gcongr with l
          exact hfac l
      _ = (latticeNorm k ^ (1 - α / (n : ℝ))) ^ n := by simp [Finset.prod_const]
      _ = latticeNorm k ^ ((1 - α / (n : ℝ)) * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le]
      _ = latticeNorm k ^ ((n : ℝ) - α) := by
          congr 1
          field_simp [hn_pos.ne']
  have hprod_pos : 0 < ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ (1 - α / (n : ℝ))) :=
    Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  simp only [discreteRieszKernel_def, hk, ↓reduceIte]
  have hinv := inv_anti₀ hprod_pos hprod_le
  rw [← Real.rpow_neg hnorm_pos.le, neg_sub] at hinv
  simpa only [discreteUnitRieszKernel_def, Finset.prod_inv_distrib] using hinv

private noncomputable def tensorUnitRieszOp (γ : ℝ) (m : ℕ) (u : (Fin m → ℤ) → ℝ≥0∞)
    (j : Fin m → ℤ) : ℝ≥0∞ :=
  ∑' i : Fin m → ℤ, (∏ l : Fin m, ENNReal.ofReal (discreteUnitRieszKernel γ (i l - j l))) * u i

private def finConsEquivRiesz (m : ℕ) : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨a, b⟩ ↦ by simp
  right_inv f := Fin.cons_self_tail f

private lemma tensorUnitRieszOp_lp_lq_bound {γ p q : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) (hpq : q⁻¹ = p⁻¹ - γ) :
    ∃ C > 0, ∀ (m : ℕ) (u : (Fin m → ℤ) → ℝ≥0∞),
      (∑' j : Fin m → ℤ, tensorUnitRieszOp γ m u j ^ q) ^ (1 / q) ≤
        ENNReal.ofReal (C ^ m) * (∑' i : Fin m → ℤ, u i ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, h1d⟩ := discreteUnitRieszOpENNReal_lp_lq_bound hγ₀ hγ₁ hp₁ hpγ hpq
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hγp : γ * p < 1 := by
    calc
      γ * p < γ * γ⁻¹ := mul_lt_mul_of_pos_left hpγ hγ₀
      _ = 1 := mul_inv_cancel₀ hγ₀.ne'
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, lt_div_iff₀ hp₀]
    simpa [mul_comm] using hγp)
  have hpq_le : p ≤ q := by
    rw [← inv_le_inv₀ hq_pos hp₀, hpq]
    linarith
  have hqp_ge : 1 ≤ q / p := (one_le_div hp₀).mpr hpq_le
  refine ⟨C, hC_pos, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro u
    have h0 : ∀ j : Fin 0 → ℤ, tensorUnitRieszOp γ 0 u j = u 0 := fun j ↦ by
      rw [tensorUnitRieszOp, tsum_fintype, Finset.sum_eq_single (0 : Fin 0 → ℤ)
        (fun i _ hi ↦ False.elim (hi (Subsingleton.elim i 0)))
        (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
      simp
    rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun i hi ↦ False.elim (hi (Subsingleton.elim i 0))),
      tsum_eq_single (0 : Fin 0 → ℤ) (fun i hi ↦ False.elim (hi (Subsingleton.elim i 0))),
      h0 0, pow_zero, ENNReal.ofReal_one, one_mul]
    simp [← ENNReal.rpow_mul, hp₀.ne', hq_pos.ne']
  | succ m ih =>
    intro u
    let v : ℤ → (Fin m → ℤ) → ℝ≥0∞ := fun i₀ i' ↦ u (Fin.cons i₀ i')
    have hsplit : ∀ (j₀ : ℤ) (j' : Fin m → ℤ),
        tensorUnitRieszOp γ (m + 1) u (Fin.cons j₀ j') =
          ∑' i₀ : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i₀ - j₀)) *
            tensorUnitRieszOp γ m (v i₀) j' := fun j₀ j' ↦ by
      rw [tensorUnitRieszOp, ← (finConsEquivRiesz m).tsum_eq, tsum_prod']
      refine tsum_congr fun i₀ ↦ ?_
      rw [tensorUnitRieszOp, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun i' ↦ ?_
      simp only [finConsEquivRiesz, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        v, mul_assoc]
      rfl
    have hLHS :
        ∑' j : Fin (m + 1) → ℤ, tensorUnitRieszOp γ (m + 1) u j ^ q =
          ∑' j' : Fin m → ℤ, ∑' j₀ : ℤ,
            (∑' i₀ : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i₀ - j₀)) *
              tensorUnitRieszOp γ m (v i₀) j') ^ q := by
      rw [← (finConsEquivRiesz m).tsum_eq, tsum_prod', tsum_comm]
      refine tsum_congr fun j' ↦ tsum_congr fun j₀ ↦ ?_
      simp only [finConsEquivRiesz, Equiv.coe_fn_mk, hsplit]
    have h1d_pow : ∀ j' : Fin m → ℤ,
        ∑' j₀ : ℤ, (∑' i₀ : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i₀ - j₀)) *
          tensorUnitRieszOp γ m (v i₀) j') ^ q ≤
          ENNReal.ofReal C ^ q * (∑' i₀ : ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ p) ^ (q / p) :=
      fun j' ↦ by
        have h := ENNReal.rpow_le_rpow (h1d (fun i₀ ↦ tensorUnitRieszOp γ m (v i₀) j')) hq_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h
        simpa [div_eq_mul_inv, mul_comm q] using h
    have hstep1 :
        (∑' j : Fin (m + 1) → ℤ, tensorUnitRieszOp γ (m + 1) u j ^ q) ^ (1 / q) ≤
          ENNReal.ofReal C *
            (∑' j' : Fin m → ℤ,
              (∑' i₀ : ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ p) ^ (q / p)) ^ (1 / q) := by
      have hsum := tsum_le_tsum h1d_pow
      rw [ENNReal.tsum_mul_left, ← hLHS] at hsum
      have hr := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq_pos.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hr
      exact hr
    have hmink :
        (∑' j' : Fin m → ℤ, (∑' i₀ : ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ p) ^ (q / p)) ^ (p / q) ≤
          ∑' i₀ : ℤ, (∑' j' : Fin m → ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ q) ^ (p / q) := by
      have hm := TauCeti.lintegral_Lp_lintegral_le
        (μ := (Measure.count : Measure (Fin m → ℤ)))
        (ν := (Measure.count : Measure ℤ))
        (f := fun j' i₀ ↦ tensorUnitRieszOp γ m (v i₀) j' ^ p)
        (measurable_of_countable _).aemeasurable hqp_ge
      simp only [lintegral_count, one_div, inv_div] at hm
      refine hm.trans_eq ?_
      refine tsum_congr fun i₀ ↦ ?_
      congr 1
      refine tsum_congr fun j' ↦ ?_
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₀.ne']
    have hih_pow :
        ∑' i₀ : ℤ, (∑' j' : Fin m → ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ q) ^ (p / q) ≤
          ENNReal.ofReal (C ^ m) ^ p * ∑' i : Fin (m + 1) → ℤ, u i ^ p := by
      have hterm : ∀ i₀ : ℤ,
          (∑' j' : Fin m → ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ q) ^ (p / q) ≤
            ENNReal.ofReal (C ^ m) ^ p * ∑' i' : Fin m → ℤ, v i₀ i' ^ p := fun i₀ ↦ by
        have h := ENNReal.rpow_le_rpow (ih (v i₀)) hp₀.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h
        simpa [div_eq_mul_inv, mul_comm p] using h
      calc
        ∑' i₀ : ℤ, (∑' j' : Fin m → ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ q) ^ (p / q)
          ≤ ∑' i₀ : ℤ, ENNReal.ofReal (C ^ m) ^ p * ∑' i' : Fin m → ℤ, v i₀ i' ^ p :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (C ^ m) ^ p * ∑' i₀ : ℤ, ∑' i' : Fin m → ℤ, u (Fin.cons i₀ i') ^ p :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (C ^ m) ^ p * ∑' i : Fin (m + 1) → ℤ, u i ^ p := by
            rw [← (finConsEquivRiesz m).tsum_eq, tsum_prod']
            rfl
    have hr_mink := ENNReal.rpow_le_rpow (hmink.trans hih_pow) (one_div_nonneg.mpr hp₀.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le)] at hr_mink
    conv_lhs at hr_mink => rw [← ENNReal.rpow_mul]
    conv_rhs at hr_mink => rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
    rw [show p / q * (1 / p) = 1 / q by field_simp [hp₀.ne', hq_pos.ne']] at hr_mink
    calc
      (∑' j : Fin (m + 1) → ℤ, tensorUnitRieszOp γ (m + 1) u j ^ q) ^ (1 / q)
        ≤ ENNReal.ofReal C *
            (∑' j' : Fin m → ℤ,
              (∑' i₀ : ℤ, tensorUnitRieszOp γ m (v i₀) j' ^ p) ^ (q / p)) ^ (1 / q) := hstep1
      _ ≤ ENNReal.ofReal C *
            (ENNReal.ofReal (C ^ m) * (∑' i : Fin (m + 1) → ℤ, u i ^ p) ^ (1 / p)) :=
          mul_le_mul_right hr_mink _
      _ = ENNReal.ofReal (C ^ (m + 1)) * (∑' i : Fin (m + 1) → ℤ, u i ^ p) ^ (1 / p) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le, pow_succ']

/-- Main `ℓ^p(ℤ^n) → ℓ^q(ℤ^n)` boundedness theorem for `discreteRieszPotentialENorm`: for
`1 ≤ n`, `0 < α < n`, `1 < p < n / α`, and `q⁻¹ = p⁻¹ - α / n`, there exists `C > 0` such that
`‖I_α |b|‖_{ℓ^q(ℤ^n)} ≤ C ‖b‖_{ℓ^p(ℤ^n)}` for all `b : (Fin n → ℤ) → ℂ`. -/
theorem discreteRieszPotential_lp_lq_bound {n : ℕ} (hn : 1 ≤ n) {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > 0, ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteRieszPotentialENorm α b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set γ : ℝ := α / (n : ℝ)
  have hγ₀ : 0 < γ := div_pos hα₀ hn_pos
  have hγ₁ : γ < 1 := (div_lt_one hn_pos).mpr hαn
  have hpγ : p < γ⁻¹ := by
    rwa [inv_div]
  obtain ⟨C₁, hC₁_pos, hT⟩ := tensorUnitRieszOp_lp_lq_bound hγ₀ hγ₁ hp₁ hpγ hpq
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hαp : α * p < (n : ℝ) := by linarith [(lt_div_iff₀ hα₀).mp hpα]
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, div_lt_div_iff₀ hn_pos hp₀]
    linarith)
  refine ⟨C₁ ^ n, pow_pos hC₁_pos n, fun b ↦ ?_⟩
  have hdom : ∀ j : Fin n → ℤ,
      discreteRieszPotentialENorm α b j ≤ tensorUnitRieszOp γ n (fun i ↦ ‖b i‖ₑ) j := fun j ↦ by
    rw [discreteRieszPotentialENorm_def, tensorUnitRieszOp]
    refine tsum_le_tsum fun i ↦ ?_
    gcongr
    have hker := discreteRieszKernel_le_prod_discreteUnitRieszKernel hn hαn.le (i - j)
    have hof := ENNReal.ofReal_le_ofReal hker
    rwa [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ discreteUnitRieszKernel_nonneg γ _)] at hof
  have hq_le :
      eLpNorm (discreteRieszPotentialENorm α b) (ENNReal.ofReal q) Measure.count ≤
        (∑' j : Fin n → ℤ, tensorUnitRieszOp γ n (fun i ↦ ‖b i‖ₑ) j ^ q) ^ (1 / q) := by
    rw [eLpNorm_ofReal_count_eq_tsum hq_pos]
    simp only [eNorm_eq_self]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow (hdom j) hq_pos.le)
      (one_div_nonneg.mpr hq_pos.le)
  refine hq_le.trans ((hT n (fun i ↦ ‖b i‖ₑ)).trans_eq ?_)
  rw [eLpNorm_ofReal_count_eq_tsum hp₀]

/-- Strong-type `(p, q)` boundedness of the `ℂ`-valued discrete Riesz potential
`discreteRieszPotential` on `ℓ^p(ℤ^n) → ℓ^q(ℤ^n)` for `1 ≤ n`, `0 < α < n`, `1 < p < n / α`,
and `q⁻¹ = p⁻¹ - α / n`. -/
theorem eLpNorm_discreteRieszPotential_le {n : ℕ} (hn : 1 ≤ n) {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < n) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > 0, ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  obtain ⟨C, hC_pos, hbound⟩ := discreteRieszPotential_lp_lq_bound hn hα₀ hαn hp₁ hpα hpq
  refine ⟨C, hC_pos, fun b ↦ ?_⟩
  refine (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun j ↦ ?_).trans
    (hbound b)
  rw [eNorm_eq_self]
  exact enorm_discreteRieszPotential_le α b j

/-! ### 5. Endpoint Sharpness Witnesses -/

private def rieszDyadicBlock (n m : ℕ) (hn : 1 ≤ n) : Finset (Fin n → ℤ) :=
  let i0 : Fin n := ⟨0, hn⟩
  Fintype.piFinset fun l : Fin n ↦
    if l = i0 then Finset.Ico ((2 ^ m : ℕ) : ℤ) ((2 ^ (m + 1) : ℕ) : ℤ)
    else Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ)

private lemma card_rieszDyadicBlock (n m : ℕ) (hn : 1 ≤ n) :
    (rieszDyadicBlock n m hn).card = 2 ^ (m * n) := by
  rw [rieszDyadicBlock, Fintype.card_piFinset]
  have hcard : ∀ l : Fin n,
      (if l = (⟨0, hn⟩ : Fin n)
        then Finset.Ico ((2 ^ m : ℕ) : ℤ) ((2 ^ (m + 1) : ℕ) : ℤ)
        else Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ)).card = 2 ^ m := fun l ↦ by
    split_ifs <;> rw [Int.card_Ico]
    · have h2 : ((2 ^ (m + 1) : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
        push_cast [pow_succ']
        ring
      rw [h2, Int.toNat_natCast]
    · rw [sub_zero, Int.toNat_natCast]
  simp_rw [hcard]
  rw [Finset.prod_const, Finset.card_fin, ← pow_mul]

private lemma rieszDyadicBlock_disjoint (n : ℕ) (hn : 1 ≤ n) :
    Pairwise (fun m₁ m₂ ↦ Disjoint (rieszDyadicBlock n m₁ hn) (rieszDyadicBlock n m₂ hn)) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂
  · exact (this n hn hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [rieszDyadicBlock, Fintype.mem_piFinset] at hj1 hj2
  have h1 := hj1 ⟨0, hn⟩
  have h2 := hj2 ⟨0, hn⟩
  simp only [↓reduceIte, Finset.mem_Ico] at h1 h2
  have hpow : ((2 ^ (m₁ + 1) : ℕ) : ℤ) ≤ ((2 ^ m₂ : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hlt
  omega

private lemma rieszDyadicBlock_norm_le_and_ne_zero (n m : ℕ) (hn : 1 ≤ n) {j : Fin n → ℤ}
    (hj : j ∈ rieszDyadicBlock n m hn) :
    latticeNorm j ≤ 2 * √(n : ℝ) * (2 : ℝ) ^ m ∧ j ≠ 0 := by
  rw [rieszDyadicBlock, Fintype.mem_piFinset] at hj
  have h0 := hj ⟨0, hn⟩
  simp only [↓reduceIte, Finset.mem_Ico] at h0
  have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  have hjne : j ≠ 0 := by
    intro heq
    have h0eq : (0 : ℤ) = j ⟨0, hn⟩ := by simp [heq]
    omega
  refine ⟨?_, hjne⟩
  have hle : latticeNorm j ≤ √(n : ℝ) * (2 : ℝ) ^ (m + 1) := by
    refine latticeNorm_le_sqrt_mul_of_forall_abs_le (by positivity) fun l ↦ ?_
    have hl := hj l
    split_ifs at hl
    · rw [Finset.mem_Ico] at hl
      have hpow : (0 : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by positivity
      have hl' : |(j l : ℝ)| ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast abs_le.mpr ⟨by linarith, hl.2.le⟩
      simpa using hl'
    · rw [Finset.mem_Ico] at hl
      have hp1 : ((2 ^ m : ℕ) : ℤ) ≤ ((2 ^ (m + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      have hl' : |(j l : ℝ)| ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast abs_le.mpr ⟨by linarith, by linarith⟩
      simpa using hl'
  calc
    latticeNorm j ≤ √(n : ℝ) * (2 : ℝ) ^ (m + 1) := hle
    _ = 2 * √(n : ℝ) * (2 : ℝ) ^ m := by rw [pow_succ']; ring

/-- Endpoint sharpness witness (`p = 1`): for `1 ≤ n` and `α < n`, the point mass
`δ₀ ∈ ℓ¹(ℤ^n)` fails to map into `ℓ^{n/(n - α)}(ℤ^n)` under `I_α`, since
`∑_j (discreteRieszPotentialENorm α δ₀ j)^{n/(n-α)} = ⊤`. -/
theorem not_eLpNorm_discreteRieszPotentialENorm_single_one_lt_top {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hαn : α < n) :
    eLpNorm (discreteRieszPotentialENorm α (fun i : Fin n → ℤ ↦ if i = 0 then (1 : ℂ) else 0))
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count =
      ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnα_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  set q : ℝ := (n : ℝ) / ((n : ℝ) - α)
  have hq_pos : 0 < q := div_pos hn_pos hnα_pos
  have hq_exp : (α - (n : ℝ)) * q = -(n : ℝ) := by
    dsimp only [q]
    field_simp [hnα_pos.ne']
    ring
  rw [eLpNorm_ofReal_count_eq_tsum hq_pos]
  simp only [eNorm_eq_self]
  let d0 : (Fin n → ℤ) → ℂ := fun i ↦ if i = 0 then 1 else 0
  have heval : ∀ j : Fin n → ℤ,
      discreteRieszPotentialENorm α d0 j = ENNReal.ofReal (discreteRieszKernel n α (-j)) := by
    intro j
    rw [discreteRieszPotentialENorm_def, tsum_eq_single (0 : Fin n → ℤ) fun i hi ↦ by simp [d0, hi]]
    simp [d0]
  let c0 : ℝ := (2 * √(n : ℝ)) ^ (-(n : ℝ))
  have hc0_pos : 0 < c0 := by positivity
  have hblock : ∀ m : ℕ, ENNReal.ofReal c0 ≤
      ∑ j ∈ rieszDyadicBlock n m hn, discreteRieszPotentialENorm α d0 j ^ q := fun m ↦ by
    have hterm : ∀ j ∈ rieszDyadicBlock n m hn,
        ENNReal.ofReal (c0 * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))) ≤
          discreteRieszPotentialENorm α d0 j ^ q := fun j hj ↦ by
      obtain ⟨hle, hjne⟩ := rieszDyadicBlock_norm_le_and_ne_zero n m hn hj
      have hnorm_pos : 0 < latticeNorm j := latticeNorm_pos_iff.mpr hjne
      have hpow_le : (2 * √(n : ℝ) * (2 : ℝ) ^ m) ^ (-(n : ℝ)) ≤ latticeNorm j ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hnorm_pos hle (neg_nonpos.mpr (Nat.cast_nonneg n))
      have hreal_lb : c0 * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ)) ≤
          (discreteRieszKernel n α (-j)) ^ q := by
        rw [discreteRieszKernel_neg, discreteRieszKernel_def]
        simp only [hjne, ↓reduceIte]
        rw [← Real.rpow_mul hnorm_pos.le, hq_exp]
        calc
          c0 * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))
            = (2 * √(n : ℝ)) ^ (-(n : ℝ)) * ((2 : ℝ) ^ m) ^ (-(n : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
              simp [c0, mul_comm]
          _ = (2 * √(n : ℝ) * (2 : ℝ) ^ m) ^ (-(n : ℝ)) := by
              rw [Real.mul_rpow (by positivity) (pow_nonneg (by norm_num) m)]
          _ ≤ latticeNorm j ^ (-(n : ℝ)) := hpow_le
      rw [heval j, ENNReal.ofReal_rpow_of_nonneg (discreteRieszKernel_nonneg n α (-j)) hq_pos.le]
      exact ENNReal.ofReal_le_ofReal hreal_lb
    calc
      ENNReal.ofReal c0
        = ENNReal.ofReal ((2 ^ (m * n) : ℕ) * (c0 * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ)))) := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m * n),
            mul_left_comm, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
      _ = ((rieszDyadicBlock n m hn).card : ℝ≥0∞) *
            ENNReal.ofReal (c0 * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))) := by
          rw [card_rieszDyadicBlock, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ = ∑ _j ∈ rieszDyadicBlock n m hn,
            ENNReal.ofReal (c0 * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ rieszDyadicBlock n m hn, discreteRieszPotentialENorm α d0 j ^ q :=
          Finset.sum_le_sum hterm
  have htsum_top : ∑' j : Fin n → ℤ, discreteRieszPotentialENorm α d0 j ^ q = ⊤ := by
    rw [← top_le_iff]
    by_contra hlt
    have hne : ∑' j : Fin n → ℤ, discreteRieszPotentialENorm α d0 j ^ q ≠ ⊤ :=
      fun h ↦ hlt (le_of_eq h.symm)
    have hK_bound : ∀ K : ℕ, (K : ℝ) * c0 ≤
        (∑' j : Fin n → ℤ, discreteRieszPotentialENorm α d0 j ^ q).toReal := fun K ↦ by
      have hK_enn : (K : ℝ≥0∞) * ENNReal.ofReal c0 ≤
          ∑' j : Fin n → ℤ, discreteRieszPotentialENorm α d0 j ^ q := calc
        (K : ℝ≥0∞) * ENNReal.ofReal c0 = ∑ _m ∈ Finset.range K, ENNReal.ofReal c0 := by
            simp [nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range K,
              ∑ j ∈ rieszDyadicBlock n m hn, discreteRieszPotentialENorm α d0 j ^ q :=
            Finset.sum_le_sum fun m _ ↦ hblock m
        _ = ∑ j ∈ (Finset.range K).biUnion (fun m ↦ rieszDyadicBlock n m hn),
              discreteRieszPotentialENorm α d0 j ^ q := by
            rw [Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ rieszDyadicBlock_disjoint n hn hne]
        _ ≤ ∑' j : Fin n → ℤ, discreteRieszPotentialENorm α d0 j ^ q := sum_le_tsum _
      have htr := ENNReal.toReal_mono hne hK_enn
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0_pos.le] using htr
    obtain ⟨K, hK⟩ := exists_nat_gt
      ((∑' j : Fin n → ℤ, discreteRieszPotentialENorm α d0 j ^ q).toReal / c0)
    exact ((div_lt_iff₀ hc0_pos).mp hK).not_ge (hK_bound K)
  rw [htsum_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq_pos)]

/-- Sharpness witness for `α < n` in `discreteFractionalMaximalENorm`: for `1 ≤ n` and `n < α`,
`discreteFractionalMaximalENorm α δ₀ 0 = ⊤`. -/
theorem discreteFractionalMaximalENorm_gt_dim_single {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : (n : ℝ) < α) :
    discreteFractionalMaximalENorm α (fun i : Fin n → ℤ ↦ if i = 0 then (1 : ℂ) else 0) 0 = ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let d0 : (Fin n → ℤ) → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hexp_pos : 0 < (α / (n : ℝ) - 1) * (n : ℝ) :=
    mul_pos (sub_pos.mpr ((one_lt_div hn_pos).mpr hα)) hn_pos
  have hterm : ∀ m : ℕ,
      (((discreteSymmCube (0 : Fin n → ℤ) m).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
          ∑ i ∈ discreteSymmCube (0 : Fin n → ℤ) m, ‖d0 i‖ₑ =
        ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) ^ ((α / (n : ℝ) - 1) * (n : ℝ))) := fun m ↦ by
    have hsum : ∑ i ∈ discreteSymmCube (0 : Fin n → ℤ) m, ‖d0 i‖ₑ = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n → ℤ)]
      · simp [d0]
      · intro i _ hi
        simp [d0, hi]
      · intro h0
        exact False.elim (h0 (self_mem_discreteSymmCube 0 m))
    rw [hsum, mul_one, card_discreteSymmCube]
    have hpos_base : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [← ENNReal.ofReal_natCast ((2 * m + 1) ^ n), Nat.cast_pow,
      ENNReal.ofReal_rpow_of_pos (pow_pos hpos_base n),
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (pow_pos hpos_base n) _),
      ← Real.rpow_neg (pow_nonneg hpos_base.le n), ← Real.rpow_natCast,
      ← Real.rpow_mul hpos_base.le]
    congr 2
    ring
  rw [← top_le_iff]
  by_contra hlt
  have hne : discreteFractionalMaximalENorm α d0 0 ≠ ⊤ := fun h ↦ hlt (le_of_eq h.symm)
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((discreteFractionalMaximalENorm α d0 0).toReal ^ (((α / (n : ℝ) - 1) * (n : ℝ))⁻¹))
  have hM_le : (M : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * M + 1)
  have hbase : (discreteFractionalMaximalENorm α d0 0).toReal ^
      (((α / (n : ℝ) - 1) * (n : ℝ))⁻¹) < ((2 * M + 1 : ℕ) : ℝ) := hM.trans_le hM_le
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hbase hexp_pos
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one] at hpow
  have hle : ENNReal.ofReal (((2 * M + 1 : ℕ) : ℝ) ^ ((α / (n : ℝ) - 1) * (n : ℝ))) ≤
      discreteFractionalMaximalENorm α d0 0 := by
    rw [← hterm M, discreteFractionalMaximalENorm_def]
    exact le_iSup (fun r ↦
      (((discreteSymmCube (0 : Fin n → ℤ) r).card : ℝ≥0∞) ^ (1 - α / (n : ℝ)))⁻¹ *
        ∑ i ∈ discreteSymmCube (0 : Fin n → ℤ) r, ‖d0 i‖ₑ) M
  have htr := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at htr
  linarith

end MainRieszBound

end MeasureTheory
