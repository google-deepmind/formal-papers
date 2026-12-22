module

public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Analysis.SpecialFunctions.MeijerG

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Meijer $G$-Kernel Specializations, Vertical-Strip Bounds, and Mellin Contour Shifts

This module provides reusable complex-analytic infrastructure for Mellin–Barnes contour
representations of Meijer $G$-functions and generalized hypergeometric functions on top of
`Complex.meijerGKernel` and `MeasureTheory.holomorphicMellinInv`:

1. **Kernel specializations and vertical-strip Stirling bounds**
   (`Complex.meijerGKernel_one_p_eq`, `Complex.meijerGKernel_four_one_eq`,
   `Complex.exists_vertical_strip_meijerGKernel_bounds`): explicit Gamma-quotient reductions for
   $K^{1,p}_{p,q+1}$ and $K^{4,1}_{4,4}$ together with uniform vertical-strip Stirling upper bounds
   for `Complex.meijerGKernel` with arbitrary complex parameters.
2. **Multi-pole rectangle residue theorem and vertical contour shift**
   (`Complex.integral_boundary_rect_eq_of_simple_poles`,
   `MeasureTheory.holomorphicMellinInv_sub_eq_of_simple_poles`): Cauchy residue evaluation around
   an axis-aligned rectangle containing finitely many simple poles, and the resulting vertical
   contour-shift identity for `MeasureTheory.holomorphicMellinInv`.
3. **Simple-pole residue limits for the Gamma function**
   (`Complex.tendsto_gamma_sub_residue_neg_nat`,
   `Complex.tendsto_gamma_one_sub_sub_residue_nat_succ`,
   `Complex.tendsto_mul_holomorphic_sub_residue`): punctured-neighborhood Laurent residue limits
   for $\Gamma(u)$ at $u = -k$, $\Gamma(1 - u)$ at $u = n + 1$, and products of a simple-pole
   function with a holomorphic factor.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Complex.meijerGKernel_one_p_eq`, `Complex.meijerGKernel_four_one_eq`,
  `Complex.exists_vertical_strip_meijerGKernel_bounds`
* `Complex.integral_boundary_rect_eq_of_simple_poles`,
  `MeasureTheory.holomorphicMellinInv_sub_eq_of_simple_poles`
* `Complex.tendsto_gamma_sub_residue_neg_nat`,
  `Complex.tendsto_gamma_one_sub_sub_residue_nat_succ`,
  `Complex.tendsto_mul_holomorphic_sub_residue`

## References

* K. A. Penson, K. Górska, A. Horzela, G. H. E. Duchamp, *Hausdorff moment problem for
  combinatorial numbers of Brown and Tutte: exact solution*, arXiv:2209.06574 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology Interval

namespace Complex

/-! ### 1. Kernel specializations and vertical-strip Stirling bounds -/

/-- Gamma-quotient expansion of
`Complex.meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j))`:
$K^{1,p}_{p,q+1}(1 - a, 0 :: 1 - b; u) =
\Gamma(u)\,\prod_i \Gamma(a_i - u) / \prod_j \Gamma(b_j - u)$. -/
theorem meijerGKernel_one_p_eq {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (u : ℂ) :
    meijerGKernel 1 p (fun i ↦ 1 - a i) (Fin.cons 0 (fun j ↦ 1 - b j)) u =
      Gamma u * ((∏ i : Fin p, Gamma (a i - u)) / (∏ j : Fin q, Gamma (b j - u))) := by
  let b' : Fin (q + 1) → ℂ := Fin.cons 0 (fun j ↦ 1 - b j)
  change meijerGKernel 1 p (fun i ↦ 1 - a i) b' u = _
  rw [meijerGKernel_def, Fin.prod_univ_succ]
  have h1 : (∏ j : Fin q, if (j.succ).val < 1 then Gamma (b' j.succ + u)
      else (Gamma (1 - b' j.succ - u))⁻¹) = (∏ j : Fin q, Gamma (b j - u))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right_iff.mpr (by simp)]
    simp only [b', Fin.cons_succ, sub_sub_cancel]
  have h2 : (∏ i : Fin p, if i.val < p then Gamma (1 - (1 - a i) - u)
      else (Gamma (1 - a i + u))⁻¹) = ∏ i : Fin p, Gamma (a i - u) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]; ring_nf
  rw [h1, h2]
  simp only [b', Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, Fin.cons_zero, zero_add, div_eq_mul_inv]
  ring

/-- Gamma-quotient expansion of `Complex.meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))`
when `α 0 = 0`:
$K^{4,1}_{4,4}(\alpha, \beta; u) = \Gamma(1 - u)\,\prod_{j=0}^3 \Gamma(\beta_j + u) /
\prod_{i \in \{1, 2, 3\}} \Gamma(\alpha_i + u)$. -/
theorem meijerGKernel_four_one_eq (α β : Fin 4 → ℝ) (hα0 : α 0 = 0) (u : ℂ) :
    meijerGKernel 4 1 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) u =
      Gamma (1 - u) *
        ((∏ j : Fin 4, Gamma ((β j : ℂ) + u)) /
          (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), Gamma ((α i : ℂ) + u))) := by
  rw [meijerGKernel_def]
  have hnum : (∏ j : Fin 4, if j.val < 4 then Gamma ((β j : ℂ) + u)
      else (Gamma (1 - (β j : ℂ) - u))⁻¹) = ∏ j : Fin 4, Gamma ((β j : ℂ) + u) :=
    Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd j.isLt h)
  have hsplit : (Finset.univ : Finset (Fin 4)) = insert 0 ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hnotmem : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hden : (∏ i : Fin 4, if i.val < 1 then Gamma (1 - (α i : ℂ) - u)
      else (Gamma ((α i : ℂ) + u))⁻¹) =
      Gamma (1 - u) * (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), Gamma ((α i : ℂ) + u))⁻¹ := by
    rw [hsplit, Finset.prod_insert hnotmem]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, hα0, ofReal_zero, sub_zero]
    congr 1
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi0 : ¬ i.val < 1 := by fin_cases i <;> simp at hi ⊢
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)
  rw [hnum, hden, div_eq_mul_inv]
  ring

private lemma exists_rpow_shifted_bounds (e₀ e₁ M : ℝ) (hM : 0 ≤ M) :
    ∃ d₁ d₂ T₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 2 * M + 2 ≤ T₀ ∧
      ∀ e ∈ Icc e₀ e₁, ∀ t τ : ℝ, T₀ ≤ |t| → |τ - t| ≤ M →
        d₁ * |t| ^ e ≤ |τ| ^ e ∧ |τ| ^ e ≤ d₂ * |t| ^ e := by
  let E : ℝ := max |e₀| |e₁|
  refine ⟨(1 / 2 : ℝ) ^ E, (2 : ℝ) ^ E, 2 * M + 2, by positivity, by positivity, le_rfl,
    fun e he t τ ht hτt ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith
  have hτ_lo : (1 / 2 : ℝ) * |t| ≤ |τ| := by
    have h1 : |t| - |τ| ≤ |τ - t| := by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub t τ
    linarith
  have hτ_hi : |τ| ≤ (3 / 2 : ℝ) * |t| := by
    have h1 : |τ| - |t| ≤ |τ - t| := abs_sub_abs_le_abs_sub τ t
    linarith
  have hτ_pos : 0 < |τ| := by linarith
  have he_bounds := abs_le.mp (abs_le.mpr
    ⟨by linarith [he.1, neg_abs_le e₀, le_max_left |e₀| |e₁|],
     by linarith [he.2, le_abs_self e₁, le_max_right |e₀| |e₁|]⟩ : |e| ≤ E)
  rcases le_total 0 e with he0 | he0
  · have hlo1 := Real.rpow_le_rpow (by positivity) hτ_lo he0
    have hhi1 := Real.rpow_le_rpow hτ_pos.le hτ_hi he0
    rw [Real.mul_rpow (by positivity) ht_pos.le] at hlo1 hhi1
    have h32 : (3 / 2 : ℝ) ^ e ≤ (2 : ℝ) ^ E :=
      (Real.rpow_le_rpow (by positivity) (by norm_num) he0).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) he_bounds.2)
    exact ⟨(mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) he_bounds.2)
        (Real.rpow_nonneg ht_pos.le _)).trans hlo1,
      hhi1.trans (mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg ht_pos.le _))⟩
  · have hlo1 := Real.rpow_le_rpow_of_nonpos hτ_pos hτ_hi he0
    have hhi1 := Real.rpow_le_rpow_of_nonpos (by positivity) hτ_lo he0
    rw [Real.mul_rpow (by positivity) ht_pos.le] at hlo1 hhi1
    have h12 : (1 / 2 : ℝ) ^ E ≤ (3 / 2 : ℝ) ^ e := by
      calc (1 / 2 : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ (-e) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by linarith)
        _ = 2 ^ e := by
            rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity), inv_inv]
        _ ≤ (3 / 2 : ℝ) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) (by norm_num) he0
    have h32 : (1 / 2 : ℝ) ^ e ≤ (2 : ℝ) ^ E := by
      calc (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-e) := by
            rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        _ ≤ (2 : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact ⟨(mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg ht_pos.le _)).trans hlo1,
      hhi1.trans (mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg ht_pos.le _))⟩

private lemma exists_shifted_vertical_strip_Gamma_add_bounds (w : ℂ) (σ₀ σ₁ : ℝ) :
    ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ (w.re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) ≤
          ‖Gamma (w + ((σ : ℂ) + (t : ℂ) * I))‖ ∧
        ‖Gamma (w + ((σ : ℂ) + (t : ℂ) * I))‖ ≤
          c₂ * |t| ^ (w.re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg⟩ := exists_vertical_strip_Gamma_bounds (w.re + σ₀) (w.re + σ₁)
  obtain ⟨d₁, d₂, T₀, hd₁, hd₂, hT₀, hrpow⟩ :=
    exists_rpow_shifted_bounds (w.re + σ₀ - 1 / 2) (w.re + σ₁ - 1 / 2) |w.im| (abs_nonneg _)
  let K : ℝ := Real.exp (Real.pi * |w.im| / 2)
  refine ⟨g₁ * d₁ / K, g₂ * d₂ * K, T₀, by positivity, by positivity,
    by linarith [abs_nonneg w.im], fun σ hσ t ht ↦ ?_⟩
  have hshift : w + ((σ : ℂ) + (t : ℂ) * I) =
      ((w.re + σ : ℝ) : ℂ) + ((w.im + t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [add_assoc]
  have hτ1 : 1 ≤ |w.im + t| := by
    have h1 : |t| - |w.im + t| ≤ |(w.im + t) - t| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub t (w.im + t)
    simp only [add_sub_cancel_right] at h1; linarith [abs_nonneg w.im]
  obtain ⟨hγ_lo, hγ_hi⟩ := hg (w.re + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (w.im + t) hτ1
  obtain ⟨hr_lo, hr_hi⟩ := hrpow (w.re + σ - 1 / 2)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t (w.im + t) ht (by simp)
  have hexp_lo : K⁻¹ * Real.exp (-Real.pi * |t| / 2) ≤ Real.exp (-Real.pi * |w.im + t| / 2) := by
    dsimp only [K]; rw [← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_add_le w.im t, Real.pi_pos])
  have hexp_hi : Real.exp (-Real.pi * |w.im + t| / 2) ≤ K * Real.exp (-Real.pi * |t| / 2) := by
    dsimp only [K]; rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |t| - |w.im + t| ≤ |w.im| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub t (w.im + t)
    nlinarith [Real.pi_pos]
  rw [hshift]
  refine ⟨?_, ?_⟩
  · calc g₁ * d₁ / K * |t| ^ (w.re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)
        = g₁ * (d₁ * |t| ^ (w.re + σ - 1 / 2)) * (K⁻¹ * Real.exp (-Real.pi * |t| / 2)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ g₁ * |w.im + t| ^ (w.re + σ - 1 / 2) * Real.exp (-Real.pi * |w.im + t| / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_lo hg₁.le) hexp_lo (by positivity)
            (by positivity)
      _ ≤ ‖Gamma (((w.re + σ : ℝ) : ℂ) + ((w.im + t : ℝ) : ℂ) * I)‖ := hγ_lo
  · calc ‖Gamma (((w.re + σ : ℝ) : ℂ) + ((w.im + t : ℝ) : ℂ) * I)‖
        ≤ g₂ * |w.im + t| ^ (w.re + σ - 1 / 2) * Real.exp (-Real.pi * |w.im + t| / 2) := hγ_hi
      _ ≤ g₂ * (d₂ * |t| ^ (w.re + σ - 1 / 2)) * (K * Real.exp (-Real.pi * |t| / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_hi hg₂.le) hexp_hi (by positivity)
            (by positivity)
      _ = g₂ * d₂ * K * |t| ^ (w.re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by ring

private lemma exists_shifted_vertical_strip_Gamma_sub_bounds (w : ℂ) (σ₀ σ₁ : ℝ) :
    ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ (w.re - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) ≤
          ‖Gamma (w - ((σ : ℂ) + (t : ℂ) * I))‖ ∧
        ‖Gamma (w - ((σ : ℂ) + (t : ℂ) * I))‖ ≤
          c₂ * |t| ^ (w.re - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨c₁, c₂, T₀, hc₁, hc₂, hT₀, h⟩ :=
    exists_shifted_vertical_strip_Gamma_add_bounds w (-σ₁) (-σ₀)
  refine ⟨c₁, c₂, T₀, hc₁, hc₂, hT₀, fun σ hσ t ht ↦ ?_⟩
  rw [show w - ((σ : ℂ) + (t : ℂ) * I) = w + (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) by
    push_cast; ring]
  simpa [sub_eq_add_neg] using
    h (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) (by simpa using ht)

/-- Uniform vertical-strip Stirling upper bound for `Complex.meijerGKernel`: for any
`m n p q : ℕ` with `m ≤ q` and `n ≤ p`, arbitrary complex parameter vectors `a : Fin p → ℂ` and
`b : Fin q → ℂ`, and any compact horizontal interval `[σ₀, σ₁]`, there exist `C > 0` and
`T₀ ≥ 1` such that for all `σ ∈ [σ₀, σ₁]` and all `t : ℝ` with `T₀ ≤ |t|`,
`‖meijerGKernel m n a b (σ + t * I)‖ ≤
  C * |t| ^ E(σ) * exp (-π / 2 * (2 * (m + n) - (p + q)) * |t|)`. -/
theorem exists_vertical_strip_meijerGKernel_bounds {m n p q : ℕ} (hmq : m ≤ q) (hnp : n ≤ p)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (σ₀ σ₁ : ℝ) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, T₀ ≤ |t| →
        ‖meijerGKernel m n a b ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C *
            |t| ^
              ((∑ j : Fin q,
                  if j.val < m then (b j).re + σ - 1 / 2 else -((1 - b j).re - σ - 1 / 2)) +
                ∑ i : Fin p,
                  if i.val < n then (1 - a i).re - σ - 1 / 2 else -((a i).re + σ - 1 / 2)) *
            Real.exp
              (-Real.pi / 2 * (2 * ((m : ℝ) + (n : ℝ)) - ((p : ℝ) + (q : ℝ))) * |t|) := by
  have hb_fac : ∀ j : Fin q, ∃ Cj Tj : ℝ, 0 < Cj ∧ 1 ≤ Tj ∧
      ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, Tj ≤ |t| →
        ‖if j.val < m then Gamma (b j + ((σ : ℂ) + (t : ℂ) * I))
          else (Gamma (1 - b j - ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
          Cj * |t| ^ (if j.val < m then (b j).re + σ - 1 / 2 else -((1 - b j).re - σ - 1 / 2)) *
            Real.exp (if j.val < m then -Real.pi * |t| / 2 else Real.pi * |t| / 2) := by
    intro j; by_cases hjm : j.val < m
    · obtain ⟨_, c₂, T, _, hc₂, hT, h⟩ :=
        exists_shifted_vertical_strip_Gamma_add_bounds (b j) σ₀ σ₁
      exact ⟨c₂, T, hc₂, hT, fun σ hσ t ht ↦ by
        simp only [hjm, ↓reduceIte]; exact (h σ hσ t ht).2⟩
    · obtain ⟨c₁, _, T, hc₁, _, hT, h⟩ :=
        exists_shifted_vertical_strip_Gamma_sub_bounds (1 - b j) σ₀ σ₁
      refine ⟨c₁⁻¹, T, inv_pos.mpr hc₁, hT, fun σ hσ t ht ↦ ?_⟩
      simp only [hjm, ↓reduceIte, norm_inv]
      have hpos : 0 < c₁ * |t| ^ ((1 - b j).re - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) :=
        mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
      calc (‖Gamma (1 - b j - ((σ : ℂ) + (t : ℂ) * I))‖)⁻¹
          ≤ (c₁ * |t| ^ ((1 - b j).re - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2))⁻¹ :=
            inv_anti₀ hpos (h σ hσ t ht).1
        _ = c₁⁻¹ * |t| ^ (-((1 - b j).re - σ - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := by
            rw [mul_inv, mul_inv, Real.rpow_neg (by linarith), ← Real.exp_neg,
              show -(-Real.pi * |t| / 2) = Real.pi * |t| / 2 by ring]
  have ha_fac : ∀ i : Fin p, ∃ Ci Ti : ℝ, 0 < Ci ∧ 1 ≤ Ti ∧
      ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, Ti ≤ |t| →
        ‖if i.val < n then Gamma (1 - a i - ((σ : ℂ) + (t : ℂ) * I))
          else (Gamma (a i + ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
          Ci * |t| ^ (if i.val < n then (1 - a i).re - σ - 1 / 2 else -((a i).re + σ - 1 / 2)) *
            Real.exp (if i.val < n then -Real.pi * |t| / 2 else Real.pi * |t| / 2) := by
    intro i; by_cases hin : i.val < n
    · obtain ⟨_, c₂, T, _, hc₂, hT, h⟩ :=
        exists_shifted_vertical_strip_Gamma_sub_bounds (1 - a i) σ₀ σ₁
      exact ⟨c₂, T, hc₂, hT, fun σ hσ t ht ↦ by
        simp only [hin, ↓reduceIte]; exact (h σ hσ t ht).2⟩
    · obtain ⟨c₁, _, T, hc₁, _, hT, h⟩ :=
        exists_shifted_vertical_strip_Gamma_add_bounds (a i) σ₀ σ₁
      refine ⟨c₁⁻¹, T, inv_pos.mpr hc₁, hT, fun σ hσ t ht ↦ ?_⟩
      simp only [hin, ↓reduceIte, norm_inv]
      have hpos : 0 < c₁ * |t| ^ ((a i).re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) :=
        mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
      calc (‖Gamma (a i + ((σ : ℂ) + (t : ℂ) * I))‖)⁻¹
          ≤ (c₁ * |t| ^ ((a i).re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2))⁻¹ :=
            inv_anti₀ hpos (h σ hσ t ht).1
        _ = c₁⁻¹ * |t| ^ (-((a i).re + σ - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := by
            rw [mul_inv, mul_inv, Real.rpow_neg (by linarith), ← Real.exp_neg,
              show -(-Real.pi * |t| / 2) = Real.pi * |t| / 2 by ring]
  choose Cb Tb hCb_pos hTb1 hCb using hb_fac
  choose Ca Ta hCa_pos hTa1 hCa using ha_fac
  let T₀ : ℝ := 1 + (∑ j : Fin q, Tb j) + (∑ i : Fin p, Ta i)
  have hT₀1 : 1 ≤ T₀ := by
    have h1 : 0 ≤ ∑ j : Fin q, Tb j := Finset.sum_nonneg fun j _ ↦ by linarith [hTb1 j]
    have h2 : 0 ≤ ∑ i : Fin p, Ta i := Finset.sum_nonneg fun i _ ↦ by linarith [hTa1 i]
    dsimp only [T₀]; linarith
  refine ⟨(∏ j : Fin q, Cb j) * (∏ i : Fin p, Ca i), T₀,
    mul_pos (Finset.prod_pos fun j _ ↦ hCb_pos j) (Finset.prod_pos fun i _ ↦ hCa_pos i),
    hT₀1, fun σ hσ t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith
  have hTb_le : ∀ j : Fin q, Tb j ≤ |t| := fun j ↦ by
    have hle : Tb j ≤ ∑ k : Fin q, Tb k :=
      Finset.single_le_sum (f := Tb) (fun k _ ↦ by linarith [hTb1 k]) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin p, Ta i := Finset.sum_nonneg fun i _ ↦ by linarith [hTa1 i]
    dsimp only [T₀] at ht; linarith
  have hTa_le : ∀ i : Fin p, Ta i ≤ |t| := fun i ↦ by
    have hle : Ta i ≤ ∑ k : Fin p, Ta k :=
      Finset.single_le_sum (f := Ta) (fun k _ ↦ by linarith [hTa1 k]) (Finset.mem_univ i)
    have h1 : 0 ≤ ∑ j : Fin q, Tb j := Finset.sum_nonneg fun j _ ↦ by linarith [hTb1 j]
    dsimp only [T₀] at ht; linarith
  have hsum_sign : ∀ {N K : ℕ} (_hKN : K ≤ N),
      (∑ x : Fin N, if x.val < K then (-Real.pi * |t| / 2) else (Real.pi * |t| / 2)) =
        ((N : ℝ) - 2 * (K : ℝ)) * (Real.pi * |t| / 2) := by
    intro N K hKN
    have hcard : (Finset.univ.filter (fun x : Fin N ↦ x.val < K)).card = K := by
      have hbij : Finset.univ.filter (fun x : Fin N ↦ x.val < K) =
          (Finset.range K).attach.image
            (fun y ↦ ⟨y.val, Nat.lt_of_lt_of_le (Finset.mem_range.mp y.property) hKN⟩) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff, exists_prop, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨x.val, h, rfl⟩, fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, Finset.card_range]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
    have hcompl :
        ((Finset.univ.filter (fun x : Fin N ↦ ¬ x.val < K)).card : ℝ) = (N : ℝ) - (K : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (fun x : Fin N ↦ x.val < K)
      rw [hcard, Finset.card_fin] at h1
      have h2 := congrArg (Nat.cast (R := ℝ)) h1
      push_cast at h2; linarith
    rw [hcompl]; ring
  rw [meijerGKernel_def, norm_mul, norm_prod, norm_prod]
  have hprod_b : (∏ j : Fin q, ‖if j.val < m then Gamma (b j + ((σ : ℂ) + (t : ℂ) * I))
      else (Gamma (1 - b j - ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖) ≤
      (∏ j : Fin q, Cb j) *
        |t| ^ (∑ j : Fin q,
          if j.val < m then (b j).re + σ - 1 / 2 else -((1 - b j).re - σ - 1 / 2)) *
        Real.exp (((q : ℝ) - 2 * (m : ℝ)) * (Real.pi * |t| / 2)) := by
    calc (∏ j : Fin q, _)
        ≤ ∏ j : Fin q, (Cb j *
            |t| ^ (if j.val < m then (b j).re + σ - 1 / 2 else -((1 - b j).re - σ - 1 / 2)) *
            Real.exp (if j.val < m then -Real.pi * |t| / 2 else Real.pi * |t| / 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hCb j σ hσ t (hTb_le j))
      _ = (∏ j : Fin q, Cb j) *
            |t| ^ (∑ j : Fin q,
              if j.val < m then (b j).re + σ - 1 / 2 else -((1 - b j).re - σ - 1 / 2)) *
            Real.exp (∑ j : Fin q,
              if j.val < m then -Real.pi * |t| / 2 else Real.pi * |t| / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            ← Real.rpow_sum_of_pos ht_pos, ← Real.exp_sum]
      _ = _ := by rw [hsum_sign hmq]
  have hprod_a : (∏ i : Fin p, ‖if i.val < n then Gamma (1 - a i - ((σ : ℂ) + (t : ℂ) * I))
      else (Gamma (a i + ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖) ≤
      (∏ i : Fin p, Ca i) *
        |t| ^ (∑ i : Fin p,
          if i.val < n then (1 - a i).re - σ - 1 / 2 else -((a i).re + σ - 1 / 2)) *
        Real.exp (((p : ℝ) - 2 * (n : ℝ)) * (Real.pi * |t| / 2)) := by
    calc (∏ i : Fin p, _)
        ≤ ∏ i : Fin p, (Ca i *
            |t| ^ (if i.val < n then (1 - a i).re - σ - 1 / 2 else -((a i).re + σ - 1 / 2)) *
            Real.exp (if i.val < n then -Real.pi * |t| / 2 else Real.pi * |t| / 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hCa i σ hσ t (hTa_le i))
      _ = (∏ i : Fin p, Ca i) *
            |t| ^ (∑ i : Fin p,
              if i.val < n then (1 - a i).re - σ - 1 / 2 else -((a i).re + σ - 1 / 2)) *
            Real.exp (∑ i : Fin p,
              if i.val < n then -Real.pi * |t| / 2 else Real.pi * |t| / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            ← Real.rpow_sum_of_pos ht_pos, ← Real.exp_sum]
      _ = _ := by rw [hsum_sign hnp]
  let eb : ℝ := ∑ j : Fin q,
    if j.val < m then (b j).re + σ - 1 / 2 else -((1 - b j).re - σ - 1 / 2)
  let ea : ℝ := ∑ i : Fin p,
    if i.val < n then (1 - a i).re - σ - 1 / 2 else -((a i).re + σ - 1 / 2)
  have hCb_prod_nn : 0 ≤ ∏ j : Fin q, Cb j := Finset.prod_nonneg fun j _ ↦ (hCb_pos j).le
  calc (∏ j : Fin q, _) * (∏ i : Fin p, _)
      ≤ ((∏ j : Fin q, Cb j) * |t| ^ eb *
          Real.exp (((q : ℝ) - 2 * (m : ℝ)) * (Real.pi * |t| / 2))) *
        ((∏ i : Fin p, Ca i) * |t| ^ ea *
          Real.exp (((p : ℝ) - 2 * (n : ℝ)) * (Real.pi * |t| / 2))) :=
        mul_le_mul hprod_b hprod_a (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (mul_nonneg hCb_prod_nn (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le)
    _ = ((∏ j : Fin q, Cb j) * (∏ i : Fin p, Ca i)) *
          (|t| ^ eb * |t| ^ ea) *
          (Real.exp (((q : ℝ) - 2 * (m : ℝ)) * (Real.pi * |t| / 2)) *
            Real.exp (((p : ℝ) - 2 * (n : ℝ)) * (Real.pi * |t| / 2))) := by ring
    _ = _ := by
        rw [← Real.rpow_add ht_pos, ← Real.exp_add]
        congr 2; ring

/-! ### 2. Multi-pole rectangle residue theorem and Gamma residue limits -/

/-- Multi-pole Cauchy residue formula on the boundary of an axis-aligned rectangle
`Complex.Rectangle z w`: if `f` is holomorphic on `Complex.Rectangle z w` away from distinct
interior simple poles `p k` (`k ∈ s`) with residues `r k`, then the counterclockwise boundary
integral of `f` equals `2 * π * I * ∑ k ∈ s, r k`. -/
theorem integral_boundary_rect_eq_of_simple_poles {ι : Type*}
    {f : ℂ → ℂ} {z w : ℂ} (s : Finset ι) (p r L : ι → ℂ)
    (hp_in : ∀ k ∈ s, p k ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hp_inj : Set.InjOn p s)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, (∀ k ∈ s, u ≠ p k) → DifferentiableAt ℂ f u)
    (htend : ∀ k ∈ s, Tendsto (fun u ↦ f u - r k * (u - p k)⁻¹) (𝓝[≠] p k) (𝓝 (L k))) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * I)) +
      I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * ∑ k ∈ s, r k := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · rw [Finset.sum_empty, mul_zero]
    have hrect : Complex.Rectangle z w = [[z.re, w.re]] ×ℂ [[z.im, w.im]] := rfl
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w fun u hu ↦
      (hdiff u (hrect ▸ hu) (fun _ h ↦ absurd h (Finset.notMem_empty _))).differentiableWithinAt
  · have hpk₀ := hp_in k₀ hk₀
    have hre_le : z.re ≤ w.re := (hpk₀.1.1.trans hpk₀.1.2).le
    have him_le : z.im ≤ w.im := (hpk₀.2.1.trans hpk₀.2.2).le
    set g : ℂ → ℂ := fun u ↦
      if h : ∃ k ∈ s, u = p k then
        L (Classical.choose h) -
          ∑ j ∈ s.erase (Classical.choose h), r j * (p (Classical.choose h) - p j)⁻¹
      else f u - ∑ j ∈ s, r j * (u - p j)⁻¹
    have hg_off : ∀ u : ℂ, (∀ k ∈ s, u ≠ p k) → g u = f u - ∑ j ∈ s, r j * (u - p j)⁻¹ := by
      intro u hu
      dsimp only [g]
      split_ifs with h
      · rcases h with ⟨k, hk, heq⟩; exact absurd heq (hu k hk)
      · rfl
    have hg_cont : ∀ k ∈ s, ContinuousAt g (p k) := by
      intro k hk
      have hgp : g (p k) = L k - ∑ j ∈ s.erase k, r j * (p k - p j)⁻¹ := by
        dsimp only [g]
        split_ifs with h
        · have hch : Classical.choose h = k :=
            hp_inj (Classical.choose_spec h).1 hk (Classical.choose_spec h).2.symm
          rw [hch]
        · exact absurd ⟨k, hk, rfl⟩ h
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hgp]
      have hfin : ((s.erase k).image p : Set ℂ).Finite := Finset.finite_toSet _
      have hnotmem : p k ∉ ((s.erase k).image p : Set ℂ) := by
        simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_erase, not_exists,
          not_and]
        exact fun j hj heq ↦ hj.1 (hp_inj hj.2 hk heq)
      have ht_sum : Tendsto (fun u ↦ ∑ j ∈ s.erase k, r j * (u - p j)⁻¹) (𝓝[≠] p k)
          (𝓝 (∑ j ∈ s.erase k, r j * (p k - p j)⁻¹)) :=
        (DifferentiableAt.fun_sum (𝕜 := ℂ) fun j hj ↦
          (differentiableAt_const (r j)).mul ((differentiableAt_id.sub
            (differentiableAt_const (p j))).inv
            (sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1
              (hp_inj (Finset.mem_erase.mp hj).2 hk heq.symm)))).continuousAt.continuousWithinAt
      refine ((htend k hk).sub ht_sum).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds hnotmem)] with u hu_ne hu_av
      have hu_all : ∀ j ∈ s, u ≠ p j := fun j hj heq ↦ by
        by_cases hjk : j = k
        · exact hu_ne (hjk ▸ heq)
        · exact hu_av (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hjk, hj⟩, heq.symm⟩))
      rw [hg_off u hu_all, ← Finset.add_sum_erase s (fun j ↦ r j * (u - p j)⁻¹) hk]; ring
    have hg_diff : ∀ u ∈ Complex.Rectangle z w, (∀ k ∈ s, u ≠ p k) → DifferentiableAt ℂ g u := by
      intro u hu hne
      have hfin : (s.image p : Set ℂ).Finite := Finset.finite_toSet _
      have hunot : u ∉ (s.image p : Set ℂ) := by
        simp only [Finset.coe_image, mem_image, Finset.mem_coe, not_exists, not_and]
        exact fun k hk heq ↦ hne k hk heq.symm
      have hev : ∀ᶠ v in 𝓝 u, ∀ k ∈ s, v ≠ p k := by
        filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds hunot] with v hv k hk heq
        exact hv (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩))
      have hd : DifferentiableAt ℂ (fun v ↦ f v - ∑ j ∈ s, r j * (v - p j)⁻¹) u :=
        (hdiff u hu hne).sub (DifferentiableAt.fun_sum fun j hj ↦
          (differentiableAt_const (r j)).mul ((differentiableAt_id.sub
            (differentiableAt_const (p j))).inv (sub_ne_zero.mpr (hne j hj))))
      exact hd.congr_of_eventuallyEq (hev.mono fun v hv ↦ hg_off v hv)
    have hrect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g z w (s.image p : Set ℂ) (Finset.finite_toSet _).countable
      (by
        rw [uIcc_of_le hre_le, uIcc_of_le him_le]
        intro u hu
        have hu_rect : u ∈ Complex.Rectangle z w := by
          change u ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
          rwa [uIcc_of_le hre_le, uIcc_of_le him_le]
        by_cases hex : ∃ k ∈ s, u = p k
        · rcases hex with ⟨k, hk, rfl⟩; exact (hg_cont k hk).continuousWithinAt
        · push Not at hex; exact (hg_diff u hu_rect hex).continuousAt.continuousWithinAt)
      (by
        rw [min_eq_left hre_le, max_eq_right hre_le, min_eq_left him_le, max_eq_right him_le]
        intro u ⟨hu_in, hu_not⟩
        have hu_rect : u ∈ Complex.Rectangle z w := by
          change u ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
          rw [uIcc_of_le hre_le, uIcc_of_le him_le]
          exact ⟨Ioo_subset_Icc_self hu_in.1, Ioo_subset_Icc_self hu_in.2⟩
        exact hg_diff u hu_rect fun k hk heq ↦
          hu_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩)))
    have hsplit_edge : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
        (∀ t ∈ uIcc a b, γ t ∈ Complex.Rectangle z w) →
        (∀ t ∈ uIcc a b, ∀ j ∈ s, γ t ≠ p j) →
        (∫ t in a..b, g (γ t)) =
          (∫ t in a..b, f (γ t)) - ∑ j ∈ s, r j * ∫ t in a..b, (γ t - p j)⁻¹ := by
      intro γ a b hγ_cont hγ_rect hγ_ne
      have hg_int : IntervalIntegrable (fun t ↦ g (γ t)) volume a b :=
        ContinuousOn.intervalIntegrable fun t ht ↦
          ((hg_diff (γ t) (hγ_rect t ht) (hγ_ne t ht)).continuousAt.comp
            hγ_cont.continuousAt).continuousWithinAt
      have hp_int : ∀ j ∈ s, IntervalIntegrable (fun t ↦ r j * (γ t - p j)⁻¹) volume a b :=
        fun j hj ↦ ContinuousOn.intervalIntegrable (continuousOn_const.mul
          ((hγ_cont.continuousOn.sub continuousOn_const).inv₀
            fun t ht h0 ↦ hγ_ne t ht j hj (sub_eq_zero.mp h0)))
      have hsum_all : ∀ t : Finset ι,
          (∀ j ∈ t, IntervalIntegrable (fun x ↦ r j * (γ x - p j)⁻¹) volume a b) →
          IntervalIntegrable (fun x ↦ ∑ j ∈ t, r j * (γ x - p j)⁻¹) volume a b ∧
            (∫ x in a..b, ∑ j ∈ t, r j * (γ x - p j)⁻¹) =
              ∑ j ∈ t, ∫ x in a..b, r j * (γ x - p j)⁻¹ := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp [intervalIntegrable_const]
        | insert j t hj ih =>
          have hj_i := ht j (Finset.mem_insert_self j t)
          obtain ⟨ht_i, ht_eq⟩ := ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)
          simp only [Finset.sum_insert hj]
          exact ⟨hj_i.add ht_i, by rw [intervalIntegral.integral_add hj_i ht_i, ht_eq]⟩
      obtain ⟨hsum_int, hsum_eq⟩ := hsum_all s hp_int
      have hcongr : EqOn (fun t ↦ f (γ t))
          (fun t ↦ g (γ t) + ∑ j ∈ s, r j * (γ t - p j)⁻¹) (uIcc a b) := fun t ht ↦ by
        dsimp only; rw [hg_off _ (hγ_ne t ht)]; ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add hg_int hsum_int, hsum_eq]
      simp_rw [intervalIntegral.integral_const_mul]; ring
    have hrect_mem_h : ∀ (y₀ : ℝ), y₀ = z.im ∨ y₀ = w.im →
        ∀ x ∈ uIcc z.re w.re, (x : ℂ) + (y₀ : ℂ) * I ∈ Complex.Rectangle z w := by
      intro y₀ hy x hx
      change (x : ℂ) + (y₀ : ℂ) * I ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
      rw [uIcc_of_le hre_le] at hx ⊢
      rw [uIcc_of_le him_le]
      refine ⟨by simpa using hx, ?_⟩
      rcases hy with rfl | rfl <;> simp [him_le]
    have hrect_mem_v : ∀ (x₀ : ℝ), x₀ = z.re ∨ x₀ = w.re →
        ∀ y ∈ uIcc z.im w.im, (x₀ : ℂ) + (y : ℂ) * I ∈ Complex.Rectangle z w := by
      intro x₀ hx y hy
      change (x₀ : ℂ) + (y : ℂ) * I ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
      rw [uIcc_of_le him_le] at hy ⊢
      rw [uIcc_of_le hre_le]
      refine ⟨?_, by simpa using hy⟩
      rcases hx with rfl | rfl <;> simp [hre_le]
    have hne_h : ∀ (y₀ : ℝ), y₀ = z.im ∨ y₀ = w.im →
        ∀ x ∈ uIcc z.re w.re, ∀ j ∈ s, (x : ℂ) + (y₀ : ℂ) * I ≠ p j := by
      intro y₀ hy x _ j hj heq
      have hpj := hp_in j hj
      have him_eq : y₀ = (p j).im := by simpa using congrArg Complex.im heq
      rcases hy with rfl | rfl <;> linarith [hpj.2.1, hpj.2.2]
    have hne_v : ∀ (x₀ : ℝ), x₀ = z.re ∨ x₀ = w.re →
        ∀ y ∈ uIcc z.im w.im, ∀ j ∈ s, (x₀ : ℂ) + (y : ℂ) * I ≠ p j := by
      intro x₀ hx y _ j hj heq
      have hpj := hp_in j hj
      have hre_eq : x₀ = (p j).re := by simpa using congrArg Complex.re heq
      rcases hx with rfl | rfl <;> linarith [hpj.1.1, hpj.1.2]
    rw [hsplit_edge _ z.re w.re (by fun_prop) (hrect_mem_h z.im (Or.inl rfl))
        (hne_h z.im (Or.inl rfl)),
      hsplit_edge _ z.re w.re (by fun_prop) (hrect_mem_h w.im (Or.inr rfl))
        (hne_h w.im (Or.inr rfl)),
      hsplit_edge _ z.im w.im (by fun_prop) (hrect_mem_v w.re (Or.inr rfl))
        (hne_v w.re (Or.inr rfl)),
      hsplit_edge _ z.im w.im (by fun_prop) (hrect_mem_v z.re (Or.inl rfl))
        (hne_v z.re (Or.inl rfl))] at hrect_zero
    have hsum_poles :
        (∑ j ∈ s, r j * ∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * I - p j)⁻¹) -
          (∑ j ∈ s, r j * ∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * I - p j)⁻¹) +
          I * (∑ j ∈ s, r j * ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * I - p j)⁻¹) -
          I * (∑ j ∈ s, r j * ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * I - p j)⁻¹) =
        2 * (Real.pi : ℂ) * I * ∑ j ∈ s, r j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_eq := ExplicitPrimeAbundancy.integral_boundary_rect_inv_sub (hp_in j hj)
      linear_combination r j * hj_eq
    simp only [smul_eq_mul] at hrect_zero
    linear_combination hrect_zero + hsum_poles

/-- Punctured-neighborhood Laurent residue limit of `Complex.Gamma u` at a non-positive integer
`-k`: `Gamma u - ((-1)^k / k!) * (u - (-k))⁻¹` tends to a finite limit as `u → -k`, `u ≠ -k`. -/
theorem tendsto_gamma_sub_residue_neg_nat (k : ℕ) :
    ∃ L : ℂ, Tendsto
      (fun u : ℂ ↦ Complex.Gamma u - (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * (u - (-(k : ℂ)))⁻¹)
      (𝓝[≠] (-(k : ℂ))) (𝓝 L) := by
  let p : ℂ := -(k : ℂ)
  let invG : ℂ → ℂ := fun u ↦ (Complex.Gamma u)⁻¹
  have hd_ne : (-1 : ℂ) ^ k * (k.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hdsl_val : dslope invG p p = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
    rw [dslope_same, (Complex.hasDerivAt_inv_Gamma_neg_nat k).deriv]
  let ψ : ℂ → ℂ := fun u ↦ (dslope invG p u)⁻¹
  have hψ_diff : DifferentiableAt ℂ ψ p :=
    ((Complex.differentiable_one_div_Gamma.analyticAt p).dslope p).differentiableAt.inv
      (hdsl_val ▸ hd_ne)
  have hψ_val : ψ p = ((-1 : ℂ) ^ k) / (k.factorial : ℂ) := by
    dsimp only [ψ]; rw [hdsl_val, div_eq_mul_inv, mul_inv, ← inv_pow]; ring
  refine ⟨deriv ψ p, (hasDerivAt_iff_tendsto_slope.mp hψ_diff.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hne : u - p ≠ 0 := sub_ne_zero.mpr hu
  have hinvGp : invG p = 0 := by simp [invG, p, Complex.Gamma_neg_nat_eq_zero]
  have hψ_u : ψ u = (u - p) * Complex.Gamma u := by
    dsimp only [ψ, invG]
    rw [dslope_of_ne invG hu, slope_def_field, hinvGp, sub_zero, div_eq_inv_mul, mul_inv, inv_inv,
      inv_inv]
  rw [slope_def_field, hψ_u, hψ_val]
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne' : u - -(k : ℂ) ≠ 0 := hne
  dsimp only [p]
  field_simp [hne', hfac_ne]

/-- Punctured-neighborhood Laurent residue limit of `Complex.Gamma (1 - u)` at a positive integer
`n + 1`: `Gamma (1 - u) - ((-1)^(n + 1) / n!) * (u - (n + 1))⁻¹` tends to a finite limit as
`u → n + 1`, `u ≠ n + 1`. -/
theorem tendsto_gamma_one_sub_sub_residue_nat_succ (n : ℕ) :
    ∃ L : ℂ, Tendsto
      (fun u : ℂ ↦
        Complex.Gamma (1 - u) - (((-1 : ℂ) ^ (n + 1)) / (n.factorial : ℂ)) *
          (u - ((n + 1 : ℕ) : ℂ))⁻¹)
      (𝓝[≠] ((n + 1 : ℕ) : ℂ)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := tendsto_gamma_sub_residue_neg_nat n
  refine ⟨L, ?_⟩
  have hmap : Tendsto (fun u : ℂ ↦ 1 - u) (𝓝[≠] ((n + 1 : ℕ) : ℂ)) (𝓝[≠] (-(n : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun u : ℂ ↦ (1 : ℂ) - u) ((n + 1 : ℕ) : ℂ) :=
        continuousAt_const.sub continuousAt_id
      have hval : (1 : ℂ) - ((n + 1 : ℕ) : ℂ) = -(n : ℂ) := by push_cast; ring
      have hct := hc.continuousWithinAt (s := {((n + 1 : ℕ) : ℂ)}ᶜ)
      rw [ContinuousWithinAt, hval] at hct
      exact hct
    · filter_upwards [self_mem_nhdsWithin] with u hu h0
      apply hu; exact sub_right_inj.mp (by rw [h0]; push_cast; ring)
  refine (hL.comp hmap).congr fun u ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show 1 - u - (-(n : ℂ)) = -(u - ((n + 1 : ℕ) : ℂ)) by push_cast; ring, inv_neg, pow_succ]
  ring

/-- Product rule for simple-pole Laurent residue limits: if `f` has a simple pole at `p` with
residue `r` and `g` is complex-differentiable at `p`, then `f * g` has a simple pole at `p` with
residue `r * g p`. -/
theorem tendsto_mul_holomorphic_sub_residue {f g : ℂ → ℂ} {p r L : ℂ}
    (hf : Tendsto (fun u ↦ f u - r * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L))
    (hg : DifferentiableAt ℂ g p) :
    ∃ L' : ℂ, Tendsto (fun u ↦ f u * g u - (r * g p) * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L') := by
  refine ⟨L * g p + r * deriv g p, ?_⟩
  refine ((hf.mul hg.continuousAt.continuousWithinAt).add
    ((hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).const_mul r)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hne : u - p ≠ 0 := sub_ne_zero.mpr hu
  rw [slope_def_field, div_eq_inv_mul]; field_simp [hne]; ring

end Complex

namespace MeasureTheory

/-! ### 3. Vertical contour shift for `holomorphicMellinInv` across simple poles -/

/-- Vertical contour-shift formula for `MeasureTheory.holomorphicMellinInv` across finitely many
simple poles: if `φ` is holomorphic on the closed vertical strip `c₁ ≤ Re u ≤ c₂` away from
distinct interior simple poles `p k` (`k ∈ s`) with residues `r k`, the Mellin integrand is
integrable on the boundary vertical lines `Re u = c₁` and `Re u = c₂`, and the integrand decays
uniformly to `0` across `[c₁, c₂]` as `|Im u| → ∞`, then
`holomorphicMellinInv c₂ φ w - holomorphicMellinInv c₁ φ w = ∑ k ∈ s, exp (-p k * log w) * r k`. -/
theorem holomorphicMellinInv_sub_eq_of_simple_poles {ι : Type*}
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {φ : ℂ → ℂ} {w : ℂ} (s : Finset ι) (p r L : ι → ℂ)
    (hp_re : ∀ k ∈ s, (p k).re ∈ Ioo c₁ c₂)
    (hp_inj : Set.InjOn p s)
    (hdiff : ∀ u : ℂ, u.re ∈ Icc c₁ c₂ → (∀ k ∈ s, u ≠ p k) → DifferentiableAt ℂ φ u)
    (htend : ∀ k ∈ s, Tendsto (fun u ↦ φ u - r k * (u - p k)⁻¹) (𝓝[≠] p k) (𝓝 (L k)))
    (hint₁ : Integrable (fun t : ℝ ↦
      Complex.exp (-((c₁ : ℂ) + (t : ℂ) * I) * Complex.log w) * φ ((c₁ : ℂ) + (t : ℂ) * I)) volume)
    (hint₂ : Integrable (fun t : ℝ ↦
      Complex.exp (-((c₂ : ℂ) + (t : ℂ) * I) * Complex.log w) * φ ((c₂ : ℂ) + (t : ℂ) * I)) volume)
    (hhoriz : ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ |R| → ∀ σ ∈ Icc c₁ c₂,
      ‖Complex.exp (-((σ : ℂ) + (R : ℂ) * I) * Complex.log w) *
        φ ((σ : ℂ) + (R : ℂ) * I)‖ ≤ ε) :
    holomorphicMellinInv c₂ φ w - holomorphicMellinInv c₁ φ w =
      ∑ k ∈ s, Complex.exp (-p k * Complex.log w) * r k := by
  let E : ℂ → ℂ := fun u ↦ Complex.exp (-u * Complex.log w)
  have hE_diff : Differentiable ℂ E :=
    Complex.differentiable_exp.comp (differentiable_id.neg.mul_const (Complex.log w))
  let F : ℂ → ℂ := fun u ↦ E u * φ u
  let LF : ι → ℂ := fun k ↦ E (p k) * L k + r k * deriv E (p k)
  have hF_tend : ∀ k ∈ s,
      Tendsto (fun u ↦ F u - (E (p k) * r k) * (u - p k)⁻¹) (𝓝[≠] p k) (𝓝 (LF k)) := by
    intro k hk
    have h1 := Tendsto.mul ((hE_diff (p k)).continuousAt.continuousWithinAt) (htend k hk)
    have h2 := (hasDerivAt_iff_tendsto_slope.mp (hE_diff (p k)).hasDerivAt).const_mul (r k)
    refine (h1.add h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : u - p k ≠ 0 := sub_ne_zero.mpr hu
    rw [slope_def_field, div_eq_inv_mul]; dsimp only [F]; field_simp [hne]; ring
  let Y₀ : ℝ := 1 + ∑ k ∈ s, |(p k).im|
  have hrect_eq : ∀ R : ℝ, Y₀ ≤ R →
      (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, F ((c₂ : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (-R)..R, F ((c₁ : ℂ) + (y : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * ∑ k ∈ s, E (p k) * r k := by
    intro R hR
    let z : ℂ := (c₁ : ℂ) + (-R : ℝ) * I
    let w' : ℂ := (c₂ : ℂ) + (R : ℝ) * I
    have hp_in : ∀ k ∈ s, p k ∈ Ioo z.re w'.re ×ℂ Ioo z.im w'.im := by
      intro k hk
      have hle := Finset.single_le_sum (f := fun j ↦ |(p j).im|) (fun _ _ ↦ abs_nonneg _) hk
      have habs : |(p k).im| < R := by dsimp only [Y₀] at hR; linarith
      exact ⟨by simpa [z, w'] using hp_re k hk, by simpa [z, w'] using abs_lt.mp habs⟩
    have hdiff_rect : ∀ u ∈ Complex.Rectangle z w', (∀ k ∈ s, u ≠ p k) →
      DifferentiableAt ℂ F u := by
      intro u hu hne
      have hu_re : u.re ∈ Icc c₁ c₂ := by
        change u ∈ [[z.re, w'.re]] ×ℂ [[z.im, w'.im]] at hu
        have h1 := hu.1; rw [uIcc_of_le (by simp [z, w', hc.le])] at h1; simpa [z, w'] using h1
      exact (hE_diff u).mul (hdiff u hu_re hne)
    simpa [z, w'] using Complex.integral_boundary_rect_eq_of_simple_poles s p
      (fun k ↦ E (p k) * r k) LF hp_in hp_inj hdiff_rect hF_tend
  have hhoriz_lim : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      Tendsto (fun R : ℝ ↦ ∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (sgn * R : ℝ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn; rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / (c₂ - c₁ + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨R₀, hR₀_pos, hR₀⟩ := hhoriz δ hδ
    refine ⟨R₀, fun R hR ↦ ?_⟩; rw [dist_zero_right]
    have habs_R : R₀ ≤ |sgn * R| := by
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos (hR₀_pos.trans_le hR), hR]
    calc ‖∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (sgn * R : ℝ) * I)‖
        ≤ δ * |c₂ - c₁| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
            rw [uIoc_of_le hc.le] at hx; exact hR₀ (sgn * R) habs_R x (Ioc_subset_Icc_self hx)
      _ = δ * (c₂ - c₁) := by rw [abs_of_pos (sub_pos.mpr hc)]
      _ < δ * (c₂ - c₁ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hm1 : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (-R : ℝ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_lim (-1) (Or.inr rfl)
  have hp1 : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (R : ℝ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_lim 1 (Or.inl rfl)
  have hb_lim : Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, F ((c₂ : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (-R)..R, F ((c₁ : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 (0 - 0 + I * (∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * I)))) :=
    ((hm1.sub hp1).add
      ((MeasureTheory.intervalIntegral_tendsto_integral hint₂
        tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
      ((MeasureTheory.intervalIntegral_tendsto_integral hint₁
        tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have hlim_eq := tendsto_nhds_unique hb_lim
    (tendsto_const_nhds.congr' ((eventually_ge_atTop Y₀).mono fun R hR ↦ (hrect_eq R hR).symm))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [holomorphicMellinInv_apply, holomorphicMellinInv_apply]
  simp only [smul_eq_mul]
  have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * z) hlim_eq
  dsimp only [F] at hmul
  have h1 : (2 * (Real.pi : ℂ) * I)⁻¹ *
      (0 - 0 + I * (∫ y : ℝ, E ((c₂ : ℂ) + (y : ℂ) * I) * φ ((c₂ : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, E ((c₁ : ℂ) + (y : ℂ) * I) * φ ((c₁ : ℂ) + (y : ℂ) * I))) =
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ y : ℝ, E ((c₂ : ℂ) + (y : ℂ) * I) * φ ((c₂ : ℂ) + (y : ℂ) * I)) -
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ y : ℝ, E ((c₁ : ℂ) + (y : ℂ) * I) * φ ((c₁ : ℂ) + (y : ℂ) * I)) := by
    field_simp [hpi, Complex.I_ne_zero]; ring
  have h2 : (2 * (Real.pi : ℂ) * I)⁻¹ *
      (2 * (Real.pi : ℂ) * I * ∑ k ∈ s, E (p k) * r k) = ∑ k ∈ s, E (p k) * r k := by
    field_simp [hpi, Complex.I_ne_zero]
  rwa [h1, h2] at hmul

end MeasureTheory
