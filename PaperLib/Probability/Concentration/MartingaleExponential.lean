module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-Regime Exponential Martingale Array Inequalities and Telescoping Survival Bounds

Sub-exponential martingale concentration inequalities and conditional survival estimates for
adapted martingale difference arrays with predictable weights:

1. **Taylor remainder bound for sub-scale exponentials**:
   - `Real.exp_mul_le_one_add_mul_add_sq_div_sq_mul_exp`: for `0 < ε` and `|r| ≤ ε`,
     `Real.exp (r * x) ≤ 1 + r * x + (r ^ 2 / ε ^ 2) * Real.exp (ε * |x|)`.
2. **One-step conditional exponential moment bound**:
   - `MeasureTheory.integrable_exp_mul_of_ae_abs_le`: automatic integrability of
     `Real.exp (t * (ξ ω * M ω))` when `|t| * A ≤ ε`, `|ξ| ≤ A` a.e., and
     `Real.exp (ε * |M|)` is integrable.
   - `MeasureTheory.condExp_exp_mul_le_of_condExp_eq_zero`: if `P[M | m₀] =ᵐ[P] 0`,
     `P[exp (ε * |M|) | m₀] ≤ᵐ[P] C`, `ξ` is `m₀`-strongly measurable with `|ξ| ≤ A` a.e.,
     and `|t| * A ≤ ε`, then
     `P[exp (t * (ξ * M)) | m₀] ≤ᵐ[P] exp (C * A ^ 2 * t ^ 2 / ε ^ 2)`.
3. **Inductive multi-step conditional MGF bounds**:
   - `MeasureTheory.condExp_exp_mul_sum_Ico_le_sum_sq`: inductive bound over `Finset.Ico k n`
     with quadratic envelope `∑ m ∈ Finset.Ico k n, A m ^ 2`.
   - `MeasureTheory.condExp_exp_mul_sum_Ico_le`: two-parameter `(γ₁, γ₂ * w)` envelope over
     `Finset.Ico k n`.
   - `MeasureTheory.condExp_exp_mul_sum_Icc_one_le`: `1`-indexed `Finset.Icc 1 n` specialization
     conditioned on `ℱ 0`.
4. **Two-regime exponential martingale array inequalities (Liu–Watbled / Thoppe–Borkar)**:
   - `ProbabilityTheory.martingaleArrayExpConst`, `ProbabilityTheory.martingaleArrayExpConst_def`,
     `ProbabilityTheory.martingaleArrayExpConst_pos`.
   - `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp_of_le`,
     `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp_of_gt`,
     `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp`: conditional two-regime
     sub-Gaussian (`δ ≤ C * γ₁ / ε`) and sub-exponential (`δ > C * γ₁ / ε`) tail bounds on
     `B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|}` for `B ∈ ℱ k`.
   - `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp_of_le`,
     `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp_of_gt`,
     `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp`: unconditional `Finset.range n`
     specializations (`B = Set.univ`, `k = 0`).
5. **Conditional telescoping survival bounds**:
   - `ProbabilityTheory.measureReal_inter_iInter_ge_sub_tsum`: additive survival lower bound
     `P.real B0 - ∑' k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real (B0 ∩ ⋂ k, E k)`.
   - `ProbabilityTheory.measureReal_inter_iInter_div_ge`: ratio survival lower bound
     `1 - ∑' k, u k ≤ P.real (B0 ∩ ⋂ k, E k) / P.real B0`.
6. **Concrete Rademacher martingale witness**:
   - `ProbabilityTheory.exists_nontrivial_rademacher_martingale_exp_witness`: explicit two-step
     Rademacher martingale on `Fin 2 → Bool` with non-constant predictable weights realizing
     both unconditional and conditional two-regime concentration bounds with positive exceedance
     probability.

## Main declarations

* `Real.exp_mul_le_one_add_mul_add_sq_div_sq_mul_exp`
* `MeasureTheory.integrable_exp_mul_of_ae_abs_le`,
  `MeasureTheory.condExp_exp_mul_le_of_condExp_eq_zero`,
  `MeasureTheory.condExp_exp_mul_sum_Ico_le_sum_sq`,
  `MeasureTheory.condExp_exp_mul_sum_Ico_le`,
  `MeasureTheory.condExp_exp_mul_sum_Icc_one_le`
* `ProbabilityTheory.martingaleArrayExpConst`,
  `ProbabilityTheory.martingaleArrayExpConst_def`,
  `ProbabilityTheory.martingaleArrayExpConst_pos`,
  `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp_of_le`,
  `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp_of_gt`,
  `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp`,
  `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp_of_le`,
  `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp_of_gt`,
  `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp`,
  `ProbabilityTheory.measureReal_inter_iInter_ge_sub_tsum`,
  `ProbabilityTheory.measureReal_inter_iInter_div_ge`,
  `ProbabilityTheory.exists_nontrivial_rademacher_martingale_exp_witness`

## References

* Harsh Dolhare, Vivek Borkar, *A Concentration Bound for Distributed Stochastic Approximation*,
  arXiv:2210.04253 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Nat

/-! ### 1. Taylor Remainder Bound for Sub-Scale Exponentials -/

namespace Real

private lemma exp_mul_le_one_add_mul_add_sq_mul_exp {c y : ℝ} (hc : |c| ≤ 1) (hy : 0 ≤ y) :
    Real.exp (c * y) ≤ 1 + c * y + c ^ 2 * Real.exp y := by
  have hs_cy : HasSum (fun n : ℕ ↦ (c * y) ^ n / (n ! : ℝ)) (Real.exp (c * y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * y)
  have hs_y : HasSum (fun n : ℕ ↦ y ^ n / (n ! : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hs_cy2 : HasSum (fun n : ℕ ↦ (c * y) ^ (n + 2) / ((n + 2)! : ℝ))
      (Real.exp (c * y) - 1 - c * y) := by
    have h := (hasSum_nat_add_iff' 2).2 hs_cy
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hs_y2 : HasSum (fun n : ℕ ↦ c ^ 2 * (y ^ (n + 2) / ((n + 2)! : ℝ)))
      (c ^ 2 * (Real.exp y - 1 - y)) := by
    have h := ((hasSum_nat_add_iff' 2).2 hs_y).mul_left (c ^ 2)
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hterm : ∀ n : ℕ, (c * y) ^ (n + 2) / ((n + 2)! : ℝ) ≤
      c ^ 2 * (y ^ (n + 2) / ((n + 2)! : ℝ)) := by
    intro n
    have hcn : c ^ n ≤ 1 := (le_abs_self (c ^ n)).trans
      (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg c) hc)
    have hyn : 0 ≤ y ^ (n + 2) / ((n + 2)! : ℝ) := by positivity
    calc
      (c * y) ^ (n + 2) / ((n + 2)! : ℝ)
          = c ^ 2 * (c ^ n * (y ^ (n + 2) / ((n + 2)! : ℝ))) := by ring
      _ ≤ c ^ 2 * (1 * (y ^ (n + 2) / ((n + 2)! : ℝ))) := by gcongr
      _ = c ^ 2 * (y ^ (n + 2) / ((n + 2)! : ℝ)) := by ring
  have hrem : Real.exp (c * y) - 1 - c * y ≤ c ^ 2 * (Real.exp y - 1 - y) :=
    hasSum_le hterm hs_cy2 hs_y2
  have hexp_sub : Real.exp y - 1 - y ≤ Real.exp y := by linarith
  have hsq_le : c ^ 2 * (Real.exp y - 1 - y) ≤ c ^ 2 * Real.exp y :=
    mul_le_mul_of_nonneg_left hexp_sub (sq_nonneg c)
  linarith

/-- For any real `x`, `r`, and `ε > 0` with `|r| ≤ ε`, the exponential `exp (r * x)` satisfies
`exp (r * x) ≤ 1 + r * x + (r ^ 2 / ε ^ 2) * exp (ε * |x|)`. -/
theorem exp_mul_le_one_add_mul_add_sq_div_sq_mul_exp {x r ε : ℝ} (hε : 0 < ε) (hr : |r| ≤ ε) :
    Real.exp (r * x) ≤ 1 + r * x + (r ^ 2 / ε ^ 2) * Real.exp (ε * |x|) := by
  have hdiv_le : |r / ε| ≤ 1 := by
    rw [abs_div, abs_of_pos hε]
    exact (div_le_one hε).mpr hr
  rcases le_total 0 x with hx | hx
  · have hbound := exp_mul_le_one_add_mul_add_sq_mul_exp hdiv_le (mul_nonneg hε.le (abs_nonneg x))
    have h1 : (r / ε) * (ε * |x|) = r * x := by
      rw [abs_of_nonneg hx]
      field_simp [hε.ne']
    have h2 : (r / ε) ^ 2 = r ^ 2 / ε ^ 2 := by ring
    rwa [h1, h2] at hbound
  · have hneg_le : |-(r / ε)| ≤ 1 := by simpa only [abs_neg] using hdiv_le
    have hbound := exp_mul_le_one_add_mul_add_sq_mul_exp hneg_le (mul_nonneg hε.le (abs_nonneg x))
    have h1 : (-(r / ε)) * (ε * |x|) = r * x := by
      rw [abs_of_nonpos hx]
      field_simp [hε.ne']
    have h2 : (-(r / ε)) ^ 2 = r ^ 2 / ε ^ 2 := by ring
    rwa [h1, h2] at hbound

end Real

/-! ### 2. One-Step and Inductive Conditional Exponential Moment Bounds -/

namespace MeasureTheory

section ConditionalMGF

variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `exp (ε * |M|)` is integrable, `|ξ| ≤ A` a.e., and `|t| * A ≤ ε`, then
`exp (t * (ξ * M))` is integrable. -/
theorem integrable_exp_mul_of_ae_abs_le {M ξ : Ω → ℝ} {ε A t : ℝ}
    (hM : AEStronglyMeasurable M P)
    (hExp : Integrable (fun ω ↦ Real.exp (ε * |M ω|)) P)
    (hξ : AEStronglyMeasurable ξ P)
    (hξ_bound : ∀ᵐ ω ∂P, |ξ ω| ≤ A) (htA : |t| * A ≤ ε) :
    Integrable (fun ω ↦ Real.exp (t * (ξ ω * M ω))) P := by
  refine hExp.mono' (Real.continuous_exp.comp_aestronglyMeasurable
    ((hξ.mul hM).const_mul t)) ?_
  filter_upwards [hξ_bound] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc
    t * (ξ ω * M ω) ≤ |t * (ξ ω * M ω)| := le_abs_self _
    _ = |t| * |ξ ω| * |M ω| := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ (|t| * A) * |M ω| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω (abs_nonneg t)) (abs_nonneg _)
    _ ≤ ε * |M ω| := mul_le_mul_of_nonneg_right htA (abs_nonneg _)

/-- **One-step conditional exponential moment bound**: if `hm : m₀ ≤ mΩ`,
`[IsProbabilityMeasure P]`, `M` is integrable with `P[M | m₀] =ᵐ[P] 0`, `exp (ε * |M|)` is
integrable with `P[exp (ε * |M|) | m₀] ≤ᵐ[P] C`, `ξ` is `m₀`-strongly measurable with
`|ξ| ≤ A` a.e., `0 < ε`, and `|t| * A ≤ ε`, then
`P[exp (t * (ξ * M)) | m₀] ≤ᵐ[P] exp (C * A ^ 2 * t ^ 2 / ε ^ 2)`. -/
theorem condExp_exp_mul_le_of_condExp_eq_zero [IsProbabilityMeasure P]
    (hm : m₀ ≤ mΩ) {M ξ : Ω → ℝ} {ε C A t : ℝ}
    (hM_int : Integrable M P) (hM_mean : P[M | m₀] =ᵐ[P] 0)
    (hExp_int : Integrable (fun ω ↦ Real.exp (ε * |M ω|)) P)
    (hExp_cond : P[fun ω ↦ Real.exp (ε * |M ω|) | m₀] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : StronglyMeasurable[m₀] ξ) (hξ_bound : ∀ᵐ ω ∂P, |ξ ω| ≤ A)
    (hε : 0 < ε) (htA : |t| * A ≤ ε) :
    P[fun ω ↦ Real.exp (t * (ξ ω * M ω)) | m₀] ≤ᵐ[P]
      fun _ ↦ Real.exp (C * A ^ 2 * t ^ 2 / ε ^ 2) := by
  have h_lhs_int : Integrable (fun ω ↦ Real.exp (t * (ξ ω * M ω))) P :=
    integrable_exp_mul_of_ae_abs_le hM_int.aestronglyMeasurable hExp_int
      (hξ_sm.mono hm).aestronglyMeasurable hξ_bound htA
  let f₁ : Ω → ℝ := fun ω ↦ t * ξ ω
  let f₂ : Ω → ℝ := fun ω ↦ (t * ξ ω) ^ 2 / ε ^ 2
  have hf₁_sm : StronglyMeasurable[m₀] f₁ := hξ_sm.const_mul t
  have hf₂_sm : StronglyMeasurable[m₀] f₂ :=
    ((continuous_pow 2).div_const (ε ^ 2)).comp_stronglyMeasurable hf₁_sm
  have hf₁M_int : Integrable (fun ω ↦ f₁ ω * M ω) P := by
    have hm_int : Integrable (f₁ * M) P := by
      refine hM_int.bdd_mul (c := |t| * A) (hf₁_sm.mono hm).aestronglyMeasurable ?_
      filter_upwards [hξ_bound] with ω hω
      simpa only [f₁, Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    exact hm_int.congr (ae_of_all _ (Pi.mul_apply f₁ M))
  have hf₂E_int : Integrable (fun ω ↦ f₂ ω * Real.exp (ε * |M ω|)) P := by
    have hm_int : Integrable (f₂ * fun ω ↦ Real.exp (ε * |M ω|)) P := by
      refine hExp_int.bdd_mul (c := (|t| * A) ^ 2 / ε ^ 2)
        (hf₂_sm.mono hm).aestronglyMeasurable ?_
      filter_upwards [hξ_bound] with ω hω
      have hsq : |t * ξ ω| ^ 2 ≤ (|t| * A) ^ 2 := by
        rw [abs_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hω (abs_nonneg t)) 2
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [f₂]
      rw [← sq_abs (t * ξ ω)]
      exact div_le_div_of_nonneg_right hsq (sq_nonneg ε)
    exact hm_int.congr (ae_of_all _ (Pi.mul_apply f₂ _))
  have hrhs_int : Integrable (fun ω ↦ (1 : ℝ) + f₁ ω * M ω + f₂ ω * Real.exp (ε * |M ω|)) P :=
    ((integrable_const (1 : ℝ)).add hf₁M_int).add hf₂E_int
  have hpt : (fun ω ↦ Real.exp (t * (ξ ω * M ω))) ≤ᵐ[P]
      fun ω ↦ (1 : ℝ) + f₁ ω * M ω + f₂ ω * Real.exp (ε * |M ω|) := by
    filter_upwards [hξ_bound] with ω hω
    have hr : |t * ξ ω| ≤ ε := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg t)).trans htA
    have h_exp := Real.exp_mul_le_one_add_mul_add_sq_div_sq_mul_exp (x := M ω) hε hr
    have hmul1 : t * (ξ ω * M ω) = (t * ξ ω) * M ω := by ring
    simpa only [hmul1, f₁, f₂] using h_exp
  have hmono := condExp_mono (m := m₀) h_lhs_int hrhs_int hpt
  have hadd1 : P[fun ω ↦ (1 : ℝ) + f₁ ω * M ω + f₂ ω * Real.exp (ε * |M ω|) | m₀] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (1 : ℝ) + f₁ ω' * M ω' | m₀] ω +
        P[fun ω' ↦ f₂ ω' * Real.exp (ε * |M ω'|) | m₀] ω :=
    condExp_add ((integrable_const (1 : ℝ)).add hf₁M_int) hf₂E_int m₀
  have hadd0 : P[fun ω ↦ (1 : ℝ) + f₁ ω * M ω | m₀] =ᵐ[P]
      fun ω ↦ P[fun _ ↦ (1 : ℝ) | m₀] ω + P[fun ω' ↦ f₁ ω' * M ω' | m₀] ω :=
    condExp_add (integrable_const (1 : ℝ)) hf₁M_int m₀
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | m₀] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
  have hpull1 : P[fun ω ↦ f₁ ω * M ω | m₀] =ᵐ[P] fun ω ↦ f₁ ω * P[M | m₀] ω :=
    condExp_mul_of_stronglyMeasurable_left hf₁_sm hf₁M_int hM_int
  have hpull2 : P[fun ω ↦ f₂ ω * Real.exp (ε * |M ω|) | m₀] =ᵐ[P]
      fun ω ↦ f₂ ω * P[fun ω' ↦ Real.exp (ε * |M ω'|) | m₀] ω :=
    condExp_mul_of_stronglyMeasurable_left hf₂_sm hf₂E_int hExp_int
  have hExp_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ Real.exp (ε * |M ω|) | m₀] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  filter_upwards [hmono, hadd1, hadd0, hpull1, hpull2, hM_mean, hExp_cond, hExp_nn, hξ_bound]
    with ω h1 h2 h3 h4 h5 hmω hCω hnnω hξω
  have hce_le : P[fun ω' ↦ Real.exp (t * (ξ ω' * M ω')) | m₀] ω ≤
      1 + f₂ ω * C := by
    have hstep1 : P[fun ω' ↦ Real.exp (t * (ξ ω' * M ω')) | m₀] ω ≤
        1 + f₁ ω * P[M | m₀] ω + f₂ ω * P[fun ω' ↦ Real.exp (ε * |M ω'|) | m₀] ω := by
      calc
        P[fun ω' ↦ Real.exp (t * (ξ ω' * M ω')) | m₀] ω
            ≤ P[fun ω' ↦ (1 : ℝ) + f₁ ω' * M ω' | m₀] ω +
                P[fun ω' ↦ f₂ ω' * Real.exp (ε * |M ω'|) | m₀] ω := h1.trans_eq h2
        _ = (1 + P[fun ω' ↦ f₁ ω' * M ω' | m₀] ω) +
              P[fun ω' ↦ f₂ ω' * Real.exp (ε * |M ω'|) | m₀] ω := by rw [h3, hconst]
        _ = 1 + f₁ ω * P[M | m₀] ω + f₂ ω * P[fun ω' ↦ Real.exp (ε * |M ω'|) | m₀] ω := by
              rw [h4, h5]
    have hm0 : P[M | m₀] ω = 0 := hmω
    rw [hm0, mul_zero, add_zero] at hstep1
    have hf₂_nn : 0 ≤ f₂ ω := by dsimp only [f₂]; positivity
    have hprod_le : f₂ ω * P[fun ω' ↦ Real.exp (ε * |M ω'|) | m₀] ω ≤ f₂ ω * C :=
      mul_le_mul_of_nonneg_left hCω hf₂_nn
    linarith
  have hC_nn : 0 ≤ C := (hnnω : (0 : ℝ) ≤ _).trans hCω
  have hf₂_le : f₂ ω ≤ A ^ 2 * t ^ 2 / ε ^ 2 := by
    have hsq : |ξ ω| ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hξω 2
    rw [sq_abs] at hsq
    dsimp only [f₂]
    have h_eq : (t * ξ ω) ^ 2 / ε ^ 2 = ξ ω ^ 2 * t ^ 2 / ε ^ 2 := by ring
    rw [h_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg t)) (sq_nonneg ε)
  have hlin_le : 1 + f₂ ω * C ≤ 1 + C * A ^ 2 * t ^ 2 / ε ^ 2 := by
    have hmul : f₂ ω * C ≤ (A ^ 2 * t ^ 2 / ε ^ 2) * C :=
      mul_le_mul_of_nonneg_right hf₂_le hC_nn
    have h_eq : (A ^ 2 * t ^ 2 / ε ^ 2) * C = C * A ^ 2 * t ^ 2 / ε ^ 2 := by ring
    linarith
  exact hce_le.trans (hlin_le.trans (by linarith [Real.add_one_le_exp (C * A ^ 2 * t ^ 2 / ε ^ 2)]))

private lemma integrable_mul_of_nonneg_condExp_le [IsProbabilityMeasure P]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) {X Y : Ω → ℝ}
    (hX_sm : StronglyMeasurable[m₁] X) (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P)
    {K : ℝ} (hK_nn : 0 ≤ K) (hY_ce : P[Y | m₁] ≤ᵐ[P] fun _ ↦ K) :
    Integrable (fun ω ↦ X ω * Y ω) P := by
  have hXY_aesm : AEStronglyMeasurable[mΩ] (fun ω ↦ X ω * Y ω) P :=
    ((hX_sm.mono hm₁).aestronglyMeasurable.mul hY_int.aestronglyMeasurable).congr
      (ae_of_all _ (Pi.mul_apply X Y))
  let S : ℕ → Set Ω := fun N ↦ {ω | X ω ≤ (N : ℝ)}
  have hS_m : ∀ N : ℕ, MeasurableSet[m₁] (S N) := fun N ↦
    measurableSet_le hX_sm.measurable measurable_const
  let XN : ℕ → Ω → ℝ := fun N ↦ (S N).indicator X
  have hXN_sm : ∀ N : ℕ, StronglyMeasurable[m₁] (XN N) := fun N ↦
    hX_sm.indicator (hS_m N)
  have hXN_bounds : ∀ N ω, 0 ≤ XN N ω ∧ XN N ω ≤ (N : ℝ) ∧ XN N ω ≤ X ω := by
    intro N ω
    dsimp only [XN, S]
    by_cases hω : X ω ≤ (N : ℝ)
    · have hmem : ω ∈ {ω' | X ω' ≤ (N : ℝ)} := hω
      simp only [Set.indicator_of_mem hmem]
      exact ⟨hX_nn ω, hω, le_rfl⟩
    · have hnmem : ω ∉ {ω' | X ω' ≤ (N : ℝ)} := hω
      simp only [Set.indicator_of_notMem hnmem]
      exact ⟨le_rfl, Nat.cast_nonneg N, hX_nn ω⟩
  have hXY_N_int : ∀ N : ℕ, Integrable (fun ω ↦ XN N ω * Y ω) P := fun N ↦ by
    have hmul : Integrable (XN N * Y) P := by
      refine hY_int.bdd_mul (c := (N : ℝ)) ((hXN_sm N).mono hm₁).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hb := hXN_bounds N ω
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2.1
    exact hmul.congr (ae_of_all _ (Pi.mul_apply (XN N) Y))
  have hlint_bound : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal (XN N ω * Y ω) ∂P ≤ ENNReal.ofReal ((∫ ω, X ω ∂P) * K) := by
    intro N
    have hnn : 0 ≤ᵐ[P] fun ω ↦ XN N ω * Y ω :=
      ae_of_all _ fun ω ↦ mul_nonneg (hXN_bounds N ω).1 (hY_nn ω)
    rw [← ofReal_integral_eq_lintegral_ofReal (hXY_N_int N) hnn]
    apply ENNReal.ofReal_le_ofReal
    rw [← integral_condExp hm₁]
    have hpull : P[fun ω ↦ XN N ω * Y ω | m₁] =ᵐ[P] fun ω ↦ XN N ω * P[Y | m₁] ω :=
      condExp_mul_of_stronglyMeasurable_left (hXN_sm N) (hXY_N_int N) hY_int
    have hle_ae : P[fun ω ↦ XN N ω * Y ω | m₁] ≤ᵐ[P] fun ω ↦ X ω * K := by
      filter_upwards [hpull, hY_ce] with ω hp hce
      rw [hp]
      have hb := hXN_bounds N ω
      exact (mul_le_mul_of_nonneg_left hce hb.1).trans (mul_le_mul_of_nonneg_right hb.2.2 hK_nn)
    calc
      ∫ ω, P[fun ω' ↦ XN N ω' * Y ω' | m₁] ω ∂P
          ≤ ∫ ω, X ω * K ∂P := integral_mono_ae integrable_condExp (hX_int.mul_const K) hle_ae
      _ = (∫ ω, X ω ∂P) * K := integral_mul_const K X
  have hmono : ∀ᵐ ω ∂P, Monotone (fun N : ℕ ↦ ENNReal.ofReal (XN N ω * Y ω)) := by
    refine ae_of_all _ fun ω N M hNM ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (hY_nn ω)
    have hsub : S N ⊆ S M := fun ω' (hω' : X ω' ≤ (N : ℝ)) ↦
      hω'.trans (Nat.cast_le.mpr hNM)
    exact Set.indicator_le_indicator_of_subset hsub (fun ω' ↦ hX_nn ω') ω
  have htend : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ENNReal.ofReal (XN N ω * Y ω))
      atTop (nhds (ENNReal.ofReal (X ω * Y ω))) := by
    refine ae_of_all _ fun ω ↦ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (X ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hmem : ω ∈ S N := hN₀.trans (Nat.cast_le.mpr hN)
    simp only [XN, Set.indicator_of_mem hmem]
  have hlint_lim := lintegral_tendsto_of_tendsto_of_monotone
    (fun N ↦ (hXY_N_int N).aemeasurable.ennreal_ofReal) hmono htend
  have hlint_top : ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P < ⊤ :=
    (le_of_tendsto' hlint_lim hlint_bound).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hXY_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have heq : (fun ω ↦ ENNReal.ofReal ‖X ω * Y ω‖) = fun ω ↦ ENNReal.ofReal (X ω * Y ω) := by
    ext ω
    rw [Real.norm_of_nonneg (mul_nonneg (hX_nn ω) (hY_nn ω))]
  rwa [heq]

/-- **Inductive multi-step conditional MGF bound (quadratic-sum form)**: over `Finset.Ico k n`,
`Real.exp (t * ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)` is integrable and its conditional expectation
given `ℱ k` is a.s. at most `Real.exp (C * (∑ m ∈ Finset.Ico k n, A m ^ 2) * t ^ 2 / ε ^ 2)`. -/
theorem condExp_exp_mul_sum_Ico_le_sum_sq [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (k n : ℕ)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C t : ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.Ico k n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.Ico k n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Ico k n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Ico k n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (htA : ∀ m ∈ Finset.Ico k n, |t| * A m ≤ ε) :
    Integrable (fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)) P ∧
      P[fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω) | ℱ k] ≤ᵐ[P]
        fun _ ↦ Real.exp (C * (∑ m ∈ Finset.Ico k n, A m ^ 2) * t ^ 2 / ε ^ 2) := by
  by_cases hkn : k ≤ n
  · obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le hkn
    subst hlen
    clear hkn
    induction len generalizing k with
    | zero =>
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, zero_mul,
        zero_div]
      refine ⟨integrable_const (1 : ℝ), ?_⟩
      rw [condExp_const (ℱ.le k) (1 : ℝ)]
    | succ len ih =>
      have hk_mem : k ∈ Finset.Ico k (k + (len + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsub : Finset.Ico (k + 1) ((k + 1) + len) ⊆ Finset.Ico k (k + (len + 1)) :=
        Finset.Ico_subset_Ico (by omega) (by omega)
      have h_eq_ico : k + (len + 1) = (k + 1) + len := by omega
      rw [h_eq_ico]
      obtain ⟨htail_int, htail_ce⟩ := ih (k + 1)
        (fun m hm ↦ hd_meas m (hsub hm))
        (fun m hm ↦ hd_int m (hsub hm))
        (fun m hm ↦ hd_mean m (hsub hm))
        (fun m hm ↦ hExp_int m (hsub hm))
        (fun m hm ↦ hExp_cond m (hsub hm))
        (fun m hm ↦ hξ_sm m (hsub hm))
        (fun m hm ↦ hξ_bound m (hsub hm))
        (fun m hm ↦ htA m (hsub hm))
      let head : Ω → ℝ := fun ω ↦ Real.exp (t * (ξ k ω * d k ω))
      let tail : Ω → ℝ := fun ω ↦
        Real.exp (t * ∑ m ∈ Finset.Ico (k + 1) ((k + 1) + len), ξ m ω * d m ω)
      have hsplit_exp : (fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Ico k ((k + 1) + len), ξ m ω * d m ω)) =
          fun ω ↦ head ω * tail ω := by
        ext ω
        have hk_lt : k < (k + 1) + len := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt, mul_add, Real.exp_add]
      have hhead_sm : StronglyMeasurable[ℱ (k + 1)] head := by
        have hξ_k1 : StronglyMeasurable[ℱ (k + 1)] (ξ k) :=
          (hξ_sm k hk_mem).mono (ℱ.mono (Nat.le_succ k))
        have hd_k1 : StronglyMeasurable[ℱ (k + 1)] (d k) :=
          (hd_meas k hk_mem).stronglyMeasurable
        exact Real.continuous_exp.comp_stronglyMeasurable ((hξ_k1.mul hd_k1).const_mul t)
      have hhead_int : Integrable head P :=
        integrable_exp_mul_of_ae_abs_le (hd_int k hk_mem).aestronglyMeasurable
          (hExp_int k hk_mem) ((hξ_sm k hk_mem).mono (ℱ.le k)).aestronglyMeasurable
          (hξ_bound k hk_mem) (htA k hk_mem)
      have hhead_ce : P[head | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp (C * A k ^ 2 * t ^ 2 / ε ^ 2) :=
        condExp_exp_mul_le_of_condExp_eq_zero (ℱ.le k) (hd_int k hk_mem) (hd_mean k hk_mem)
          (hExp_int k hk_mem) (hExp_cond k hk_mem) (hξ_sm k hk_mem) (hξ_bound k hk_mem)
          hε (htA k hk_mem)
      let M_head : ℝ := Real.exp (C * A k ^ 2 * t ^ 2 / ε ^ 2)
      let M_tail : ℝ :=
        Real.exp (C * (∑ m ∈ Finset.Ico (k + 1) ((k + 1) + len), A m ^ 2) * t ^ 2 / ε ^ 2)
      have hprod_int : Integrable (fun ω ↦ head ω * tail ω) P :=
        integrable_mul_of_nonneg_condExp_le (ℱ.le (k + 1)) hhead_sm
          (fun ω ↦ (Real.exp_pos _).le) hhead_int (fun ω ↦ (Real.exp_pos _).le) htail_int
          (Real.exp_pos _).le htail_ce
      refine ⟨hsplit_exp ▸ hprod_int, ?_⟩
      rw [hsplit_exp]
      have hpull : P[fun ω ↦ head ω * tail ω | ℱ (k + 1)] =ᵐ[P]
          fun ω ↦ head ω * P[tail | ℱ (k + 1)] ω :=
        condExp_mul_of_stronglyMeasurable_left hhead_sm hprod_int htail_int
      have hle_k1 : P[fun ω ↦ head ω * tail ω | ℱ (k + 1)] ≤ᵐ[P] fun ω ↦ head ω * M_tail := by
        filter_upwards [hpull, htail_ce] with ω hp hce
        rw [hp]
        exact mul_le_mul_of_nonneg_left hce (Real.exp_pos _).le
      have htower : P[fun ω ↦ head ω * tail ω | ℱ k] =ᵐ[P]
          P[P[fun ω ↦ head ω * tail ω | ℱ (k + 1)] | ℱ k] :=
        (condExp_condExp_of_le (ℱ.mono (Nat.le_succ k)) (ℱ.le (k + 1))).symm
      have hmono_k : P[P[fun ω ↦ head ω * tail ω | ℱ (k + 1)] | ℱ k] ≤ᵐ[P]
          P[fun ω ↦ head ω * M_tail | ℱ k] :=
        condExp_mono integrable_condExp (hhead_int.mul_const M_tail) hle_k1
      have hpull_k : P[fun ω ↦ head ω * M_tail | ℱ k] =ᵐ[P] fun ω ↦ P[head | ℱ k] ω * M_tail := by
        have hcomm : (fun ω ↦ head ω * M_tail) = fun ω ↦ M_tail * head ω :=
          funext fun ω ↦ mul_comm _ _
        rw [hcomm]
        exact (condExp_mul_of_stronglyMeasurable_left (f := fun _ ↦ M_tail)
          stronglyMeasurable_const (hhead_int.const_mul M_tail) hhead_int).mono
          fun ω hω ↦ hω.trans (mul_comm _ _)
      filter_upwards [htower, hmono_k, hpull_k, hhead_ce] with ω h1 h2 h3 h4
      have h_le_prod : P[fun ω' ↦ head ω' * tail ω' | ℱ k] ω ≤ M_head * M_tail := by
        calc
          P[fun ω' ↦ head ω' * tail ω' | ℱ k] ω
              ≤ P[fun ω' ↦ head ω' * M_tail | ℱ k] ω := h1.trans_le h2
          _ = P[head | ℱ k] ω * M_tail := h3
          _ ≤ M_head * M_tail := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      refine h_le_prod.trans_eq ?_
      dsimp only [M_head, M_tail]
      rw [← Real.exp_add]
      congr 1
      have hk_lt : k < (k + 1) + len := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt]
      ring
  · have hemp : Finset.Ico k n = ∅ := Finset.Ico_eq_empty_of_le (not_le.mp hkn).le
    simp only [hemp, Finset.sum_empty, mul_zero, Real.exp_zero, zero_mul, zero_div]
    refine ⟨integrable_const (1 : ℝ), ?_⟩
    rw [condExp_const (ℱ.le k) (1 : ℝ)]

/-- **Inductive multi-step conditional MGF bound**: over `Finset.Ico k n`, when
`∑ m ∈ Finset.Ico k n, A m ≤ γ₁`, `∀ m ∈ Finset.Ico k n, A m ≤ γ₂ * w` (`0 ≤ w`), and
`|t| * (γ₂ * w) ≤ ε`,
`P[exp (t * ∑ m ∈ Finset.Ico k n, ξ m * d m) | ℱ k] ≤ᵐ[P]`
`exp ((C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)`. -/
theorem condExp_exp_mul_sum_Ico_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k n : ℕ} (_hkn : k ≤ n)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w t : ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.Ico k n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.Ico k n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Ico k n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Ico k n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 ≤ C) (hγ₂ : 0 ≤ γ₂) (hw : 0 ≤ w)
    (hγ₁ : ∑ m ∈ Finset.Ico k n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.Ico k n, A m ≤ γ₂ * w)
    (htw : |t| * (γ₂ * w) ≤ ε) :
    P[fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp ((C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2) := by
  have htA : ∀ m ∈ Finset.Ico k n, |t| * A m ≤ ε := fun m hm ↦
    (mul_le_mul_of_nonneg_left (hA_le m hm) (abs_nonneg t)).trans htw
  have hce := (condExp_exp_mul_sum_Ico_le_sum_sq k n hd_meas hd_int hd_mean hExp_int hExp_cond
    hξ_sm hξ_bound hε htA).2
  have hA_nn : ∀ m ∈ Finset.Ico k n, 0 ≤ A m := fun m hm ↦ by
    obtain ⟨ω, hω⟩ := (hξ_bound m hm).exists
    exact (abs_nonneg _).trans hω
  have hsum_sq : ∑ m ∈ Finset.Ico k n, A m ^ 2 ≤ γ₁ * (γ₂ * w) := by
    calc
      ∑ m ∈ Finset.Ico k n, A m ^ 2
          ≤ ∑ m ∈ Finset.Ico k n, A m * (γ₂ * w) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hA_le m hm) (hA_nn m hm)
      _ = (∑ m ∈ Finset.Ico k n, A m) * (γ₂ * w) := (Finset.sum_mul _ _ _).symm
      _ ≤ γ₁ * (γ₂ * w) := mul_le_mul_of_nonneg_right hγ₁ (mul_nonneg hγ₂ hw)
  have hexp_le : C * (∑ m ∈ Finset.Ico k n, A m ^ 2) * t ^ 2 / ε ^ 2 ≤
      (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2 := by
    have hmul : C * (∑ m ∈ Finset.Ico k n, A m ^ 2) * t ^ 2 ≤ C * (γ₁ * (γ₂ * w)) * t ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sq hC) (sq_nonneg t)
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg ε)
    refine hdiv.trans_eq ?_
    ring
  exact hce.mono fun ω hω ↦ hω.trans (Real.exp_le_exp.mpr hexp_le)

/-- `1`-indexed `Finset.Icc 1 n` specialization of `MeasureTheory.condExp_exp_mul_sum_Ico_le`
conditioned on `ℱ 0`. -/
theorem condExp_exp_mul_sum_Icc_one_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (n : ℕ)
    {M ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w t : ℝ}
    (hM_meas : ∀ m ∈ Finset.Icc 1 n, Measurable[ℱ m] (M m))
    (hM_int : ∀ m ∈ Finset.Icc 1 n, Integrable (M m) P)
    (hM_mean : ∀ m ∈ Finset.Icc 1 n, P[M m | ℱ (m - 1)] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Icc 1 n, Integrable (fun ω ↦ Real.exp (ε * |M m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Icc 1 n,
      P[fun ω ↦ Real.exp (ε * |M m ω|) | ℱ (m - 1)] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Icc 1 n, StronglyMeasurable[ℱ (m - 1)] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Icc 1 n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 ≤ C) (hγ₂ : 0 ≤ γ₂) (hw : 0 ≤ w)
    (hγ₁ : ∑ m ∈ Finset.Icc 1 n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.Icc 1 n, A m ≤ γ₂ * w)
    (htw : |t| * (γ₂ * w) ≤ ε) :
    P[fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Icc 1 n, ξ m ω * M m ω) | ℱ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp ((C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2) := by
  have hshift_sum : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.Icc 1 n, f m = ∑ j ∈ Finset.Ico 0 n, f (j + 1) := by
    intro f
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      rfl
  have hmem_succ : ∀ j ∈ Finset.Ico 0 n, j + 1 ∈ Finset.Icc 1 n := fun j hj ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
    omega
  have hce := condExp_exp_mul_sum_Ico_le (ℱ := ℱ) (Nat.zero_le n)
    (d := fun j ↦ M (j + 1)) (ξ := fun j ↦ ξ (j + 1)) (A := fun j ↦ A (j + 1))
    (fun j hj ↦ hM_meas (j + 1) (hmem_succ j hj))
    (fun j hj ↦ hM_int (j + 1) (hmem_succ j hj))
    (fun j hj ↦ by simpa only [Nat.add_sub_cancel] using hM_mean (j + 1) (hmem_succ j hj))
    (fun j hj ↦ hExp_int (j + 1) (hmem_succ j hj))
    (fun j hj ↦ by simpa only [Nat.add_sub_cancel] using hExp_cond (j + 1) (hmem_succ j hj))
    (fun j hj ↦ by simpa only [Nat.add_sub_cancel] using hξ_sm (j + 1) (hmem_succ j hj))
    (fun j hj ↦ hξ_bound (j + 1) (hmem_succ j hj))
    hε hC hγ₂ hw
    (by simpa only [← hshift_sum A] using hγ₁)
    (fun j hj ↦ hA_le (j + 1) (hmem_succ j hj))
    htw
  have hfun_eq : (fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Icc 1 n, ξ m ω * M m ω)) =
      fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Ico 0 n, ξ (j + 1) ω * M (j + 1) ω) := by
    ext ω
    rw [hshift_sum (fun m ↦ ξ m ω * M m ω)]
  rwa [hfun_eq]

end ConditionalMGF

end MeasureTheory

/-! ### 3. Two-Regime Exponential Martingale Array Inequality and Survival Bounds -/

namespace ProbabilityTheory

section MartingaleArrayExp

/-- Two-regime exponential concentration rate constant
`min (ε ^ 2 / (4 * C * γ₁ * γ₂)) (ε / (4 * γ₂))` for martingale difference arrays. -/
@[expose] def martingaleArrayExpConst (ε C γ₁ γ₂ : ℝ) : ℝ :=
  min (ε ^ 2 / (4 * C * γ₁ * γ₂)) (ε / (4 * γ₂))

/-- Definitional unfolding of `ProbabilityTheory.martingaleArrayExpConst`. -/
theorem martingaleArrayExpConst_def (ε C γ₁ γ₂ : ℝ) :
    martingaleArrayExpConst ε C γ₁ γ₂ =
      min (ε ^ 2 / (4 * C * γ₁ * γ₂)) (ε / (4 * γ₂)) := rfl

/-- Positivity of `ProbabilityTheory.martingaleArrayExpConst` for positive parameters. -/
theorem martingaleArrayExpConst_pos {ε C γ₁ γ₂ : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < martingaleArrayExpConst ε C γ₁ γ₂ := by
  rw [martingaleArrayExpConst_def]
  exact lt_min (by positivity) (by positivity)

private lemma measureReal_inter_sum_Ico_ge_le_of_tilt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (k n : ℕ)
    {B : Set Ω} (hB : MeasurableSet[ℱ k] B) {d ξ : ℕ → Ω → ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    {t δ M_S : ℝ} (ht : 0 ≤ t)
    (hexp_int : Integrable (fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)) P)
    (hce : P[fun ω ↦ Real.exp (t * ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ M_S) :
    P.real (B ∩ {ω | δ ≤ ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω}) ≤
      P.real B * (Real.exp (-t * δ) * M_S) := by
  let S : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum _ fun m hm ↦ ?_
    have hξ_m : Measurable (ξ m) := ((hξ_sm m hm).mono (ℱ.le m)).measurable
    have hd_m : Measurable (d m) := (hd_meas m hm).mono (ℱ.le (m + 1)) le_rfl
    exact hξ_m.mul hd_m
  have hB_mΩ : MeasurableSet B := ℱ.le k B hB
  have hA_mΩ : MeasurableSet (B ∩ {ω | δ ≤ S ω}) :=
    hB_mΩ.inter (measurableSet_le measurable_const hS_meas)
  have hpt : ∀ ω, (B ∩ {ω' | δ ≤ S ω'}).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      B.indicator (fun ω' ↦ Real.exp (-t * δ) * Real.exp (t * S ω')) ω := by
    intro ω
    by_cases hωB : ω ∈ B
    · simp only [Set.indicator_of_mem hωB]
      by_cases hωS : δ ≤ S ω
      · have hmem : ω ∈ B ∩ {ω' | δ ≤ S ω'} := ⟨hωB, hωS⟩
        simp only [Set.indicator_of_mem hmem]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      · have hnmem : ω ∉ B ∩ {ω' | δ ≤ S ω'} := fun h ↦ hωS h.2
        simp only [Set.indicator_of_notMem hnmem]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · have hnmem : ω ∉ B ∩ {ω' | δ ≤ S ω'} := fun h ↦ hωB h.1
      simp only [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hωB, le_rfl]
  have hint_lhs : Integrable ((B ∩ {ω' | δ ≤ S ω'}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA_mΩ
  have hint_rhs : Integrable (B.indicator (fun ω' ↦ Real.exp (-t * δ) * Real.exp (t * S ω'))) P :=
    (hexp_int.const_mul (Real.exp (-t * δ))).indicator hB_mΩ
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_indicator hA_mΩ, setIntegral_const, smul_eq_mul, mul_one,
    integral_indicator hB_mΩ, integral_const_mul] at hint_mono
  rw [← setIntegral_condExp (ℱ.le k) hexp_int hB] at hint_mono
  have hset_le : ∫ ω in B, P[fun ω' ↦ Real.exp (t * S ω') | ℱ k] ω ∂P ≤ P.real B * M_S := by
    have hle := setIntegral_mono_ae_restrict (s := B) integrable_condExp.integrableOn
      (integrable_const M_S).integrableOn (ae_restrict_of_ae hce)
    simpa only [setIntegral_const, smul_eq_mul] using hle
  calc
    P.real (B ∩ {ω | δ ≤ S ω})
        ≤ Real.exp (-t * δ) * ∫ ω in B, P[fun ω' ↦ Real.exp (t * S ω') | ℱ k] ω ∂P := hint_mono
    _ ≤ Real.exp (-t * δ) * (P.real B * M_S) :=
        mul_le_mul_of_nonneg_left hset_le (Real.exp_pos _).le
    _ = P.real B * (Real.exp (-t * δ) * M_S) := by ring

private lemma measureReal_inter_abs_sum_Ico_gt_le_of_tilt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (k n : ℕ)
    {B : Set Ω} (hB : MeasurableSet[ℱ k] B)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w t δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.Ico k n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.Ico k n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Ico k n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Ico k n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 ≤ C) (hγ₂ : 0 ≤ γ₂) (hw : 0 ≤ w)
    (hγ₁ : ∑ m ∈ Finset.Ico k n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.Ico k n, A m ≤ γ₂ * w)
    (ht : 0 ≤ t) (htw : |t| * (γ₂ * w) ≤ ε) :
    P.real (B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|}) ≤
      P.real B * (2 * Real.exp (-t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)) := by
  by_cases hkn : k ≤ n
  · have htA : ∀ m ∈ Finset.Ico k n, |t| * A m ≤ ε := fun m hm ↦
      (mul_le_mul_of_nonneg_left (hA_le m hm) (abs_nonneg t)).trans htw
    have hexp_pos_int := (condExp_exp_mul_sum_Ico_le_sum_sq k n hd_meas hd_int hd_mean
      hExp_int hExp_cond hξ_sm hξ_bound hε htA).1
    have hce_pos := condExp_exp_mul_sum_Ico_le hkn hd_meas hd_int hd_mean hExp_int hExp_cond
      hξ_sm hξ_bound hε hC hγ₂ hw hγ₁ hA_le htw
    have hupper := measureReal_inter_sum_Ico_ge_le_of_tilt k n hB hd_meas hξ_sm ht
      hexp_pos_int hce_pos (δ := δ)
    have hneg_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (fun ω ↦ -ξ m ω) :=
      fun m hm ↦ (hξ_sm m hm).neg
    have hneg_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |-ξ m ω| ≤ A m := fun m hm ↦ by
      simpa only [abs_neg] using hξ_bound m hm
    have hexp_neg_int := (condExp_exp_mul_sum_Ico_le_sum_sq k n hd_meas hd_int hd_mean
      hExp_int hExp_cond hneg_sm hneg_bound hε htA).1
    have hce_neg := condExp_exp_mul_sum_Ico_le hkn hd_meas hd_int hd_mean hExp_int hExp_cond
      hneg_sm hneg_bound hε hC hγ₂ hw hγ₁ hA_le htw
    have hlower_raw := measureReal_inter_sum_Ico_ge_le_of_tilt k n hB hd_meas hneg_sm ht
      hexp_neg_int hce_neg (δ := δ)
    have hneg_sum : ∀ ω, (∑ m ∈ Finset.Ico k n, (-ξ m ω) * d m ω) =
        -(∑ m ∈ Finset.Ico k n, ξ m ω * d m ω) := fun ω ↦ by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
    have hlower : P.real (B ∩ {ω | δ ≤ -(∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)}) ≤
        P.real B * (Real.exp (-t * δ) * Real.exp ((C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)) := by
      simpa only [hneg_sum] using hlower_raw
    have hsub : B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|} ⊆
        (B ∩ {ω | δ ≤ ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω}) ∪
          (B ∩ {ω | δ ≤ -(∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)}) := by
      intro ω ⟨hωB, hωδ⟩
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hlt : δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω| := hωδ
      rcases le_abs'.1 hlt.le with hle | hge
      · exact Or.inr ⟨hωB, by linarith⟩
      · exact Or.inl ⟨hωB, hge⟩
    calc
      P.real (B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|})
          ≤ P.real ((B ∩ {ω | δ ≤ ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω}) ∪
              (B ∩ {ω | δ ≤ -(∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)})) :=
            measureReal_mono hsub
      _ ≤ P.real (B ∩ {ω | δ ≤ ∑ m ∈ Finset.Ico k n, ξ m ω * d m ω}) +
            P.real (B ∩ {ω | δ ≤ -(∑ m ∈ Finset.Ico k n, ξ m ω * d m ω)}) :=
          measureReal_union_le _ _
      _ ≤ P.real B * (Real.exp (-t * δ) * Real.exp ((C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)) +
            P.real B * (Real.exp (-t * δ) * Real.exp ((C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)) :=
          add_le_add hupper hlower
      _ = P.real B * (2 * Real.exp (-t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)) := by
          rw [← Real.exp_add]
          ring
  · have hemp : Finset.Ico k n = ∅ := Finset.Ico_eq_empty_of_le (not_le.mp hkn).le
    simp only [hemp, Finset.sum_empty, abs_zero]
    by_cases hδ : δ < 0
    · have hle : (1 : ℝ) ≤ 2 * Real.exp (-t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2) := by
        have harg : 0 ≤ -t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2 := by
          have h1 : 0 ≤ -t * δ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) hδ.le
          have h2 : 0 ≤ (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2 := by
            have hγ₁_nn : 0 ≤ γ₁ := by simpa [hemp] using hγ₁
            positivity
          linarith
        linarith [Real.one_le_exp harg]
      calc
        P.real (B ∩ {ω : Ω | δ < 0}) ≤ P.real B := measureReal_mono Set.inter_subset_left
        _ ≤ P.real B * (2 * Real.exp (-t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2)) :=
            le_mul_of_one_le_right measureReal_nonneg hle
    · have hemp_set : B ∩ {ω : Ω | δ < 0} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun _ ↦ hδ
      rw [hemp_set, measureReal_empty]
      exact mul_nonneg measureReal_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)

section ArrayTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Sub-Gaussian regime (`δ ≤ C * γ₁ / ε`) of the conditional two-regime exponential martingale
array inequality over `Finset.Ico k n` on an event `B ∈ ℱ k`. -/
theorem measureReal_inter_abs_sum_Ico_gt_le_exp_of_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (k n : ℕ) {B : Set Ω} (hB : MeasurableSet[ℱ k] B)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.Ico k n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.Ico k n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Ico k n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Ico k n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.Ico k n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.Ico k n, A m ≤ γ₂ * w)
    (hδ_le : δ ≤ C * γ₁ / ε) :
    P.real (B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|}) ≤
      P.real B * (2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ ^ 2 / w)) := by
  let t : ℝ := ε ^ 2 * δ / (2 * C * γ₁ * γ₂ * w)
  have ht_pos : 0 < t := by positivity
  have htw : |t| * (γ₂ * w) ≤ ε := by
    rw [abs_of_pos ht_pos]
    have hmul : δ * ε ≤ C * γ₁ := (le_div_iff₀ hε).mp hδ_le
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      ε ^ 2 * δ * (γ₂ * w) = ε * (δ * ε) * (γ₂ * w) := by ring
      _ ≤ ε * (C * γ₁) * (γ₂ * w) := by gcongr
      _ ≤ ε * (2 * C * γ₁ * γ₂ * w) := by
          nlinarith [mul_pos hε (mul_pos hC hγ₁_pos), mul_pos hγ₂ hw]
  have hbound := measureReal_inter_abs_sum_Ico_gt_le_of_tilt k n hB hd_meas hd_int hd_mean
    hExp_int hExp_cond hξ_sm hξ_bound hε hC.le hγ₂.le hw.le hγ₁ hA_le ht_pos.le htw (δ := δ)
  refine hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) measureReal_nonneg)
  have h_eq : -t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2 =
      -(ε ^ 2 / (4 * C * γ₁ * γ₂)) * δ ^ 2 / w := by
    dsimp only [t]
    field_simp [hε.ne', hC.ne', hγ₁_pos.ne', hγ₂.ne', hw.ne']
    ring
  rw [h_eq]
  have hc_le : martingaleArrayExpConst ε C γ₁ γ₂ ≤ ε ^ 2 / (4 * C * γ₁ * γ₂) :=
    min_le_left _ _
  have hneg : -(ε ^ 2 / (4 * C * γ₁ * γ₂)) ≤ -martingaleArrayExpConst ε C γ₁ γ₂ :=
    neg_le_neg hc_le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hneg (sq_nonneg δ)) hw.le

/-- Sub-exponential regime (`C * γ₁ / ε < δ`) of the conditional two-regime exponential martingale
array inequality over `Finset.Ico k n` on an event `B ∈ ℱ k`. -/
theorem measureReal_inter_abs_sum_Ico_gt_le_exp_of_gt [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (k n : ℕ) {B : Set Ω} (hB : MeasurableSet[ℱ k] B)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.Ico k n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.Ico k n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Ico k n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Ico k n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (_hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.Ico k n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.Ico k n, A m ≤ γ₂ * w)
    (hδ_gt : C * γ₁ / ε < δ) :
    P.real (B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|}) ≤
      P.real B * (2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ / w)) := by
  let t : ℝ := ε / (2 * γ₂ * w)
  have ht_pos : 0 < t := by positivity
  have htw : |t| * (γ₂ * w) ≤ ε := by
    rw [abs_of_pos ht_pos]
    dsimp only [t]
    have h_eq : ε / (2 * γ₂ * w) * (γ₂ * w) = ε / 2 := by
      field_simp [hγ₂.ne', hw.ne']
    linarith
  have hbound := measureReal_inter_abs_sum_Ico_gt_le_of_tilt k n hB hd_meas hd_int hd_mean
    hExp_int hExp_cond hξ_sm hξ_bound hε hC.le hγ₂.le hw.le hγ₁ hA_le ht_pos.le htw (δ := δ)
  refine hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) measureReal_nonneg)
  have hCγ_lt : C * γ₁ < δ * ε := (div_lt_iff₀ hε).mp hδ_gt
  have h_eq : -t * δ + (C * γ₁ * γ₂ / ε ^ 2) * w * t ^ 2 =
      (-2 * ε * δ + C * γ₁) / (4 * γ₂ * w) := by
    dsimp only [t]
    field_simp [hε.ne', hγ₂.ne', hw.ne']
    ring
  have hexp_sub : (-2 * ε * δ + C * γ₁) / (4 * γ₂ * w) ≤ -(ε / (4 * γ₂)) * δ / w := by
    have hnum : -2 * ε * δ + C * γ₁ ≤ -ε * δ := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 4 * γ₂ * w)
    refine hdiv.trans_eq ?_
    ring
  have hc_le : martingaleArrayExpConst ε C γ₁ γ₂ ≤ ε / (4 * γ₂) := min_le_right _ _
  have hneg : -(ε / (4 * γ₂)) ≤ -martingaleArrayExpConst ε C γ₁ γ₂ := neg_le_neg hc_le
  have hrate : -(ε / (4 * γ₂)) * δ / w ≤ -martingaleArrayExpConst ε C γ₁ γ₂ * δ / w :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hneg hδ.le) hw.le
  exact (h_eq ▸ hexp_sub).trans hrate

/-- **Two-regime exponential martingale array inequality** (Liu–Watbled / Thoppe–Borkar):
for an event `B ∈ ℱ k` and `δ, w > 0`,
`P.real (B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|})` is bounded by
`P.real B * (2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ ^ 2 / w))` when
`δ ≤ C * γ₁ / ε`, and by
`P.real B * (2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ / w))` otherwise. -/
theorem measureReal_inter_abs_sum_Ico_gt_le_exp [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (k n : ℕ) {B : Set Ω} (hB : MeasurableSet[ℱ k] B)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.Ico k n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.Ico k n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.Ico k n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.Ico k n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.Ico k n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.Ico k n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.Ico k n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.Ico k n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.Ico k n, A m ≤ γ₂ * w) :
    P.real (B ∩ {ω | δ < |∑ m ∈ Finset.Ico k n, ξ m ω * d m ω|}) ≤
      if δ ≤ C * γ₁ / ε then
        P.real B * (2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ ^ 2 / w))
      else
        P.real B * (2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ / w)) := by
  split_ifs with hδ_le
  · exact measureReal_inter_abs_sum_Ico_gt_le_exp_of_le k n hB hd_meas hd_int hd_mean
      hExp_int hExp_cond hξ_sm hξ_bound hε hC hγ₁_pos hγ₂ hw hδ hγ₁ hA_le hδ_le
  · exact measureReal_inter_abs_sum_Ico_gt_le_exp_of_gt k n hB hd_meas hd_int hd_mean
      hExp_int hExp_cond hξ_sm hξ_bound hε hC hγ₁_pos hγ₂ hw hδ hγ₁ hA_le (lt_of_not_ge hδ_le)

/-- Unconditional `Finset.range n` specialization (`B = Set.univ`, `k = 0`) of
`ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp`. -/
theorem measureReal_abs_sum_range_gt_le_exp [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (n : ℕ)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.range n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.range n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.range n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.range n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.range n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.range n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.range n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.range n, A m ≤ γ₂ * w) :
    P.real {ω | δ < |∑ m ∈ Finset.range n, ξ m ω * d m ω|} ≤
      if δ ≤ C * γ₁ / ε then
        2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ ^ 2 / w)
      else
        2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ / w) := by
  have hico := measureReal_inter_abs_sum_Ico_gt_le_exp (P := P) (ℱ := ℱ) 0 n
    MeasurableSet.univ
    (by simpa only [Nat.Ico_zero_eq_range] using hd_meas)
    (by simpa only [Nat.Ico_zero_eq_range] using hd_int)
    (by simpa only [Nat.Ico_zero_eq_range] using hd_mean)
    (by simpa only [Nat.Ico_zero_eq_range] using hExp_int)
    (by simpa only [Nat.Ico_zero_eq_range] using hExp_cond)
    (by simpa only [Nat.Ico_zero_eq_range] using hξ_sm)
    (by simpa only [Nat.Ico_zero_eq_range] using hξ_bound)
    hε hC hγ₁_pos hγ₂ hw hδ
    (by simpa only [Nat.Ico_zero_eq_range] using hγ₁)
    (by simpa only [Nat.Ico_zero_eq_range] using hA_le)
  simpa only [Nat.Ico_zero_eq_range, Set.univ_inter, probReal_univ, one_mul] using hico

/-- Sub-Gaussian regime (`δ ≤ C * γ₁ / ε`) of
`ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp`. -/
theorem measureReal_abs_sum_range_gt_le_exp_of_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (n : ℕ)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.range n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.range n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.range n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.range n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.range n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.range n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.range n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.range n, A m ≤ γ₂ * w)
    (hδ_le : δ ≤ C * γ₁ / ε) :
    P.real {ω | δ < |∑ m ∈ Finset.range n, ξ m ω * d m ω|} ≤
      2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ ^ 2 / w) := by
  have h := measureReal_abs_sum_range_gt_le_exp n hd_meas hd_int hd_mean hExp_int hExp_cond
    hξ_sm hξ_bound hε hC hγ₁_pos hγ₂ hw hδ hγ₁ hA_le
  rwa [ite_eq_left_of_eq_true _ _ (eq_true hδ_le)] at h

/-- Sub-exponential regime (`C * γ₁ / ε < δ`) of
`ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp`. -/
theorem measureReal_abs_sum_range_gt_le_exp_of_gt [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (n : ℕ)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.range n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.range n, Integrable (d m) P)
    (hd_mean : ∀ m ∈ Finset.range n, P[d m | ℱ m] =ᵐ[P] 0)
    (hExp_int : ∀ m ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P)
    (hExp_cond : ∀ m ∈ Finset.range n,
      P[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.range n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.range n, ∀ᵐ ω ∂P, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.range n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.range n, A m ≤ γ₂ * w)
    (hδ_gt : C * γ₁ / ε < δ) :
    P.real {ω | δ < |∑ m ∈ Finset.range n, ξ m ω * d m ω|} ≤
      2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ / w) := by
  have h := measureReal_abs_sum_range_gt_le_exp n hd_meas hd_int hd_mean hExp_int hExp_cond
    hξ_sm hξ_bound hε hC hγ₁_pos hγ₂ hw hδ hγ₁ hA_le
  rwa [ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hδ_gt))] at h

end ArrayTail

end MartingaleArrayExp

/-! ### 4. Conditional Telescoping Survival Bounds -/

section TelescopingSurvival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma mem_rec_inter_of_forall_lt {B0 : Set Ω} {E : ℕ → Set Ω} {ω : Ω}
    (hB0 : ω ∈ B0) (k : ℕ) (hE : ∀ j < k, ω ∈ E j) :
    ω ∈ Nat.rec (motive := fun _ ↦ Set Ω) B0 (fun m Bm ↦ Bm ∩ E m) k := by
  induction k with
  | zero => exact hB0
  | succ m ih => exact ⟨ih (fun j hj ↦ hE j (Nat.lt_succ_of_lt hj)), hE m (Nat.lt_succ_self m)⟩

private lemma rec_inter_subset_base (B0 : Set Ω) (E : ℕ → Set Ω) (k : ℕ) :
    Nat.rec (motive := fun _ ↦ Set Ω) B0 (fun m Bm ↦ Bm ∩ E m) k ⊆ B0 := by
  induction k with
  | zero => exact le_rfl
  | succ m ih => exact Set.inter_subset_left.trans ih

/-- **Conditional telescoping survival bound (additive form)**: for a finite measure `P`, an
initial event `B0`, and a sequence of survival events `E : ℕ → Set Ω` with prefix intersections
`Bseq 0 = B0` and `Bseq (k + 1) = Bseq k ∩ E k`, if `∑' k, P.real (Bseq k ∩ (E k)ᶜ)` converges,
then `P.real B0 - ∑' k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real (B0 ∩ ⋂ k, E k)`. -/
theorem measureReal_inter_iInter_ge_sub_tsum [IsFiniteMeasure P]
    (B0 : Set Ω) (E : ℕ → Set Ω) :
    let Bseq : ℕ → Set Ω := Nat.rec B0 (fun k Bk ↦ Bk ∩ E k)
    Summable (fun k ↦ P.real (Bseq k ∩ (E k)ᶜ)) →
    P.real B0 - ∑' k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real (B0 ∩ ⋂ k, E k) := by
  classical
  intro Bseq hsum
  have hsub : B0 ⊆ (B0 ∩ ⋂ k, E k) ∪ ⋃ k, (Bseq k ∩ (E k)ᶜ) := by
    intro ω hωB0
    by_cases hE : ∀ k, ω ∈ E k
    · exact Or.inl ⟨hωB0, Set.mem_iInter.mpr hE⟩
    · push Not at hE
      let k₀ : ℕ := Nat.find hE
      have hk₀ : ω ∉ E k₀ := Nat.find_spec hE
      have hprev : ∀ j < k₀, ω ∈ E j := fun j hj ↦
        Classical.not_not.mp (Nat.find_min hE hj)
      have hBk₀ : ω ∈ Bseq k₀ := mem_rec_inter_of_forall_lt hωB0 k₀ hprev
      exact Or.inr (Set.mem_iUnion.mpr ⟨k₀, hBk₀, hk₀⟩)
  have hmeas_le : P B0 ≤ P (B0 ∩ ⋂ k, E k) + ∑' k, P (Bseq k ∩ (E k)ᶜ) :=
    calc
      P B0 ≤ P ((B0 ∩ ⋂ k, E k) ∪ ⋃ k, (Bseq k ∩ (E k)ᶜ)) := measure_mono hsub
      _ ≤ P (B0 ∩ ⋂ k, E k) + P (⋃ k, (Bseq k ∩ (E k)ᶜ)) := measure_union_le _ _
      _ ≤ P (B0 ∩ ⋂ k, E k) + ∑' k, P (Bseq k ∩ (E k)ᶜ) := by
        gcongr
        exact measure_iUnion_le fun k ↦ Bseq k ∩ (E k)ᶜ
  have htsum_eq : ∑' k, P (Bseq k ∩ (E k)ᶜ) =
      ENNReal.ofReal (∑' k, P.real (Bseq k ∩ (E k)ᶜ)) := by
    have h1 : (fun k ↦ P (Bseq k ∩ (E k)ᶜ)) =
        fun k ↦ ENNReal.ofReal (P.real (Bseq k ∩ (E k)ᶜ)) := by
      ext k
      exact (ofReal_measureReal (measure_ne_top P _)).symm
    rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  have hsum_nn : 0 ≤ ∑' k, P.real (Bseq k ∩ (E k)ᶜ) :=
    tsum_nonneg fun _ ↦ measureReal_nonneg
  rw [← ofReal_measureReal (measure_ne_top P B0),
    ← ofReal_measureReal (measure_ne_top P (B0 ∩ ⋂ k, E k)), htsum_eq,
    ← ENNReal.ofReal_add measureReal_nonneg hsum_nn,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg hsum_nn)] at hmeas_le
  linarith

/-- **Conditional telescoping survival bound (ratio form)**: if `0 < P.real B0`,
`∀ k, 0 ≤ u k`, `∀ k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real (Bseq k) * u k`, and `Summable u`, then
`1 - ∑' k, u k ≤ P.real (B0 ∩ ⋂ k, E k) / P.real B0`. -/
theorem measureReal_inter_iInter_div_ge [IsFiniteMeasure P]
    (B0 : Set Ω) (E : ℕ → Set Ω) (u : ℕ → ℝ)
    (hB0 : 0 < P.real B0) (hu_nonneg : ∀ k, 0 ≤ u k) :
    let Bseq : ℕ → Set Ω := Nat.rec B0 (fun k Bk ↦ Bk ∩ E k)
    (∀ k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real (Bseq k) * u k) →
    Summable u →
    1 - ∑' k, u k ≤ P.real (B0 ∩ ⋂ k, E k) / P.real B0 := by
  intro Bseq hu_le hu_sum
  have hterm_le : ∀ k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real B0 * u k := fun k ↦
    (hu_le k).trans (mul_le_mul_of_nonneg_right
      (measureReal_mono (rec_inter_subset_base B0 E k)) (hu_nonneg k))
  have hsum_fail : Summable (fun k ↦ P.real (Bseq k ∩ (E k)ᶜ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm_le (hu_sum.mul_left (P.real B0))
  have htsum_le : ∑' k, P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real B0 * ∑' k, u k := by
    calc
      ∑' k, P.real (Bseq k ∩ (E k)ᶜ)
          ≤ ∑' k, P.real B0 * u k :=
            Summable.tsum_le_tsum hterm_le hsum_fail (hu_sum.mul_left (P.real B0))
      _ = P.real B0 * ∑' k, u k := tsum_mul_left
  have hsurv := measureReal_inter_iInter_ge_sub_tsum B0 E hsum_fail
  rw [le_div_iff₀ hB0]
  nlinarith

end TelescopingSurvival

/-! ### 5. Concrete Rademacher Martingale Witness on `Fin 2 → Bool` -/

section RademacherWitness

private def rademacherTwoMeasure : Measure (Fin 2 → Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac ![true, true] + Measure.dirac ![true, false] +
    Measure.dirac ![false, true] + Measure.dirac ![false, false])

private instance instIsProbabilityMeasureRademacherTwoMeasure :
    IsProbabilityMeasure rademacherTwoMeasure := by
  refine ⟨?_⟩
  simp only [rademacherTwoMeasure, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private def rademacherTwoFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
    | _ + 2 => inferInstance
  mono' m n hmn := by
    have : DiscreteMeasurableSpace (Fin 2 → Bool) := ⟨fun s ↦ s.toFinite.measurableSet⟩
    rcases m with _ | _ | m
    · exact bot_le
    · rcases n with _ | _ | n
      · omega
      · exact le_rfl
      · exact fun _ _ ↦ MeasurableSet.of_discrete
    · rcases n with _ | _ | n
      · omega
      · omega
      · exact le_rfl
  le' n := by
    have : DiscreteMeasurableSpace (Fin 2 → Bool) := ⟨fun s ↦ s.toFinite.measurableSet⟩
    rcases n with _ | _ | n
    · exact bot_le
    · exact fun _ _ ↦ MeasurableSet.of_discrete
    · exact le_rfl

private def rademacherStep (m : ℕ) (ω : Fin 2 → Bool) : ℝ :=
  if m = 0 then (if ω 0 then 1 else -1)
  else if m = 1 then (if ω 1 then 1 else -1)
  else 0

private def rademacherWeight (m : ℕ) (ω : Fin 2 → Bool) : ℝ :=
  if m = 0 then 1 / 2
  else if m = 1 then (if ω 0 then 1 else 1 / 2)
  else 0

private lemma rademacherStep_measurable (m : ℕ) :
    Measurable[rademacherTwoFiltration (m + 1)] (rademacherStep m) := by
  have : DiscreteMeasurableSpace (Fin 2 → Bool) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  rcases m with _ | _ | m
  · have h0 : Measurable[rademacherTwoFiltration (0 + 1)]
        (fun ω : Fin 2 → Bool ↦ ω 0) :=
      comap_measurable (fun ω : Fin 2 → Bool ↦ ω 0)
    exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp h0
  · have h1 : Measurable (rademacherStep 1) := Measurable.of_discrete
    exact h1
  · have h2 : Measurable (rademacherStep (m + 2)) := Measurable.of_discrete
    exact h2

private lemma rademacherWeight_stronglyMeasurable (m : ℕ) :
    StronglyMeasurable[rademacherTwoFiltration m] (rademacherWeight m) := by
  have : DiscreteMeasurableSpace (Fin 2 → Bool) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  rcases m with _ | _ | m
  · have hconst : rademacherWeight 0 = fun _ ↦ (1 / 2 : ℝ) := by
      ext ω; simp [rademacherWeight]
    rw [hconst]
    exact stronglyMeasurable_const
  · have h0 : Measurable[rademacherTwoFiltration 1] (fun ω : Fin 2 → Bool ↦ ω 0) :=
      comap_measurable (fun ω : Fin 2 → Bool ↦ ω 0)
    exact ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 1 / 2)).comp
      h0).stronglyMeasurable
  · have h2 : Measurable (rademacherWeight (m + 2)) := Measurable.of_discrete
    exact h2.stronglyMeasurable

private lemma rademacherTwoMeasure_singleton_TT :
    rademacherTwoMeasure {![true, true]} = (1 / 4 : ℝ≥0∞) := by
  simp [rademacherTwoMeasure]

private lemma integral_rademacherTwoMeasure (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂rademacherTwoMeasure =
      (1 / 4 : ℝ) *
        (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  rw [rademacherTwoMeasure, integral_smul_measure]
  have h1 : Integrable f (Measure.dirac ![true, true]) := Integrable.of_finite
  have h2 : Integrable f (Measure.dirac ![true, false]) := Integrable.of_finite
  have h3 : Integrable f (Measure.dirac ![false, true]) := Integrable.of_finite
  have h4 : Integrable f (Measure.dirac ![false, false]) := Integrable.of_finite
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4]
  simp only [integral_add_measure h1 h2, integral_add_measure (h1.add_measure h2) h3,
    integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma condExp_rademacherStep_eq_zero (m : ℕ) :
    rademacherTwoMeasure[rademacherStep m | rademacherTwoFiltration m] =ᵐ[rademacherTwoMeasure]
      0 := by
  have : DiscreteMeasurableSpace (Fin 2 → Bool) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  rcases m with _ | _ | m
  · have hbot : rademacherTwoFiltration 0 = ⊥ := rfl
    rw [hbot, condExp_bot]
    have hint : ∫ ω, rademacherStep 0 ω ∂rademacherTwoMeasure = 0 := by
      rw [integral_rademacherTwoMeasure]
      norm_num [rademacherStep]
    rw [hint]
    exact ae_of_all _ fun _ ↦ rfl
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (rademacherTwoFiltration.le 1)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite) ?_
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    intro s hs _
    rcases hs with ⟨t, _, rfl⟩
    simp only [Pi.zero_apply, setIntegral_const, smul_zero]
    symm
    rw [← integral_indicator (MeasurableSet.of_discrete)]
    rw [integral_rademacherTwoMeasure]
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
      simp [rademacherStep, ht, hf]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (rademacherTwoFiltration.le (m + 2))
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite) ?_
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    intro s _ _
    have h0 : rademacherStep (m + 2) = 0 := by
      ext ω; simp [rademacherStep]
    simp [h0]

private lemma condExp_exp_rademacherStep_le (m : ℕ) :
    rademacherTwoMeasure[fun ω ↦ Real.exp (1 * |rademacherStep m ω|) |
      rademacherTwoFiltration m] ≤ᵐ[rademacherTwoMeasure] fun _ ↦ Real.exp 1 := by
  have hle : (fun ω ↦ Real.exp (1 * |rademacherStep m ω|)) ≤ᵐ[rademacherTwoMeasure]
      fun _ ↦ Real.exp 1 := by
    refine ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_
    rcases m with _ | _ | m
    · cases h0 : ω 0 <;> simp [rademacherStep, h0]
    · cases h1 : ω 1 <;> simp [rademacherStep, h1]
    · simp [rademacherStep]
  have hmono := condExp_mono (m := rademacherTwoFiltration m) Integrable.of_finite
    (integrable_const (Real.exp 1)) hle
  rwa [condExp_const (rademacherTwoFiltration.le m) (Real.exp 1)] at hmono

/-- **Concrete Rademacher martingale witness on `Fin 2 → Bool`**:
realizes a non-constant predictable weight `ξ 1 ![true, true] ≠ ξ 1 ![false, true]` and strictly
positive exceedance probabilities bounded by both
`ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp` and
`ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp`. -/
theorem exists_nontrivial_rademacher_martingale_exp_witness :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (d ξ : ℕ → (Fin 2 → Bool) → ℝ) (B : Set (Fin 2 → Bool)),
      IsProbabilityMeasure P ∧
      MeasurableSet[ℱ 1] B ∧
      (∀ m, P[d m | ℱ m] =ᵐ[P] 0) ∧
      ξ 1 ![true, true] ≠ ξ 1 ![false, true] ∧
      0 < P.real {ω | 1 < |∑ m ∈ Finset.range 2, ξ m ω * d m ω|} ∧
      P.real {ω | 1 < |∑ m ∈ Finset.range 2, ξ m ω * d m ω|} ≤
        2 * Real.exp (-martingaleArrayExpConst 1 (Real.exp 1) (3 / 2) 1 * 1 ^ 2 / 1) ∧
      0 < P.real (B ∩ {ω | 1 / 2 < |∑ m ∈ Finset.Ico 1 2, ξ m ω * d m ω|}) ∧
      P.real (B ∩ {ω | 1 / 2 < |∑ m ∈ Finset.Ico 1 2, ξ m ω * d m ω|}) ≤
        P.real B *
          (2 * Real.exp (-martingaleArrayExpConst 1 (Real.exp 1) (3 / 2) 1 * (1 / 2) ^ 2 / 1)) := by
  let A : ℕ → ℝ := fun m ↦ if m = 0 then 1 / 2 else if m = 1 then 1 else 0
  let B : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  have hB : MeasurableSet[rademacherTwoFiltration 1] B :=
    ⟨{true}, MeasurableSet.singleton true, rfl⟩
  have hξ_bound : ∀ m, ∀ᵐ ω ∂rademacherTwoMeasure, |rademacherWeight m ω| ≤ A m := fun m ↦ by
    refine ae_of_all _ fun ω ↦ ?_
    rcases m with _ | _ | m
    · norm_num [rademacherWeight, A]
    · cases h0 : ω 0 <;> norm_num [rademacherWeight, A, h0]
    · norm_num [rademacherWeight, A]
  have hC_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h_e_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hrange := measureReal_abs_sum_range_gt_le_exp_of_le (P := rademacherTwoMeasure)
    (ℱ := rademacherTwoFiltration) 2 (d := rademacherStep) (ξ := rademacherWeight) (A := A)
    (ε := 1) (C := Real.exp 1) (γ₁ := 3 / 2) (γ₂ := 1) (w := 1) (δ := 1)
    (fun m _ ↦ rademacherStep_measurable m)
    (fun _ _ ↦ Integrable.of_finite)
    (fun m _ ↦ condExp_rademacherStep_eq_zero m)
    (fun _ _ ↦ Integrable.of_finite)
    (fun m _ ↦ condExp_exp_rademacherStep_le m)
    (fun m _ ↦ rademacherWeight_stronglyMeasurable m)
    (fun m _ ↦ hξ_bound m)
    one_pos hC_pos (by norm_num) one_pos one_pos one_pos
    (by simp [Finset.sum_range_succ, A]; norm_num)
    (fun m hm ↦ by
      rw [Finset.mem_range] at hm
      interval_cases m <;> norm_num [A])
    (by linarith)
  have hico := measureReal_inter_abs_sum_Ico_gt_le_exp_of_le (P := rademacherTwoMeasure)
    (ℱ := rademacherTwoFiltration) 1 2 hB (d := rademacherStep) (ξ := rademacherWeight) (A := A)
    (ε := 1) (C := Real.exp 1) (γ₁ := 3 / 2) (γ₂ := 1) (w := 1) (δ := 1 / 2)
    (fun m _ ↦ rademacherStep_measurable m)
    (fun _ _ ↦ Integrable.of_finite)
    (fun m _ ↦ condExp_rademacherStep_eq_zero m)
    (fun _ _ ↦ Integrable.of_finite)
    (fun m _ ↦ condExp_exp_rademacherStep_le m)
    (fun m _ ↦ rademacherWeight_stronglyMeasurable m)
    (fun m _ ↦ hξ_bound m)
    one_pos hC_pos (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num [A])
    (fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      obtain rfl : m = 1 := by omega
      norm_num [A])
    (by linarith)
  have hpos1 : 0 < rademacherTwoMeasure.real
      {ω | 1 < |∑ m ∈ Finset.range 2, rademacherWeight m ω * rademacherStep m ω|} := by
    have hsub : ({![true, true]} : Set (Fin 2 → Bool)) ⊆
        {ω | 1 < |∑ m ∈ Finset.range 2, rademacherWeight m ω * rademacherStep m ω|} := by
      intro ω hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      simp only [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, rademacherWeight, rademacherStep]
      norm_num
    have hlt : 0 < rademacherTwoMeasure.real ({![true, true]} : Set (Fin 2 → Bool)) := by
      rw [measureReal_def, rademacherTwoMeasure_singleton_TT]
      norm_num
    exact hlt.trans_le (measureReal_mono hsub)
  have hpos2 : 0 < rademacherTwoMeasure.real
      (B ∩ {ω | 1 / 2 < |∑ m ∈ Finset.Ico 1 2, rademacherWeight m ω * rademacherStep m ω|}) := by
    have hsub : ({![true, true]} : Set (Fin 2 → Bool)) ⊆
        B ∩ {ω | 1 / 2 < |∑ m ∈ Finset.Ico 1 2, rademacherWeight m ω * rademacherStep m ω|} := by
      intro ω hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      refine ⟨rfl, ?_⟩
      simp only [Set.mem_ofPred_eq, Nat.Ico_succ_singleton, Finset.sum_singleton, rademacherWeight,
        rademacherStep]
      norm_num
    have hlt : 0 < rademacherTwoMeasure.real ({![true, true]} : Set (Fin 2 → Bool)) := by
      rw [measureReal_def, rademacherTwoMeasure_singleton_TT]
      norm_num
    exact hlt.trans_le (measureReal_mono hsub)
  refine ⟨rademacherTwoMeasure, rademacherTwoFiltration, rademacherStep, rademacherWeight, B,
    inferInstance, hB, condExp_rademacherStep_eq_zero, ?_, hpos1, hrange, hpos2, hico⟩
  norm_num [rademacherWeight]

end RademacherWitness

end ProbabilityTheory

end
