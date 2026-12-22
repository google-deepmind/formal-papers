module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Contingency-Table Pearson Quadratic Form and Cubic Mutual-Information Expansion

This module defines the Pearson contingency-table quadratic form
`ProbabilityTheory.contingencyQuadForm` for finite bivariate probability mass functions and
establishes two fundamental deterministic tools:

1. Exact nonnegativity `ProbabilityTheory.contingencyQuadForm_nonneg` for every zero-sum table
   perturbation `δ : α × β → ℝ` around positive marginals `p₁ : PMF α`, `p₂ : PMF β`.
2. The global cubic-norm quadratic approximation
   `ProbabilityTheory.exists_bound_two_mul_toReal_mutualInfo_sub_contingencyQuadForm`:
   around any positive product distribution `p₁.prod p₂`,
   `|2 I(q) - Q_{p₁, p₂}(q - p₁ ⊗ p₂)| ≤ C ‖q - p₁ ⊗ p₂‖₂³` uniformly over all `q : PMF (α × β)`.

## Main declarations

* `ProbabilityTheory.contingencyQuadForm`, `ProbabilityTheory.contingencyQuadForm_def`,
  `ProbabilityTheory.contingencyQuadForm_nonneg`.
* `ProbabilityTheory.exists_bound_two_mul_toReal_mutualInfo_sub_contingencyQuadForm`.

## References

* A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley, 2013, §3.2 and §16.3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §11.1.
* Amadou Diadié Bâ, *Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and
  Mutual Information in the Discrete Bivariate Case: Theory and an Application to Motor
  Insurance*, arXiv:2610.02558 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set InformationTheory WithLp
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Contingency Quadratic Form and Nonnegativity -/

section ContingencyQuadForm

/-- The Pearson contingency-table quadratic form
`∑_{a,b} δ(a,b)² / (p₁(a) p₂(b)) - ∑_a (∑_b δ(a,b))² / p₁(a) - ∑_b (∑_a δ(a,b))² / p₂(b)`
associated with marginals `p₁ : PMF α`, `p₂ : PMF β` and signed table perturbation
`δ : α × β → ℝ`. -/
@[expose] def contingencyQuadForm {α β : Type*} [Fintype α] [Fintype β]
    (p₁ : PMF α) (p₂ : PMF β) (δ : α × β → ℝ) : ℝ :=
  (∑ a : α, ∑ b : β, δ (a, b) ^ 2 / ((p₁ a).toReal * (p₂ b).toReal)) -
    (∑ a : α, (∑ b : β, δ (a, b)) ^ 2 / (p₁ a).toReal) -
    ∑ b : β, (∑ a : α, δ (a, b)) ^ 2 / (p₂ b).toReal

/-- Definitional unfolding of `ProbabilityTheory.contingencyQuadForm`. -/
lemma contingencyQuadForm_def {α β : Type*} [Fintype α] [Fintype β]
    (p₁ : PMF α) (p₂ : PMF β) (δ : α × β → ℝ) :
    contingencyQuadForm p₁ p₂ δ =
      (∑ a : α, ∑ b : β, δ (a, b) ^ 2 / ((p₁ a).toReal * (p₂ b).toReal)) -
        (∑ a : α, (∑ b : β, δ (a, b)) ^ 2 / (p₁ a).toReal) -
        ∑ b : β, (∑ a : α, δ (a, b)) ^ 2 / (p₂ b).toReal := rfl

private lemma pmf_toReal_pos {γ : Type*} {p : PMF γ} (hp : ∀ c, 0 < p c) (c : γ) :
    0 < (p c).toReal :=
  ENNReal.toReal_pos (hp c).ne' (p.apply_ne_top c)

/-- **Nonnegativity of `contingencyQuadForm`**: for positive marginals `p₁ : PMF α`, `p₂ : PMF β`
and any zero-sum perturbation `δ : α × β → ℝ`, `0 ≤ contingencyQuadForm p₁ p₂ δ`. -/
theorem contingencyQuadForm_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    {δ : α × β → ℝ} (hsum : ∑ z : α × β, δ z = 0) :
    0 ≤ contingencyQuadForm p₁ p₂ δ := by
  let r : α → ℝ := fun a ↦ ∑ b : β, δ (a, b)
  let c : β → ℝ := fun b ↦ ∑ a : α, δ (a, b)
  have hr_sum : ∑ a : α, r a = 0 := by
    simpa only [r, ← Fintype.sum_prod_type] using hsum
  have hc_sum : ∑ b : β, c b = 0 := by
    dsimp [c]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hsum
  have hid :
      (∑ a : α, ∑ b : β,
          (δ (a, b) - r a * (p₂ b).toReal - (p₁ a).toReal * c b) ^ 2 /
            ((p₁ a).toReal * (p₂ b).toReal)) =
        contingencyQuadForm p₁ p₂ δ := by
    have hterm (a : α) (b : β) :
        (δ (a, b) - r a * (p₂ b).toReal - (p₁ a).toReal * c b) ^ 2 /
            ((p₁ a).toReal * (p₂ b).toReal) =
          δ (a, b) ^ 2 / ((p₁ a).toReal * (p₂ b).toReal) +
            (r a ^ 2 / (p₁ a).toReal) * (p₂ b).toReal +
            (p₁ a).toReal * (c b ^ 2 / (p₂ b).toReal) -
            2 * (r a / (p₁ a).toReal) * δ (a, b) -
            2 * (c b / (p₂ b).toReal) * δ (a, b) +
            2 * (r a * c b) := by
      have hp1 := (pmf_toReal_pos hp₁ a).ne'
      have hp2 := (pmf_toReal_pos hp₂ b).ne'
      field_simp [hp1, hp2]
      ring
    simp_rw [hterm]
    have h1 : (∑ a : α, ∑ b : β, (r a ^ 2 / (p₁ a).toReal) * (p₂ b).toReal) =
        ∑ a : α, r a ^ 2 / (p₁ a).toReal := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one p₂, mul_one]
    have h2 : (∑ a : α, ∑ b : β, (p₁ a).toReal * (c b ^ 2 / (p₂ b).toReal)) =
        ∑ b : β, c b ^ 2 / (p₂ b).toReal := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p₁, one_mul]
    have h3 : (∑ a : α, ∑ b : β, 2 * (r a / (p₁ a).toReal) * δ (a, b)) =
        2 * ∑ a : α, r a ^ 2 / (p₁ a).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsub : (∑ b : β, 2 * (r a / (p₁ a).toReal) * δ (a, b)) =
          2 * (r a / (p₁ a).toReal) * ∑ b : β, δ (a, b) := (Finset.mul_sum _ _ _).symm
      rw [hsub]
      change 2 * (r a / (p₁ a).toReal) * r a = 2 * (r a ^ 2 / (p₁ a).toReal)
      ring
    have h4 : (∑ a : α, ∑ b : β, 2 * (c b / (p₂ b).toReal) * δ (a, b)) =
        2 * ∑ b : β, c b ^ 2 / (p₂ b).toReal := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub : (∑ a : α, 2 * (c b / (p₂ b).toReal) * δ (a, b)) =
          2 * (c b / (p₂ b).toReal) * ∑ a : α, δ (a, b) := (Finset.mul_sum _ _ _).symm
      rw [hsub]
      change 2 * (c b / (p₂ b).toReal) * c b = 2 * (c b ^ 2 / (p₂ b).toReal)
      ring
    have h5 : (∑ a : α, ∑ b : β, 2 * (r a * c b)) = 0 := by
      have hmul : (∑ a : α, ∑ b : β, 2 * (r a * c b)) =
          2 * ((∑ a : α, r a) * ∑ b : β, c b) := by
        have hinner (a : α) : (∑ b : β, 2 * (r a * c b)) = 2 * (r a * ∑ b : β, c b) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
        simp_rw [hinner]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hmul, hr_sum, hc_sum, mul_zero, mul_zero]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3, h4, h5, contingencyQuadForm_def]
    dsimp [r, c]
    ring
  rw [← hid]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end ContingencyQuadForm

/-! ### 2. Global Cubic-Norm Taylor Bound for Mutual Information -/

section MutualInfoTaylorBound

private lemma hasDerivAt_log_one_add {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + u)⁻¹ u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt Real.log (1 + u)⁻¹ (1 + u) := Real.hasDerivAt_log (by linarith)
  simpa only [Function.comp_def, mul_one] using hlog.comp u h1

private lemma hasDerivAt_one_add_mul_log {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t)) (Real.log (1 + u) + 1) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have h2 := hasDerivAt_log_one_add hu
  have hmul := h1.mul h2
  have hne : 1 + u ≠ 0 := by linarith
  convert hmul using 1
  field_simp [hne]

private lemma deriv_nonneg_nonneg_on_Ici {f f' : ℝ → ℝ} {a : ℝ}
    (hf_cont : ContinuousOn f (Ici a))
    (hf_deriv : ∀ u ∈ Ioi a, HasDerivAt f (f' u) u)
    (hf'_nn : ∀ u ∈ Ioi a, 0 ≤ f' u)
    (ha0 : f a = 0) : ∀ u ∈ Ici a, 0 ≤ f u := by
  intro u hu
  have hdiff : DifferentiableOn ℝ f (interior (Ici a)) := by
    rw [interior_Ici]
    intro x hx
    exact (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici a) hf_cont hdiff fun x hx ↦ by
    rw [interior_Ici] at hx
    rw [(hf_deriv x hx).deriv]
    exact hf'_nn x hx
  exact ha0 ▸ hmono self_mem_Ici hu hu

private lemma deriv_nonpos_nonneg_on_Iic {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u)
    (hf'_np : ∀ u ∈ Ioo a b, f' u ≤ 0)
    (hb0 : f b = 0) : ∀ u ∈ Icc a b, 0 ≤ f u := by
  intro u hu
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    rw [interior_Icc]
    intro x hx
    exact (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf_cont hdiff fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hf_deriv x hx).deriv]
    exact hf'_np x hx
  exact hb0 ▸ hanti hu (right_mem_Icc.mpr hab) hu.2

private lemma negMulLog_one_add_sq_bounds {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    0 ≤ (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) ∧
      (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) ≤ u ^ 4 / 6 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - (t + t ^ 2 / 2 - t ^ 3 / 6)
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  let g'' : ℝ → ℝ := fun t ↦ t ^ 2 / (1 + t)
  have hg_deriv : ∀ t, -1 < t → HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_one_add_mul_log ht
    have h2 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 - s ^ 3 / 6) (1 + t - t ^ 2 / 2) t := by
      have hsub := ((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)
      convert hsub using 1; ring
    convert h1.fun_sub h2 using 1; dsimp [g']; ring
  have hg'_deriv : ∀ t, -1 < t → HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_log_one_add ht
    have h2 : HasDerivAt (fun s : ℝ ↦ -s + s ^ 2 / 2) (-1 + t) t := by
      convert (hasDerivAt_id' t).neg.fun_add ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    have hne : 1 + t ≠ 0 := by linarith
    have heq : g' = fun s ↦ Real.log (1 + s) + (-s + s ^ 2 / 2) := by
      funext s; dsimp [g']; ring
    rw [heq]
    exact (h1.fun_add h2).congr_deriv (by dsimp [g'']; field_simp [hne]; ring)
  have hmem_ne : ∀ t ∈ Ici (-(1 / 2 : ℝ)), 1 + t ≠ 0 := fun t ht ↦ by
    have hge : -(1 / 2 : ℝ) ≤ t := ht; linarith
  have hg_cont : ContinuousOn g (Ici (-(1 / 2 : ℝ))) :=
    ContinuousOn.sub (ContinuousOn.mul (by fun_prop)
      (Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ hmem_ne t ht)) (by fun_prop)
  have hg'_cont : ContinuousOn g' (Ici (-(1 / 2 : ℝ))) :=
    ContinuousOn.add (ContinuousOn.sub
      (Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ hmem_ne t ht) (by fun_prop))
      (by fun_prop)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg'_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g' t := deriv_nonneg_nonneg_on_Ici
    (hg'_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
    (fun t ht ↦ hg'_deriv t (by linarith [mem_Ioi.mp ht]))
    (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [mem_Ioi.mp ht])) hg'0
  have hg'_np : ∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, g' t ≤ 0 := by
    have h := deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
      (hg'_cont.neg.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hg'_deriv t (by linarith [ht.1])).neg)
      (fun t ht ↦ neg_nonpos.mpr (div_nonneg (sq_nonneg t) (by linarith [ht.1]))) (by simp [hg'0])
    intro t ht; have ht' := h t ht; simp only [Pi.neg_apply] at ht'; linarith
  have hg_low : 0 ≤ g u := by
    rcases le_total 0 u with h0 | h0
    · exact deriv_nonneg_nonneg_on_Ici (hg_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
        (fun t ht ↦ hg_deriv t (by linarith [mem_Ioi.mp ht]))
        (fun t ht ↦ hg'_nn t (le_of_lt ht)) hg0 u h0
    · exact deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
        (hg_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ hg_deriv t (by linarith [ht.1]))
        (fun t ht ↦ hg'_np t ⟨ht.1.le, ht.2.le⟩) hg0 u ⟨hu, h0⟩
  let h : ℝ → ℝ := fun t ↦ t ^ 4 / 6 - g t
  let h' : ℝ → ℝ := fun t ↦ 2 / 3 * t ^ 3 - g' t
  let h'' : ℝ → ℝ := fun t ↦ t ^ 2 * (1 + 2 * t) / (1 + t)
  have hh_deriv : ∀ t, -1 < t → HasDerivAt h (h' t) t := fun t ht ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 6) (2 / 3 * t ^ 3) t := by
      convert (hasDerivAt_pow 4 t).div_const 6 using 1; ring
    exact hp.fun_sub (hg_deriv t ht)
  have hh'_deriv : ∀ t, -1 < t → HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ 2 / 3 * s ^ 3) (2 * t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)) using 1; ring
    have hne : 1 + t ≠ 0 := by linarith
    convert hp.fun_sub (hg'_deriv t ht) using 1
    dsimp [h'', g'']; field_simp [hne]; ring
  have hh_cont : ContinuousOn h (Ici (-(1 / 2 : ℝ))) := ContinuousOn.sub (by fun_prop) hg_cont
  have hh'_cont : ContinuousOn h' (Ici (-(1 / 2 : ℝ))) := ContinuousOn.sub (by fun_prop) hg'_cont
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh'0 : h' 0 = 0 := by simp [h', hg'0]
  have hh''_nn : ∀ t, -(1 / 2 : ℝ) ≤ t → 0 ≤ h'' t := fun t ht ↦
    div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by linarith)
  have hh'_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ h' t := deriv_nonneg_nonneg_on_Ici
    (hh'_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
    (fun t ht ↦ hh'_deriv t (by linarith [mem_Ioi.mp ht]))
    (fun t ht ↦ hh''_nn t (by linarith [mem_Ioi.mp ht])) hh'0
  have hh'_np : ∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, h' t ≤ 0 := by
    have hneg := deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
      (hh'_cont.neg.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hh'_deriv t (by linarith [ht.1])).neg)
      (fun t ht ↦ neg_nonpos.mpr (hh''_nn t ht.1.le)) (by simp [hh'0])
    intro t ht; have ht' := hneg t ht; simp only [Pi.neg_apply] at ht'; linarith
  have hh_nn : 0 ≤ h u := by
    rcases le_total 0 u with h0 | h0
    · exact deriv_nonneg_nonneg_on_Ici (hh_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
        (fun t ht ↦ hh_deriv t (by linarith [mem_Ioi.mp ht]))
        (fun t ht ↦ hh'_nn t (le_of_lt ht)) hh0 u h0
    · exact deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
        (hh_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ hh_deriv t (by linarith [ht.1]))
        (fun t ht ↦ hh'_np t ⟨ht.1.le, ht.2.le⟩) hh0 u ⟨hu, h0⟩
  exact ⟨hg_low, by dsimp [h, g] at hh_nn ⊢; linarith⟩

private lemma abs_negMulLog_sub_quad_le (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      |Real.negMulLog x - (Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) -
        (x - p₀) ^ 2 / (2 * p₀))| ≤ M * |x - p₀| ^ 3 := by
  let P₃ : ℝ → ℝ := fun x ↦ Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) -
    (x - p₀) ^ 2 / (2 * p₀) + (x - p₀) ^ 3 / (6 * p₀ ^ 2)
  let B : ℝ := 1 + (|Real.negMulLog p₀| + (|Real.log p₀| + 1) + (2 * p₀)⁻¹ + (6 * p₀ ^ 2)⁻¹)
  let K : ℝ := max (1 / (6 * p₀ ^ 3)) (16 * B / p₀ ^ 4)
  have hK : ∀ x ∈ Icc (0 : ℝ) 1, |Real.negMulLog x - P₃ x| ≤ K * (x - p₀) ^ 4 := by
    intro x hx
    by_cases hgood : p₀ / 2 ≤ x
    · let u : ℝ := (x - p₀) / p₀
      have hu_ge : -(1 / 2 : ℝ) ≤ u := by dsimp [u]; rw [le_div_iff₀ hp₀]; linarith
      have hx_eq : x = p₀ * (1 + u) := by dsimp [u]; field_simp [hp₀.ne']; ring
      have hu1_pos : 0 < 1 + u := by linarith
      have hid : Real.negMulLog x - P₃ x =
          -p₀ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6)) := by
        rw [Real.negMulLog, hx_eq, Real.log_mul hp₀.ne' hu1_pos.ne']
        dsimp [P₃, u, Real.negMulLog]; field_simp [hp₀.ne']; ring
      obtain ⟨h0, h1⟩ := negMulLog_one_add_sq_bounds hu_ge
      rw [hid, abs_mul, abs_neg, abs_of_pos hp₀, abs_of_nonneg h0]
      have hpow : p₀ * (u ^ 4 / 6) = 1 / (6 * p₀ ^ 3) * (x - p₀) ^ 4 := by
        dsimp [u]; field_simp [hp₀.ne']
      calc
        p₀ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6))
            ≤ p₀ * (u ^ 4 / 6) := mul_le_mul_of_nonneg_left h1 hp₀.le
        _ = 1 / (6 * p₀ ^ 3) * (x - p₀) ^ 4 := hpow
        _ ≤ K * (x - p₀) ^ 4 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hgood
      have hdiff_ge : p₀ / 2 ≤ |x - p₀| := by rw [abs_of_neg (by linarith)]; linarith
      have hpow_ge : (p₀ / 2) ^ 4 ≤ (x - p₀) ^ 4 := by
        have hsq : (p₀ / 2) ^ 2 ≤ (x - p₀) ^ 2 := by
          rw [← sq_abs (x - p₀)]; exact sq_le_sq' (by linarith) hdiff_ge
        calc
          (p₀ / 2) ^ 4 = ((p₀ / 2) ^ 2) ^ 2 := by ring
          _ ≤ ((x - p₀) ^ 2) ^ 2 :=
                sq_le_sq' (by linarith [sq_nonneg (p₀ / 2), sq_nonneg (x - p₀)]) hsq
          _ = (x - p₀) ^ 4 := by ring
      have hlog_le : Real.negMulLog x ≤ 1 := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          have hlin : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
          rw [Real.log_inv] at hlin
          rw [Real.negMulLog]
          calc
            -x * Real.log x = x * (-Real.log x) := by ring
            _ ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hlin hx.1
            _ = 1 - x := by field_simp [hx0]
            _ ≤ 1 := by linarith [hx.1]
      have hneg_abs : |Real.negMulLog x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Real.negMulLog_nonneg hx.1 hx.2], hlog_le⟩
      have hxp : |x - p₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hp₁], by linarith [hx.2, hp₀]⟩
      have hxp2 : (x - p₀) ^ 2 ≤ 1 := by
        simpa using sq_le_sq' (by linarith [abs_nonneg (x - p₀), hxp]) hxp
      have hxp3 : |x - p₀| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hxp
      have hP_abs : |P₃ x| ≤ |Real.negMulLog p₀| + (|Real.log p₀| + 1) + (2 * p₀)⁻¹ +
          (6 * p₀ ^ 2)⁻¹ := by
        dsimp [P₃]
        have h1 : |(Real.log p₀ + 1) * (x - p₀)| ≤ |Real.log p₀| + 1 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hxp (abs_nonneg _)).trans
            (by rw [mul_one]; exact (abs_add_le _ _).trans (by norm_num))
        have h2 : |(x - p₀) ^ 2 / (2 * p₀)| ≤ (2 * p₀)⁻¹ := by
          rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (by positivity : 0 < (2 * p₀)⁻¹)]
          exact mul_le_of_le_one_left (by positivity) hxp2
        have h3 : |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| ≤ (6 * p₀ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, abs_mul, abs_pow (x - p₀) 3,
            abs_of_pos (by positivity : 0 < (6 * p₀ ^ 2)⁻¹)]
          exact mul_le_of_le_one_left (by positivity) hxp3
        calc
          |Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) - (x - p₀) ^ 2 / (2 * p₀) +
              (x - p₀) ^ 3 / (6 * p₀ ^ 2)|
              ≤ |Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) - (x - p₀) ^ 2 / (2 * p₀)| +
                  |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| := abs_add_le _ _
          _ ≤ |Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀)| +
                |(x - p₀) ^ 2 / (2 * p₀)| + |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| := by
                  gcongr; exact abs_sub _ _
          _ ≤ |Real.negMulLog p₀| + |(Real.log p₀ + 1) * (x - p₀)| +
                |(x - p₀) ^ 2 / (2 * p₀)| + |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| := by
                  gcongr; exact abs_sub _ _
          _ ≤ |Real.negMulLog p₀| + (|Real.log p₀| + 1) + (2 * p₀)⁻¹ + (6 * p₀ ^ 2)⁻¹ := by gcongr
      have hdiff_le : |Real.negMulLog x - P₃ x| ≤ B :=
        (abs_sub _ _).trans (add_le_add hneg_abs hP_abs)
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have h16 : B = (16 * B / p₀ ^ 4) * (p₀ / 2) ^ 4 := by field_simp [hp₀.ne']; ring
      calc
        |Real.negMulLog x - P₃ x| ≤ B := hdiff_le
        _ = (16 * B / p₀ ^ 4) * (p₀ / 2) ^ 4 := h16
        _ ≤ (16 * B / p₀ ^ 4) * (x - p₀) ^ 4 :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        _ ≤ K * (x - p₀) ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨1 / (6 * p₀ ^ 2) + K, by positivity, fun x hx ↦ ?_⟩
  have hxp : |x - p₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hp₁], by linarith [hx.2, hp₀]⟩
  have h4_le_3 : (x - p₀) ^ 4 ≤ |x - p₀| ^ 3 := by
    calc
      (x - p₀) ^ 4 = |x - p₀| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ = |x - p₀| ^ 3 * |x - p₀| := by ring
      _ ≤ |x - p₀| ^ 3 * 1 := mul_le_mul_of_nonneg_left hxp (by positivity)
      _ = |x - p₀| ^ 3 := mul_one _
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have htri := abs_add_le (Real.negMulLog x - P₃ x) ((x - p₀) ^ 3 / (6 * p₀ ^ 2))
  have hid : Real.negMulLog x - (Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) -
      (x - p₀) ^ 2 / (2 * p₀)) =
      (Real.negMulLog x - P₃ x) + (x - p₀) ^ 3 / (6 * p₀ ^ 2) := by
    dsimp [P₃]; ring
  rw [hid]
  refine htri.trans ?_
  have hcube : |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| = (1 / (6 * p₀ ^ 2)) * |x - p₀| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 6 * p₀ ^ 2), div_eq_inv_mul,
      one_div]
  calc
    |Real.negMulLog x - P₃ x| + |(x - p₀) ^ 3 / (6 * p₀ ^ 2)|
        ≤ K * (x - p₀) ^ 4 + (1 / (6 * p₀ ^ 2)) * |x - p₀| ^ 3 := by
          rw [← hcube]; exact add_le_add (hK x hx) le_rfl
    _ ≤ K * |x - p₀| ^ 3 + (1 / (6 * p₀ ^ 2)) * |x - p₀| ^ 3 := by
          gcongr
    _ = (1 / (6 * p₀ ^ 2) + K) * |x - p₀| ^ 3 := by ring

private lemma toReal_mutualInfo_pmf_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (q : PMF (α × β)) :
    (mutualInfo q.toMeasure).toReal =
      pmfShannonEntropyReal (q.map Prod.fst) + pmfShannonEntropyReal (q.map Prod.snd) -
        pmfShannonEntropyReal q := by
  have hfst : q.toMeasure.fst = (q.map Prod.fst).toMeasure :=
    PMF.toMeasure_map (p := q) Prod.fst measurable_fst
  have hsnd : q.toMeasure.snd = (q.map Prod.snd).toMeasure :=
    PMF.toMeasure_map (p := q) Prod.snd measurable_snd
  rw [toReal_mutualInfo_eq q.toMeasure, hfst, hsnd, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]

private lemma negMulLog_mul_of_nonneg {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [Real.negMulLog, Real.log_mul ha0 hb0]
      ring

private lemma pmfShannonEntropyReal_prod_eq {α β : Type*} [Fintype α] [Fintype β]
    (p₁ : PMF α) (p₂ : PMF β) :
    pmfShannonEntropyReal (p₁.prod p₂) =
      pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ := by
  simp only [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hterm (a : α) (b : β) :
      Real.negMulLog ((p₁.prod p₂ (a, b)).toReal) =
        (p₂ b).toReal * Real.negMulLog (p₁ a).toReal +
          (p₁ a).toReal * Real.negMulLog (p₂ b).toReal := by
    rw [PMF.prod_apply, ENNReal.toReal_mul]
    exact negMulLog_mul_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [PMF.sum_toReal_eq_one p₂, one_mul, ← Finset.sum_mul, PMF.sum_toReal_eq_one p₁, one_mul]

private lemma pmf_toReal_Icc {γ : Type*} (p : PMF γ) (c : γ) :
    (p c).toReal ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one c)⟩

/-- **Global cubic-norm quadratic approximation of mutual information**: around any positive
product mass function `p₁.prod p₂`, there exists `C ≥ 0` depending only on `(p₁, p₂)` such that
for every `q : PMF (α × β)`,
`|2 * (mutualInfo q.toMeasure).toReal - contingencyQuadForm p₁ p₂ δ| ≤ C * ‖toLp 2 δ‖ ^ 3`,
where `δ z = (q z).toReal - (p₁ z.1).toReal * (p₂ z.2).toReal`. -/
theorem exists_bound_two_mul_toReal_mutualInfo_sub_contingencyQuadForm {α β : Type*}
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b) :
    ∃ C ≥ (0 : ℝ), ∀ q : PMF (α × β),
      |2 * (mutualInfo q.toMeasure).toReal -
          contingencyQuadForm p₁ p₂ (fun z ↦ (q z).toReal - (p₁ z.1).toReal * (p₂ z.2).toReal)| ≤
        C * ‖toLp 2 (fun z : α × β ↦ (q z).toReal - (p₁ z.1).toReal * (p₂ z.2).toReal)‖ ^ 3 := by
  classical
  have h1 : ∀ a : α, ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      |Real.negMulLog x - (Real.negMulLog (p₁ a).toReal -
        (Real.log (p₁ a).toReal + 1) * (x - (p₁ a).toReal) -
        (x - (p₁ a).toReal) ^ 2 / (2 * (p₁ a).toReal))| ≤ M * |x - (p₁ a).toReal| ^ 3 :=
    fun a ↦ abs_negMulLog_sub_quad_le (p₁ a).toReal (pmf_toReal_pos hp₁ a)
      (ENNReal.toReal_mono ENNReal.one_ne_top (p₁.coe_le_one a))
  have h2 : ∀ b : β, ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      |Real.negMulLog x - (Real.negMulLog (p₂ b).toReal -
        (Real.log (p₂ b).toReal + 1) * (x - (p₂ b).toReal) -
        (x - (p₂ b).toReal) ^ 2 / (2 * (p₂ b).toReal))| ≤ M * |x - (p₂ b).toReal| ^ 3 :=
    fun b ↦ abs_negMulLog_sub_quad_le (p₂ b).toReal (pmf_toReal_pos hp₂ b)
      (ENNReal.toReal_mono ENNReal.one_ne_top (p₂.coe_le_one b))
  have h0 : ∀ z : α × β, ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      |Real.negMulLog x - (Real.negMulLog ((p₁ z.1).toReal * (p₂ z.2).toReal) -
        (Real.log ((p₁ z.1).toReal * (p₂ z.2).toReal) + 1) *
          (x - (p₁ z.1).toReal * (p₂ z.2).toReal) -
        (x - (p₁ z.1).toReal * (p₂ z.2).toReal) ^ 2 /
          (2 * ((p₁ z.1).toReal * (p₂ z.2).toReal)))| ≤
        M * |x - (p₁ z.1).toReal * (p₂ z.2).toReal| ^ 3 := fun z ↦
    abs_negMulLog_sub_quad_le ((p₁ z.1).toReal * (p₂ z.2).toReal)
      (mul_pos (pmf_toReal_pos hp₁ z.1) (pmf_toReal_pos hp₂ z.2))
      (mul_le_mul (ENNReal.toReal_mono ENNReal.one_ne_top (p₁.coe_le_one z.1))
        (ENNReal.toReal_mono ENNReal.one_ne_top (p₂.coe_le_one z.2))
        ENNReal.toReal_nonneg zero_le_one |>.trans_eq (one_mul 1))
  choose M₁ hM₁_nn hM₁ using h1
  choose M₂ hM₂_nn hM₂ using h2
  choose M₀ hM₀_nn hM₀ using h0
  let C : ℝ := 2 * ((∑ a : α, M₁ a * (Fintype.card β : ℝ) ^ 3) +
    (∑ b : β, M₂ b * (Fintype.card α : ℝ) ^ 3) + ∑ z : α × β, M₀ z)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hM₁_nn a) (by positivity)
    · exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM₂_nn b) (by positivity)
    · exact Finset.sum_nonneg fun z _ ↦ hM₀_nn z
  refine ⟨C, hC_nn, fun q ↦ ?_⟩
  let δ : α × β → ℝ := fun z ↦ (q z).toReal - (p₁ z.1).toReal * (p₂ z.2).toReal
  let δ₁ : α → ℝ := fun a ↦ (q.map Prod.fst a).toReal - (p₁ a).toReal
  let δ₂ : β → ℝ := fun b ↦ (q.map Prod.snd b).toReal - (p₂ b).toReal
  have hδ₁_eq (a : α) : δ₁ a = ∑ b : β, δ (a, b) := by
    dsimp [δ₁, δ]
    rw [PMF.map_fst_apply_fintype q a, ENNReal.toReal_sum (fun b _ ↦ q.apply_ne_top (a, b)),
      Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one p₂, mul_one]
  have hδ₂_eq (b : β) : δ₂ b = ∑ a : α, δ (a, b) := by
    dsimp [δ₂, δ]
    rw [PMF.map_snd_apply_fintype q b, ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top (a, b)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p₁, one_mul]
  have hδ_sum : ∑ z : α × β, δ z = 0 := by
    dsimp [δ]
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one q, Fintype.sum_prod_type]
    have hprod_sum : (∑ a : α, ∑ b : β, (p₁ a).toReal * (p₂ b).toReal) = 1 := by
      simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one p₂, mul_one, PMF.sum_toReal_eq_one p₁]
    rw [hprod_sum, sub_self]
  let R₁ : α → ℝ := fun a ↦ Real.negMulLog (q.map Prod.fst a).toReal -
    (Real.negMulLog (p₁ a).toReal - (Real.log (p₁ a).toReal + 1) * δ₁ a -
      δ₁ a ^ 2 / (2 * (p₁ a).toReal))
  let R₂ : β → ℝ := fun b ↦ Real.negMulLog (q.map Prod.snd b).toReal -
    (Real.negMulLog (p₂ b).toReal - (Real.log (p₂ b).toReal + 1) * δ₂ b -
      δ₂ b ^ 2 / (2 * (p₂ b).toReal))
  let R₀ : α × β → ℝ := fun z ↦ Real.negMulLog (q z).toReal -
    (Real.negMulLog ((p₁ z.1).toReal * (p₂ z.2).toReal) -
      (Real.log ((p₁ z.1).toReal * (p₂ z.2).toReal) + 1) * δ z -
      δ z ^ 2 / (2 * ((p₁ z.1).toReal * (p₂ z.2).toReal)))
  have hconst_cancel :
      pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ -
        ∑ z : α × β, Real.negMulLog ((p₁ z.1).toReal * (p₂ z.2).toReal) = 0 := by
    have hprod : (∑ z : α × β, Real.negMulLog ((p₁ z.1).toReal * (p₂ z.2).toReal)) =
        pmfShannonEntropyReal (p₁.prod p₂) := by
      rw [pmfShannonEntropyReal_def]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [PMF.prod_apply, ENNReal.toReal_mul]
    rw [hprod, pmfShannonEntropyReal_prod_eq p₁ p₂, sub_self]
  have hlin_cancel :
      (-(∑ a : α, (Real.log (p₁ a).toReal + 1) * δ₁ a) -
        ∑ b : β, (Real.log (p₂ b).toReal + 1) * δ₂ b) +
        ∑ z : α × β, (Real.log ((p₁ z.1).toReal * (p₂ z.2).toReal) + 1) * δ z = 0 := by
    have hs1 : (∑ a : α, (Real.log (p₁ a).toReal + 1) * δ₁ a) =
        ∑ a : α, ∑ b : β, (Real.log (p₁ a).toReal + 1) * δ (a, b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hδ₁_eq a, Finset.mul_sum]
    have hs2 : (∑ b : β, (Real.log (p₂ b).toReal + 1) * δ₂ b) =
        ∑ a : α, ∑ b : β, (Real.log (p₂ b).toReal + 1) * δ (a, b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hδ₂_eq b, Finset.mul_sum]
    have hs0 : (∑ z : α × β, (Real.log ((p₁ z.1).toReal * (p₂ z.2).toReal) + 1) * δ z) =
        ∑ a : α, ∑ b : β, (Real.log (p₁ a).toReal + Real.log (p₂ b).toReal + 1) * δ (a, b) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.log_mul (pmf_toReal_pos hp₁ a).ne' (pmf_toReal_pos hp₂ b).ne']
    rw [hs1, hs2, hs0]
    have hcombine :
        (-(∑ a : α, ∑ b : β, (Real.log (p₁ a).toReal + 1) * δ (a, b)) -
          ∑ a : α, ∑ b : β, (Real.log (p₂ b).toReal + 1) * δ (a, b)) +
          ∑ a : α, ∑ b : β, (Real.log (p₁ a).toReal + Real.log (p₂ b).toReal + 1) * δ (a, b) =
          ∑ a : α, ∑ b : β, -δ (a, b) := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hcombine]
    have hs_neg : (∑ a : α, ∑ b : β, -δ (a, b)) = -∑ z : α × β, δ z := by
      simp_rw [Finset.sum_neg_distrib, ← Fintype.sum_prod_type]
    rw [hs_neg, hδ_sum, neg_zero]
  have hid : 2 * (mutualInfo q.toMeasure).toReal - contingencyQuadForm p₁ p₂ δ =
      2 * ((∑ a : α, R₁ a) + (∑ b : β, R₂ b) - ∑ z : α × β, R₀ z) := by
    rw [toReal_mutualInfo_pmf_eq, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def]
    have hR₁_sum : (∑ a : α, R₁ a) = (∑ a : α, Real.negMulLog (q.map Prod.fst a).toReal) -
        (pmfShannonEntropyReal p₁ - (∑ a : α, (Real.log (p₁ a).toReal + 1) * δ₁ a) -
          ∑ a : α, δ₁ a ^ 2 / (2 * (p₁ a).toReal)) := by
      dsimp [R₁]; rw [pmfShannonEntropyReal_def]
      simp only [Finset.sum_sub_distrib]
    have hR₂_sum : (∑ b : β, R₂ b) = (∑ b : β, Real.negMulLog (q.map Prod.snd b).toReal) -
        (pmfShannonEntropyReal p₂ - (∑ b : β, (Real.log (p₂ b).toReal + 1) * δ₂ b) -
          ∑ b : β, δ₂ b ^ 2 / (2 * (p₂ b).toReal)) := by
      dsimp [R₂]; rw [pmfShannonEntropyReal_def]
      simp only [Finset.sum_sub_distrib]
    have hR₀_sum : (∑ z : α × β, R₀ z) = (∑ z : α × β, Real.negMulLog (q z).toReal) -
        ((∑ z : α × β, Real.negMulLog ((p₁ z.1).toReal * (p₂ z.2).toReal)) -
          (∑ z : α × β, (Real.log ((p₁ z.1).toReal * (p₂ z.2).toReal) + 1) * δ z) -
          ∑ z : α × β, δ z ^ 2 / (2 * ((p₁ z.1).toReal * (p₂ z.2).toReal))) := by
      dsimp [R₀]; simp only [Finset.sum_sub_distrib]
    have hquad_eq : 2 * (-(∑ a : α, δ₁ a ^ 2 / (2 * (p₁ a).toReal)) -
        (∑ b : β, δ₂ b ^ 2 / (2 * (p₂ b).toReal)) +
        ∑ z : α × β, δ z ^ 2 / (2 * ((p₁ z.1).toReal * (p₂ z.2).toReal))) =
        contingencyQuadForm p₁ p₂ δ := by
      rw [contingencyQuadForm_def, Fintype.sum_prod_type]
      simp_rw [hδ₁_eq, hδ₂_eq]
      have hterm₁ : (∑ a : α, (∑ b : β, δ (a, b)) ^ 2 / (2 * (p₁ a).toReal)) =
          (∑ a : α, (∑ b : β, δ (a, b)) ^ 2 / (p₁ a).toReal) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      have hterm₂ : (∑ b : β, (∑ a : α, δ (a, b)) ^ 2 / (2 * (p₂ b).toReal)) =
          (∑ b : β, (∑ a : α, δ (a, b)) ^ 2 / (p₂ b).toReal) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      have hterm₀ : (∑ a : α, ∑ b : β, δ (a, b) ^ 2 / (2 * ((p₁ a).toReal * (p₂ b).toReal))) =
          (∑ a : α, ∑ b : β, δ (a, b) ^ 2 / ((p₁ a).toReal * (p₂ b).toReal)) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      linarith
    linarith [hR₁_sum, hR₂_sum, hR₀_sum, hconst_cancel, hlin_cancel, hquad_eq]
  have hnorm_coord (z : α × β) : |δ z| ≤ ‖toLp 2 δ‖ := by
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (toLp 2 δ) z
  have hδ₁_bd (a : α) : |δ₁ a| ≤ (Fintype.card β : ℝ) * ‖toLp 2 δ‖ := by
    rw [hδ₁_eq a]
    calc
      |∑ b : β, δ (a, b)| ≤ ∑ b : β, |δ (a, b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, ‖toLp 2 δ‖ := Finset.sum_le_sum fun b _ ↦ hnorm_coord (a, b)
      _ = (Fintype.card β : ℝ) * ‖toLp 2 δ‖ := by simp
  have hδ₂_bd (b : β) : |δ₂ b| ≤ (Fintype.card α : ℝ) * ‖toLp 2 δ‖ := by
    rw [hδ₂_eq b]
    calc
      |∑ a : α, δ (a, b)| ≤ ∑ a : α, |δ (a, b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : α, ‖toLp 2 δ‖ := Finset.sum_le_sum fun a _ ↦ hnorm_coord (a, b)
      _ = (Fintype.card α : ℝ) * ‖toLp 2 δ‖ := by simp
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hR1_le : |∑ a : α, R₁ a| ≤ (∑ a : α, M₁ a * (Fintype.card β : ℝ) ^ 3) * ‖toLp 2 δ‖ ^ 3 := by
    calc
      |∑ a : α, R₁ a| ≤ ∑ a : α, |R₁ a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : α, M₁ a * |δ₁ a| ^ 3 := Finset.sum_le_sum fun a _ ↦
            hM₁ a (q.map Prod.fst a).toReal (pmf_toReal_Icc _ _)
      _ ≤ ∑ a : α, M₁ a * ((Fintype.card β : ℝ) * ‖toLp 2 δ‖) ^ 3 := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hM₁_nn a)
            exact pow_le_pow_left₀ (abs_nonneg _) (hδ₁_bd a) 3
      _ = (∑ a : α, M₁ a * (Fintype.card β : ℝ) ^ 3) * ‖toLp 2 δ‖ ^ 3 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hR2_le : |∑ b : β, R₂ b| ≤ (∑ b : β, M₂ b * (Fintype.card α : ℝ) ^ 3) * ‖toLp 2 δ‖ ^ 3 := by
    calc
      |∑ b : β, R₂ b| ≤ ∑ b : β, |R₂ b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : β, M₂ b * |δ₂ b| ^ 3 := Finset.sum_le_sum fun b _ ↦
            hM₂ b (q.map Prod.snd b).toReal (pmf_toReal_Icc _ _)
      _ ≤ ∑ b : β, M₂ b * ((Fintype.card α : ℝ) * ‖toLp 2 δ‖) ^ 3 := by
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hM₂_nn b)
            exact pow_le_pow_left₀ (abs_nonneg _) (hδ₂_bd b) 3
      _ = (∑ b : β, M₂ b * (Fintype.card α : ℝ) ^ 3) * ‖toLp 2 δ‖ ^ 3 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hR0_le : |∑ z : α × β, R₀ z| ≤ (∑ z : α × β, M₀ z) * ‖toLp 2 δ‖ ^ 3 := by
    calc
      |∑ z : α × β, R₀ z| ≤ ∑ z : α × β, |R₀ z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : α × β, M₀ z * |δ z| ^ 3 := Finset.sum_le_sum fun z _ ↦
            hM₀ z (q z).toReal (pmf_toReal_Icc _ _)
      _ ≤ ∑ z : α × β, M₀ z * ‖toLp 2 δ‖ ^ 3 := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hM₀_nn z)
            exact pow_le_pow_left₀ (abs_nonneg _) (hnorm_coord z) 3
      _ = (∑ z : α × β, M₀ z) * ‖toLp 2 δ‖ ^ 3 := (Finset.sum_mul _ _ _).symm
  calc
    2 * |(∑ a : α, R₁ a) + (∑ b : β, R₂ b) - ∑ z : α × β, R₀ z|
        ≤ 2 * (|∑ a : α, R₁ a| + |∑ b : β, R₂ b| + |∑ z : α × β, R₀ z|) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C * ‖toLp 2 δ‖ ^ 3 := by
          dsimp [C]
          nlinarith [hR1_le, hR2_le, hR0_le]

end MutualInfoTaylorBound

end ProbabilityTheory
end
