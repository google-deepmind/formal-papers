/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.SmoothMinimax

/-!
# Smooth Log-Sum-Exp Min-Max Approximation and Quadratic Comparison

Compatibility layer factoring `logSumExpMax`, `logSumExpMinMax`, `logSumExpMaxWt`, and
`logSumExpMinWt` onto the canonical smooth minimax definitions in
`PaperLib.Probability.RandomMatrix.SmoothMinimax`.

## Main declarations

* `ProbabilityTheory.logSumExpMax`, `ProbabilityTheory.logSumExpMinMax`:
  compatibility aliases for `lseMax` and `smoothMinimax`.
* `ProbabilityTheory.logSumExpMaxWt`, `ProbabilityTheory.logSumExpMinWt`:
  compatibility aliases for `lseMaxWeight` and outer `softminWeight`.
* `ProbabilityTheory.sup'_le_logSumExpMax`, `ProbabilityTheory.logSumExpMax_le_sup'_add`,
  `ProbabilityTheory.inf'_sub_le_logSumExpMinMax`, `ProbabilityTheory.logSumExpMinMax_le_inf'_add`:
  quantitative approximation bounds within `α⁻¹ * log |I| + β⁻¹ * log |J|`.
* `ProbabilityTheory.hasDerivAt_logSumExpMax`, `ProbabilityTheory.hasDerivAt_logSumExpMinMax`,
  `ProbabilityTheory.hasDerivAt_logSumExpMaxWt`, `ProbabilityTheory.hasDerivAt_logSumExpMinWt`:
  exact first-order derivatives.
* `ProbabilityTheory.logSumExpMinMax_ibp_bilinear_identity`,
  `ProbabilityTheory.logSumExpMinMax_quadratic_comparison`:
  bilinear and quadratic increment comparison identities.

## References

* Hang Zhang, Afshin Abdi, Faramarz Fekri, *Compressive Sensing with a Multiple Convex Sets
  Domain*, arXiv:1901.07512 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators

namespace ProbabilityTheory

section SmoothMinMax

/-- Smooth log-sum-exp approximation `β⁻¹ * log ∑_{v ∈ J} exp(β * y v)` to `sup_{v ∈ J} y v`. -/
@[expose] def logSumExpMax {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) : ℝ :=
  lseMax β y

/-- Unfolding lemma for `logSumExpMax`. -/
theorem logSumExpMax_def {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) :
    logSumExpMax β y = β⁻¹ * Real.log (∑ v : J, Real.exp (β * y v)) :=
  lseMax_def β y

/-- Smooth softmin-of-softmax approximation to `inf_{u ∈ I} sup_{v ∈ J} z u v`. -/
@[expose] def logSumExpMinMax {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ) :
    ℝ :=
  smoothMinimax α β z

/-- Unfolding lemma for `logSumExpMinMax`. -/
theorem logSumExpMinMax_def {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ) :
    logSumExpMinMax α β z = -α⁻¹ * Real.log (∑ u : I, Real.exp (-α * logSumExpMax β (z u))) := by
  rw [logSumExpMinMax, smoothMinimax_def, softmin_def]; rfl

/-- Softmax Gibbs weight `exp(β * y v) / ∑_{v' ∈ J} exp(β * y v')`. -/
@[expose] def logSumExpMaxWt {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) (v : J) : ℝ :=
  lseMaxWeight β y v

/-- Unfolding lemma for `logSumExpMaxWt`. -/
theorem logSumExpMaxWt_def {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) (v : J) :
    logSumExpMaxWt β y v = Real.exp (β * y v) / ∑ v' : J, Real.exp (β * y v') :=
  lseMaxWeight_def β y v

/-- Outer softmin Gibbs weight `exp(-α * logSumExpMax β (z u)) / ∑_{u'} ...`. -/
@[expose] def logSumExpMinWt {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ)
    (u : I) : ℝ :=
  softminWeight α (fun u' ↦ lseMax β (z u')) u

/-- Unfolding lemma for `logSumExpMinWt`. -/
theorem logSumExpMinWt_def {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ)
    (u : I) :
    logSumExpMinWt α β z u =
      Real.exp (-α * logSumExpMax β (z u)) / ∑ u' : I, Real.exp (-α * logSumExpMax β (z u')) := by
  rw [logSumExpMinWt, softminWeight_def]; rfl

/-- Nonnegativity of softmax Gibbs weights. -/
theorem logSumExpMaxWt_nonneg {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (y : J → ℝ) (v : J) :
    0 ≤ logSumExpMaxWt β y v :=
  lseMaxWeight_nonneg β y v

/-- Upper bound `logSumExpMaxWt β y v ≤ 1`. -/
theorem logSumExpMaxWt_le_one {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (y : J → ℝ) (v : J) :
    logSumExpMaxWt β y v ≤ 1 :=
  lseMaxWeight_le_one β y v

/-- Softmax Gibbs weights sum to `1`. -/
theorem sum_logSumExpMaxWt {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (y : J → ℝ) :
    ∑ v : J, logSumExpMaxWt β y v = 1 :=
  sum_lseMaxWeight β y

/-- Nonnegativity of outer softmin Gibbs weights. -/
theorem logSumExpMinWt_nonneg {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) (u : I) :
    0 ≤ logSumExpMinWt α β z u :=
  softminWeight_nonneg α _ u

/-- Upper bound `logSumExpMinWt α β z u ≤ 1`. -/
theorem logSumExpMinWt_le_one {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) (u : I) :
    logSumExpMinWt α β z u ≤ 1 :=
  softminWeight_le_one α _ u

/-- Outer softmin Gibbs weights sum to `1`. -/
theorem sum_logSumExpMinWt {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) :
    ∑ u : I, logSumExpMinWt α β z u = 1 :=
  sum_softminWeight α _

/-- Lower bound `sup'_{v ∈ J} y v ≤ logSumExpMax β y` for `0 < β`. -/
theorem sup'_le_logSumExpMax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (y : J → ℝ) : Finset.univ.sup' Finset.univ_nonempty y ≤ logSumExpMax β y :=
  sup'_le_lseMax hβ y

/-- Upper bound `logSumExpMax β y ≤ sup'_{v ∈ J} y v + β⁻¹ * log |J|` for `0 < β`. -/
theorem logSumExpMax_le_sup'_add {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (y : J → ℝ) :
    logSumExpMax β y ≤
      Finset.univ.sup' Finset.univ_nonempty y + β⁻¹ * Real.log (Fintype.card J) :=
  lseMax_le_sup'_add hβ y

/-- Identity expressing `logSumExpMinMax` via negated `logSumExpMax`. -/
theorem logSumExpMinMax_eq_neg_logSumExpMax {I J : Type*} [Fintype I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) :
    logSumExpMinMax α β z = -logSumExpMax α (fun u : I ↦ -logSumExpMax β (z u)) := by
  rw [logSumExpMinMax, smoothMinimax_def, softmin_eq_neg_lseMax]; rfl

/-- Lower bound `inf'_u sup'_v z u v - (α⁻¹ log |I| + β⁻¹ log |J|) ≤ logSumExpMinMax α β z`. -/
theorem inf'_sub_le_logSumExpMinMax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty (z u)) -
      (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) ≤
      logSumExpMinMax α β z :=
  inf'_sub_le_smoothMinimax hα hβ z

/-- Upper bound `logSumExpMinMax α β z ≤ inf'_u sup'_v z u v + β⁻¹ * log |J|`. -/
theorem logSumExpMinMax_le_inf'_add {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    logSumExpMinMax α β z ≤
      (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty (z u)) + β⁻¹ * Real.log (Fintype.card J) :=
  smoothMinimax_le_inf'_add hα hβ z

/-- First-order derivative of `t ↦ logSumExpMax β (fun v ↦ f v t)`. -/
theorem hasDerivAt_logSumExpMax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    {f : J → ℝ → ℝ} {f' : J → ℝ} {t : ℝ} (hf : ∀ v, HasDerivAt (f v) (f' v) t) :
    HasDerivAt (fun s ↦ logSumExpMax β fun v ↦ f v s)
      (∑ v : J, logSumExpMaxWt β (fun v' ↦ f v' t) v * f' v) t :=
  hasDerivAt_lseMax hβ hf

/-- First-order derivative of `t ↦ logSumExpMinMax α β (fun u v ↦ f u v t)`. -/
theorem hasDerivAt_logSumExpMinMax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ}
    (hf : ∀ u v, HasDerivAt (f u v) (f' u v) t) :
    HasDerivAt (fun s ↦ logSumExpMinMax α β fun u v ↦ f u v s)
      (∑ u : I, ∑ v : J,
        logSumExpMinWt α β (fun u' v' ↦ f u' v' t) u *
          logSumExpMaxWt β (fun v' ↦ f u v' t) v * f' u v) t := by
  simpa only [logSumExpMinMax, logSumExpMinWt, logSumExpMaxWt, smoothMinimaxWeight_def] using
    hasDerivAt_smoothMinimax hα hβ hf

/-- First-order derivative of the softmax weight `t ↦ logSumExpMaxWt β (fun v' ↦ f v' t) v`. -/
theorem hasDerivAt_logSumExpMaxWt {J : Type*} [Fintype J] [Nonempty J] (β : ℝ)
    {f : J → ℝ → ℝ} {f' : J → ℝ} {t : ℝ} (hf : ∀ v, HasDerivAt (f v) (f' v) t) (v : J) :
    HasDerivAt (fun s ↦ logSumExpMaxWt β (fun v' ↦ f v' s) v)
      (β * logSumExpMaxWt β (fun v' ↦ f v' t) v *
        (f' v - ∑ v' : J, logSumExpMaxWt β (fun w ↦ f w t) v' * f' v')) t :=
  hasDerivAt_lseMaxWeight β hf v

/-- First-order derivative of the outer softmin Gibbs weight `logSumExpMinWt`. -/
theorem hasDerivAt_logSumExpMinWt {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ}
    (hf : ∀ u v, HasDerivAt (f u v) (f' u v) t) (u : I) :
    HasDerivAt (fun s ↦ logSumExpMinWt α β (fun u' v' ↦ f u' v' s) u)
      (-α * logSumExpMinWt α β (fun u' v' ↦ f u' v' t) u *
        ((∑ v : J, logSumExpMaxWt β (fun v' ↦ f u v' t) v * f' u v) -
          ∑ u' : I, logSumExpMinWt α β (fun w₁ w₂ ↦ f w₁ w₂ t) u' *
            ∑ v : J, logSumExpMaxWt β (fun v' ↦ f u' v' t) v * f' u' v)) t :=
  hasDerivAt_softminWeight α (fun u' ↦ hasDerivAt_lseMax hβ (fun v ↦ hf u' v)) u

/-- Bilinear symmetry identity rewriting the Gaussian integration-by-parts gradient form in terms
of squared differences `(M_u - M_{u'})^2` and `(C_{u,v} - C_{u,v'})^2`. -/
theorem logSumExpMinMax_ibp_bilinear_identity {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (z : I → J → ℝ) (C : I → J → ℝ) :
    let q := logSumExpMinWt α β z
    let p := fun u : I ↦ logSumExpMaxWt β (z u)
    let M := fun u : I ↦ ∑ v : J, p u v * C u v
    let Mbar := ∑ u : I, q u * M u
    ∑ u : I, ∑ v : J, C u v *
      ((-α * q u * (M u - Mbar)) * p u v + q u * (β * p u v * (C u v - M u))) =
    (1 / 2 : ℝ) *
      (-(α * ∑ u : I, ∑ u' : I, q u * q u' * (M u - M u') ^ 2) +
        β * ∑ u : I, q u * ∑ v : J, ∑ v' : J, p u v * p u v' * (C u v - C u v') ^ 2) :=
  smoothMinimax_ibp_bilinear_identity α β z C

/-- Quadratic form comparison under Gordon's variance and increment inequalities. -/
theorem logSumExpMinMax_quadratic_comparison {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ u v, ∑ a : ι₁, A u v a ^ 2 = ∑ b : ι₂, B u v b ^ 2)
    (hsame : ∀ u v₁ v₂, ∑ b : ι₂, (B u v₁ b - B u v₂ b) ^ 2 ≤
      ∑ a : ι₁, (A u v₁ a - A u v₂ a) ^ 2)
    (hdiff : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ →
      ∑ a : ι₁, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤ ∑ b : ι₂, (B u₁ v₁ b - B u₂ v₂ b) ^ 2)
    (q : I → ℝ) (hq : ∀ u, 0 ≤ q u) (p : I → J → ℝ) (hp : ∀ u v, 0 ≤ p u v) :
    (∑ a : ι₁, ∑ u : I, ∑ u' : I,
        q u * q u' * (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2) ≤
      (∑ b : ι₂, ∑ u : I, ∑ u' : I,
        q u * q u' * (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2) ∧
    (∀ u : I,
      (∑ b : ι₂, ∑ v : J, ∑ v' : J, p u v * p u v' * (B u v b - B u v' b) ^ 2) ≤
        (∑ a : ι₁, ∑ v : J, ∑ v' : J, p u v * p u v' * (A u v a - A u v' a) ^ 2)) :=
  smoothMinimax_quadratic_comparison A B hdiag hsame hdiff q hq p hp

end SmoothMinMax

end ProbabilityTheory
