module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.Control.TeamControl.EmpiricalFiber
public import PaperLib.Statistics.Asymptotic.ContingencyQuadForm
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Wilks' Theorem and Chi-Squared Calibration for Finite Contingency Tables

This module establishes Wilks' chi-squared limit theorem for mutual information on finite
contingency tables via the whitened orthogonal-projection factorization onto the
`(r - 1)(s - 1)`-dimensional interaction subspace, together with asymptotic level-`α`
chi-squared test calibration and an active non-vacuity witness on `Bool × Bool`.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_succ_chiSquared`,
  `ProbabilityTheory.tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_chiSquared`,
  `ProbabilityTheory.tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_of_eq_prod`:
  Wilks' theorem `2 n I(p̂_n) →_d χ²_{(|α| - 1)(|β| - 1)}` for finite contingency tables under
  independence and full support.
* `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile_contingency`,
  `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_contingency`: asymptotic acceptance
  (`1 - α`) and rejection (`α`) probability calibration when `2 ≤ |α|` and `2 ≤ |β|`.
* `ProbabilityTheory.exists_contingencyWilks_witness`: active non-vacuity witness on
  `ℕ → Bool × Bool` equipped with `Measure.infinitePi` of the uniform product law.

## References

* S. S. Wilks, *The large-sample distribution of the likelihood ratio for testing composite
  hypotheses*, Ann. Math. Statist. 9 (1938), 60–62.
* A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley, 2013, §3.2 and §16.3.
* Amadou Diadié Bâ, *Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and
  Mutual Information in the Discrete Bivariate Case: Theory and an Application to Motor
  Insurance*, arXiv:2610.02558 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set TauCeti.Probability
  InformationTheory WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Whitened Contingency Geometry and Interaction Subspace Projection -/

section ProjectionGeometry

private lemma pmf_toReal_pos {γ : Type*} {p : PMF γ} (hp : ∀ c, 0 < p c) (c : γ) :
    0 < (p c).toReal :=
  ENNReal.toReal_pos (hp c).ne' (p.apply_ne_top c)

private lemma nonempty_of_pmf {γ : Type*} (p : PMF γ) : Nonempty γ :=
  ⟨p.support_nonempty.choose⟩

private def tableWeight {α β : Type*} (p₁ : PMF α) (p₂ : PMF β) :
    EuclideanSpace ℝ (α × β) :=
  toLp 2 (fun z : α × β ↦ √((p₁ z.1).toReal * (p₂ z.2).toReal))

private def rowBasisVec {α β : Type*} [DecidableEq α] (p₂ : PMF β) (a : α) :
    EuclideanSpace ℝ (α × β) :=
  toLp 2 (fun z : α × β ↦ if z.1 = a then √((p₂ z.2).toReal) else 0)

private def colBasisVec {α β : Type*} [DecidableEq β] (p₁ : PMF α) (b : β) :
    EuclideanSpace ℝ (α × β) :=
  toLp 2 (fun z : α × β ↦ if z.2 = b then √((p₁ z.1).toReal) else 0)

private lemma inner_tableWeight_self {α β : Type*} [Fintype α] [Fintype β]
    (p₁ : PMF α) (p₂ : PMF β) : ‖tableWeight p₁ p₂‖ = 1 := by
  have hsq : ‖tableWeight p₁ p₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have heq : (∑ a : α, ∑ b : β, ‖tableWeight p₁ p₂ (a, b)‖ ^ 2) =
        (∑ a : α, (p₁ a).toReal) * ∑ b : β, (p₂ b).toReal := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [tableWeight, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [heq, PMF.sum_toReal_eq_one p₁, PMF.sum_toReal_eq_one p₂, one_mul]
  nlinarith [norm_nonneg (tableWeight p₁ p₂)]

private lemma orthonormal_rowBasisVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p₂ : PMF β) : Orthonormal ℝ (rowBasisVec (α := α) p₂) := by
  rw [orthonormal_iff_ite]
  intro a₁ a₂
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    rowBasisVec]
  by_cases h : a₁ = a₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a₁]
    · simp only [↓reduceIte, ← sq]
      simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using PMF.sum_toReal_eq_one p₂
    · intro a _ ha; simp [ha]
    · intro ha; exact absurd (Finset.mem_univ a₁) ha
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha1 : a = a₁
    · subst ha1; simp [h]
    · simp [ha1]

private lemma orthonormal_colBasisVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p₁ : PMF α) : Orthonormal ℝ (colBasisVec (β := β) p₁) := by
  rw [orthonormal_iff_ite]
  intro b₁ b₂
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    colBasisVec]
  by_cases h : b₁ = b₂
  · subst h
    simp only [↓reduceIte]
    have hswap : (∑ a : α, ∑ b : β,
        (if b = b₁ then √((p₁ a).toReal) else 0) *
          (if b = b₁ then √((p₁ a).toReal) else 0)) =
        ∑ b : β, ∑ a : α,
          (if b = b₁ then √((p₁ a).toReal) else 0) *
            (if b = b₁ then √((p₁ a).toReal) else 0) := Finset.sum_comm
    rw [hswap, Finset.sum_eq_single b₁]
    · simp only [↓reduceIte, ← sq]
      simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using PMF.sum_toReal_eq_one p₁
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ b₁) hb
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb1 : b = b₁
    · subst hb1; simp [h]
    · simp [hb1]

private lemma inner_rowBasisVec_colBasisVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p₁ : PMF α) (p₂ : PMF β) (a : α) (b : β) :
    ⟪rowBasisVec p₂ a, colBasisVec p₁ b⟫ = tableWeight p₁ p₂ (a, b) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    rowBasisVec, colBasisVec, tableWeight]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, Real.sqrt_mul ENNReal.toReal_nonneg]
    · intro b' _ hb'; simp [hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma tableWeight_eq_sum_rowBasisVec {α β : Type*} [Fintype α]
    [DecidableEq α] (p₁ : PMF α) (p₂ : PMF β) :
    tableWeight p₁ p₂ = ∑ a : α, √((p₁ a).toReal) • rowBasisVec p₂ a := by
  ext z
  have hsum_eval : (∑ a : α, √((p₁ a).toReal) • rowBasisVec p₂ a) z =
      ∑ a : α, √((p₁ a).toReal) * rowBasisVec p₂ a z := by
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) z)
        (fun a : α ↦ √((p₁ a).toReal) • rowBasisVec p₂ a) Finset.univ
  rw [hsum_eval, Finset.sum_eq_single z.1]
  · simp [tableWeight, rowBasisVec, Real.sqrt_mul ENNReal.toReal_nonneg]
  · intro a _ ha; simp [rowBasisVec, ha.symm]
  · intro ha; exact absurd (Finset.mem_univ z.1) ha

private lemma tableWeight_eq_sum_colBasisVec {α β : Type*} [Fintype β]
    [DecidableEq β] (p₁ : PMF α) (p₂ : PMF β) :
    tableWeight p₁ p₂ = ∑ b : β, √((p₂ b).toReal) • colBasisVec p₁ b := by
  ext z
  have hsum_eval : (∑ b : β, √((p₂ b).toReal) • colBasisVec p₁ b) z =
      ∑ b : β, √((p₂ b).toReal) * colBasisVec p₁ b z := by
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) z)
        (fun b : β ↦ √((p₂ b).toReal) • colBasisVec p₁ b) Finset.univ
  rw [hsum_eval, Finset.sum_eq_single z.2]
  · simp [tableWeight, colBasisVec, Real.sqrt_mul ENNReal.toReal_nonneg, mul_comm]
  · intro b _ hb; simp [colBasisVec, hb.symm]
  · intro hb; exact absurd (Finset.mem_univ z.2) hb

private lemma inner_rowBasisVec_scaledDelta {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    (δ : α × β → ℝ) (a : α) :
    ⟪rowBasisVec p₂ a, toLp 2 (fun z : α × β ↦ δ z / tableWeight p₁ p₂ z)⟫ =
      (∑ b : β, δ (a, b)) / √((p₁ a).toReal) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    rowBasisVec, tableWeight, PiLp.toLp_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : 0 < √((p₁ a).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₁ a)
    have h2 : 0 < √((p₂ b).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₂ b)
    rw [Real.sqrt_mul ENNReal.toReal_nonneg]
    field_simp [h1.ne', h2.ne']
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ ↦ by simp [ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma inner_colBasisVec_scaledDelta {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    (δ : α × β → ℝ) (b : β) :
    ⟪colBasisVec p₁ b, toLp 2 (fun z : α × β ↦ δ z / tableWeight p₁ p₂ z)⟫ =
      (∑ a : α, δ (a, b)) / √((p₂ b).toReal) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    colBasisVec, tableWeight, PiLp.toLp_apply]
  have hswap : (∑ a : α, ∑ b' : β,
      δ (a, b') / √((p₁ a).toReal * (p₂ b').toReal) *
        (if b' = b then √((p₁ a).toReal) else 0)) =
      ∑ b' : β, ∑ a : α,
        δ (a, b') / √((p₁ a).toReal * (p₂ b').toReal) *
          (if b' = b then √((p₁ a).toReal) else 0) := Finset.sum_comm
  rw [hswap, Finset.sum_eq_single b]
  · simp only [↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : 0 < √((p₁ a).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₁ a)
    have h2 : 0 < √((p₂ b).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₂ b)
    rw [Real.sqrt_mul ENNReal.toReal_nonneg]
    field_simp [h1.ne', h2.ne']
  · intro b' _ hb'; refine Finset.sum_eq_zero fun a _ ↦ by simp [hb']
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma inner_projRow_projCol_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a)
    (hp₂ : ∀ b, 0 < p₂ b) {δ : α × β → ℝ} (hsum : ∑ z : α × β, δ z = 0) :
    let u := toLp 2 (fun z : α × β ↦ δ z / tableWeight p₁ p₂ z)
    ⟪∑ a : α, ⟪rowBasisVec p₂ a, u⟫ • rowBasisVec p₂ a,
      ∑ b : β, ⟪colBasisVec p₁ b, u⟫ • colBasisVec p₁ b⟫ = 0 := by
  intro u
  rw [sum_inner]
  have h1 : ∑ a : α, ⟪⟪rowBasisVec p₂ a, u⟫ • rowBasisVec p₂ a,
      ∑ b : β, ⟪colBasisVec p₁ b, u⟫ • colBasisVec p₁ b⟫ =
      (∑ a : α, ∑ b : β, δ (a, b)) * (∑ b : β, ∑ a : α, δ (a, b)) := by
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_rowBasisVec_colBasisVec]
    dsimp [u]
    simp_rw [inner_rowBasisVec_scaledDelta hp₁ hp₂ δ, inner_colBasisVec_scaledDelta hp₁ hp₂ δ]
    have hterm (a : α) (b : β) :
        (∑ a' : α, δ (a', b)) / √((p₂ b).toReal) *
          ((∑ b' : β, δ (a, b')) / √((p₁ a).toReal) *
            tableWeight p₁ p₂ (a, b)) =
          (∑ b' : β, δ (a, b')) * (∑ a' : α, δ (a', b)) := by
      have h1' : 0 < √((p₁ a).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₁ a)
      have h2' : 0 < √((p₂ b).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₂ b)
      dsimp [tableWeight]
      rw [Real.sqrt_mul ENNReal.toReal_nonneg]
      field_simp [h1'.ne', h2'.ne']
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm a b).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  have hsum1 : (∑ a : α, ∑ b : β, δ (a, b)) = 0 := by
    rw [← Fintype.sum_prod_type]
    exact hsum
  rw [h1, hsum1, zero_mul]

private lemma norm_sq_residual_eq_contingencyQuadForm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a)
    (hp₂ : ∀ b, 0 < p₂ b) {δ : α × β → ℝ} (hsum : ∑ z : α × β, δ z = 0) :
    let u := toLp 2 (fun z : α × β ↦ δ z / tableWeight p₁ p₂ z)
    let pRow := ∑ a : α, ⟪rowBasisVec p₂ a, u⟫ • rowBasisVec p₂ a
    let pCol := ∑ b : β, ⟪colBasisVec p₁ b, u⟫ • colBasisVec p₁ b
    ‖u - (pRow + pCol)‖ ^ 2 = contingencyQuadForm p₁ p₂ δ := by
  intro u pRow pCol
  have horth : ⟪pRow, pCol⟫ = 0 := inner_projRow_projCol_eq_zero hp₁ hp₂ hsum
  have hpRow_u : ⟪u, pRow⟫ = ∑ a : α, (∑ b : β, δ (a, b)) ^ 2 / (p₁ a).toReal := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (rowBasisVec p₂ a) u]
    dsimp [u]
    rw [inner_rowBasisVec_scaledDelta hp₁ hp₂ δ a, div_mul_div_comm, ← sq,
      Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hpCol_u : ⟪u, pCol⟫ = ∑ b : β, (∑ a : α, δ (a, b)) ^ 2 / (p₂ b).toReal := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (colBasisVec p₁ b) u]
    dsimp [u]
    rw [inner_colBasisVec_scaledDelta hp₁ hp₂ δ b, div_mul_div_comm, ← sq,
      Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hpCol_self : ‖pCol‖ ^ 2 = ⟪u, pCol⟫ := by
    dsimp [pCol]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hortho := orthonormal_iff_ite.mp (orthonormal_colBasisVec (β := β) p₁)
    simp_rw [hortho]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one, real_inner_comm (colBasisVec p₁ b) u]
    · intro b' _ hb'; simp [hb'.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hpRow_self : ‖pRow‖ ^ 2 = ⟪u, pRow⟫ := by
    dsimp [pRow]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hortho := orthonormal_iff_ite.mp (orthonormal_rowBasisVec (α := α) p₂)
    simp_rw [hortho]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one, real_inner_comm (rowBasisVec p₂ a) u]
    · intro a' _ ha'; simp [ha'.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hu_sq : ‖u‖ ^ 2 =
      ∑ a : α, ∑ b : β, δ (a, b) ^ 2 / ((p₁ a).toReal * (p₂ b).toReal) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [u, tableWeight, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [norm_sub_sq_real, norm_add_sq_real, horth, hpRow_self, hpCol_self, inner_add_right]
  rw [contingencyQuadForm_def, ← hu_sq, ← hpRow_u, ← hpCol_u]
  ring

end ProjectionGeometry

/-! ### 2. Interaction Subspace Projection, Contingency CLT, and Wilks' Theorem -/

section ContingencyWilksTheorem

section SubspaceAndMatrix

private lemma rowCol_inf_eq_span_tableWeight {α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] (p₁ : PMF α) (p₂ : PMF β) :
    Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊓
        Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)) =
      ℝ ∙ tableWeight p₁ p₂ := by
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf] at hx
    rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hx.1 with ⟨c₁, hc₁⟩
    rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hx.2 with ⟨c₂, hc₂⟩
    have hcoord (a : α) (b : β) : c₁ a * √((p₂ b).toReal) = c₂ b * √((p₁ a).toReal) := by
      have hx1 : x (a, b) = c₁ a * √((p₂ b).toReal) := by
        have hse : (∑ a' : α, c₁ a' • rowBasisVec p₂ a') (a, b) =
            ∑ a' : α, c₁ a' * rowBasisVec p₂ a' (a, b) := by
          simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
            map_sum (EuclideanSpace.proj (𝕜 := ℝ) (a, b))
              (fun a' : α ↦ c₁ a' • rowBasisVec p₂ a') Finset.univ
        rw [← hc₁, hse, Finset.sum_eq_single a]
        · simp [rowBasisVec]
        · intro a' _ ha'; simp [rowBasisVec, ha'.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hx2 : x (a, b) = c₂ b * √((p₁ a).toReal) := by
        have hse : (∑ b' : β, c₂ b' • colBasisVec p₁ b') (a, b) =
            ∑ b' : β, c₂ b' * colBasisVec p₁ b' (a, b) := by
          simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
            map_sum (EuclideanSpace.proj (𝕜 := ℝ) (a, b))
              (fun b' : β ↦ c₂ b' • colBasisVec p₁ b') Finset.univ
        rw [← hc₂, hse, Finset.sum_eq_single b]
        · simp [colBasisVec]
        · intro b' _ hb'; simp [colBasisVec, hb'.symm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      exact hx1.symm.trans hx2
    let K : ℝ := ∑ b : β, c₂ b * √((p₂ b).toReal)
    have hc₁_eq (a : α) : c₁ a = K * √((p₁ a).toReal) := by
      have hsum : ∑ b : β, c₁ a * (p₂ b).toReal =
          ∑ b : β, (c₂ b * √((p₂ b).toReal)) * √((p₁ a).toReal) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hsq : √((p₂ b).toReal) * √((p₂ b).toReal) = (p₂ b).toReal :=
          Real.mul_self_sqrt ENNReal.toReal_nonneg
        calc
          c₁ a * (p₂ b).toReal = (c₁ a * √((p₂ b).toReal)) * √((p₂ b).toReal) := by
            rw [mul_assoc, hsq]
          _ = (c₂ b * √((p₁ a).toReal)) * √((p₂ b).toReal) := by rw [hcoord a b]
          _ = (c₂ b * √((p₂ b).toReal)) * √((p₁ a).toReal) := by ring
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one p₂, mul_one, ← Finset.sum_mul] at hsum
      exact hsum
    have hx_eq : x = K • tableWeight p₁ p₂ := by
      ext z
      have hse : (∑ a' : α, c₁ a' • rowBasisVec p₂ a') z =
          ∑ a' : α, c₁ a' * rowBasisVec p₂ a' z := by
        simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
          map_sum (EuclideanSpace.proj (𝕜 := ℝ) z)
            (fun a' : α ↦ c₁ a' • rowBasisVec p₂ a') Finset.univ
      rw [← hc₁, hse, Finset.sum_eq_single z.1]
      · simp only [PiLp.smul_apply, smul_eq_mul, tableWeight, rowBasisVec, PiLp.toLp_apply,
          ↓reduceIte, hc₁_eq z.1, Real.sqrt_mul ENNReal.toReal_nonneg, mul_assoc]
      · intro a' _ ha'; simp [rowBasisVec, ha'.symm]
      · intro ha; exact absurd (Finset.mem_univ z.1) ha
    rw [hx_eq]
    exact Submodule.smul_mem _ K (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [tableWeight_eq_sum_rowBasisVec]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    · rw [tableWeight_eq_sum_colBasisVec]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))

private lemma finrank_interactionSubspace {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p₁ : PMF α) (p₂ : PMF β) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ =
      (Fintype.card α - 1) * (Fintype.card β - 1) := by
  let S₁ := Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂))
  let S₂ := Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁))
  have hS₁ : Module.finrank ℝ S₁ = Fintype.card α :=
    finrank_span_eq_card (orthonormal_rowBasisVec p₂).linearIndependent
  have hS₂ : Module.finrank ℝ S₂ = Fintype.card β :=
    finrank_span_eq_card (orthonormal_colBasisVec p₁).linearIndependent
  have hinf : Module.finrank ℝ (S₁ ⊓ S₂ : Submodule ℝ (EuclideanSpace ℝ (α × β))) = 1 := by
    rw [rowCol_inf_eq_span_tableWeight]
    exact finrank_span_singleton fun h ↦ by
      have h1 := inner_tableWeight_self p₁ p₂
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hS₁, hS₂, hinf] at hsup
  have htot := Submodule.finrank_add_finrank_orthogonal (S₁ ⊔ S₂)
  rw [finrank_euclideanSpace, Fintype.card_prod] at htot
  have _ : Nonempty α := nonempty_of_pmf p₁
  have _ : Nonempty β := nonempty_of_pmf p₂
  obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := α))
  obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := β))
  rw [hr', hs'] at hsup htot ⊢
  simp only [Nat.add_sub_cancel]
  have hmul : (r' + 1) * (s' + 1) = (r' + s' + 1) + r' * s' := by ring
  have hlin : r' + 1 + (s' + 1) - 1 = r' + s' + 1 := by omega
  linarith

private lemma interactionProj_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a)
    (hp₂ : ∀ b, 0 < p₂ b)
    (bW : OrthonormalBasis
      (Fin (Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ)) ℝ
      (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
        Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ)
    (δ : α × β → ℝ) (hsum : ∑ z : α × β, δ z = 0) :
    let u := toLp 2 (fun z : α × β ↦ δ z / tableWeight p₁ p₂ z)
    let B : Matrix
      (Fin (Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ))
      (α × β) ℝ := fun k z ↦ (bW k : EuclideanSpace ℝ (α × β)) z
    ‖B.toEuclideanLin u‖ ^ 2 = contingencyQuadForm p₁ p₂ δ := by
  intro u B
  let pRow := ∑ a : α, ⟪rowBasisVec p₂ a, u⟫ • rowBasisVec p₂ a
  let pCol := ∑ b : β, ⟪colBasisVec p₁ b, u⟫ • colBasisVec p₁ b
  let r : EuclideanSpace ℝ (α × β) := u - (pRow + pCol)
  have hpRow_mem : pRow ∈ Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
      Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)) :=
    Submodule.mem_sup_left (Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a)))
  have hpCol_mem : pCol ∈ Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
      Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)) :=
    Submodule.mem_sup_right (Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b)))
  have hp_mem : pRow + pCol ∈ Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
      Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)) :=
    Submodule.add_mem _ hpRow_mem hpCol_mem
  have hr_row (a : α) : ⟪rowBasisVec p₂ a, r⟫ = 0 := by
    have hpRow_orth : ⟪rowBasisVec p₂ a, pRow⟫ = ⟪rowBasisVec p₂ a, u⟫ := by
      dsimp [pRow]
      rw [inner_sum]
      rw [Finset.sum_eq_single a]
      · have h1 := (orthonormal_iff_ite.mp (orthonormal_rowBasisVec (α := α) p₂)) a a
        simp only [↓reduceIte] at h1
        rw [real_inner_smul_right, h1, mul_one]
      · intro a' _ ha'
        have h1 := (orthonormal_iff_ite.mp (orthonormal_rowBasisVec (α := α) p₂)) a a'
        simp only [ha'.symm, ↓reduceIte] at h1
        rw [real_inner_smul_right, h1, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hpCol_orth : ⟪rowBasisVec p₂ a, pCol⟫ = 0 := by
      dsimp [pCol]
      rw [inner_sum]
      simp only [real_inner_smul_right, inner_rowBasisVec_colBasisVec]
      dsimp [u]
      simp_rw [inner_colBasisVec_scaledDelta hp₁ hp₂ δ]
      have hterm (b : β) : ((∑ a' : α, δ (a', b)) / √((p₂ b).toReal)) *
          tableWeight p₁ p₂ (a, b) = √((p₁ a).toReal) * ∑ a' : α, δ (a', b) := by
        have h2' : 0 < √((p₂ b).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₂ b)
        dsimp [tableWeight]
        rw [Real.sqrt_mul ENNReal.toReal_nonneg]
        field_simp [h2'.ne']
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type, hsum, mul_zero]
    dsimp [r]
    rw [inner_sub_right, inner_add_right, hpRow_orth, hpCol_orth, add_zero, sub_self]
  have hr_col (b : β) : ⟪colBasisVec p₁ b, r⟫ = 0 := by
    have hpCol_orth : ⟪colBasisVec p₁ b, pCol⟫ = ⟪colBasisVec p₁ b, u⟫ := by
      dsimp [pCol]
      rw [inner_sum]
      rw [Finset.sum_eq_single b]
      · have h1 := (orthonormal_iff_ite.mp (orthonormal_colBasisVec (β := β) p₁)) b b
        simp only [↓reduceIte] at h1
        rw [real_inner_smul_right, h1, mul_one]
      · intro b' _ hb'
        have h1 := (orthonormal_iff_ite.mp (orthonormal_colBasisVec (β := β) p₁)) b b'
        simp only [hb'.symm, ↓reduceIte] at h1
        rw [real_inner_smul_right, h1, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hpRow_orth : ⟪colBasisVec p₁ b, pRow⟫ = 0 := by
      dsimp [pRow]
      rw [inner_sum]
      have hrc (a : α) : ⟪colBasisVec p₁ b, rowBasisVec p₂ a⟫ = tableWeight p₁ p₂ (a, b) :=
        (real_inner_comm (rowBasisVec p₂ a) (colBasisVec p₁ b)).trans
          (inner_rowBasisVec_colBasisVec p₁ p₂ a b)
      simp only [real_inner_smul_right, hrc]
      dsimp [u]
      simp_rw [inner_rowBasisVec_scaledDelta hp₁ hp₂ δ]
      have hterm (a : α) : ((∑ b' : β, δ (a, b')) / √((p₁ a).toReal)) *
          tableWeight p₁ p₂ (a, b) = √((p₂ b).toReal) * ∑ b' : β, δ (a, b') := by
        have h1' : 0 < √((p₁ a).toReal) := Real.sqrt_pos.mpr (pmf_toReal_pos hp₁ a)
        dsimp [tableWeight]
        rw [Real.sqrt_mul ENNReal.toReal_nonneg]
        field_simp [h1'.ne']
      simp_rw [hterm, ← Finset.mul_sum, ← Fintype.sum_prod_type]
      rw [hsum, mul_zero]
    dsimp [r]
    rw [inner_sub_right, inner_add_right, hpRow_orth, hpCol_orth, zero_add, sub_self]
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
      Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [inner_add_left]
    have hv₁_eq : ⟪v₁, r⟫ = 0 := by
      rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv₁ with ⟨c₁, rfl⟩
      rw [sum_inner]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [real_inner_smul_left, hr_row a, mul_zero]
    have hv₂_eq : ⟪v₂, r⟫ = 0 := by
      rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv₂ with ⟨c₂, rfl⟩
      rw [sum_inner]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [real_inner_smul_left, hr_col b, mul_zero]
    rw [hv₁_eq, hv₂_eq, add_zero]
  let Wsub := (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
    Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ
  have hB_coord (k : Fin (Module.finrank ℝ Wsub)) :
      (B.toEuclideanLin u) k = ⟪bW k, (⟨r, hr_mem⟩ : Wsub)⟫ := by
    have hbu : (B.toEuclideanLin u) k = ⟪(bW k : EuclideanSpace ℝ (α × β)), u⟫ := by
      simp only [B, Matrix.toEuclideanLin, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    have hbp : ⟪(bW k : EuclideanSpace ℝ (α × β)), pRow + pCol⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hp_mem (bW k).property
    have hur : u = (pRow + pCol) + r := by dsimp [r]; abel
    rw [hbu, hur, inner_add_right, hbp, zero_add]
    rfl
  calc
    ‖B.toEuclideanLin u‖ ^ 2 = ∑ k, ‖(B.toEuclideanLin u) k‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ = ∑ k, ⟪bW k, (⟨r, hr_mem⟩ : Wsub)⟫ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hB_coord k, Real.norm_eq_abs, sq_abs]
    _ = ‖(⟨r, hr_mem⟩ : Wsub)‖ ^ 2 := bW.sum_sq_inner_right (⟨r, hr_mem⟩ : Wsub)
    _ = ‖r‖ ^ 2 := rfl
    _ = contingencyQuadForm p₁ p₂ δ := norm_sq_residual_eq_contingencyQuadForm hp₁ hp₂ hsum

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

private lemma integral_pmf_eval_eq_sum {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p : PMF γ) (g : γ → ℝ) :
    ∫ z, g z ∂p.toMeasure = ∑ z : γ, (p z).toReal * g z := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, Measure.real, p.toMeasure_apply_singleton z (measurableSet_singleton z)]

private lemma covMatrix_whitenIndicator {Ω α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z₀ : Ω → α × β} (hZ₀ : HasLaw Z₀ (p₁.prod p₂).toMeasure P) :
    let X₀ : Ω → EuclideanSpace ℝ (α × β) :=
      fun ω ↦ toLp 2 (fun z ↦ (if Z₀ ω = z then (1 : ℝ) else 0) / tableWeight p₁ p₂ z)
    MemLp X₀ 2 P ∧
      ∫ ω, X₀ ω ∂P = tableWeight p₁ p₂ ∧
      ∀ z₁ z₂ : α × β,
        TauCeti.covMatrix (P.map X₀) z₁ z₂ =
          (if z₁ = z₂ then (1 : ℝ) else 0) - tableWeight p₁ p₂ z₁ * tableWeight p₁ p₂ z₂ := by
  intro X₀
  let Cbound : ℝ := ∑ z : α × β, (tableWeight p₁ p₂ z)⁻¹
  have hw_pos (z : α × β) : 0 < tableWeight p₁ p₂ z := by
    dsimp [tableWeight]
    exact Real.sqrt_pos.mpr (mul_pos (pmf_toReal_pos hp₁ z.1) (pmf_toReal_pos hp₂ z.2))
  have hw_sq (z : α × β) : tableWeight p₁ p₂ z ^ 2 = (p₁ z.1).toReal * (p₂ z.2).toReal := by
    dsimp [tableWeight]
    exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hX₀_meas : AEMeasurable X₀ P := by
    let g : α × β → EuclideanSpace ℝ (α × β) :=
      fun u ↦ toLp 2 (fun z ↦ (if u = z then (1 : ℝ) else 0) / tableWeight p₁ p₂ z)
    change AEMeasurable (g ∘ Z₀) P
    exact Measurable.of_discrete.comp_aemeasurable hZ₀.aemeasurable
  have hX₀_Lp : MemLp X₀ 2 P := by
    refine MemLp.of_bound hX₀_meas.aestronglyMeasurable Cbound (ae_of_all P fun ω ↦ ?_)
    have hnorm_sq : ‖X₀ ω‖ ^ 2 = (tableWeight p₁ p₂ (Z₀ ω))⁻¹ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (Z₀ ω)]
      · simp [X₀, Real.norm_eq_abs, sq_abs]
      · intro z _ hz; simp [X₀, hz.symm]
      · intro hz; exact absurd (Finset.mem_univ (Z₀ ω)) hz
    have hinv_le : (tableWeight p₁ p₂ (Z₀ ω))⁻¹ ≤ Cbound :=
      Finset.single_le_sum (fun z _ ↦ (inv_pos.mpr (hw_pos z)).le) (Finset.mem_univ (Z₀ ω))
    have hC_nn : 0 ≤ Cbound := Finset.sum_nonneg fun z _ ↦ (inv_pos.mpr (hw_pos z)).le
    nlinarith [norm_nonneg (X₀ ω), (inv_pos.mpr (hw_pos (Z₀ ω))).le]
  have hX₀_int : ∫ ω, X₀ ω ∂P = tableWeight p₁ p₂ := by
    ext z
    have hproj : (∫ ω, X₀ ω ∂P) z = ∫ ω, X₀ ω z ∂P := by
      simpa only [PiLp.proj_apply] using
        ((EuclideanSpace.proj (𝕜 := ℝ) z).integral_comp_comm
          (hX₀_Lp.integrable one_le_two)).symm
    rw [hproj]
    have hmap : ∫ ω, X₀ ω z ∂P =
        ∫ u : α × β, (if u = z then (1 : ℝ) else 0) / tableWeight p₁ p₂ z
          ∂(p₁.prod p₂).toMeasure := by
      have hm : AEStronglyMeasurable
          (fun u : α × β ↦ (if u = z then (1 : ℝ) else 0) / tableWeight p₁ p₂ z)
          (P.map Z₀) := Measurable.of_discrete.aestronglyMeasurable
      rw [← hZ₀.map_eq, integral_map hZ₀.aemeasurable hm]
    rw [hmap, integral_pmf_eval_eq_sum, Finset.sum_eq_single z]
    · simp only [↓reduceIte, PMF.prod_apply, ENNReal.toReal_mul, ← hw_sq z]
      field_simp [(hw_pos z).ne']
    · intro u _ hu; simp [hu]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  refine ⟨hX₀_Lp, hX₀_int, fun z₁ z₂ ↦ ?_⟩
  rw [covMatrix_map_apply hX₀_Lp z₁ z₂]
  have hz₁_Lp : MemLp (fun ω ↦ X₀ ω z₁) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) z₁).comp_memLp' hX₀_Lp
  have hz₂_Lp : MemLp (fun ω ↦ X₀ ω z₂) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) z₂).comp_memLp' hX₀_Lp
  rw [covariance_eq_sub hz₁_Lp hz₂_Lp]
  have hmean (z : α × β) : P[fun ω ↦ X₀ ω z] = tableWeight p₁ p₂ z := by
    have hproj : (∫ ω, X₀ ω ∂P) z = ∫ ω, X₀ ω z ∂P := by
      simpa only [PiLp.proj_apply] using
        ((EuclideanSpace.proj (𝕜 := ℝ) z).integral_comp_comm
          (hX₀_Lp.integrable one_le_two)).symm
    rw [← hproj, hX₀_int]
  have hcross : P[(fun ω ↦ X₀ ω z₁) * (fun ω ↦ X₀ ω z₂)] = if z₁ = z₂ then (1 : ℝ) else 0 := by
    have hm : AEStronglyMeasurable
        (fun u : α × β ↦
          ((if u = z₁ then (1 : ℝ) else 0) / tableWeight p₁ p₂ z₁) *
            ((if u = z₂ then (1 : ℝ) else 0) / tableWeight p₁ p₂ z₂))
        (P.map Z₀) := Measurable.of_discrete.aestronglyMeasurable
    have hmap : ∫ ω, X₀ ω z₁ * X₀ ω z₂ ∂P =
        ∫ u : α × β,
          ((if u = z₁ then (1 : ℝ) else 0) / tableWeight p₁ p₂ z₁) *
            ((if u = z₂ then (1 : ℝ) else 0) / tableWeight p₁ p₂ z₂)
          ∂(p₁.prod p₂).toMeasure := by
      rw [← hZ₀.map_eq, integral_map hZ₀.aemeasurable hm]
    change ∫ ω, X₀ ω z₁ * X₀ ω z₂ ∂P = _
    rw [hmap, integral_pmf_eval_eq_sum]
    by_cases heq : z₁ = z₂
    · subst heq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single z₁]
      · simp only [↓reduceIte, PMF.prod_apply, ENNReal.toReal_mul, ← hw_sq z₁]
        field_simp [(hw_pos z₁).ne']
      · intro u _ hu; simp [hu]
      · intro hz; exact absurd (Finset.mem_univ z₁) hz
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu1 : u = z₁
      · subst hu1; simp [heq]
      · simp [hu1]
  rw [hcross, hmean z₁, hmean z₂]

private lemma projMatrix_mul_covMatrix_mul_transpose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {p₁ : PMF α} {p₂ : PMF β}
    (bW : OrthonormalBasis
      (Fin (Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ)) ℝ
      (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
        Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ) :
    let B : Matrix
      (Fin (Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ))
      (α × β) ℝ := fun k z ↦ (bW k : EuclideanSpace ℝ (α × β)) z
    let S₀ : Matrix (α × β) (α × β) ℝ :=
      fun z₁ z₂ ↦ (if z₁ = z₂ then (1 : ℝ) else 0) - tableWeight p₁ p₂ z₁ * tableWeight p₁ p₂ z₂
    B * S₀ * B.transpose = 1 := by
  intro B S₀
  ext k l
  have hw_mem : tableWeight p₁ p₂ ∈
      Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
        Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)) := by
    rw [tableWeight_eq_sum_rowBasisVec]
    exact Submodule.mem_sup_left (Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a)))
  have hbw (m : _) : (∑ z : α × β, B m z * tableWeight p₁ p₂ z) = 0 := by
    have hinner : ∑ z : α × β, B m z * tableWeight p₁ p₂ z =
        ⟪(bW m : EuclideanSpace ℝ (α × β)), tableWeight p₁ p₂⟫ := by
      simp only [B, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    rw [hinner]
    exact Submodule.inner_left_of_mem_orthogonal hw_mem (bW m).property
  have hterm (z₁ : α × β) :
      (∑ z₂ : α × β, B k z₂ * ((if z₂ = z₁ then (1 : ℝ) else 0) -
        tableWeight p₁ p₂ z₂ * tableWeight p₁ p₂ z₁)) = B k z₁ := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, hbw k,
      zero_mul, sub_zero]
  have hBS_apply (z₁ : α × β) : (B * S₀) k z₁ = B k z₁ := by
    rw [Matrix.mul_apply]
    dsimp [S₀]
    exact hterm z₁
  rw [Matrix.mul_apply]
  simp_rw [hBS_apply, Matrix.transpose_apply, Matrix.one_apply]
  have hortho : (∑ z₁ : α × β, B k z₁ * B l z₁) = ⟪bW k, bW l⟫ := by
    change ∑ z₁ : α × β, (bW k : EuclideanSpace ℝ (α × β)) z₁ *
      (bW l : EuclideanSpace ℝ (α × β)) z₁ = _
    simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun z₁ _ ↦ mul_comm _ _
  rw [hortho, bW.inner_eq_ite]

private lemma hasLaw_proj_norm_sq_multivariateGaussian {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {p₁ : PMF α} {p₂ : PMF β}
    {S₀ : Matrix (α × β) (α × β) ℝ} (hS₀ : S₀.PosSemidef)
    (hS₀_eq : ∀ z₁ z₂, S₀ z₁ z₂ =
      (if z₁ = z₂ then (1 : ℝ) else 0) - tableWeight p₁ p₂ z₁ * tableWeight p₁ p₂ z₂)
    (bW : OrthonormalBasis
      (Fin (Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ)) ℝ
      (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
        Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ) :
    let B : Matrix
      (Fin (Module.finrank ℝ
        (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
          Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ))
      (α × β) ℝ := fun k z ↦ (bW k : EuclideanSpace ℝ (α × β)) z
    HasLaw (fun x : EuclideanSpace ℝ (α × β) ↦ ‖B.toEuclideanLin x‖ ^ 2)
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ))
      (multivariateGaussian 0 S₀) := by
  intro B
  let d : ℕ := Module.finrank ℝ
    (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
      Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ
  have hd : d = (Fintype.card α - 1) * (Fintype.card β - 1) :=
    finrank_interactionSubspace p₁ p₂
  have hBSB : B * S₀ * B.transpose = 1 := by
    have hS₀' : S₀ = fun z₁ z₂ ↦
        (if z₁ = z₂ then (1 : ℝ) else 0) - tableWeight p₁ p₂ z₁ * tableWeight p₁ p₂ z₂ := by
      ext z₁ z₂; exact hS₀_eq z₁ z₂
    rw [hS₀']
    exact projMatrix_mul_covMatrix_mul_transpose bW
  have hmap_aff : (multivariateGaussian (0 : EuclideanSpace ℝ (α × β)) S₀).map B.toEuclideanLin =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [add_zero, map_zero, hBSB] using
      TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀ B 0
  have hmap_chi : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) =
      chiSquaredMeasure (d : ℝ) := by
    have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d))
    have h0 : (fun i : Fin d ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) 1) =
        fun _ : Fin d ↦ gaussianReal 0 1 := by
      ext i; simp
    rw [h1, h0, Measure.map_map (by fun_prop) (by fun_prop)]
    have hnorm : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ∘ (toLp 2 : (Fin d → ℝ) → _) =
        fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := by
      ext y
      simp only [Function.comp_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm, TauCeti.Probability.map_sum_sq_pi_gaussianReal (1 : ℝ≥0)]
    simp only [NNReal.coe_one, one_mul, Measure.map_id', Fintype.card_fin]
  refine ⟨(by fun_prop : Measurable fun x ↦ ‖B.toEuclideanLin x‖ ^ 2).aemeasurable, ?_⟩
  have hcomp : (fun x : EuclideanSpace ℝ (α × β) ↦ ‖B.toEuclideanLin x‖ ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ∘ B.toEuclideanLin := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_aff, hmap_chi, hd]

private lemma aemeasurable_mutualInfo_empiricalPMF {Ω α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {n : ℕ} [NeZero n] {Z : Fin n → Ω → α × β} (hZ : ∀ k, AEMeasurable (Z k) P) :
    AEMeasurable (fun ω ↦ (mutualInfo (empiricalPMF fun k ↦ Z k ω).toMeasure).toReal) P := by
  have heq (ω : Ω) : (mutualInfo (empiricalPMF fun k ↦ Z k ω).toMeasure).toReal =
      pmfShannonEntropyReal ((empiricalPMF fun k ↦ Z k ω).map Prod.fst) +
        pmfShannonEntropyReal ((empiricalPMF fun k ↦ Z k ω).map Prod.snd) -
        pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω) :=
    toReal_mutualInfo_pmf_eq _
  simp_rw [heq]
  have hae_cell (z : α × β) :
      AEMeasurable (fun ω ↦ (empiricalPMF (fun k ↦ Z k ω) z).toReal) P := by
    have hcell (ω : Ω) : (empiricalPMF (fun k ↦ Z k ω) z).toReal =
        ((n : ℝ))⁻¹ * ∑ k : Fin n, if Z k ω = z then (1 : ℝ) else 0 := by
      rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def, Finset.card_filter,
        Nat.cast_sum]
      simp [div_eq_inv_mul]
    simp_rw [hcell]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_).const_mul _
    exact (Measurable.of_discrete
      (f := fun u : α × β ↦ if u = z then (1 : ℝ) else 0)).comp_aemeasurable (hZ k)
  have hae_fst : AEMeasurable
      (fun ω ↦ pmfShannonEntropyReal ((empiricalPMF fun k ↦ Z k ω).map Prod.fst)) P := by
    simp_rw [pmfShannonEntropyReal_def, PMF.map_fst_apply_fintype]
    refine Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦ ?_
    have hsum_eq (ω : Ω) : ((∑ b : β, empiricalPMF (fun k ↦ Z k ω) (a, b))).toReal =
        ∑ b : β, (empiricalPMF (fun k ↦ Z k ω) (a, b)).toReal :=
      ENNReal.toReal_sum fun b _ ↦ (empiricalPMF _).apply_ne_top (a, b)
    simp_rw [hsum_eq]
    exact Real.continuous_negMulLog.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun b _ ↦ hae_cell (a, b))
  have hae_snd : AEMeasurable
      (fun ω ↦ pmfShannonEntropyReal ((empiricalPMF fun k ↦ Z k ω).map Prod.snd)) P := by
    simp_rw [pmfShannonEntropyReal_def, PMF.map_snd_apply_fintype]
    refine Finset.aemeasurable_fun_sum Finset.univ fun b _ ↦ ?_
    have hsum_eq (ω : Ω) : ((∑ a : α, empiricalPMF (fun k ↦ Z k ω) (a, b))).toReal =
        ∑ a : α, (empiricalPMF (fun k ↦ Z k ω) (a, b)).toReal :=
      ENNReal.toReal_sum fun a _ ↦ (empiricalPMF _).apply_ne_top (a, b)
    simp_rw [hsum_eq]
    exact Real.continuous_negMulLog.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦ hae_cell (a, b))
  have hae_joint : AEMeasurable
      (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω)) P := by
    simp_rw [pmfShannonEntropyReal_def]
    exact Finset.aemeasurable_fun_sum Finset.univ fun z _ ↦
      Real.continuous_negMulLog.measurable.comp_aemeasurable (hae_cell z)
  exact (hae_fst.add hae_snd).sub hae_joint

private lemma tendstoInDistribution_congr_target_law {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (P₁.map Z₁).toProbabilityMeasure = (P₂.map Z₂).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hmap
  exact ⟨fun h ↦ ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩,
    fun h ↦ ⟨h.forall_aemeasurable, hZ₁, hpm.symm ▸ h.tendsto⟩⟩

private lemma tendsto_measureReal_abs_ge_of_tendstoInDistribution_zero {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {R : ℕ → Ω → ℝ} (hR : TendstoInDistribution R atTop (fun _ : Ω' ↦ (0 : ℝ)) (fun _ ↦ P) P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let F : Set ℝ := {x : ℝ | ε ≤ |x|}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_abs
  have hF_zero : (P'.map (fun _ : Ω' ↦ (0 : ℝ))) F = 0 := by
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hF_closed.measurableSet]
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, abs_zero, not_le_of_gt hε, ↓reduceIte]
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hR.tendsto hF_closed
  simp only [Measure.coe_toProbabilityMeasure, hF_zero] at hlimsup
  have hlt : atTop.limsup (fun n ↦ (P.map (R n)) F) < ENNReal.ofReal η :=
    hlimsup.trans_lt (ENNReal.ofReal_pos.mpr hη)
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hmap : (P.map (R n)) F = P {ω | ε ≤ |R n ω|} :=
    Measure.map_apply_of_aemeasurable (hR.forall_aemeasurable n) hF_closed.measurableSet
  rw [hmap] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hn

end SubspaceAndMatrix

/-- **Wilks' theorem for finite contingency tables (successor-indexed form)**: if
`Z : ℕ → Ω → α × β` are i.i.d. random pairs with positive product law `(p₁.prod p₂).toMeasure`
and `W` has chi-squared law with `(|α| - 1)(|β| - 1)` degrees of freedom, then
`2 * (n + 1) * I(empiricalPMF (Z 0, ..., Z n))` converges in distribution to `W` as `n → ∞`. -/
theorem tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_succ_chiSquared
    {Ω Ω' α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (p₁.prod p₂).toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ 2 * ((n + 1 : ℕ) : ℝ) *
        (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal)
      atTop W (fun _ ↦ P) P' := by
  let w₀ := tableWeight p₁ p₂
  let X : ℕ → Ω → EuclideanSpace ℝ (α × β) := fun k ω ↦
    toLp 2 (fun z ↦ (if Z k ω = z then (1 : ℝ) else 0) / w₀ z)
  obtain ⟨hX₀_Lp, hX₀_int, hS₀_eq⟩ := covMatrix_whitenIndicator hp₁ hp₂ (hZ 0)
  let S₀ := TauCeti.covMatrix (P.map (X 0))
  have hS₀ : S₀.PosSemidef := posSemidef_covMatrix_map hX₀_Lp
  have hX_meas (k : ℕ) : Measurable (fun u : α × β ↦
      toLp 2 (fun z : α × β ↦ (if u = z then (1 : ℝ) else 0) / w₀ z)) :=
    Measurable.of_discrete
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ u ↦ toLp 2 (fun z ↦ (if u = z then (1 : ℝ) else 0) / w₀ z))
      (fun _ ↦ Measurable.of_discrete)
  have hX_ident (k : ℕ) : IdentDistrib (X k) (X 0) P P := by
    have hZ_id : IdentDistrib (Z k) (Z 0) P P :=
      ⟨(hZ k).aemeasurable, (hZ 0).aemeasurable, (hZ k).map_eq.trans (hZ 0).map_eq.symm⟩
    exact hZ_id.comp (hX_meas k)
  let μG : Measure (EuclideanSpace ℝ (α × β)) := multivariateGaussian 0 S₀
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • w₀))
      atTop (id : EuclideanSpace ℝ (α × β) → _) (fun _ ↦ P) μG := by
    have hX0_eq : X 0 = fun ω ↦
        toLp 2 (fun z ↦ (if Z 0 ω = z then (1 : ℝ) else 0) / tableWeight p₁ p₂ z) := rfl
    have hres := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hX_indep hX_ident hX₀_Lp (HasLaw.id (μ := μG))
    rwa [hX0_eq, hX₀_int] at hres
  let U : ℕ → Ω → EuclideanSpace ℝ (α × β) := fun n ω ↦
    (√((n + 1 : ℕ) : ℝ))⁻¹ • (∑ k ∈ Finset.range (n + 1), X k ω - ((n + 1 : ℕ) : ℝ) • w₀)
  have hU : TendstoInDistribution U atTop (id : EuclideanSpace ℝ (α × β) → _) (fun _ ↦ P) μG :=
    ⟨fun n ↦ hCLT.forall_aemeasurable (n + 1), hCLT.aemeasurable_limit,
      hCLT.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  let Y : ℕ → Ω → EuclideanSpace ℝ (α × β) := fun n ω ↦
    ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), X k ω
  have hr_top : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hr_smul (n : ℕ) (ω : Ω) : √((n + 1 : ℕ) : ℝ) • (Y n ω - w₀) = U n ω := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn_pos.le
    have hinv1 : √((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ = (√((n + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [hn_pos.ne', hsqrt_pos.ne']; linarith [hsq]
    have hinv2 : (√((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) = √((n + 1 : ℕ) : ℝ) := by
      field_simp [hsqrt_pos.ne']; linarith [hsq]
    dsimp [U, Y]
    rw [smul_sub, smul_smul, hinv1, smul_sub, smul_smul, hinv2]
  have hU' : TendstoInDistribution (fun n ω ↦ √((n + 1 : ℕ) : ℝ) • (Y n ω - w₀)) atTop
      (id : EuclideanSpace ℝ (α × β) → _) (fun _ ↦ P) μG := by
    simpa only [hr_smul] using hU
  have hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖Y n ω - w₀‖}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr_top hU' hε
  let Wsub := (Submodule.span ℝ (Set.range (rowBasisVec (α := α) p₂)) ⊔
    Submodule.span ℝ (Set.range (colBasisVec (β := β) p₁)))ᗮ
  let bW := stdOrthonormalBasis ℝ Wsub
  let B : Matrix (Fin (Module.finrank ℝ Wsub)) (α × β) ℝ :=
    fun k z ↦ (bW k : EuclideanSpace ℝ (α × β)) z
  have hB_law := hasLaw_proj_norm_sq_multivariateGaussian hS₀ hS₀_eq bW
  have hBU_dist : TendstoInDistribution (fun n ω ↦ ‖B.toEuclideanLin (U n ω)‖ ^ 2)
      atTop W (fun _ ↦ P) P' := by
    have hcont : TendstoInDistribution (fun n ω ↦ ‖B.toEuclideanLin (U n ω)‖ ^ 2)
        atTop (fun x : EuclideanSpace ℝ (α × β) ↦ ‖B.toEuclideanLin x‖ ^ 2) (fun _ ↦ P) μG :=
      hU.continuous_comp (g := fun x : EuclideanSpace ℝ (α × β) ↦ ‖B.toEuclideanLin x‖ ^ 2)
        (by fun_prop)
    exact (tendstoInDistribution_congr_target_law hB_law.aemeasurable hW.aemeasurable
      (hB_law.map_eq.trans hW.map_eq.symm)).mp hcont
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_two_mul_toReal_mutualInfo_sub_contingencyQuadForm hp₁ hp₂
  let δ : ℕ → Ω → α × β → ℝ := fun n ω z ↦
    (empiricalPMF (fun k : Fin (n + 1) ↦ Z k.val ω) z).toReal - (p₁ z.1).toReal * (p₂ z.2).toReal
  have hU_coord (n : ℕ) (ω : Ω) (z : α × β) :
      U n ω z = √((n + 1 : ℕ) : ℝ) * δ n ω z / w₀ z := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsum_eval : (∑ k ∈ Finset.range (n + 1), X k ω) z =
        ∑ k ∈ Finset.range (n + 1), X k ω z := by
      simpa only [PiLp.proj_apply] using
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) z) (fun k ↦ X k ω) (Finset.range (n + 1))
    have hsum_emp : (∑ k ∈ Finset.range (n + 1), if Z k ω = z then (1 : ℝ) else 0) =
        ((n + 1 : ℕ) : ℝ) * (empiricalPMF (fun k : Fin (n + 1) ↦ Z k.val ω) z).toReal := by
      rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def, Finset.card_filter,
        Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ if Z k ω = z then (1 : ℝ) else 0)]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      field_simp [hn_pos.ne']
    have hsum_X : (∑ k ∈ Finset.range (n + 1), X k ω z) =
        ((n + 1 : ℕ) : ℝ) * (empiricalPMF (fun k : Fin (n + 1) ↦ Z k.val ω) z).toReal / w₀ z := by
      simp only [X, ← Finset.sum_div, hsum_emp]
    have hw_sq : w₀ z ^ 2 = (p₁ z.1).toReal * (p₂ z.2).toReal := by
      dsimp [w₀, tableWeight]
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hw_pos : 0 < w₀ z := by
      dsimp [w₀, tableWeight]
      exact Real.sqrt_pos.mpr (mul_pos (pmf_toReal_pos hp₁ z.1) (pmf_toReal_pos hp₂ z.2))
    simp only [U, δ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hsum_eval, hsum_X]
    have hsqrt_sq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt hn_pos.le
    rw [← hw_sq]
    field_simp [hn_pos.ne', hsqrt_pos.ne', hw_pos.ne']
    rw [hsqrt_sq]
  have hY_coord (n : ℕ) (ω : Ω) (z : α × β) : (Y n ω - w₀) z = δ n ω z / w₀ z := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 := hr_smul n ω
    have h2 := congrArg (fun v : EuclideanSpace ℝ (α × β) ↦ v z) h1
    rw [PiLp.smul_apply, smul_eq_mul, hU_coord n ω z] at h2
    field_simp [hsqrt_pos.ne'] at h2 ⊢
    exact h2
  have hBU_quad (n : ℕ) (ω : Ω) :
      ‖B.toEuclideanLin (U n ω)‖ ^ 2 =
        ((n + 1 : ℕ) : ℝ) * contingencyQuadForm p₁ p₂ (δ n ω) := by
    have hsum0 : ∑ z : α × β, √((n + 1 : ℕ) : ℝ) * δ n ω z = 0 := by
      rw [← Finset.mul_sum]
      have hδ0 : ∑ z : α × β, δ n ω z = 0 := by
        dsimp [δ]
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one _, Fintype.sum_prod_type]
        have hps : (∑ a : α, ∑ b : β, (p₁ a).toReal * (p₂ b).toReal) = 1 := by
          simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one p₂, mul_one, PMF.sum_toReal_eq_one p₁]
        rw [hps, sub_self]
      rw [hδ0, mul_zero]
    have hU_eq : U n ω = toLp 2 (fun z : α × β ↦ (√((n + 1 : ℕ) : ℝ) * δ n ω z) / w₀ z) := by
      ext z; exact hU_coord n ω z
    rw [hU_eq, interactionProj_norm_sq hp₁ hp₂ bW (fun z ↦ √((n + 1 : ℕ) : ℝ) * δ n ω z) hsum0,
      contingencyQuadForm_def, contingencyQuadForm_def]
    have hsq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have ht1 : (∑ a : α, ∑ b : β, (√((n + 1 : ℕ) : ℝ) * δ n ω (a, b)) ^ 2 /
        ((p₁ a).toReal * (p₂ b).toReal)) =
        ((n + 1 : ℕ) : ℝ) * ∑ a : α, ∑ b : β,
          δ n ω (a, b) ^ 2 / ((p₁ a).toReal * (p₂ b).toReal) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_pow, hsq]; ring
    have ht2 : (∑ a : α, (∑ b : β, √((n + 1 : ℕ) : ℝ) * δ n ω (a, b)) ^ 2 / (p₁ a).toReal) =
        ((n + 1 : ℕ) : ℝ) * ∑ a : α, (∑ b : β, δ n ω (a, b)) ^ 2 / (p₁ a).toReal := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, mul_pow, hsq]; ring
    have ht3 : (∑ b : β, (∑ a : α, √((n + 1 : ℕ) : ℝ) * δ n ω (a, b)) ^ 2 / (p₂ b).toReal) =
        ((n + 1 : ℕ) : ℝ) * ∑ b : β, (∑ a : α, δ n ω (a, b)) ^ 2 / (p₂ b).toReal := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.mul_sum, mul_pow, hsq]; ring
    rw [ht1, ht2, ht3]; ring
  have hw_le_one (z : α × β) : w₀ z ≤ 1 := by
    dsimp [w₀, tableWeight]
    refine Real.sqrt_le_one.mpr ?_
    exact mul_le_mul (ENNReal.toReal_mono ENNReal.one_ne_top (p₁.coe_le_one z.1))
      (ENNReal.toReal_mono ENNReal.one_ne_top (p₂.coe_le_one z.2))
      ENNReal.toReal_nonneg zero_le_one |>.trans_eq (one_mul 1)
  have hw_nn (z : α × β) : 0 ≤ w₀ z := Real.sqrt_nonneg _
  have hdiff_bound (n : ℕ) (ω : Ω) :
      |2 * ((n + 1 : ℕ) : ℝ) *
          (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal -
          ‖B.toEuclideanLin (U n ω)‖ ^ 2| ≤
        C * ‖U n ω‖ ^ 2 * ‖Y n ω - w₀‖ := by
    have hn_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul_eq : 2 * ((n + 1 : ℕ) : ℝ) *
        (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal -
        ‖B.toEuclideanLin (U n ω)‖ ^ 2 =
        ((n + 1 : ℕ) : ℝ) *
          (2 * (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal -
            contingencyQuadForm p₁ p₂ (δ n ω)) := by
      rw [hBU_quad n ω]; ring
    have hnorm_d_le_Y : ‖toLp 2 (δ n ω)‖ ≤ ‖Y n ω - w₀‖ := by
      have hsq : ‖toLp 2 (δ n ω)‖ ^ 2 ≤ ‖Y n ω - w₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs, hY_coord n ω z]
        have hpos : 0 < w₀ z := by
          dsimp [w₀, tableWeight]
          exact Real.sqrt_pos.mpr (mul_pos (pmf_toReal_pos hp₁ z.1) (pmf_toReal_pos hp₂ z.2))
        have h1 : |δ n ω z| ≤ |δ n ω z / w₀ z| := by
          rw [abs_div, abs_of_pos hpos]
          exact le_div_self (abs_nonneg _) hpos (hw_le_one z)
        exact sq_le_sq.mpr h1
      nlinarith [norm_nonneg (toLp 2 (δ n ω)), norm_nonneg (Y n ω - w₀)]
    have hnorm_n_le_U : ((n + 1 : ℕ) : ℝ) * ‖toLp 2 (δ n ω)‖ ^ 2 ≤ ‖U n ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, hU_coord n ω z]
      have hpos : 0 < w₀ z := by
        dsimp [w₀, tableWeight]
        exact Real.sqrt_pos.mpr (mul_pos (pmf_toReal_pos hp₁ z.1) (pmf_toReal_pos hp₂ z.2))
      have hsqrt_sq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn_nn
      have hle : ((n + 1 : ℕ) : ℝ) * δ n ω z ^ 2 ≤ (√((n + 1 : ℕ) : ℝ) * δ n ω z / w₀ z) ^ 2 := by
        rw [div_pow, mul_pow, hsqrt_sq]
        have hw2 : w₀ z ^ 2 ≤ 1 := by nlinarith [hw_nn z, hw_le_one z]
        exact le_div_self (by positivity) (sq_pos_of_pos hpos) hw2
      exact hle
    rw [hmul_eq, abs_mul, abs_of_nonneg hn_nn]
    calc
      ((n + 1 : ℕ) : ℝ) *
          |2 * (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal -
            contingencyQuadForm p₁ p₂ (δ n ω)|
          ≤ ((n + 1 : ℕ) : ℝ) * (C * ‖toLp 2 (δ n ω)‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hC (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω)) hn_nn
      _ = C * (((n + 1 : ℕ) : ℝ) * ‖toLp 2 (δ n ω)‖ ^ 2) * ‖toLp 2 (δ n ω)‖ := by ring
      _ ≤ C * ‖U n ω‖ ^ 2 * ‖Y n ω - w₀‖ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_n_le_U hC_nn) hnorm_d_le_Y
              (norm_nonneg _) (by positivity)
  have hY_aem (n : ℕ) : AEMeasurable (fun ω ↦ Y n ω - w₀) P := by
    have hsum_aem : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω) P :=
      Finset.aemeasurable_fun_sum _ fun k _ ↦ hX_meas k |>.comp_aemeasurable (hZ k).aemeasurable
    exact ((measurable_const_smul ((n + 1 : ℕ) : ℝ)⁻¹).comp_aemeasurable hsum_aem).sub_const w₀
  have hRem_dist :
      TendstoInDistribution (fun n ω ↦ C * ‖U n ω‖ ^ 2 * ‖Y n ω - w₀‖) atTop
        (fun _ : EuclideanSpace ℝ (α × β) ↦ (0 : ℝ)) (fun _ ↦ P) μG := by
    let g : EuclideanSpace ℝ (α × β) × EuclideanSpace ℝ (α × β) → ℝ :=
      fun p ↦ C * ‖p.1‖ ^ 2 * ‖p.2‖
    have hg_cont : Continuous g := by fun_prop
    have hprob_dist : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ P.real {ω | ε ≤ dist (Y n ω - w₀) 0}) atTop (𝓝 0) := by
      intro ε hε
      simpa only [dist_zero_right] using hY_prob ε hε
    simpa only [g, norm_zero, mul_zero] using
      hU.continuous_comp_prodMk_of_tendsto_measure_dist_ge hg_cont hY_aem hprob_dist
  have hstat_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ 2 * ((n + 1 : ℕ) : ℝ) *
        (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal) P :=
    (aemeasurable_mutualInfo_empiricalPMF (fun k ↦ (hZ k.val).aemeasurable)).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hBU_dist hstat_aem fun ε hε ↦ ?_
  have hRem_prob := tendsto_measureReal_abs_ge_of_tendstoInDistribution_zero hRem_dist hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hRem_prob
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  calc
    ε ≤ |2 * ((n + 1 : ℕ) : ℝ) *
          (mutualInfo (empiricalPMF fun k : Fin (n + 1) ↦ Z k.val ω).toMeasure).toReal -
          ‖B.toEuclideanLin (U n ω)‖ ^ 2| := hω
    _ ≤ C * ‖U n ω‖ ^ 2 * ‖Y n ω - w₀‖ := hdiff_bound n ω
    _ = |C * ‖U n ω‖ ^ 2 * ‖Y n ω - w₀‖| := (abs_of_nonneg (by positivity)).symm

/-- **Wilks' theorem for finite contingency tables (`n : ℕ` form)**: for i.i.d. samples
`Z : ℕ → Ω → α × β` from a positive product mass function `(p₁.prod p₂).toMeasure`, the
likelihood-ratio / mutual-information statistic `2 n I(p̂_n)` converges in distribution as `n → ∞`
to `chiSquaredMeasure ((|α| - 1) * (|β| - 1))`. -/
theorem tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_chiSquared
    {Ω Ω' α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (p₁.prod p₂).toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        2 * (n : ℝ) *
          (mutualInfo (empiricalPMF fun k : Fin n ↦ Z k.val ω).toMeasure).toReal)
      atTop W (fun _ ↦ P) P' := by
  have hsucc :=
    tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_succ_chiSquared
      hp₁ hp₂ hindep hZ hW
  have hae (n : ℕ) :
      AEMeasurable (fun ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        2 * (n : ℝ) *
          (mutualInfo (empiricalPMF fun k : Fin n ↦ Z k.val ω).toMeasure).toReal) P := by
    by_cases hn : n = 0
    · simp [hn]
    · let _ : NeZero n := ⟨hn⟩
      simp only [hn, ↓reduceDIte]
      exact (aemeasurable_mutualInfo_empiricalPMF (fun k ↦ (hZ k.val).aemeasurable)).const_mul _
  refine ⟨hae, hW.aemeasurable, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  refine hsucc.tendsto.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp [Nat.add_eq_zero_iff]

/-- **Wilks' theorem for finite contingency tables (factorized-joint form)**: if `p : PMF (α × β)`
has full support (`∀ z, 0 < p z`) and factorizes as `(p.map Prod.fst).prod (p.map Prod.snd)`,
then `2 n I(p̂_n)` converges in distribution as `n → ∞` to `chiSquaredMeasure ((|α| - 1)(|β| - 1))`.
-/
theorem tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_of_eq_prod
    {Ω Ω' α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {p : PMF (α × β)} (hp_pos : ∀ z, 0 < p z)
    (hp_prod : p = (p.map Prod.fst).prod (p.map Prod.snd))
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        2 * (n : ℝ) *
          (mutualInfo (empiricalPMF fun k : Fin n ↦ Z k.val ω).toMeasure).toReal)
      atTop W (fun _ ↦ P) P' := by
  have _ : Nonempty (α × β) := nonempty_of_pmf p
  have _ : Nonempty α := ⟨Classical.arbitrary (α × β) |>.1⟩
  have _ : Nonempty β := ⟨Classical.arbitrary (α × β) |>.2⟩
  have hp₁ : ∀ a : α, 0 < p.map Prod.fst a := fun a ↦ by
    rw [PMF.map_fst_apply_fintype]
    let b₀ : β := Classical.arbitrary β
    exact lt_of_lt_of_le (hp_pos (a, b₀))
      (Finset.single_le_sum (f := fun b ↦ p (a, b)) (fun _ _ ↦ bot_le) (Finset.mem_univ b₀))
  have hp₂ : ∀ b : β, 0 < p.map Prod.snd b := fun b ↦ by
    rw [PMF.map_snd_apply_fintype]
    let a₀ : α := Classical.arbitrary α
    exact lt_of_lt_of_le (hp_pos (a₀, b))
      (Finset.single_le_sum (f := fun a ↦ p (a, b)) (fun _ _ ↦ bot_le) (Finset.mem_univ a₀))
  have hZ' (k : ℕ) : HasLaw (Z k) ((p.map Prod.fst).prod (p.map Prod.snd)).toMeasure P :=
    hp_prod ▸ hZ k
  exact tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_chiSquared
    hp₁ hp₂ hindep hZ' hW

/-- **Asymptotic acceptance probability calibration for contingency-table Wilks tests**: for
non-degenerate finite alphabets (`2 ≤ |α|`, `2 ≤ |β|`) and level `α_sig ∈ (0, 1)`, the probability
that `2 n I(p̂_n)` falls in `chiSquaredAcceptSet ((|α| - 1)(|β| - 1)) α_sig id` converges to
`1 - α_sig` as `n → ∞`. -/
theorem tendsto_measureReal_le_chiSquaredQuantile_contingency
    {Ω α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard₁ : 2 ≤ Fintype.card α) (hcard₂ : 2 ≤ Fintype.card β)
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (p₁.prod p₂).toMeasure P)
    {α_sig : ℝ} (hα₀ : 0 < α_sig) (hα₁ : α_sig < 1) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | (if hn : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn⟩
          2 * (n : ℝ) *
            (mutualInfo (empiricalPMF fun k : Fin n ↦ Z k.val ω).toMeasure).toReal) ∈
          chiSquaredAcceptSet (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) α_sig id})
      atTop (𝓝 (1 - α_sig)) := by
  let d : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    have h1 : 0 < Fintype.card α - 1 := Nat.sub_pos_of_lt hcard₁
    have h2 : 0 < Fintype.card β - 1 := Nat.sub_pos_of_lt hcard₂
    exact_mod_cast Nat.mul_pos h1 h2
  let _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd.le
  have hdist := tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_chiSquared
    hp₁ hp₂ hindep hZ (HasLaw.id (μ := chiSquaredMeasure d))
  simpa only [mem_chiSquaredAcceptSet, mem_ofPred_eq, id_eq] using
    tendsto_measureReal_le_chiSquaredQuantile hd hα₀ hα₁ hdist
      (HasLaw.id (μ := chiSquaredMeasure d))

/-- **Asymptotic size calibration (rejection probability) for contingency-table Wilks tests**: for
non-degenerate finite alphabets (`2 ≤ |α|`, `2 ≤ |β|`) and level `α_sig ∈ (0, 1)`, the probability
that `2 n I(p̂_n)` falls in `chiSquaredRejectSet ((|α| - 1)(|β| - 1)) α_sig id` converges to
`α_sig` as `n → ∞`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_contingency
    {Ω α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard₁ : 2 ≤ Fintype.card α) (hcard₂ : 2 ≤ Fintype.card β)
    {p₁ : PMF α} {p₂ : PMF β} (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (p₁.prod p₂).toMeasure P)
    {α_sig : ℝ} (hα₀ : 0 < α_sig) (hα₁ : α_sig < 1) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | (if hn : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn⟩
          2 * (n : ℝ) *
            (mutualInfo (empiricalPMF fun k : Fin n ↦ Z k.val ω).toMeasure).toReal) ∈
          chiSquaredRejectSet (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) α_sig id})
      atTop (𝓝 α_sig) := by
  let d : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    have h1 : 0 < Fintype.card α - 1 := Nat.sub_pos_of_lt hcard₁
    have h2 : 0 < Fintype.card β - 1 := Nat.sub_pos_of_lt hcard₂
    exact_mod_cast Nat.mul_pos h1 h2
  let _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd.le
  have hdist := tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_chiSquared
    hp₁ hp₂ hindep hZ (HasLaw.id (μ := chiSquaredMeasure d))
  simpa only [mem_chiSquaredRejectSet, mem_ofPred_eq, id_eq] using
    tendsto_measureReal_gt_chiSquaredQuantile hd hα₀ hα₁ hdist
      (HasLaw.id (μ := chiSquaredMeasure d))

end ContingencyWilksTheorem

/-! ### 3. Active Non-Vacuity Witness on `Bool × Bool` -/

section NonVacuityWitness

/-- **Active non-vacuity witness** on `ℕ → Bool × Bool` equipped with `Measure.infinitePi` of the
uniform product distribution `PMF.uniformFintype Bool ⊗ PMF.uniformFintype Bool`: establishes
nontriviality of the domain and hypotheses, i.i.d. `HasLaw` for the coordinate projections,
weak convergence of `2 n I(p̂_n)` to `chiSquaredMeasure 1`, and asymptotic level-`1/20` size
calibration. -/
theorem exists_contingencyWilks_witness :
    let _ : MeasurableSpace Bool := ⊤
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    Nontrivial (Bool × Bool) ∧
      ∃ (p₁ p₂ : PMF Bool) (P : Measure (ℕ → Bool × Bool)),
        ∃ (_ : IsProbabilityMeasure P),
        (∀ a : Bool, 0 < p₁ a) ∧ (∀ b : Bool, 0 < p₂ b) ∧
        iIndepFun (fun k (ω : ℕ → Bool × Bool) ↦ ω k) P ∧
        (∀ k, HasLaw (fun ω : ℕ → Bool × Bool ↦ ω k) (p₁.prod p₂).toMeasure P) ∧
        TendstoInDistribution
          (fun (n : ℕ) (ω : ℕ → Bool × Bool) ↦ if hn : n = 0 then (0 : ℝ) else
            let _ : NeZero n := ⟨hn⟩
            2 * (n : ℝ) *
              (mutualInfo (empiricalPMF fun k : Fin n ↦ ω k.val).toMeasure).toReal)
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 1) ∧
        Tendsto (fun n : ℕ ↦
            P.real {ω | (if hn : n = 0 then (0 : ℝ) else
              let _ : NeZero n := ⟨hn⟩
              2 * (n : ℝ) *
                (mutualInfo (empiricalPMF fun k : Fin n ↦ ω k.val).toMeasure).toReal) ∈
              chiSquaredRejectSet 1 (1 / 20 : ℝ) id})
          atTop (𝓝 (1 / 20 : ℝ)) := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  let u : PMF Bool := PMF.uniformFintype Bool
  let μ : Measure (Bool × Bool) := (u.prod u).toMeasure
  let P : Measure (ℕ → Bool × Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  have hu_pos (b : Bool) : 0 < u b := by
    simp only [u, PMF.uniformFintype_apply, Fintype.card_bool]
    norm_num
  have hindep : iIndepFun (fun k (ω : ℕ → Bool × Bool) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw (k : ℕ) : HasLaw (fun ω : ℕ → Bool × Bool ↦ ω k) μ P :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ ↦ μ) k⟩
  have h1 : (((Fintype.card Bool - 1) * (Fintype.card Bool - 1) : ℕ) : ℝ) = 1 := by
    norm_num [Fintype.card_bool]
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ)
      (chiSquaredMeasure (((Fintype.card Bool - 1) * (Fintype.card Bool - 1) : ℕ) : ℝ))
      (chiSquaredMeasure 1) := by
    rw [h1]
    exact HasLaw.id
  have hdist := tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_chiSquared
    hu_pos hu_pos hindep hlaw hW
  have hrej := tendsto_measureReal_gt_chiSquaredQuantile_contingency
    (by decide : 2 ≤ Fintype.card Bool) (by decide : 2 ≤ Fintype.card Bool)
    hu_pos hu_pos hindep hlaw (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
  rw [h1] at hrej
  refine ⟨⟨(true, true), (true, false), by decide⟩, u, u, P, inferInstance, hu_pos, hu_pos,
    hindep, hlaw, hdist, hrej⟩

end NonVacuityWitness

end ProbabilityTheory
end
