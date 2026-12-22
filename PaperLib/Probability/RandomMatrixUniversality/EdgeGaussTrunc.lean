module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGaussHelper

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Edge Gaussian Truncation, Taylor Bounds, and 3rd-Derivative Killing

Foundations (under standard Lean axioms) for edge Gaussian comparison of
`F(H) = twEdgeCut₁ (edgeResolventInt H E₁ E₂ η₂)`:

1. `continuous_iteratedDeriv_edgeCutoff_edgeResolventInt`, `taylor_integral_sub_le_four`, and
   `taylor_integral_sub_five_split`: continuity of coordinate derivatives and localized 1D
   4th/5th-order Taylor comparison bounds.
2. `truncGaussMeasure`, `truncGaussEnsembleMeasure`, `truncGaussMeasure_moments`, and
   `abs_integral_gaussEnsemble_sub_truncGaussEnsemble_le`: symmetric truncation of centered
   Gaussians to `[-B, B]` with quantitative moment and product-ensemble TV bounds.
3. `abs_integral_iteratedDeriv_three_edgeCutoff_le`: 1-step resolvent/cumulant killing of the
   3rd off-diagonal derivative expectation `E[∂_{ij}^3 (twEdgeCut₁ ∘ edgeResolventInt)]`.
-/

public section
noncomputable section

open Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

private local instance matrixComplexNormedAlgebraReal (N : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Continuity of derivatives and localized 1D 4th/5th-order Taylor comparisons -/

section ContinuityAndTaylor

/-- Continuity of `x ↦ iteratedDeriv k (fun s ↦ twEdgeCut₁ (edgeResolventInt
(symmMatrixOfCoords (Function.update x p s)) E₁ E₂ η)) 0` for `1 ≤ k ≤ 4` and `0 < η`. -/
theorem continuous_iteratedDeriv_edgeCutoff_edgeResolventInt {N : ℕ} (p : GoeUpTri N)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    Continuous (fun x : GoeUpTri N → ℝ ↦
      iteratedDeriv k (fun s : ℝ ↦
        twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p s))
          E₁ E₂ η)) 0) := by
  set B := Matrix.symmElementary p.val.1 p.val.2
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary p.val.1 p.val.2
  have hupd_cont : Continuous (fun x : GoeUpTri N → ℝ ↦ Function.update x p 0) :=
    continuous_pi fun q ↦ by
      by_cases hq : q = p
      · subst hq; simpa using continuous_const
      · simp_rw [Function.update_of_ne hq]; exact continuous_apply q
  have hX0_cont : Continuous (fun x : GoeUpTri N → ℝ ↦
      edgeResolventInt (symmMatrixOfCoords (Function.update x p 0)) E₁ E₂ η) :=
    (continuous_edgeResolventInt_coords E₁ E₂ hη.ne').comp hupd_cont
  have hq_cont (r : ℕ) (hr : r ≤ 5) : Continuous (fun x : GoeUpTri N → ℝ ↦
      iteratedDeriv r twEdgeCut₁
        (edgeResolventInt (symmMatrixOfCoords (Function.update x p 0)) E₁ E₂ η)) :=
    (tw_cd_edgeCut₁.continuous_iteratedDeriv r (by exact_mod_cast hr)).comp hX0_cont
  have hG_cont (E : ℝ) : Continuous (fun x : GoeUpTri N → ℝ ↦
      (symmMatrixOfCoords (Function.update x p 0) - (⟨E, η⟩ : ℂ) • 1)⁻¹) :=
    (continuous_symmMatrixOfCoords_inv hη.ne').comp (hupd_cont.prodMk continuous_const)
  have htr_cont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  have hXr_cont (r : ℕ) (hr1 : 1 ≤ r) : Continuous (fun x : GoeUpTri N → ℝ ↦
      iteratedDeriv r (fun s : ℝ ↦ edgeResolventInt
        (symmMatrixOfCoords (Function.update x p 0) + s • B) E₁ E₂ η) 0) := by
    have heq : (fun x : GoeUpTri N → ℝ ↦ iteratedDeriv r (fun s : ℝ ↦ edgeResolventInt
        (symmMatrixOfCoords (Function.update x p 0) + s • B) E₁ E₂ η) 0) =
        fun x ↦ ((-1 : ℝ) ^ r * ((r - 1).factorial : ℝ) / Real.pi) *
          (((B * (symmMatrixOfCoords (Function.update x p 0) - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ r -
            (B * (symmMatrixOfCoords (Function.update x p 0) -
              (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ r).trace).im := funext fun x ↦ by
      simpa using iteratedDeriv_edgeResolventInt (symmMatrixOfCoords_isHermitian _) hB E₁ E₂
        hη hr1 0
    rw [heq]
    exact continuous_const.mul (Complex.continuous_im.comp (htr_cont.comp
      (((continuous_const.mul (hG_cont E₂)).pow r).sub
        ((continuous_const.mul (hG_cont E₁)).pow r))))
  have hshift (x : GoeUpTri N → ℝ) :
      (fun s : ℝ ↦ twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p s))
        E₁ E₂ η)) = fun s ↦ twEdgeCut₁ (edgeResolventInt
          (symmMatrixOfCoords (Function.update x p 0) + s • B) E₁ E₂ η) :=
    funext fun s ↦ by rw [symmMatrixOfCoords_update]
  simp_rw [hshift]
  have hfdb (x : GoeUpTri N → ℝ) := iteratedDeriv_comp_one_to_five tw_cd_edgeCut₁
    ((contDiff_edgeResolventInt (symmMatrixOfCoords_isHermitian (Function.update x p 0)) hB
      E₁ E₂ hη).of_le (by simp)) 0
  interval_cases k
  · simp_rw [fun x ↦ (hfdb x).1, zero_smul, add_zero]
    exact (hq_cont 1 (by norm_num)).mul (hXr_cont 1 le_rfl)
  · simp_rw [fun x ↦ (hfdb x).2.1, zero_smul, add_zero]
    exact ((hq_cont 2 (by norm_num)).mul ((hXr_cont 1 le_rfl).pow 2)).add
      ((hq_cont 1 (by norm_num)).mul (hXr_cont 2 (by norm_num)))
  · simp_rw [fun x ↦ (hfdb x).2.2.1, zero_smul, add_zero]
    exact (((hq_cont 3 (by norm_num)).mul ((hXr_cont 1 le_rfl).pow 3)).add
      (((continuous_const.mul (hq_cont 2 (by norm_num))).mul (hXr_cont 1 le_rfl)).mul
        (hXr_cont 2 (by norm_num)))).add
      ((hq_cont 1 (by norm_num)).mul (hXr_cont 3 (by norm_num)))
  · simp_rw [fun x ↦ (hfdb x).2.2.2.1, zero_smul, add_zero]
    exact (((((hq_cont 4 (by norm_num)).mul ((hXr_cont 1 le_rfl).pow 4)).add
      (((continuous_const.mul (hq_cont 3 (by norm_num))).mul ((hXr_cont 1 le_rfl).pow 2)).mul
        (hXr_cont 2 (by norm_num)))).add
      ((continuous_const.mul (hq_cont 2 (by norm_num))).mul
        ((hXr_cont 2 (by norm_num)).pow 2))).add
      (((continuous_const.mul (hq_cont 2 (by norm_num))).mul (hXr_cont 1 le_rfl)).mul
        (hXr_cont 3 (by norm_num)))).add
      ((hq_cont 1 (by norm_num)).mul (hXr_cont 4 (by norm_num)))

private lemma integral_taylor_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} {r : ℕ} (hg : ContDiff ℝ (r + 1) g) {B M : ℝ}
    (hB : 0 ≤ B) (hμB : ∀ᵐ t ∂μ, |t| ≤ B) (hνB : ∀ᵐ t ∂ν, |t| ≤ B)
    (hM : ∀ t ∈ Icc (-B) B, |iteratedDeriv (r + 1) g t| ≤ M) :
    |(∫ t, g t ∂μ - ∫ t, g t ∂ν) -
      ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) *
        (∫ t, t ^ k ∂μ - ∫ t, t ^ k ∂ν)| ≤
      M / ((r + 1).factorial : ℝ) * (∫ t, |t| ^ (r + 1) ∂μ + ∫ t, |t| ^ (r + 1) ∂ν) := by
  let T : ℝ → ℝ := fun t ↦ taylorWithinEval g r Set.univ 0 t
  have hPc : Continuous T := by
    simp only [T, taylor_within_apply, iteratedDerivWithin_univ]; fun_prop
  have hRb (t : ℝ) (ht : |t| ≤ B) :
      |g t - T t| ≤ M / ((r + 1).factorial : ℝ) * |t| ^ (r + 1) := by
    rw [div_mul_eq_mul_div]
    have hsub' : ∀ s ∈ uIoo (0 : ℝ) t, |iteratedDeriv (r + 1) g s| ≤ M := fun s hs ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp ht
      exact hM s ⟨(le_min (by linarith) hlo).trans hs.1.le, hs.2.le.trans (max_le hB hhi)⟩
    simpa [T, sub_zero] using TauCeti.abs_sub_taylorWithinEval_le (x₀ := 0) (x := t) (f := g)
      (n := r) (M := M) (fun s _ ↦ hg.contDiffAt) hsub'
  have hPterm (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (k : ℕ) :
      Integrable (fun t : ℝ ↦
        ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDeriv k g 0) ρ :=
    (((edgeGauss_integrable_pow_of_ae_abs_le hρB k).2).const_mul ((k.factorial : ℝ)⁻¹ *
      iteratedDeriv k g 0)).congr (.of_forall fun t ↦ by simp only [sub_zero, smul_eq_mul]; ring)
  have hPint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      Integrable T ρ := by
    dsimp only [T]; simp only [taylor_within_apply, iteratedDerivWithin_univ]
    exact integrable_finsetSum _ fun k _ ↦ hPterm ρ hρB k
  have hRint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      Integrable (fun t ↦ g t - T t) ρ :=
    Integrable.mono' (((edgeGauss_integrable_pow_of_ae_abs_le hρB (r + 1)).1).const_mul _)
      (hg.continuous.sub hPc).aestronglyMeasurable
      (by filter_upwards [hρB] with t ht; rw [Real.norm_eq_abs]; exact hRb t ht)
  have hgint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      Integrable g ρ := ((hRint ρ hρB).add (hPint ρ hρB)).congr (.of_forall fun t ↦ by simp)
  have hPint_val (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      ∫ t, T t ∂ρ = ∑ k ∈ Finset.range (r + 1),
        ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) * ∫ t, t ^ k ∂ρ := by
    dsimp only [T]; simp only [taylor_within_apply, iteratedDerivWithin_univ]
    rw [integral_finsetSum _ fun k _ ↦ hPterm ρ hρB k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDeriv k g 0) =
      fun t ↦ ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) * t ^ k from
      funext fun t ↦ by simp only [sub_zero, smul_eq_mul]; ring, integral_const_mul]
  have hPdiff : ∫ t, T t ∂μ - ∫ t, T t ∂ν = ∑ k ∈ Finset.range (r + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) * (∫ t, t ^ k ∂μ - ∫ t, t ^ k ∂ν) := by
    rw [hPint_val μ hμB, hPint_val ν hνB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit : (∫ t, g t ∂μ - ∫ t, g t ∂ν) -
      ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) *
        (∫ t, t ^ k ∂μ - ∫ t, t ^ k ∂ν) =
      (∫ t, (g t - T t) ∂μ) - ∫ t, (g t - T t) ∂ν := by
    rw [← hPdiff, integral_sub (hgint μ hμB) (hPint μ hμB),
      integral_sub (hgint ν hνB) (hPint ν hνB)]; ring
  have hb (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      |∫ t, (g t - T t) ∂ρ| ≤ M / ((r + 1).factorial : ℝ) * ∫ t, |t| ^ (r + 1) ∂ρ := by
    have h := norm_integral_le_of_norm_le
      (((edgeGauss_integrable_pow_of_ae_abs_le hρB (r + 1)).1).const_mul _)
      (by filter_upwards [hρB] with t ht; rw [Real.norm_eq_abs]; exact hRb t ht)
    rwa [integral_const_mul, Real.norm_eq_abs] at h
  rw [hsplit]
  exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add (hb μ hμB) (hb ν hνB))

/-- **4th-order Taylor comparison** for two bounded probability measures with mean `0` and 3rd
moment `0` (allowing different 2nd moments). -/
theorem taylor_integral_sub_le_four {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {B M₄ : ℝ}
    (hB : 0 ≤ B) (hμB : ∀ᵐ t ∂μ, |t| ≤ B) (hνB : ∀ᵐ t ∂ν, |t| ≤ B)
    (hM₄ : ∀ t ∈ Icc (-B) B, |iteratedDeriv 4 g t| ≤ M₄)
    (hm1_μ : ∫ t, t ∂μ = 0) (hm1_ν : ∫ t, t ∂ν = 0)
    (hm3_μ : ∫ t, t ^ 3 ∂μ = 0) (hm3_ν : ∫ t, t ^ 3 ∂ν = 0) :
    |∫ t, g t ∂μ - ∫ t, g t ∂ν| ≤
      (1 / 2 : ℝ) * |∫ t, t ^ 2 ∂μ - ∫ t, t ^ 2 ∂ν| * |iteratedDeriv 2 g 0| +
        M₄ / 24 * (∫ t, |t| ^ 4 ∂μ + ∫ t, |t| ^ 4 ∂ν) := by
  have h := integral_taylor_sub_le (r := 3) hg hB hμB hνB hM₄
  have hsum : ∑ k ∈ Finset.range 4, ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) *
      (∫ t, t ^ k ∂μ - ∫ t, t ^ k ∂ν) =
      (1 / 2 : ℝ) * (∫ t, t ^ 2 ∂μ - ∫ t, t ^ 2 ∂ν) * iteratedDeriv 2 g 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, integral_const, probReal_univ, one_smul, sub_self, mul_zero,
      hm1_μ, hm1_ν, hm3_μ, hm3_ν, Nat.factorial_two, Nat.cast_ofNat, add_zero]; ring
  rw [hsum] at h; norm_num [Nat.factorial] at h
  have htri := abs_sub_le (∫ t, g t ∂μ - ∫ t, g t ∂ν)
    ((1 / 2 : ℝ) * (∫ t, t ^ 2 ∂μ - ∫ t, t ^ 2 ∂ν) * iteratedDeriv 2 g 0) 0
  simp only [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  linarith

/-- **5th-order Taylor split** for two bounded mean-0 probability measures: separates the
2nd-, 3rd-, and 4th-moment terms and bounds the 5th-order remainder. -/
theorem taylor_integral_sub_five_split {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : ContDiff ℝ 5 g) {B M₅ : ℝ}
    (hB : 0 ≤ B) (hμB : ∀ᵐ t ∂μ, |t| ≤ B) (hνB : ∀ᵐ t ∂ν, |t| ≤ B)
    (hM₅ : ∀ t ∈ Icc (-B) B, |iteratedDeriv 5 g t| ≤ M₅)
    (hm1_μ : ∫ t, t ∂μ = 0) (hm1_ν : ∫ t, t ∂ν = 0) :
    |(∫ t, g t ∂μ - ∫ t, g t ∂ν) -
      ((1 / 2 : ℝ) * (∫ t, t ^ 2 ∂μ - ∫ t, t ^ 2 ∂ν) * iteratedDeriv 2 g 0 +
        (1 / 6 : ℝ) * (∫ t, t ^ 3 ∂μ - ∫ t, t ^ 3 ∂ν) * iteratedDeriv 3 g 0 +
        (1 / 24 : ℝ) * (∫ t, t ^ 4 ∂μ - ∫ t, t ^ 4 ∂ν) * iteratedDeriv 4 g 0)| ≤
      M₅ / 120 * (∫ t, |t| ^ 5 ∂μ + ∫ t, |t| ^ 5 ∂ν) := by
  have h := integral_taylor_sub_le (r := 4) hg hB hμB hνB hM₅
  have hsum : ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0) *
      (∫ t, t ^ k ∂μ - ∫ t, t ^ k ∂ν) =
      (1 / 2 : ℝ) * (∫ t, t ^ 2 ∂μ - ∫ t, t ^ 2 ∂ν) * iteratedDeriv 2 g 0 +
      (1 / 6 : ℝ) * (∫ t, t ^ 3 ∂μ - ∫ t, t ^ 3 ∂ν) * iteratedDeriv 3 g 0 +
      (1 / 24 : ℝ) * (∫ t, t ^ 4 ∂μ - ∫ t, t ^ 4 ∂ν) * iteratedDeriv 4 g 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, integral_const, probReal_univ, one_smul, sub_self, mul_zero,
      hm1_μ, hm1_ν, add_zero]
    norm_num [Nat.factorial]; ring
  rw [hsum] at h; norm_num [Nat.factorial] at h; exact h

end ContinuityAndTaylor

/-! ### 2. Hybrid-telescoping helpers and symmetric Gaussian truncation -/

section TruncatedGaussian

/-- Every coordinate marginal of `hybridCoordMeasure μ₁ μ₂ e γ` is a probability measure. -/
theorem hybridCoordMeasure_prob {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    [∀ q, IsProbabilityMeasure (μ₁ q)] [∀ q, IsProbabilityMeasure (μ₂ q)]
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) (γ : ℕ) (q : GoeUpTri N) :
    IsProbabilityMeasure (hybridCoordMeasure μ₁ μ₂ e γ q) := by
  rw [hybridCoordMeasure_def]; split_ifs <;> infer_instance

/-- Endpoint identities `hybridCoordMeasure μ₁ μ₂ e 0 = μ₁` and
`hybridCoordMeasure μ₁ μ₂ e (card (GoeUpTri N)) = μ₂`. -/
theorem hybridCoordMeasure_endpoints {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) :
    hybridCoordMeasure μ₁ μ₂ e 0 = μ₁ ∧
    hybridCoordMeasure μ₁ μ₂ e (Fintype.card (GoeUpTri N)) = μ₂ :=
  ⟨funext fun q ↦ by rw [hybridCoordMeasure_def]; simp,
   funext fun q ↦ by rw [hybridCoordMeasure_def, ite_eq_left (e.symm q).isLt]⟩

/-- Single-step Fubini identity for replacing coordinate `e ⟨γ, hγ⟩` in a hybrid product measure. -/
theorem hybrid_step_fubini {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    [∀ q, IsProbabilityMeasure (μ₁ q)] [∀ q, IsProbabilityMeasure (μ₂ q)]
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N)
    {F : (GoeUpTri N → ℝ) → ℝ} {M : ℝ} (hF_meas : Measurable F) (hF_bd : ∀ x, |F x| ≤ M)
    (γ : ℕ) (hγ : γ < Fintype.card (GoeUpTri N)) :
    let p := e ⟨γ, hγ⟩; let ν := hybridCoordMeasure μ₁ μ₂ e γ; let P := Measure.pi ν
    Integrable (fun x ↦ ∫ t, F (Function.update x p t) ∂(μ₁ p)) P ∧
    Integrable (fun x ↦ ∫ t, F (Function.update x p t) ∂(μ₂ p)) P ∧
    ∫ x, F x ∂P - ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ₁ μ₂ e (γ + 1)) =
      ∫ x, ((∫ t, F (Function.update x p t) ∂(μ₁ p)) -
        (∫ t, F (Function.update x p t) ∂(μ₂ p))) ∂P := by
  intro p ν P
  have _ : ∀ q, IsProbabilityMeasure (ν q) := hybridCoordMeasure_prob μ₁ μ₂ e γ
  have hν1 : Function.update ν p (μ₁ p) = ν := funext fun q ↦ by
    by_cases hqp : q = p
    · subst hqp; simp [ν, hybridCoordMeasure_def, p]
    · exact update_of_ne hqp _ _
  have hν2 : Function.update ν p (μ₂ p) = hybridCoordMeasure μ₁ μ₂ e (γ + 1) := funext fun q ↦ by
    by_cases hqp : q = p
    · subst hqp; simp [hybridCoordMeasure_def, p]
    · rw [Function.update_of_ne hqp]; dsimp only [ν]
      rw [hybridCoordMeasure_def, hybridCoordMeasure_def]
      have hne : (e.symm q : ℕ) ≠ γ := fun h ↦ hqp (e.symm.injective (Fin.ext (by simp [p, h])))
      simp [show (e.symm q : ℕ) < γ + 1 ↔ (e.symm q : ℕ) < γ by omega]
  have hint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Integrable F (Measure.pi (Function.update ν p ρ)) := by
    have _ (q : GoeUpTri N) : IsProbabilityMeasure (Function.update ν p ρ q) := by
      by_cases hqp : q = p
      · subst hqp; simpa
      · rw [Function.update_of_ne hqp]; infer_instance
    exact Integrable.of_bound hF_meas.aestronglyMeasurable M (.of_forall hF_bd)
  have hI1 : ∫ x, F x ∂P = ∫ x, (∫ t, F (Function.update x p t) ∂(μ₁ p)) ∂P := by
    simpa [P, ν, hν1] using integral_pi_update_eq_integral_integral (F := F) ν p (μ₁ p) (hint _)
  have hI2 : ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ₁ μ₂ e (γ + 1)) =
      ∫ x, (∫ t, F (Function.update x p t) ∂(μ₂ p)) ∂P := by
    simpa [P, ν, hν2] using integral_pi_update_eq_integral_integral (F := F) ν p (μ₂ p) (hint _)
  have hin1 : Integrable (fun x ↦ ∫ t, F (Function.update x p t) ∂(μ₁ p)) P :=
    ((measurePreserving_update_prod_pi_replace ν p (μ₁ p)).integrable_comp_of_integrable
      (hint _)).integral_prod_left
  have hin2 : Integrable (fun x ↦ ∫ t, F (Function.update x p t) ∂(μ₂ p)) P :=
    ((measurePreserving_update_prod_pi_replace ν p (μ₂ p)).integrable_comp_of_integrable
      (hint _)).integral_prod_left
  exact ⟨hin1, hin2, by rw [hI1, hI2, ← integral_sub hin1 hin2]⟩

/-- Upper bounds `card (GoeUpTri N) ≤ N ^ 2` and diagonal index count `≤ N`. -/
theorem card_upperTri_and_diag {N : ℕ} (hN : 1 ≤ N)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) :
    (Fintype.card (GoeUpTri N) : ℝ) ≤ (N : ℝ) ^ 2 ∧
    (((Finset.range (Fintype.card (GoeUpTri N))).filter fun γ ↦
      if h : γ < Fintype.card (GoeUpTri N) then (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2
      else False).card : ℝ) ≤ (N : ℝ) := by
  constructor
  · have hle : Fintype.card (GoeUpTri N) ≤ N * N := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        Fintype.card_subtype_le (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)
    have hle' : (Fintype.card (GoeUpTri N) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hle
    simpa [sq] using hle'
  · have hle : ((Finset.range (Fintype.card (GoeUpTri N))).filter fun γ ↦
        if h : γ < Fintype.card (GoeUpTri N) then (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2
        else False).card ≤ Fintype.card (Fin N) := by
      refine Finset.card_le_card_of_injOn (fun γ ↦
        if h : γ < Fintype.card (GoeUpTri N) then (e ⟨γ, h⟩).val.1 else ⟨0, hN⟩)
        (fun _ _ ↦ Finset.mem_univ _) fun γ₁ h₁ γ₂ h₂ heq ↦ ?_
      have h₁' := Finset.mem_filter.mp h₁; have h₂' := Finset.mem_filter.mp h₂
      have hlt₁ := Finset.mem_range.mp h₁'.1; have hlt₂ := Finset.mem_range.mp h₂'.1
      have hd₁ : (e ⟨γ₁, hlt₁⟩).val.1 = (e ⟨γ₁, hlt₁⟩).val.2 := by simpa [hlt₁] using h₁'.2
      have hd₂ : (e ⟨γ₂, hlt₂⟩).val.1 = (e ⟨γ₂, hlt₂⟩).val.2 := by simpa [hlt₂] using h₂'.2
      have hfst : (e ⟨γ₁, hlt₁⟩).val.1 = (e ⟨γ₂, hlt₂⟩).val.1 := by simpa [hlt₁, hlt₂] using heq
      exact congr_arg Fin.val (e.injective
        (Subtype.ext (Prod.ext hfst (by rw [← hd₁, ← hd₂, hfst]))))
    simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle

private lemma am_gm_mul_le {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    x * y ≤ (a / 2) * x ^ 2 + (1 / (2 * a)) * y ^ 2 := by
  have hdiv : 0 ≤ (a * x - y) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
  have heq : (a * x - y) ^ 2 / (2 * a) = (a / 2) * x ^ 2 + (1 / (2 * a)) * y ^ 2 - x * y := by
    field_simp [ha.ne']; ring
  linarith

/-- Centered Gaussian `N(0, v)` conditioned on `[-B, B]` (with fallback `δ_0` if mass is `0`). -/
def truncGaussMeasure (v B : ℝ) : Measure ℝ :=
  let μ := gaussianReal 0 (Real.toNNReal v)
  if 0 < μ (Icc (-B) B) then (μ (Icc (-B) B))⁻¹ • μ.restrict (Icc (-B) B)
  else Measure.dirac 0

/-- Definitional expansion of `truncGaussMeasure`. -/
theorem truncGaussMeasure_def (v B : ℝ) :
    truncGaussMeasure v B =
      let μ := gaussianReal 0 (Real.toNNReal v)
      if 0 < μ (Icc (-B) B) then (μ (Icc (-B) B))⁻¹ • μ.restrict (Icc (-B) B)
      else Measure.dirac 0 := (rfl)

/-- `truncGaussMeasure v B` is a probability measure for all `v, B : ℝ`. -/
instance isProbabilityMeasure_truncGaussMeasure (v B : ℝ) :
    IsProbabilityMeasure (truncGaussMeasure v B) := by
  rw [truncGaussMeasure_def]; dsimp only; split_ifs with h
  · constructor
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)]
  · infer_instance

/-- Product truncated-Gaussian measure on `GoeUpTri N → ℝ`. -/
def truncGaussEnsembleMeasure {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (B : ℝ) :
    Measure (GoeUpTri N → ℝ) :=
  Measure.pi fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B

/-- Definitional expansion of `truncGaussEnsembleMeasure`. -/
theorem truncGaussEnsembleMeasure_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (B : ℝ) :
    truncGaussEnsembleMeasure S B =
      Measure.pi fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B := (rfl)

/-- `truncGaussEnsembleMeasure S B` is a probability measure. -/
instance isProbabilityMeasure_truncGaussEnsembleMeasure {N : ℕ}
    (S : Matrix (Fin N) (Fin N) ℝ) (B : ℝ) :
    IsProbabilityMeasure (truncGaussEnsembleMeasure S B) := by
  rw [truncGaussEnsembleMeasure_def]; infer_instance

private lemma truncGaussMeasure_odd_integral (v B : ℝ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_odd : ∀ t, f (-t) = -f t) :
    ∫ t, f t ∂truncGaussMeasure v B = 0 := by
  rw [truncGaussMeasure_def]; dsimp only
  set μ := gaussianReal 0 (Real.toNNReal v); set S := Icc (-B) B
  split_ifs with h
  · rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    suffices h0 : ∫ t in S, f t ∂μ = 0 by rw [h0, mul_zero]
    let neg1 : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t
    have hmap : μ.map neg1 = μ := by dsimp only [neg1]; rw [gaussianReal_map_const_mul]; simp [μ]
    have hS_pre : neg1 ⁻¹' S = S := by
      ext t; simp only [Set.mem_preimage, S, Set.mem_Icc, neg1, neg_one_mul]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hself : ∫ t in S, f t ∂μ = -∫ t in S, f t ∂μ := by
      calc ∫ t in S, f t ∂μ = ∫ t in S, f t ∂(μ.map neg1) := by rw [hmap]
        _ = ∫ t in neg1 ⁻¹' S, f (neg1 t) ∂μ :=
            setIntegral_map measurableSet_Icc hf_meas.aestronglyMeasurable
              (by fun_prop : Measurable neg1).aemeasurable
        _ = ∫ t in S, (-f t) ∂μ := by
            rw [hS_pre]; exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
              simp [neg1, hf_odd t]
        _ = -∫ t in S, f t ∂μ := integral_neg _
    linarith
  · rw [integral_dirac]; have h0 := hf_odd 0; rw [neg_zero] at h0; linarith

/-- Every `truncGaussMeasure v B` has mean `0`. -/
@[simp]
theorem integral_id_truncGaussMeasure (v B : ℝ) :
    ∫ t, t ∂truncGaussMeasure v B = 0 :=
  truncGaussMeasure_odd_integral v B measurable_id fun _ ↦ rfl

/-- Every `truncGaussMeasure v B` has 3rd moment `0`. -/
@[simp]
theorem integral_cube_truncGaussMeasure (v B : ℝ) :
    ∫ t, t ^ 3 ∂truncGaussMeasure v B = 0 :=
  truncGaussMeasure_odd_integral v B (measurable_id.pow_const 3) fun t ↦ by ring

/-- `truncGaussMeasure v B` is a.e. supported on `|t| ≤ B` whenever `0 ≤ B`. -/
theorem truncGaussMeasure_ae_abs_le {v B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ t ∂truncGaussMeasure v B, |t| ≤ B := by
  rw [truncGaussMeasure_def]; dsimp only; split_ifs with h
  · rw [ae_iff, smul_apply, smul_eq_mul]
    have hm : MeasurableSet {t : ℝ | ¬|t| ≤ B} :=
      (measurableSet_le continuous_abs.measurable measurable_const).compl
    rw [Measure.restrict_apply hm]
    have hemp : {t : ℝ | ¬|t| ≤ B} ∩ Icc (-B) B = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h0 h1 h2 ↦ h0 (abs_le.mpr ⟨h1, h2⟩)
    rw [hemp, measure_empty, mul_zero]
  · simp [hB]

private lemma gaussianReal_abs_gt_le {v b R : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v) (hvb : v ≤ b)
    (hR : 0 ≤ R) :
    (gaussianReal 0 (Real.toNNReal v)).real {t : ℝ | R < |t|} ≤
      2 * Real.exp (-R ^ 2 / (2 * b)) := by
  set μ := gaussianReal 0 (Real.toNNReal v)
  have hpos_tail (s : ℝ) (hs : 0 ≤ s) :
      μ.real {t : ℝ | R < t} ≤ Real.exp (-s * R + v * s ^ 2 / 2) := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun t : ℝ ↦ Real.exp (s * t)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal v) s) (Real.exp (s * R))
    have hint : ∫ t, Real.exp (s * t) ∂μ = Real.exp (v * s ^ 2 / 2) := by
      simpa [mgf, Real.coe_toNNReal _ hv0] using
        congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal v)) s
    rw [hint] at hmark
    have hsub : {t : ℝ | R < t} ⊆ {t : ℝ | Real.exp (s * R) ≤ Real.exp (s * t)} := fun t ht ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt ht) hs)
    have hle2 : μ.real {t : ℝ | Real.exp (s * R) ≤ Real.exp (s * t)} ≤
        Real.exp (v * s ^ 2 / 2) / Real.exp (s * R) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmark
    exact ((measureReal_mono hsub).trans hle2).trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
  have hneg_tail : μ.real {t : ℝ | R < -t} = μ.real {t : ℝ | R < t} := by
    let neg1 : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t
    have hmap : μ.map neg1 = μ := by dsimp only [neg1]; rw [gaussianReal_map_const_mul]; simp [μ]
    have hset : neg1 ⁻¹' {t : ℝ | R < t} = {t : ℝ | R < -t} := by ext t; simp [neg1]
    have hmlt : MeasurableSet {t : ℝ | R < t} := measurableSet_lt measurable_const measurable_id
    rw [measureReal_def, measureReal_def, ← hset,
      ← Measure.map_apply (by fun_prop : Measurable neg1) hmlt, hmap]
  have hunion : {t : ℝ | R < |t|} ⊆ {t : ℝ | R < t} ∪ {t : ℝ | R < -t} := fun t ht ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at ht ⊢; exact lt_abs.mp ht
  have h1 : μ.real {t : ℝ | R < |t|} ≤ μ.real {t : ℝ | R < t} + μ.real {t : ℝ | R < -t} :=
    (measureReal_mono hunion).trans (measureReal_union_le _ _)
  rw [hneg_tail] at h1
  have ht := hpos_tail (R / b) (div_nonneg hR hb.le)
  have hexp_le : -(R / b) * R + v * (R / b) ^ 2 / 2 ≤ -R ^ 2 / (2 * b) := by
    have hdiff : -(R / b) * R + v * (R / b) ^ 2 / 2 - (-R ^ 2 / (2 * b)) =
        (v - b) * R ^ 2 / (2 * b ^ 2) := by field_simp [hb.ne']; ring
    have hnp : (v - b) * R ^ 2 / (2 * b ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg R))
        (by positivity)
    linarith
  linarith [ht.trans (Real.exp_le_exp.mpr hexp_le)]

private lemma gaussianReal_even_moments {v : ℝ} (hv0 : 0 ≤ v) :
    let μ := gaussianReal 0 (Real.toNNReal v)
    (Integrable (fun t : ℝ ↦ t ^ 2) μ ∧ ∫ t, t ^ 2 ∂μ = v) ∧
    (Integrable (fun t : ℝ ↦ t ^ 4) μ ∧ ∫ t, t ^ 4 ∂μ = 3 * v ^ 2) ∧
    (Integrable (fun t : ℝ ↦ t ^ 6) μ ∧ ∫ t, t ^ 6 ∂μ = 15 * v ^ 3) := by
  intro μ
  have hint (k : ℕ) (hk : 1 ≤ k) : Integrable (fun t : ℝ ↦ t ^ (2 * k)) μ := by
    have hmem := memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal v) ((2 * k : ℕ) : ℝ≥0)
    refine (hmem.integrable_norm_pow (by positivity : (2 * k : ℕ) ≠ 0)).congr
      (.of_forall fun t ↦ ?_)
    dsimp only; rw [id_eq, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have hm2 : ∫ t, t ^ 2 ∂μ = v := by
    simpa [μ, Real.coe_toNNReal _ hv0] using integral_sq_gaussianReal 0 (Real.toNNReal v)
  have hm4 : ∫ t, t ^ 4 ∂μ = 3 * v ^ 2 := by
    simpa [μ, Real.coe_toNNReal _ hv0] using
      integral_sub_pow_four_gaussianReal 0 (Real.toNNReal v)
  have hm6 : ∫ t, t ^ 6 ∂μ = 15 * v ^ 3 := by
    have h6 := centralMoment_id_two_mul_gaussianReal 0 (Real.toNNReal v) 3
    have hdf : Nat.doubleFactorial (2 * 3 - 1) = 15 := by norm_num [Nat.doubleFactorial]
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero, hdf, Nat.reduceMul, Nat.cast_ofNat, Real.coe_toNNReal _ hv0] at h6
    linarith [h6]
  exact ⟨⟨hint 1 le_rfl, hm2⟩, ⟨hint 2 (by norm_num), hm4⟩, ⟨hint 3 (by norm_num), hm6⟩⟩

private lemma truncGauss_mass_bounds {v b B : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v) (hvb : v ≤ b)
    (hB : 0 < B) (htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2) :
    let μ := gaussianReal 0 (Real.toNNReal v); let S := Icc (-B) B
    μ.real S + μ.real Sᶜ = 1 ∧ 0 < μ.real S ∧ (μ.real S)⁻¹ ≤ 2 ∧
    μ.real Sᶜ ≤ 2 * Real.exp (-B ^ 2 / (2 * b)) ∧
    ∀ f : ℝ → ℝ, ∫ t, f t ∂truncGaussMeasure v B = (μ.real S)⁻¹ * ∫ t in S, f t ∂μ := by
  intro μ S
  have hcompl_eq : Sᶜ = {t : ℝ | B < |t|} := by
    ext t; simp only [Set.mem_compl_iff, S, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
  have hq_le : μ.real Sᶜ ≤ 2 * Real.exp (-B ^ 2 / (2 * b)) := by
    rw [hcompl_eq]; exact gaussianReal_abs_gt_le hb hv0 hvb hB.le
  have hpq : μ.real S + μ.real Sᶜ = 1 := by rw [probReal_compl_eq_one_sub measurableSet_Icc]; ring
  have hp_pos : 0 < μ.real S := by linarith
  have hS_pos : 0 < μ S := by
    rw [pos_iff_ne_zero]; intro h0
    have : μ.real S = 0 := by simp [Measure.real_def, h0]
    linarith
  refine ⟨hpq, hp_pos, (inv_le_comm₀ hp_pos (by norm_num)).mpr (by linarith), hq_le, fun f ↦ ?_⟩
  rw [truncGaussMeasure_def]; dsimp only
  rw [ite_eq_left hS_pos, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl

/-- **Moment bounds for `truncGaussMeasure v B`**: for `0 ≤ v ≤ b`, `0 < B`, and
`2 * exp (-B ^ 2 / (2 * b)) ≤ 1 / 2`, the 2nd moment is within `4 * b * exp (-B ^ 2 / (4 * b))`
of `v`, and the 3rd/4th/5th absolute moments are bounded by `4 b^(3/2)`, `6 b^2`, `18 b^(5/2)`. -/
theorem truncGaussMeasure_moments {v b B : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v) (hvb : v ≤ b)
    (hB : 0 < B) (htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2) :
    |∫ t, t ^ 2 ∂truncGaussMeasure v B - v| ≤ 4 * b * Real.exp (-B ^ 2 / (4 * b)) ∧
    ∫ t, |t| ^ 3 ∂truncGaussMeasure v B ≤ 4 * (Real.sqrt b) ^ 3 ∧
    ∫ t, t ^ 4 ∂truncGaussMeasure v B ≤ 6 * b ^ 2 ∧
    ∫ t, |t| ^ 5 ∂truncGaussMeasure v B ≤ 18 * (Real.sqrt b) ^ 5 := by
  set μ := gaussianReal 0 (Real.toNNReal v); set S := Icc (-B) B
  obtain ⟨hpq, hp_pos, hp_inv_le, hq_le, htrunc_eq⟩ := truncGauss_mass_bounds hb hv0 hvb hB htail
  set q := μ.real Sᶜ; set p := μ.real S; have hq_nn : 0 ≤ q := measureReal_nonneg
  obtain ⟨⟨hi2, hm2⟩, ⟨hi4, hm4⟩, ⟨hi6, hm6⟩⟩ := gaussianReal_even_moments hv0
  have htrunc_le_two {f : ℝ → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ t, 0 ≤ f t) :
      ∫ t, f t ∂truncGaussMeasure v B ≤ 2 * ∫ t, f t ∂μ := by
    rw [htrunc_eq f]
    exact mul_le_mul hp_inv_le (setIntegral_le_integral hf_int (.of_forall hf_nn))
      (setIntegral_nonneg measurableSet_Icc fun t _ ↦ hf_nn t) zero_le_two
  have h2_split : (∫ t in S, t ^ 2 ∂μ) + (∫ t in Sᶜ, t ^ 2 ∂μ) = v := by
    rw [integral_add_compl measurableSet_Icc hi2, hm2]
  have h2_compl : ∫ t in Sᶜ, t ^ 2 ∂μ ≤ 2 * b * Real.sqrt q := by
    by_cases hq0 : q = 0
    · have hmeas0 : μ Sᶜ = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp (by simpa [q, Measure.real_def] using hq0)).resolve_right
          (measure_ne_top _ _)
      rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure, hq0, Real.sqrt_zero, mul_zero]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      set lam : ℝ := Real.sqrt q / (2 * b); have hlam_pos : 0 < lam := by positivity
      have hpt (t : ℝ) : Sᶜ.indicator (fun u ↦ u ^ 2) t ≤
          (lam / 2) * t ^ 4 + (1 / (2 * lam)) * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) t := by
        by_cases ht : t ∈ Sᶜ
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_one]
          have h := am_gm_mul_le hlam_pos (t ^ 2) 1
          rwa [mul_one, one_pow, mul_one, show (t ^ 2) ^ 2 = t ^ 4 by ring] at h
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero, add_zero]
          positivity
      rw [← integral_indicator measurableSet_Icc.compl]
      refine (integral_mono (hi2.indicator measurableSet_Icc.compl)
        ((hi4.const_mul (lam / 2)).add
          (((integrable_const (1 : ℝ)).indicator measurableSet_Icc.compl).const_mul _))
        hpt).trans ?_
      change ∫ t, (lam / 2 * t ^ 4 +
        1 / (2 * lam) * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) t) ∂μ ≤ _
      rw [integral_add (hi4.const_mul _)
          (((integrable_const (1 : ℝ)).indicator measurableSet_Icc.compl).const_mul _),
        integral_const_mul, hm4, integral_const_mul,
        integral_indicator_const _ measurableSet_Icc.compl, smul_eq_mul, mul_one]
      have h1 : lam / 2 * (3 * v ^ 2) ≤ (3 / 4 : ℝ) * b * Real.sqrt q :=
        (mul_le_mul_of_nonneg_left
          (show 3 * v ^ 2 ≤ 3 * b ^ 2 by nlinarith [pow_le_pow_left₀ hv0 hvb 2])
          (by positivity)).trans_eq (by dsimp only [lam]; field_simp [hb.ne']; ring)
      have h2 : 1 / (2 * lam) * q = b * Real.sqrt q := by
        dsimp only [lam]; have hsr : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        field_simp [hb.ne', hsr]; linarith [Real.sq_sqrt hq_nn]
      change lam / 2 * (3 * v ^ 2) + 1 / (2 * lam) * q ≤ 2 * b * Real.sqrt q
      linarith [show 0 ≤ b * Real.sqrt q by positivity]
  have hsqrt_q : Real.sqrt q ≤ 2 * Real.exp (-B ^ 2 / (4 * b)) := by
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    calc Real.sqrt q ≤ Real.sqrt (2 * Real.exp (-B ^ 2 / (2 * b))) := Real.sqrt_le_sqrt hq_le
      _ = Real.sqrt 2 * Real.exp (-B ^ 2 / (4 * b)) := by
          rw [Real.sqrt_mul zero_le_two, ← Real.exp_half]; congr 2; ring
      _ ≤ 2 * Real.exp (-B ^ 2 / (4 * b)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hb_sq : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb.le).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htrunc_eq (fun t ↦ t ^ 2)]
    have hIS_nn : 0 ≤ ∫ t in S, t ^ 2 ∂μ :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hIC_nn : 0 ≤ ∫ t in Sᶜ, t ^ 2 ∂μ :=
      setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ sq_nonneg _
    have hdiff : p⁻¹ * ∫ t in S, t ^ 2 ∂μ - v =
        (q / p) * ∫ t in S, t ^ 2 ∂μ - ∫ t in Sᶜ, t ^ 2 ∂μ := by
      have hp1 : p⁻¹ - 1 = q / p := by field_simp [hp_pos.ne']; linarith
      have : p⁻¹ * ∫ t in S, t ^ 2 ∂μ - ∫ t in S, t ^ 2 ∂μ = (q / p) * ∫ t in S, t ^ 2 ∂μ := by
        rw [← hp1]; ring
      linarith
    have hq_sq : q ≤ Real.sqrt q :=
      (Real.sqrt_sq hq_nn).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hT1 : (q / p) * ∫ t in S, t ^ 2 ∂μ ≤ 2 * b * Real.sqrt q := by
      have hqp : q / p ≤ 2 * q := by rw [div_eq_mul_inv]; nlinarith
      calc (q / p) * ∫ t in S, t ^ 2 ∂μ ≤ (2 * q) * b :=
            mul_le_mul hqp (by linarith) hIS_nn (by positivity)
        _ ≤ 2 * b * Real.sqrt q := by nlinarith
    rw [hdiff, abs_le]; constructor <;>
      linarith [mul_nonneg (div_nonneg hq_nn hp_pos.le) hIS_nn, h2_compl, hT1, hIC_nn,
        mul_le_mul_of_nonneg_left hsqrt_q (by positivity : 0 ≤ 2 * b)]
  · have hpt (t : ℝ) : |t| ^ 3 ≤ (Real.sqrt b / 2) * t ^ 2 + (1 / (2 * Real.sqrt b)) * t ^ 4 := by
      have h := am_gm_mul_le hsb |t| (t ^ 2)
      rwa [show |t| * t ^ 2 = |t| ^ 3 by rw [show t ^ 2 = |t| ^ 2 from (sq_abs t).symm]; ring,
        sq_abs, show (t ^ 2) ^ 2 = t ^ 4 by ring] at h
    have hi3 : Integrable (fun t : ℝ ↦ |t| ^ 3) μ :=
      Integrable.mono' ((hi2.const_mul _).add (hi4.const_mul _))
        (continuous_abs.pow 3).aestronglyMeasurable
        (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
    refine (htrunc_le_two hi3 fun _ ↦ by positivity).trans ?_
    have hint3 : ∫ t, |t| ^ 3 ∂μ ≤ 2 * (Real.sqrt b) ^ 3 := by
      refine (integral_mono hi3 ((hi2.const_mul _).add (hi4.const_mul _)) hpt).trans ?_
      change ∫ t, (Real.sqrt b / 2 * t ^ 2 + 1 / (2 * Real.sqrt b) * t ^ 4) ∂μ ≤ _
      rw [integral_add (hi2.const_mul _) (hi4.const_mul _), integral_const_mul,
        integral_const_mul, hm2, hm4]
      have h1 := mul_le_mul_of_nonneg_left hvb (by positivity : 0 ≤ Real.sqrt b / 2)
      have h2 := mul_le_mul_of_nonneg_left
        (by nlinarith [pow_le_pow_left₀ hv0 hvb 2] : 3 * v ^ 2 ≤ 3 * b ^ 2)
        (by positivity : 0 ≤ 1 / (2 * Real.sqrt b))
      have h3 : Real.sqrt b / 2 * b + 1 / (2 * Real.sqrt b) * (3 * b ^ 2) =
          2 * (Real.sqrt b) ^ 3 := by
        set s := Real.sqrt b; rw [hb_sq]; field_simp [hsb.ne']; ring
      linarith
    linarith
  · refine (htrunc_le_two hi4 fun _ ↦ by positivity).trans ?_
    rw [hm4]; nlinarith [pow_le_pow_left₀ hv0 hvb 2]
  · have hpt (t : ℝ) : |t| ^ 5 ≤ (Real.sqrt b / 2) * t ^ 4 + (1 / (2 * Real.sqrt b)) * t ^ 6 := by
      have h := am_gm_mul_le hsb (t ^ 2) (|t| ^ 3)
      have h6 : (|t| ^ 3) ^ 2 = t ^ 6 := by
        rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rwa [show t ^ 2 * |t| ^ 3 = |t| ^ 5 by rw [show t ^ 2 = |t| ^ 2 from (sq_abs t).symm]; ring,
        show (t ^ 2) ^ 2 = t ^ 4 by ring, h6] at h
    have hi5 : Integrable (fun t : ℝ ↦ |t| ^ 5) μ :=
      Integrable.mono' ((hi4.const_mul _).add (hi6.const_mul _))
        (continuous_abs.pow 5).aestronglyMeasurable
        (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
    refine (htrunc_le_two hi5 fun _ ↦ by positivity).trans ?_
    have hint5 : ∫ t, |t| ^ 5 ∂μ ≤ 9 * (Real.sqrt b) ^ 5 := by
      refine (integral_mono hi5 ((hi4.const_mul _).add (hi6.const_mul _)) hpt).trans ?_
      change ∫ t, (Real.sqrt b / 2 * t ^ 4 + 1 / (2 * Real.sqrt b) * t ^ 6) ∂μ ≤ _
      rw [integral_add (hi4.const_mul _) (hi6.const_mul _), integral_const_mul,
        integral_const_mul, hm4, hm6]
      have h1 := mul_le_mul_of_nonneg_left
        (by nlinarith [pow_le_pow_left₀ hv0 hvb 2] : 3 * v ^ 2 ≤ 3 * b ^ 2)
        (by positivity : 0 ≤ Real.sqrt b / 2)
      have h2 := mul_le_mul_of_nonneg_left
        (by nlinarith [pow_le_pow_left₀ hv0 hvb 3] : 15 * v ^ 3 ≤ 15 * b ^ 3)
        (by positivity : 0 ≤ 1 / (2 * Real.sqrt b))
      have h3 : Real.sqrt b / 2 * (3 * b ^ 2) + 1 / (2 * Real.sqrt b) * (15 * b ^ 3) =
          9 * (Real.sqrt b) ^ 5 := by
        set s := Real.sqrt b; rw [hb_sq]; field_simp [hsb.ne']; ring
      linarith
    linarith

private lemma abs_integral_gauss_sub_truncGauss_le {v b B M : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v)
    (hvb : v ≤ b) (hB : 0 < B) (hM : 0 ≤ M) (htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ t, |g t| ≤ M) :
    |∫ t, g t ∂gaussianReal 0 (Real.toNNReal v) - ∫ t, g t ∂truncGaussMeasure v B| ≤
      6 * M * Real.exp (-B ^ 2 / (2 * b)) := by
  set μ := gaussianReal 0 (Real.toNNReal v); set S := Icc (-B) B
  obtain ⟨hpq, hp_pos, hp_inv, hq_le, htrunc_eq⟩ := truncGauss_mass_bounds hb hv0 hvb hB htail
  set q := μ.real Sᶜ; set p := μ.real S; have hq_nn : 0 ≤ q := measureReal_nonneg
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (.of_forall hg_bd)
  have hsplit : ∫ t, g t ∂μ - ∫ t, g t ∂truncGaussMeasure v B =
      (∫ t in Sᶜ, g t ∂μ) - (q / p) * ∫ t in S, g t ∂μ := by
    rw [htrunc_eq g, ← integral_add_compl (s := S) measurableSet_Icc hg_int]
    have hp1 : p⁻¹ - 1 = q / p := by field_simp [hp_pos.ne']; linarith
    have : ∫ t in S, g t ∂μ - p⁻¹ * ∫ t in S, g t ∂μ = -((q / p) * ∫ t in S, g t ∂μ) := by
      rw [← hp1]; ring
    linarith
  have h1 : |∫ t in Sᶜ, g t ∂μ| ≤ M * q := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Sᶜ) (C := M)
      (measure_lt_top μ Sᶜ) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hg_bd t)
    rwa [Real.norm_eq_abs] at h
  have h2 : |∫ t in S, g t ∂μ| ≤ M := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S) (C := M)
      (measure_lt_top μ S) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hg_bd t)
    rw [Real.norm_eq_abs] at h
    have hp1 : p ≤ 1 := by linarith
    exact h.trans (mul_le_of_le_one_right hM hp1)
  have hqp : q / p ≤ 2 * q := by rw [div_eq_mul_inv]; nlinarith
  rw [hsplit]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (div_nonneg hq_nn hp_pos.le)]
  have h3 := mul_le_mul hqp h2 (abs_nonneg _) (by positivity)
  nlinarith

/-- **Product-ensemble TV comparison** between `gaussEnsembleMeasure S` and
`truncGaussEnsembleMeasure S B` on any bounded measurable functional `F` (`|F x| ≤ M`). -/
theorem abs_integral_gaussEnsemble_sub_truncGaussEnsemble_le {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {b B M : ℝ} (hb : 0 < b)
    (hS : ∀ p : GoeUpTri N, 0 ≤ S p.val.1 p.val.2 ∧ S p.val.1 p.val.2 ≤ b)
    (hB : 0 < B) (hM : 0 ≤ M) (htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2)
    {F : (GoeUpTri N → ℝ) → ℝ} (hF_meas : Measurable F) (hF_bd : ∀ x, |F x| ≤ M) :
    |∫ x, F x ∂gaussEnsembleMeasure S - ∫ x, F x ∂truncGaussEnsembleMeasure S B| ≤
      6 * M * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) := by
  let μ₁ (p : GoeUpTri N) := gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))
  let μ₂ (p : GoeUpTri N) := truncGaussMeasure (S p.val.1 p.val.2) B
  let e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N := (Fintype.equivFin (GoeUpTri N)).symm
  let a (γ : ℕ) : ℝ := ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)
  obtain ⟨h0_m, hlast_m⟩ := hybridCoordMeasure_endpoints μ₁ μ₂ e
  have h0 : a 0 = ∫ x, F x ∂gaussEnsembleMeasure S := by
    dsimp only [a]; rw [h0_m, gaussEnsembleMeasure_def]
  have hlast : a (Fintype.card (GoeUpTri N)) = ∫ x, F x ∂truncGaussEnsembleMeasure S B := by
    dsimp only [a]; rw [hlast_m, truncGaussEnsembleMeasure_def]
  have hstep (γ : ℕ) (hγ : γ < Fintype.card (GoeUpTri N)) :
      |a γ - a (γ + 1)| ≤ 6 * M * Real.exp (-B ^ 2 / (2 * b)) := by
    set p := e ⟨γ, hγ⟩; let ν := hybridCoordMeasure μ₁ μ₂ e γ
    have _ : ∀ q, IsProbabilityMeasure (ν q) := hybridCoordMeasure_prob μ₁ μ₂ e γ
    rw [show a γ - a (γ + 1) = _ from (hybrid_step_fubini μ₁ μ₂ e hF_meas hF_bd γ hγ).2.2]
    have h := norm_integral_le_of_norm_le
      (integrable_const (μ := Measure.pi ν) (6 * M * Real.exp (-B ^ 2 / (2 * b))))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        have hg_m : Measurable (fun t : ℝ ↦ F (Function.update x p t)) :=
          hF_meas.comp (measurable_pi_iff.mpr fun q ↦ by
            by_cases hqp : q = p
            · subst hqp; simp only [Function.update_self]; exact measurable_id
            · have heq : (fun t : ℝ ↦ Function.update x p t q) = fun _ ↦ x q :=
                funext fun t ↦ Function.update_of_ne hqp t x
              rw [heq]; exact measurable_const)
        exact abs_integral_gauss_sub_truncGauss_le hb (hS p).1 (hS p).2 hB hM htail hg_m
          (fun t ↦ hF_bd _))
    rwa [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at h
  have htel : a 0 - a (Fintype.card (GoeUpTri N)) =
      ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (a γ - a (γ + 1)) := by
    induction Fintype.card (GoeUpTri N) with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hcard : (Fintype.card (GoeUpTri N) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hle : Fintype.card (GoeUpTri N) ≤ N * N := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        Fintype.card_subtype_le (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)
    have hle' : (Fintype.card (GoeUpTri N) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hle
    simpa [sq] using hle'
  rw [← h0, ← hlast, htel]
  calc |∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (a γ - a (γ + 1))|
      ≤ ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), |a γ - a (γ + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (6 * M * Real.exp (-B ^ 2 / (2 * b))) :=
        Finset.sum_le_sum fun γ hγ ↦ hstep γ (Finset.mem_range.mp hγ)
    _ = (Fintype.card (GoeUpTri N) : ℝ) * (6 * M * Real.exp (-B ^ 2 / (2 * b))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (6 * M * Real.exp (-B ^ 2 / (2 * b))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 6 * M * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) := by ring

end TruncatedGaussian

/-! ### 3. 1-step killing of `E[∂_{ij}^3 (twEdgeCut₁ ∘ edgeResolventInt)]` -/

section ThirdDerivKilling

private lemma deriv3_leading_error_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hreal : ∀ a b, (A a b).im = 0)
    (i j : Fin N) (hij : i ≠ j) (E₁ E₂ : ℝ) {η₂ Cq : ℝ} (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1)
    (hCq : 1 ≤ Cq) (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq) :
    let Bm := Matrix.symmElementary i j
    let q1 : ℝ := deriv twEdgeCut₁ (edgeResolventInt A E₁ E₂ η₂)
    let f3 : ℝ :=
      iteratedDeriv 3 (fun s : ℝ ↦ twEdgeCut₁ (edgeResolventInt (A + s • Bm) E₁ E₂ η₂)) 0
    let z₁ : ℂ := ⟨E₁, η₂⟩; let z₂ : ℂ := ⟨E₂, η₂⟩
    let m₁ := resolventTransform (semicircleReal 0 1) z₁
    let m₂ := resolventTransform (semicircleReal 0 1) z₂
    let L : ℝ := (-12 / Real.pi) *
      ((m₂ ^ 2 * (((q1 : ℝ) : ℂ) * (A - z₂ • 1)⁻¹ i j)).im -
        (m₁ ^ 2 * (((q1 : ℝ) : ℂ) * (A - z₁ • 1)⁻¹ i j)).im)
    (|f3 - L| ≤ 100 * Cq * η₂⁻¹ ^ 3) ∧
    (∀ Ψ : ℝ, 0 < Ψ → 13 * Ψ ≤ 1 / 2 →
      (∀ E' ∈ ({E₁, E₂} : Finset ℝ),
        let G := (A - (⟨E', η₂⟩ : ℂ) • 1)⁻¹
        (∀ a b : Fin N, ‖G a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₂⟩ else 0)‖ ≤ 13 * Ψ) ∧
        (∀ a b : Fin N, ‖G a b‖ ≤ 3) ∧ (∀ a : Fin N, |(G a a).im| ≤ 13 * Ψ) ∧
        (∀ a b : Fin N, a ≠ b → ‖G a b‖ ≤ 13 * Ψ)) →
      |f3 - L| ≤ (2 * 10 ^ 12) * Cq * Ψ ^ 2) := by
  intro Bm q1 f3 z₁ z₂ m₁ m₂ L
  have hBm : Bm.IsHermitian := Matrix.isHermitian_symmElementary i j
  have hη₂_inv1 : 1 ≤ η₂⁻¹ := (one_le_inv₀ hη₂).mpr hη₂1
  have hpi2 : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  set X := fun s : ℝ ↦ edgeResolventInt (A + s • Bm) E₁ E₂ η₂
  have hX_cd : ContDiff ℝ 5 X :=
    (contDiff_edgeResolventInt hA hBm E₁ E₂ hη₂).of_le (WithTop.coe_le_coe.mpr le_top)
  have hf3_eq : f3 = iteratedDeriv 3 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 ^ 3 +
      3 * iteratedDeriv 2 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 * iteratedDeriv 2 X 0 +
      q1 * iteratedDeriv 3 X 0 := by
    have hfdb := (iteratedDeriv_comp_one_to_five tw_cd_edgeCut₁ hX_cd 0).2.2.1
    simpa only [f3, X, q1, zero_smul, add_zero, iteratedDeriv_one] using hfdb
  have hX3 : iteratedDeriv 3 X 0 = (-2 / Real.pi) *
      (((Bm * (A - z₂ • 1)⁻¹) ^ 3).trace.im - ((Bm * (A - z₁ • 1)⁻¹) ^ 3).trace.im) := by
    have h := iteratedDeriv_edgeResolventInt hA hBm E₁ E₂ hη₂ (k := 3) (by norm_num) 0
    simp only [zero_smul, add_zero, Matrix.trace_sub, Complex.sub_im] at h
    have hc : (-1 : ℝ) ^ 3 * ((3 - 1).factorial : ℝ) / Real.pi = -2 / Real.pi := by
      norm_num [Nat.factorial]
    simpa only [X, hc] using h
  have htr3 (E' : ℝ) : let G := (A - (⟨E', η₂⟩ : ℂ) • 1)⁻¹
      ((Bm * G) ^ 3).trace = 2 * G i j ^ 3 + 6 * G i j * G i i * G j j := by
    intro G
    exact (trace_symmElementary_mul_pow_offDiag hij
      (hA.inv_sub_smul_one_apply_symm_of_im_eq_zero hreal ⟨E', η₂⟩ j i)).2.2.1
  have hL_rew (E' : ℝ) : let z' : ℂ := ⟨E', η₂⟩
      let m' := resolventTransform (semicircleReal 0 1) z'; let G := (A - z' • 1)⁻¹
      ((m' ^ 2 * (((q1 : ℝ) : ℂ) * G i j)).im) = q1 * (m' ^ 2 * G i j).im := by
    intro z' m' G
    rw [show m' ^ 2 * (((q1 : ℝ) : ℂ) * G i j) = ((q1 : ℝ) : ℂ) * (m' ^ 2 * G i j) by ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  set Rtr : ℝ → ℝ := fun E' ↦ let z' : ℂ := ⟨E', η₂⟩
    let m' := resolventTransform (semicircleReal 0 1) z'; let G := (A - z' • 1)⁻¹
    (2 * G i j ^ 3 + 6 * G i j * (G i i * G j j - m' ^ 2)).im
  have herr_eq : f3 - L = iteratedDeriv 3 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 ^ 3 +
      3 * iteratedDeriv 2 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 * iteratedDeriv 2 X 0 +
      (-2 / Real.pi) * q1 * (Rtr E₂ - Rtr E₁) := by
    have hpt (E' : ℝ) : let z' : ℂ := ⟨E', η₂⟩
        let m' := resolventTransform (semicircleReal 0 1) z'; let G := (A - z' • 1)⁻¹
        ((Bm * G) ^ 3).trace.im - 6 * (m' ^ 2 * G i j).im = Rtr E' := by
      intro z' m' G; dsimp only [Rtr]; rw [htr3 E']
      have h6 : ((6 : ℝ) : ℂ) * (m' ^ 2 * G i j) = 6 * (m' ^ 2 * G i j) := by norm_num
      have him6 : (6 * (m' ^ 2 * G i j)).im = 6 * (m' ^ 2 * G i j).im := by
        rw [← h6, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [show (2 * G i j ^ 3 + 6 * G i j * (G i i * G j j - m' ^ 2)) =
        (2 * G i j ^ 3 + 6 * G i j * G i i * G j j) - 6 * (m' ^ 2 * G i j) by ring,
        Complex.sub_im, him6]
    rw [hf3_eq, hX3]; dsimp only [L]; rw [hL_rew E₂, hL_rew E₁]
    have h2 := hpt E₂; have h1 := hpt E₁; dsimp only at h2 h1
    linear_combination (-2 / Real.pi) * q1 * h2 - (-2 / Real.pi) * q1 * h1
  have htr_combine {M_r : ℝ} (hMr : 0 ≤ M_r) (hE2 : |Rtr E₂| ≤ M_r) (hE1 : |Rtr E₁| ≤ M_r) :
      |(-2 / Real.pi) * q1 * (Rtr E₂ - Rtr E₁)| ≤ 2 * Cq * M_r := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos]
    have hq1_le : |q1| ≤ Cq := by simpa [q1, iteratedDeriv_one] using hCq_bd 1 (by norm_num) _
    calc (2 / Real.pi) * |q1| * |Rtr E₂ - Rtr E₁| ≤ 1 * Cq * (2 * M_r) :=
          mul_le_mul (mul_le_mul ((div_le_one Real.pi_pos).mpr hpi2) hq1_le (abs_nonneg _)
            zero_le_one) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = 2 * Cq * M_r := by ring
  constructor
  · have hX1 : |iteratedDeriv 1 X 0| ≤ 2 * η₂⁻¹ := by
      have h := abs_iteratedDeriv_edgeResolventInt_le_det hA i j E₁ E₂ hη₂ (k := 1) le_rfl 0
      simpa [Nat.factorial, X, Bm] using h
    have hX2 : |iteratedDeriv 2 X 0| ≤ 8 * η₂⁻¹ ^ 2 := by
      have h := abs_iteratedDeriv_edgeResolventInt_le_det hA i j E₁ E₂ hη₂ (k := 2) (by norm_num) 0
      have h' : (2 : ℝ) * 2 ^ 2 = 8 := by norm_num
      simpa [Nat.factorial, X, Bm, h'] using h
    have htr_det (E' : ℝ) : |Rtr E'| ≤ 14 * η₂⁻¹ ^ 3 := by
      set z' : ℂ := ⟨E', η₂⟩; set m' := resolventTransform (semicircleReal 0 1) z'
      set G := (A - z' • 1)⁻¹
      have hG (a b : Fin N) : ‖G a b‖ ≤ η₂⁻¹ := by
        simpa [z', abs_of_pos hη₂] using
          hA.norm_inv_sub_smul_one_apply_le (z := z') (by simp [z', hη₂.ne']) a b
      have hm' : ‖m'‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z') hη₂).le
      refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
      have h1 : ‖2 * G i j ^ 3‖ ≤ 2 * η₂⁻¹ ^ 3 := by
        rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG i j) 3) zero_le_two
      have h2 : ‖6 * G i j * (G i i * G j j - m' ^ 2)‖ ≤ 12 * η₂⁻¹ ^ 3 := by
        rw [norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by simp]
        have hd : ‖G i i * G j j - m' ^ 2‖ ≤ 2 * η₂⁻¹ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_pow]
          have ha := mul_le_mul (hG i i) (hG j j) (norm_nonneg _) (by positivity)
          have hb : ‖m'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m']
          nlinarith
        calc 6 * ‖G i j‖ * ‖G i i * G j j - m' ^ 2‖ ≤ 6 * η₂⁻¹ * (2 * η₂⁻¹ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hG i j) (by norm_num)) hd
                (norm_nonneg _) (by positivity)
          _ = 12 * η₂⁻¹ ^ 3 := by ring
      linarith
    have hc1 : |iteratedDeriv 3 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 ^ 3| ≤
        8 * Cq * η₂⁻¹ ^ 3 := by
      rw [abs_mul, abs_pow]
      have h1 := mul_le_mul (hCq_bd 3 (by norm_num) (X 0))
        (pow_le_pow_left₀ (abs_nonneg _) hX1 3) (by positivity) (by positivity)
      linarith [show Cq * (2 * η₂⁻¹) ^ 3 = 8 * Cq * η₂⁻¹ ^ 3 by ring]
    have hc2 : |3 * iteratedDeriv 2 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 *
        iteratedDeriv 2 X 0| ≤ 48 * Cq * η₂⁻¹ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hCq_bd 2 (by norm_num) (X 0))
        (by norm_num : (0 : ℝ) ≤ 3)) hX1 (abs_nonneg _) (by positivity)) hX2 (abs_nonneg _)
        (by positivity)
      linarith [show 3 * Cq * (2 * η₂⁻¹) * (8 * η₂⁻¹ ^ 2) = 48 * Cq * η₂⁻¹ ^ 3 by ring]
    have hc3 : |(-2 / Real.pi) * q1 * (Rtr E₂ - Rtr E₁)| ≤ 28 * Cq * η₂⁻¹ ^ 3 :=
      (htr_combine (by positivity) (htr_det E₂) (htr_det E₁)).trans_eq (by ring)
    rw [herr_eq]
    have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hc1 hc2)) hc3)
    have hnn : 0 ≤ Cq * η₂⁻¹ ^ 3 := by positivity
    linarith only [htot, hnn]
  · intro Ψ hΨ0 hΨ1 hG_A
    have hX_bd : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → |iteratedDeriv r X 0| ≤ 35100 * Ψ := by
      have h1 := (abs_iteratedDeriv_edgeResolventInt_le_of_small hA hreal i j hη₂
        (K := 3) (Λ := 13 * Ψ) (t := 0) (by norm_num) (by positivity) (hΨ1.trans (by norm_num))
        fun E' hE' ↦ by
          have h := hG_A E' hE'; simp only [zero_smul, add_zero]
          exact ⟨fun a _ b _ ↦ h.2.1 a b, fun a _ ↦ h.2.2.1 a, fun hij' ↦ h.2.2.2 i j hij'⟩).1
      intro r hr1 hr4; linarith [h1 r hr1 hr4]
    have htr_bd (E' : ℝ) (hE' : E' ∈ ({E₁, E₂} : Finset ℝ)) : |Rtr E'| ≤ 10 ^ 4 * Ψ ^ 2 := by
      set z' : ℂ := ⟨E', η₂⟩; set m' := resolventTransform (semicircleReal 0 1) z'
      set G := (A - z' • 1)⁻¹
      obtain ⟨herr, hall, _, hoff⟩ := hG_A E' hE'
      have hm' : ‖m'‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z') hη₂).le
      have hGij : ‖G i j‖ ≤ 13 * Ψ := hoff i j hij
      have hprod : ‖G i i * G j j - m' ^ 2‖ ≤ 52 * Ψ := by
        rw [show G i i * G j j - m' ^ 2 = (G i i - m') * G j j + m' * (G j j - m') by ring]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have h1 := mul_le_mul (by simpa [G, m'] using herr i i) (hall j j)
          (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul hm' (by simpa [G, m'] using herr j j) (norm_nonneg _) zero_le_one
        linarith
      refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
      have h1 : ‖2 * G i j ^ 3‖ ≤ 2 * (13 * Ψ) ^ 3 := by
        rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGij 3) zero_le_two
      have h2 : ‖6 * G i j * (G i i * G j j - m' ^ 2)‖ ≤ 6 * (13 * Ψ) * (52 * Ψ) := by
        rw [norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by simp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hGij (by norm_num)) hprod
          (norm_nonneg _) (by positivity)
      have hcb : (13 * Ψ) ^ 3 ≤ (13 * Ψ) ^ 2 := by nlinarith [sq_nonneg (13 * Ψ)]
      nlinarith
    have hX1 := hX_bd 1 le_rfl (by norm_num); have hX2 := hX_bd 2 (by norm_num) (by norm_num)
    have hch1 : |iteratedDeriv 3 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 ^ 3| ≤
        (1.7 * 10 ^ 12) * Cq * Ψ ^ 2 := by
      rw [abs_mul, abs_pow]
      have h1 := mul_le_mul (hCq_bd 3 (by norm_num) (X 0))
        (pow_le_pow_left₀ (abs_nonneg _) hX1 3) (by positivity) (by positivity)
      have h3 : (35100 * Ψ) ^ 3 ≤ (35100 ^ 3 / 26 : ℝ) * Ψ ^ 2 := by
        have : (35100 * Ψ) ^ 3 = 35100 ^ 3 * Ψ * Ψ ^ 2 := by ring
        nlinarith [sq_nonneg Ψ]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Cq)
      have hnn : 0 ≤ Cq * Ψ ^ 2 := by positivity
      linarith only [h1, h4, hnn]
    have hch2 : |3 * iteratedDeriv 2 twEdgeCut₁ (X 0) * iteratedDeriv 1 X 0 *
        iteratedDeriv 2 X 0| ≤ (4 * 10 ^ 9) * Cq * Ψ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hCq_bd 2 (by norm_num) (X 0))
        (by norm_num : (0 : ℝ) ≤ 3)) hX1 (abs_nonneg _) (by positivity)) hX2 (abs_nonneg _)
        (by positivity)
      have h2 : 3 * Cq * (35100 * Ψ) * (35100 * Ψ) = (3 * 35100 ^ 2) * Cq * Ψ ^ 2 := by ring
      have hnn : 0 ≤ Cq * Ψ ^ 2 := by positivity
      linarith only [h1, h2, hnn]
    have hch3 : |(-2 / Real.pi) * q1 * (Rtr E₂ - Rtr E₁)| ≤ (2 * 10 ^ 4) * Cq * Ψ ^ 2 :=
      (htr_combine (by positivity) (htr_bd E₂ (by simp)) (htr_bd E₁ (by simp))).trans_eq (by ring)
    rw [herr_eq]
    have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hch1 hch2)) hch3)
    have hnn : 0 ≤ Cq * Ψ ^ 2 := by positivity
    linarith only [htot, hnn]

/-- **1-step resolvent/cumulant killing of `E[∂_{ij}^3 (twEdgeCut₁ ∘ edgeResolventInt)]`**:
for any off-diagonal coordinate `p` (`p.1.1 ≠ p.1.2`) of a bounded mean-0 product ensemble
satisfying the entrywise local law on `{E₁, E₂}` at scale `η₁` with error `δ₁` and tail `p_bad`,
the 3rd derivative expectation shrinks from `O(Ψ)` to `O(Ψ ^ 2 + N ^ (-1/2) * Ψ + N⁻¹)`. -/
theorem abs_integral_iteratedDeriv_three_edgeCutoff_le :
    ∃ C_k : ℝ, 0 < C_k ∧
    ∀ {N : ℕ}, 1 ≤ N →
    ∀ {c₂ c₃ B κ η₁ η₂ δ₁ Ψ m₃_c p_bad : ℝ},
      0 < c₂ → 0 ≤ c₃ → 0 ≤ B → 50 * B ≤ 1 / 2 →
      0 ≤ κ → κ ≤ 1 / 2 → 0 < η₂ → η₂ ≤ η₁ → η₁ ≤ 1 →
      0 ≤ δ₁ → 0 < Ψ → 13 * Ψ ≤ 1 / 2 →
      3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ →
      0 ≤ m₃_c → 0 ≤ p_bad →
      ∀ (E₁ E₂ : ℝ), |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
      ∀ (ν : GoeUpTri N → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)],
        (∀ q, ∀ᵐ t ∂(ν q), |t| ≤ B) → (∀ q, ∫ t, t ∂(ν q) = 0) →
        (∀ q, ∫ t, t ^ 2 ∂(ν q) ≤ c₂ / (N : ℝ)) →
        (∀ q, ∫ t, |t| ^ 3 ∂(ν q) ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        (∀ i : Fin N, |∑ k : Fin N,
          (∫ t, t ^ 2 ∂(ν (if h : i ≤ k then ⟨(i, k), h⟩
            else ⟨(k, i), le_of_not_ge h⟩))) - 1| ≤ c₃ / (N : ℝ)) →
        (Measure.pi ν).real {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
          ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
            (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
              else 0)‖ ≤ δ₁} ≤ p_bad →
        ∀ (p : GoeUpTri N), p.val.1 ≠ p.val.2 →
          |∫ x, iteratedDeriv 3 (fun s ↦
              twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p s))
                E₁ E₂ η₂)) 0 ∂Measure.pi ν| ≤
            C_k * (c₂ + c₃ + m₃_c + 1) ^ 2 *
              (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) := by
  obtain ⟨Cq₀, hCq₀_nn, hCq₀⟩ := tw_ex_bd_iterDeriv_edgeCut₁
  set Cq : ℝ := Cq₀ + 1; have hCq1 : 1 ≤ Cq := by linarith
  have hCq_bd (r : ℕ) (hr : r ≤ 5) (u : ℝ) : |iteratedDeriv r twEdgeCut₁ u| ≤ Cq :=
    (hCq₀ r hr u).trans (by linarith)
  refine ⟨(3.4 * 10 ^ 12) * Cq, by positivity,
    fun {N} hN {c₂ c₃ B κ η₁ η₂ δ₁ Ψ m₃_c p_bad} hc₂ hc₃ hB0 hB hκ0 hκ1 hη₂ hη hη₁1 hδ₁0
      hΨ0 hΨ1 hΛΨ hm₃_c hp_bad E₁ E₂ hE₁ hE₂ ν _ hνB hmean hvar_ub hm3_ub hrow hSLL p
      hp_ne ↦ ?_⟩
  set P := Measure.pi ν; set i := p.val.1; set j := p.val.2; set Bm := Matrix.symmElementary i j
  set A : (GoeUpTri N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun x ↦ symmMatrixOfCoords (Function.update x p 0)
  set q1 : (GoeUpTri N → ℝ) → ℝ := fun x ↦ deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂)
  set z₁ : ℂ := ⟨E₁, η₂⟩; set z₂ : ℂ := ⟨E₂, η₂⟩
  set m₁ := resolventTransform (semicircleReal 0 1) z₁
  set m₂ := resolventTransform (semicircleReal 0 1) z₂
  have hm₁_norm : ‖m₁‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z₁) hη₂).le
  have hm₂_norm : ‖m₂‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z₂) hη₂).le
  set f3 : (GoeUpTri N → ℝ) → ℝ := fun x ↦ iteratedDeriv 3 (fun s ↦
    twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p s)) E₁ E₂ η₂)) 0
  set L : (GoeUpTri N → ℝ) → ℝ := fun x ↦ (-12 / Real.pi) *
    ((m₂ ^ 2 * (((q1 x : ℝ) : ℂ) * (A x - z₂ • 1)⁻¹ i j)).im -
      (m₁ ^ 2 * (((q1 x : ℝ) : ℂ) * (A x - z₁ • 1)⁻¹ i j)).im)
  set Good : Set (GoeUpTri N → ℝ) := {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
    ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁}
  have hGood_bad : P.real Goodᶜ ≤ p_bad := good_event_compl_le hνB hSLL
  have hW_int (E : ℝ) : Integrable (fun x ↦
      ((q1 x : ℝ) : ℂ) * (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j) P :=
    (integrable_q1_mul_green p E₁ E₂ E hη₂ hCq1 hCq_bd P i j).2.2
  have him_int (E : ℝ) (mc : ℂ) : Integrable (fun x ↦
      (mc ^ 2 * (((q1 x : ℝ) : ℂ) * (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j)).im) P :=
    Complex.imCLM.integrable_comp ((hW_int E).const_mul (mc ^ 2))
  have hL_int : Integrable L P := ((him_int E₂ m₂).sub (him_int E₁ m₁)).const_mul _
  have hsh (x : GoeUpTri N → ℝ) : (fun s ↦ twEdgeCut₁ (edgeResolventInt
      (symmMatrixOfCoords (Function.update x p s)) E₁ E₂ η₂)) =
      fun s ↦ twEdgeCut₁ (edgeResolventInt (A x + s • Bm) E₁ E₂ η₂) :=
    funext fun s ↦ by rw [symmMatrixOfCoords_update]
  have hf3_int : Integrable f3 P := by
    obtain ⟨C_det, _, hC_det⟩ := exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det
    refine Integrable.of_bound
      (continuous_iteratedDeriv_edgeCutoff_edgeResolventInt p E₁ E₂ hη₂ (k := 3)
        (by norm_num) (by norm_num)).aestronglyMeasurable
      (C_det * η₂⁻¹ ^ 3) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [f3]; rw [hsh x]
    exact hC_det (symmMatrixOfCoords_isHermitian _) i j E₁ E₂ hη₂ (hη.trans hη₁1)
      (by norm_num) (by norm_num) 0
  have herr_int : |∫ x, (f3 x - L x) ∂P| ≤
      (2 * 10 ^ 12) * Cq * Ψ ^ 2 + 100 * Cq * η₂⁻¹ ^ 3 * p_bad := by
    refine abs_integral_le_of_good_bad (Good := Good) (by positivity) (by positivity) hGood_bad
      (fun x hx ↦ ?_) (fun x ↦ ?_)
    · have hreal_A (a b : Fin N) : (A x a b).im = 0 :=
        (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) _ a b
      have h1 := (deriv3_leading_error_bounds (symmMatrixOfCoords_isHermitian _) hreal_A i j
        hp_ne E₁ E₂ hη₂ (hη.trans hη₁1) hCq1 hCq_bd).2 Ψ hΨ0 hΨ1 fun E' hE' ↦ by
          have hp := good_pert_two_coord hB0 hB hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ1 hΛΨ hE₁ hE₂
            hx.1 hx.2 p p (s := 0) (by rw [abs_zero]; exact hB0) E' hE'
          simpa [A, Function.update_idem] using hp
      dsimp only [f3, L]; rw [hsh x]; exact h1
    · have hreal_A (a b : Fin N) : (A x a b).im = 0 :=
        (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) _ a b
      have h1 := (deriv3_leading_error_bounds (symmMatrixOfCoords_isHermitian _) hreal_A i j
        hp_ne E₁ E₂ hη₂ (hη.trans hη₁1) hCq1 hCq_bd).1
      dsimp only [f3, L]; rw [hsh x]; exact h1
  set cT : ℝ := (c₂ + c₃ + m₃_c + 1) ^ 2
  set S_bd : ℝ := Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad
  have hL_bd : |∫ x, L x ∂P| ≤ (3.2 * 10 ^ 10) * Cq * cT * S_bd := by
    have hcomm (E : ℝ) (mc : ℂ) :
        ∫ x, (mc ^ 2 * (((q1 x : ℝ) : ℂ) * (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j)).im ∂P =
          (mc ^ 2 * ∫ x, ((q1 x : ℝ) : ℂ) * (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j ∂P).im := by
      simpa only [Function.comp_def, Complex.imCLM_apply, integral_const_mul] using
        Complex.imCLM.integral_comp_comm ((hW_int E).const_mul (mc ^ 2))
    have hL_eq : ∫ x, L x ∂P = (-12 / Real.pi) *
        ((m₂ ^ 2 * ∫ x, ((q1 x : ℝ) : ℂ) * (A x - z₂ • 1)⁻¹ i j ∂P).im -
          (m₁ ^ 2 * ∫ x, ((q1 x : ℝ) : ℂ) * (A x - z₁ • 1)⁻¹ i j ∂P).im) := by
      dsimp only [L]
      rw [integral_const_mul, integral_sub (him_int E₂ m₂) (him_int E₁ m₁),
        hcomm E₂ m₂, hcomm E₁ m₁]
    have h12pi : |-12 / Real.pi| ≤ 4 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos Real.pi_pos,
        div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hE_bd (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) (mc : ℂ) (hmc : ‖mc‖ ≤ 1) :
        |(mc ^ 2 * ∫ x, ((q1 x : ℝ) : ℂ) * (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j ∂P).im| ≤
          (4 * 10 ^ 9) * Cq * cT * S_bd := by
      refine (Complex.abs_im_le_norm _).trans ?_; rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg mc])).trans
        (norm_integral_deriv_edgeCutoff_mul_green_le hN hc₂ hc₃ hB0 hB hκ0 hκ1 hη₂ hη hη₁1
          hδ₁0 hΨ0 hΨ1 hΛΨ hm₃_c hp_bad E₁ E₂ E hE₁ hE₂ hE ν hνB hmean hvar_ub hm3_ub
          hrow hSLL p hp_ne hCq1 hCq_bd)
    rw [hL_eq, abs_mul]
    have hsub := (abs_sub _ _).trans
      (add_le_add (hE_bd E₂ (by simp) m₂ hm₂_norm) (hE_bd E₁ (by simp) m₁ hm₁_norm))
    have hprod := mul_le_mul h12pi hsub (abs_nonneg _) (by norm_num)
    linarith only [hprod]
  have hcT1 : 1 ≤ cT := by dsimp only [cT]; nlinarith
  have hΨ2_le : Ψ ^ 2 ≤ S_bd := by dsimp only [S_bd]; linarith [show 0 ≤
    (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad by positivity]
  have hp_le : η₂⁻¹ ^ 3 * p_bad ≤ S_bd := by dsimp only [S_bd]; linarith [show 0 ≤
    Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ by positivity]
  have h1 : |∫ x, f3 x ∂P| ≤ |∫ x, (f3 x - L x) ∂P| + |∫ x, L x ∂P| := by
    rw [integral_sub hf3_int hL_int]
    have := abs_add_le (∫ x, f3 x ∂P - ∫ x, L x ∂P) (∫ x, L x ∂P)
    rwa [sub_add_cancel] at this
  have hha : (2 * 10 ^ 12) * Cq * Ψ ^ 2 ≤ (2 * 10 ^ 12) * Cq * cT * S_bd := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hcT1 hΨ2_le (sq_nonneg Ψ) (by positivity))
      (by positivity : 0 ≤ (2 * 10 ^ 12) * Cq)
    linarith only [this]
  have hhb : 100 * Cq * η₂⁻¹ ^ 3 * p_bad ≤ 100 * Cq * cT * S_bd := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hcT1 hp_le (by positivity) (by positivity))
      (by positivity : 0 ≤ 100 * Cq)
    linarith only [this]
  have hnn : 0 ≤ Cq * cT * S_bd := by dsimp only [cT, S_bd]; positivity
  linarith only [h1, herr_int, hL_bd, hha, hhb, hnn]

end ThirdDerivKilling

end ProbabilityTheory
