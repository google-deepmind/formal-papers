module

public import PaperLib.Probability.Concentration.LindebergComparison.Quintic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.GaussianComparison.Slepian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Slepian's Inequality and Harper's Normal Comparison Result

This module derives Slepian's comparison inequality for centered multivariate Gaussian lower
orthants and `quinticProduct` from `PaperLib.Probability.GaussianComparison.Slepian`, establishes
the one-dimensional Gaussian mixture representation for equicorrelated Gaussian lower orthants,
and deduces Harper's quantitative normal comparison upper bound for the maximum of weakly
correlated standard normal random variables.

## Main declarations

- `ProbabilityTheory.integral_quinticProduct_multivariateGaussian_le_of_cov_le`:
  smooth Gaussian covariance monotonicity for `ProbabilityTheory.quinticProduct`.
- `ProbabilityTheory.probReal_forall_le_multivariateGaussian_le`,
  `ProbabilityTheory.probReal_forall_le_multivariateGaussian_le_of_fintype`,
  `ProbabilityTheory.probReal_forall_le_hasLaw_multivariateGaussian_le`,
  `ProbabilityTheory.probReal_forall_le_hasLaw_multivariateGaussian_le_of_fintype`:
  **Slepian's inequality for lower orthants** on `Fin n` and general finite index types `ι`.
- `ProbabilityTheory.equicorrMatrix`, `ProbabilityTheory.equicorrMatrix_def`,
  `ProbabilityTheory.equicorrMatrix_apply`, `ProbabilityTheory.posSemidef_equicorrMatrix`,
  `ProbabilityTheory.probReal_forall_le_equicorrMatrix_eq`:
  the `n × n` equicorrelated matrix `(1 - ε) • I + ε • J`, its positive semidefiniteness for
  `0 ≤ ε ≤ 1`, and the Gaussian mixture identity for lower-orthant probabilities.
- `ProbabilityTheory.harper_normal_comparison_multivariateGaussian`,
  `ProbabilityTheory.harper_normal_comparison`,
  `ProbabilityTheory.harper_normal_comparison_of_fintype`:
  **Harper's Normal Comparison Result**: for `2 ≤ n`, `0 < ε`, `100 * ε ≤ δ`, `δ ≤ 1 / 100`,
  and a centered multivariate Gaussian vector `X` with unit diagonal and off-diagonal covariances
  at most `ε`,
  `P(∀ i, X i ≤ √((2 - δ) * log n)) ≤
    exp (-(1 / 12) * n ^ (δ / 20) / √(log n)) + n ^ (-(δ ^ 2 / (50 * ε)))`.

## References

* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Slepian's Inequality for Smooth Product Bumps and Lower Orthants -/

section Slepian

private lemma antitone_quinticStepScaled {η : ℝ} (hη : 0 < η) (t : ℝ) :
    Antitone (quinticStepScaled η t) := fun x y hxy ↦ by
  rw [quinticStepScaled_def, quinticStepScaled_def]
  exact monotone_quinticStep (div_le_div_of_nonneg_right (sub_le_sub_left hxy t) hη.le)

/-- **Smooth Slepian inequality for `quinticProduct`**: if `S₁, S₂` are positive semidefinite
matrices with identical diagonal entries `S₁ r r = S₂ r r` and dominated off-diagonal entries
`S₁ r q ≤ S₂ r q` (`r ≠ q`), then for every `η > 0` and threshold vector `t : Fin k → ℝ`,
`∫ x, quinticProduct η t x ∂N(0, S₁) ≤ ∫ x, quinticProduct η t x ∂N(0, S₂)`. -/
theorem integral_quinticProduct_multivariateGaussian_le_of_cov_le {k : ℕ}
    {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ r : Fin k, S₁ r r = S₂ r r) (hoff : ∀ r q : Fin k, r ≠ q → S₁ r q ≤ S₂ r q)
    {η : ℝ} (hη : 0 < η) (t : Fin k → ℝ) :
    ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S₁ ≤
      ∫ x, quinticProduct η t (fun r ↦ x r) ∂multivariateGaussian 0 S₂ := by
  simp_rw [quinticProduct_def]
  exact multivariateGaussian_integral_prod_le_of_entrywise_le hS₁ hS₂ hdiag hoff
    (fun r ↦ quinticStepScaled η (t r))
    (fun r ↦ contDiff_quinticStepScaled η (t r))
    (fun r x ↦ quinticStepScaled_nonneg η (t r) x)
    (fun r x ↦ quinticStepScaled_le_one η (t r) x)
    (fun r x ↦ (antitone_quinticStepScaled hη (t r)).deriv_nonpos)
    (fun r ↦ ⟨2 * η⁻¹, fun x ↦ abs_deriv_quinticStepScaled_le hη (t r) x⟩)
    (fun r ↦ ⟨6 * η⁻¹ ^ 2, fun x ↦ by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      exact abs_iteratedDeriv_two_quinticStepScaled_le η (t r) x⟩)

private lemma measurableSet_forall_le {ι : Type*} [Countable ι] (t : ι → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} := by
  have hset : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} =
      ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Iic (t i) := by
    ext x; simp
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (by fun_prop)

/-- **Slepian's inequality for lower orthants**: if `S₁, S₂ : Matrix (Fin n) (Fin n) ℝ` are
positive semidefinite with `∀ i, S₁ i i = S₂ i i` and `∀ i j, i ≠ j → S₁ i j ≤ S₂ i j`, then for
every threshold vector `t : Fin n → ℝ`,
`(multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
  (multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i}`. -/
theorem probReal_forall_le_multivariateGaussian_le {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i : Fin n, S₁ i i = S₂ i i) (hoff : ∀ i j : Fin n, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : Fin n → ℝ) :
    (multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i} :=
  multivariateGaussian_real_le_of_entrywise_le 0 hS₁ hS₂ hdiag
    (fun i j ↦ if hij : i = j then hij ▸ (hdiag i).le else hoff i j hij) t

/-- **Slepian's inequality for lower orthants on an arbitrary finite index type `ι`**. -/
theorem probReal_forall_le_multivariateGaussian_le_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i : ι, S₁ i i = S₂ i i) (hoff : ∀ i j : ι, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : ι → ℝ) :
    (multivariateGaussian 0 S₁).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 S₂).real {x | ∀ i, x i ≤ t i} :=
  multivariateGaussian_real_le_of_entrywise_le 0 hS₁ hS₂ hdiag
    (fun i j ↦ if hij : i = j then hij ▸ (hdiag i).le else hoff i j hij) t

private lemma probReal_forall_le_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ ι)} {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X μ P) (t : ι → ℝ) :
    P.real {ω | ∀ i, X ω i ≤ t i} = μ.real {x | ∀ i, x i ≤ t i} := by
  rw [← hX.map_eq, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_forall_le t)]
  rfl

/-- **`HasLaw` form of Slepian's inequality for lower orthants on `Fin n`**. -/
theorem probReal_forall_le_hasLaw_multivariateGaussian_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {X₁ : Ω₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Ω₂ → EuclideanSpace ℝ (Fin n)}
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 S₁) P₁)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 S₂) P₂)
    (hdiag : ∀ i : Fin n, S₁ i i = S₂ i i) (hoff : ∀ i j : Fin n, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : Fin n → ℝ) :
    P₁.real {ω | ∀ i, X₁ ω i ≤ t i} ≤ P₂.real {ω | ∀ i, X₂ ω i ≤ t i} := by
  rw [probReal_forall_le_of_hasLaw hX₁ t, probReal_forall_le_of_hasLaw hX₂ t]
  exact probReal_forall_le_multivariateGaussian_le hS₁ hS₂ hdiag hoff t

/-- **`HasLaw` form of Slepian's inequality for lower orthants on an arbitrary finite type `ι`**. -/
theorem probReal_forall_le_hasLaw_multivariateGaussian_le_of_fintype {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {X₁ : Ω₁ → EuclideanSpace ℝ ι} {X₂ : Ω₂ → EuclideanSpace ℝ ι}
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 S₁) P₁)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 S₂) P₂)
    (hdiag : ∀ i : ι, S₁ i i = S₂ i i) (hoff : ∀ i j : ι, i ≠ j → S₁ i j ≤ S₂ i j)
    (t : ι → ℝ) :
    P₁.real {ω | ∀ i, X₁ ω i ≤ t i} ≤ P₂.real {ω | ∀ i, X₂ ω i ≤ t i} := by
  rw [probReal_forall_le_of_hasLaw hX₁ t, probReal_forall_le_of_hasLaw hX₂ t]
  exact probReal_forall_le_multivariateGaussian_le_of_fintype hS₁ hS₂ hdiag hoff t
end Slepian

/-! ### 2. Equicorrelated Gaussian Matrix and Mixture Representation -/

section Equicorrelated

/-- The `n × n` equicorrelated covariance matrix with `1` on the diagonal and `ε` off the
diagonal. -/
@[expose] def equicorrMatrix (n : ℕ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ε

/-- Definitional formula for `ProbabilityTheory.equicorrMatrix`. -/
theorem equicorrMatrix_def (n : ℕ) (ε : ℝ) :
    equicorrMatrix n ε = Matrix.of fun i j ↦ if i = j then 1 else ε := rfl

/-- Entry evaluation of `ProbabilityTheory.equicorrMatrix`. -/
@[simp, grind =]
theorem equicorrMatrix_apply (n : ℕ) (ε : ℝ) (i j : Fin n) :
    equicorrMatrix n ε i j = if i = j then 1 else ε := rfl

/-- `equicorrMatrix n ε` is positive semidefinite whenever `0 ≤ ε ≤ 1`. -/
theorem posSemidef_equicorrMatrix {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (equicorrMatrix n ε).PosSemidef := by
  have hsym : (equicorrMatrix n ε).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [equicorrMatrix_apply, h, eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  have hquad : star x ⬝ᵥ (equicorrMatrix n ε).mulVec x =
      (1 - ε) * (∑ i : Fin n, x i ^ 2) + ε * (∑ i : Fin n, x i) ^ 2 := by
    have hdecomp : equicorrMatrix n ε =
        (1 - ε) • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
      ext i j
      by_cases h : i = j <;> simp [equicorrMatrix_apply, h]
    have hof : Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ x = fun _ ↦ ∑ j : Fin n, x j := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hof, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [star_trivial, dotProduct, sq, ← Finset.sum_mul]
  rw [hquad]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hε0 (sq_nonneg _))

/-- **Gaussian mixture formula for equicorrelated lower orthants**: for `0 ≤ ε < 1` and `u : ℝ`,
`(multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} =
  ∫ g, (cdf (gaussianReal 0 1) ((u - √ε * g) / √(1 - ε))) ^ n ∂gaussianReal 0 1`. -/
theorem probReal_forall_le_equicorrMatrix_eq (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u : ℝ) :
    (multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} =
      ∫ g, (cdf (gaussianReal 0 1) ((u - Real.sqrt ε * g) / Real.sqrt (1 - ε))) ^ n
        ∂gaussianReal 0 1 := by
  let L : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (Real.sqrt ε) (fun k ↦ if i = k then Real.sqrt (1 - ε) else 0) j
  have hLLt :
      L * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * L.transpose = equicorrMatrix n ε := by
    rw [Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [L, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      equicorrMatrix_apply]
    have hsq1 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
    have hsq2 : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε :=
      Real.mul_self_sqrt (sub_nonneg.mpr hε1.le)
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp [hsq1, hsq2]
      · intro k _ hki
        rw [ite_eq_right hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij, Finset.sum_eq_zero, add_zero, hsq1]
      intro k _
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_right (Ne.symm hij), mul_zero]
      · rw [ite_eq_right hik, zero_mul]
  let ν₀ : Measure ℝ := gaussianReal 0 1
  let νₙ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let ν : Measure (ℝ × (Fin n → ℝ)) := ν₀.prod νₙ
  let ψ : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦
    WithLp.toLp 2 fun i ↦ Real.sqrt ε * p.1 + Real.sqrt (1 - ε) * p.2 i
  have hψ_meas : Measurable ψ := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_const.mul measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hlaw : ν.map ψ = multivariateGaussian 0 (equicorrMatrix n ε) := by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + 1)))
      Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero, hLLt] at haff
    rw [← haff, multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
    have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
        ν.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm := by
      have hsym := hmp.symm.map_eq
      simpa [ν, ν₀, νₙ] using hsym.symm
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    ext i
    simp only [Function.comp_apply, ψ]
    have hLapply : (L.toEuclideanLin
        (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))).ofLp
        i = (L.mulVec ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p)) i := by
      have h := Matrix.ofLp_toLpLin (p := 2) (q := 2) L
        (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))
      exact congrFun h i
    rw [hLapply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ]
    have h0 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) 0 = p.1 := by
      simp [MeasurableEquiv.piFinSuccAbove]
    have hs (k : Fin n) :
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) k.succ = p.2 k := by
      simp [MeasurableEquiv.piFinSuccAbove]
    rw [h0]
    simp_rw [hs]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [ite_eq_right hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let S : Set (ℝ × (Fin n → ℝ)) := ψ ⁻¹' {x | ∀ i, x i ≤ u}
  have hS_meas : MeasurableSet S := (measurableSet_forall_le (fun _ ↦ u)).preimage hψ_meas
  have hprob_eq : (multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} =
      ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂ν := by
    rw [← hlaw, Measure.real, Measure.map_apply hψ_meas (measurableSet_forall_le (fun _ ↦ u)),
      ← Measure.real, integral_indicator_const _ hS_meas]
    simp [S]
  rw [hprob_eq, integral_prod _ ((integrable_const (1 : ℝ)).indicator hS_meas)]
  refine integral_congr_ae (ae_of_all _ fun g₀ ↦ ?_)
  dsimp only
  have hpos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (sub_pos.mpr hε1)
  let c : ℝ := (u - Real.sqrt ε * g₀) / Real.sqrt (1 - ε)
  have hslice : (fun g : Fin n → ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (g₀, g)) =
      (Set.univ.pi fun _ : Fin n ↦ Iic c).indicator (fun _ ↦ (1 : ℝ)) := by
    funext g
    have hiff : (g₀, g) ∈ S ↔ g ∈ Set.univ.pi (fun _ : Fin n ↦ Iic c) := by
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, ψ, Set.mem_univ_pi, Set.mem_Iic, c]
      refine forall_congr' fun i ↦ ?_
      rw [le_div_iff₀ hpos]
      constructor <;> intro h <;> linarith
    by_cases hg : (g₀, g) ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hiff.mp hg)]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hiff.mpr hg)]
  rw [hslice]
  have hpi_meas : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Iic c) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [integral_indicator_const _ hpi_meas, smul_eq_mul, mul_one, Measure.real,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← Measure.real, ← cdf_eq_real]

end Equicorrelated

/-! ### 3. Harper's Normal Comparison Result -/

section HarperNormalComparison

private lemma one_sub_pow_le_exp_neg_mul {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    (1 - a) ^ n ≤ Real.exp (-(n : ℝ) * a) := by
  have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  calc
    (1 - a) ^ n ≤ (Real.exp (-a)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr ha1) h1 n
    _ = Real.exp (-(n : ℝ) * a) := by
      rw [← exp_natCast_mul]
      congr 1
      ring

private lemma harper_cutoff_tail_lower {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100) :
    (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt (Real.log n) ≤
      gaussianQ ((Real.sqrt ((2 - δ) * Real.log n) +
        (δ / (5 * Real.sqrt ε)) * Real.sqrt ε * Real.sqrt (Real.log n)) / Real.sqrt (1 - ε)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hε_lt_one : ε < 1 := by linarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  have hsqε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  set L : ℝ := Real.log n
  set A : ℝ := (Real.sqrt (2 - δ) + δ / 5) / Real.sqrt (1 - ε)
  set x : ℝ := A * Real.sqrt L
  have hx_eq :
      (Real.sqrt ((2 - δ) * L) +
        (δ / (5 * Real.sqrt ε)) * Real.sqrt ε * Real.sqrt L) / Real.sqrt (1 - ε) = x := by
    have hsqrt_mul : Real.sqrt ((2 - δ) * L) = Real.sqrt (2 - δ) * Real.sqrt L :=
      Real.sqrt_mul (by linarith) L
    have hcancel : (δ / (5 * Real.sqrt ε)) * Real.sqrt ε = δ / 5 := by
      field_simp [hsqε_ne]
    rw [hsqrt_mul, hcancel]
    dsimp only [x, A]
    ring
  rw [hx_eq]
  have hA_lo : (1 : ℝ) ≤ A := by
    dsimp only [A]
    rw [one_le_div (Real.sqrt_pos.mpr h1mε_pos)]
    have h1 : Real.sqrt (1 - ε) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ Real.sqrt (2 - δ) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]
      linarith
    linarith
  have hA_hi : A ≤ 3 / 2 := by
    dsimp only [A]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1mε_pos)]
    have h2mδ : Real.sqrt (2 - δ) ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have h1mε : (99 / 100 : ℝ) ≤ Real.sqrt (1 - ε) := by
      rw [Real.le_sqrt (by norm_num) h1mε_pos.le]
      linarith
    linarith
  have hA_sq : A ^ 2 ≤ 2 - δ / 10 := by
    have hnum_sq : (Real.sqrt (2 - δ) + δ / 5) ^ 2 ≤ 2 - 2 / 5 * δ := by
      have hsq : Real.sqrt (2 - δ) ^ 2 = 2 - δ := Real.sq_sqrt (by linarith)
      have hrt : Real.sqrt (2 - δ) ≤ 142 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      nlinarith [hδ, hε, hεδ]
    dsimp only [A]
    rw [div_pow, Real.sq_sqrt h1mε_pos.le, div_le_iff₀ h1mε_pos]
    nlinarith [hδ, hε, hεδ]
  have hlog2 : (69 / 100 : ℝ) < L := by
    have h2 := Real.log_two_gt_d9
    have hle : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn2
    linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hlog_pos
  have hmills : 2 / (9 * Real.sqrt L) ≤ millsRatio x := by
    have hgordon : x / (x ^ 2 + 1) < millsRatio x := div_add_one_lt_millsRatio x
    have hstep : 2 / (9 * Real.sqrt L) ≤ x / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : x ^ 2 = A ^ 2 * L := by
        dsimp only [x]
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      have hpoly : 2 * A ^ 2 + 2 / L ≤ 9 * A := by
        have hinv : 2 / L < 3 := by
          rw [div_lt_iff₀ hlog_pos]
          linarith
        nlinarith [hA_lo, hA_hi]
      have hmul : 2 * (A ^ 2 * L + 1) ≤ 9 * A * L := by
        have h := mul_le_mul_of_nonneg_right hpoly hlog_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne'] at h
        linarith
      have hlhs : x * (9 * Real.sqrt L) = 9 * A * L := by
        dsimp only [x]
        rw [show A * Real.sqrt L * (9 * Real.sqrt L) = 9 * A * (Real.sqrt L * Real.sqrt L) by ring,
          Real.mul_self_sqrt hlog_pos.le]
      linarith
    exact hstep.trans hgordon.le
  have hpdf_lb : (3 / 8 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) ≤ gaussianPDFReal 0 1 x := by
    have hinv_pi : (3 / 8 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
        Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    have hexp_ge : (n : ℝ) ^ (δ / 20 - 1) ≤ Real.exp (-(x ^ 2 / 2)) := by
      have hn_pos : (0 : ℝ) < n := by linarith
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hsq : x ^ 2 = A ^ 2 * L := by
        dsimp only [x]
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      rw [hsq]
      nlinarith [hA_sq, hlog_pos]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_mul hinv_pi hexp_ge (Real.rpow_nonneg (by linarith) _) (by positivity)
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  have hprod : (2 / (9 * Real.sqrt L)) * ((3 / 8 : ℝ) * (n : ℝ) ^ (δ / 20 - 1)) ≤
      millsRatio x * gaussianPDFReal 0 1 x :=
    mul_le_mul hmills hpdf_lb (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (millsRatio_nonneg x)
  have hsimp : (2 / (9 * Real.sqrt L)) * ((3 / 8 : ℝ) * (n : ℝ) ^ (δ / 20 - 1)) =
      (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt L := by
    ring
  linarith

/-- **Harper's Normal Comparison Result (measure form)**: let `2 ≤ n`, `0 < ε`, `100 * ε ≤ δ`,
`δ ≤ 1 / 100`, and let `S : Matrix (Fin n) (Fin n) ℝ` be positive semidefinite with unit diagonal
`S i i = 1` and off-diagonal entries `S i j ≤ ε` (`i ≠ j`). Then
`(multivariateGaussian 0 S).real {x | ∀ i, x i ≤ √((2 - δ) * log n)} ≤
  exp (-(1 / 12) * n ^ (δ / 20) / √(log n)) + n ^ (-(δ ^ 2 / (50 * ε)))`. -/
theorem harper_normal_comparison_multivariateGaussian {n : ℕ} (hn : 2 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin n, S i i = 1) (hoff : ∀ i j : Fin n, i ≠ j → S i j ≤ ε) :
    (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ Real.sqrt ((2 - δ) * Real.log n)} ≤
      Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) +
        (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hε_lt_one : ε < 1 := by linarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  let u : ℝ := Real.sqrt ((2 - δ) * Real.log n)
  let c : ℝ := (δ / (5 * Real.sqrt ε)) * Real.sqrt (Real.log n)
  have hδ_pos : 0 < δ := by linarith
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  -- Step 1: Slepian comparison against the equicorrelated covariance matrix `equicorrMatrix n ε`.
  have hslepian :
      (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ u} ≤
        (multivariateGaussian 0 (equicorrMatrix n ε)).real {x | ∀ i, x i ≤ u} := by
    refine probReal_forall_le_multivariateGaussian_le hS
      (posSemidef_equicorrMatrix hε.le hε_lt_one.le) ?_ ?_ (fun _ ↦ u)
    · intro i
      simp [hdiag i]
    · intro i j hij
      simp [hij, hoff i j hij]
  -- Step 2: Equicorrelated mixture formula and split at `g ≥ -c` vs `g < -c`.
  rw [probReal_forall_le_equicorrMatrix_eq n hε.le hε_lt_one u] at hslepian
  let f : ℝ → ℝ := fun g ↦ (cdf (gaussianReal 0 1) ((u - Real.sqrt ε * g) / Real.sqrt (1 - ε))) ^ n
  let a : ℝ := gaussianQ ((u + Real.sqrt ε * c) / Real.sqrt (1 - ε))
  have hf_bound (g : ℝ) :
      f g ≤ Real.exp (-(n : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g := by
    by_cases hg : g < -c
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hg)]
      have hf1 : f g ≤ 1 := by
        dsimp only [f]
        exact pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
      linarith [Real.exp_pos (-(n : ℝ) * a)]
    · push Not at hg
      rw [Set.indicator_of_notMem (by simp [not_lt.mpr hg]), add_zero]
      have harg : (u - Real.sqrt ε * g) / Real.sqrt (1 - ε) ≤
          (u + Real.sqrt ε * c) / Real.sqrt (1 - ε) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        nlinarith [Real.sqrt_nonneg ε]
      have hcdf : cdf (gaussianReal 0 1) ((u - Real.sqrt ε * g) / Real.sqrt (1 - ε)) ≤ 1 - a := by
        have hmono := monotone_cdf (gaussianReal 0 1) harg
        have hq : a = 1 - cdf (gaussianReal 0 1) ((u + Real.sqrt ε * c) / Real.sqrt (1 - ε)) :=
          gaussianQ_eq_one_sub_cdf _
        linarith
      calc
        f g ≤ (1 - a) ^ n := pow_le_pow_left₀ (cdf_nonneg _ _) hcdf n
        _ ≤ Real.exp (-(n : ℝ) * a) :=
          one_sub_pow_le_exp_neg_mul (gaussianQ_lt_one _).le n
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun g ↦ ?_)
    · have hmeas : Measurable f :=
        (((monotone_cdf (gaussianReal 0 1)).measurable.comp
          ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _)).pow_const n)
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cdf_nonneg _ _) _)]
      exact pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
  have hrhs_int : Integrable
      (fun g ↦ Real.exp (-(n : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g)
      (gaussianReal 0 1) :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hint_le :
      ∫ g, f g ∂gaussianReal 0 1 ≤
        Real.exp (-(n : ℝ) * a) + (gaussianReal 0 1).real (Set.Iio (-c)) := by
    calc
      ∫ g, f g ∂gaussianReal 0 1
          ≤ ∫ g, (Real.exp (-(n : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g)
              ∂gaussianReal 0 1 := integral_mono hf_int hrhs_int hf_bound
      _ = (∫ _, Real.exp (-(n : ℝ) * a) ∂gaussianReal 0 1) +
            ∫ g, (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g ∂gaussianReal 0 1 :=
          integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
      _ = Real.exp (-(n : ℝ) * a) + (gaussianReal 0 1).real (Set.Iio (-c)) := by
          simp [integral_indicator_const _ measurableSet_Iio]
  -- Step 3: Bound the first term via `harper_cutoff_tail_lower`.
  have hterm1 :
      Real.exp (-(n : ℝ) * a) ≤
        Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) := by
    refine Real.exp_le_exp.mpr ?_
    have ha_lb : (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt (Real.log n) ≤ a := by
      have h := harper_cutoff_tail_lower hn hε hεδ hδ
      simpa [a, u, c, mul_assoc, mul_comm, mul_left_comm] using h
    have hmul := mul_le_mul_of_nonneg_left ha_lb hn_pos.le
    have hpow : (n : ℝ) * (n : ℝ) ^ (δ / 20 - 1) = (n : ℝ) ^ (δ / 20) := by
      calc
        (n : ℝ) * (n : ℝ) ^ (δ / 20 - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (δ / 20 - 1)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (δ / 20) := by ring_nf
    have hrew : (n : ℝ) * ((1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20 - 1) / Real.sqrt (Real.log n)) =
        (1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n) := by
      rw [mul_div_assoc', ← mul_assoc, mul_comm (n : ℝ) (1 / 12 : ℝ), mul_assoc, hpow]
    have hneg : -(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n) =
        -((1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) := by ring
    linarith
  -- Step 4: Bound the second term via Chernoff's Gaussian tail bound.
  have hterm2 :
      (gaussianReal 0 1).real (Set.Iio (-c)) ≤ (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
    have hle_iic :
        (gaussianReal 0 1).real (Set.Iio (-c)) ≤ (gaussianReal 0 1).real (Set.Iic (-c)) :=
      measureReal_mono Set.Iio_subset_Iic_self
    have hiic_eq : (gaussianReal 0 1).real (Set.Iic (-c)) = gaussianQ c := by
      rw [← cdf_eq_real, ← gaussianQ_eq_cdf_neg]
    have hchern : gaussianQ c ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) :=
      gaussianQ_le_half_mul_exp_neg_sq_div_two hc_nonneg
    have hcsq : -c ^ 2 / 2 = -(δ ^ 2 / (50 * ε)) * Real.log n := by
      dsimp only [c]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hlog_pos.le]
      field_simp [hε.ne']
      ring
    have hexp_eq : Real.exp (-c ^ 2 / 2) = (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
      rw [hcsq, Real.rpow_def_of_pos hn_pos, mul_comm]
    have hexp_pos : 0 < Real.exp (-c ^ 2 / 2) := Real.exp_pos _
    linarith
  exact hslepian.trans (hint_le.trans (add_le_add hterm1 hterm2))

/-- **Harper's Normal Comparison Result (`HasLaw` form on `Fin n`)**:
if `2 ≤ n`, `0 < ε`, `100 * ε ≤ δ`, `δ ≤ 1 / 100`, `S` is PSD with unit diagonal and
off-diagonal entries `≤ ε`, and `HasLaw X (multivariateGaussian 0 S) P`, then
`P.real {ω | ∀ i, X ω i ≤ √((2 - δ) * log n)} ≤
  exp (-(1 / 12) * n ^ (δ / 20) / √(log n)) + n ^ (-(δ ^ 2 / (50 * ε)))`. -/
theorem harper_normal_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin n, S i i = 1) (hoff : ∀ i j : Fin n, i ≠ j → S i j ≤ ε)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P.real {ω | ∀ i : Fin n, X ω i ≤ Real.sqrt ((2 - δ) * Real.log n)} ≤
      Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) +
        (n : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
  rw [probReal_forall_le_of_hasLaw hX (fun _ ↦ Real.sqrt ((2 - δ) * Real.log n))]
  exact harper_normal_comparison_multivariateGaussian hn hε hεδ hδ hS hdiag hoff

/-- **Harper's Normal Comparison Result (`HasLaw` form on an arbitrary finite index type `ι`)**. -/
theorem harper_normal_comparison_of_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} (hcard : 2 ≤ Fintype.card ι)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : ι, S i i = 1) (hoff : ∀ i j : ι, i ≠ j → S i j ≤ ε)
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P.real {ω | ∀ i : ι, X ω i ≤ Real.sqrt ((2 - δ) * Real.log (Fintype.card ι))} ≤
      Real.exp (-(1 / 12 : ℝ) * (Fintype.card ι : ℝ) ^ (δ / 20) /
          Real.sqrt (Real.log (Fintype.card ι))) +
        (Fintype.card ι : ℝ) ^ (-(δ ^ 2 / (50 * ε))) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
  have hf_meas : Measurable f := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    exact Measurable.of_eval fun k ↦ by fun_prop
  have hY : HasLaw (f ∘ X) (multivariateGaussian 0 (S.submatrix e e)) P := by
    refine ⟨hf_meas.aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hcomp : P.map (f ∘ X) = (P.map X).map f :=
      (AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX.aemeasurable).symm
    have h0 : (WithLp.toLp 2 fun _ : Fin (Fintype.card ι) ↦ (0 : ℝ)) = 0 := by ext k; simp
    rw [hcomp, hX.map_eq]
    simpa only [f, PiLp.zero_apply, h0] using
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS e
  have hset : {ω | ∀ i : ι, X ω i ≤ Real.sqrt ((2 - δ) * Real.log (Fintype.card ι))} =
      {ω | ∀ k : Fin (Fintype.card ι), (f ∘ X) ω k ≤
        Real.sqrt ((2 - δ) * Real.log (Fintype.card ι))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply, f, WithLp.ofLp_toLp]
    exact ⟨fun h k ↦ h (e k), fun h i ↦ by simpa [e.apply_symm_apply] using h (e.symm i)⟩
  rw [hset]
  exact harper_normal_comparison hcard hε hεδ hδ (hS.submatrix e)
    (fun k ↦ hdiag (e k)) (fun k₁ k₂ hk ↦ hoff (e k₁) (e k₂) (e.injective.ne hk)) hY

/-- Concrete non-vacuity witness on `Fin 2` (`ε = 1 / 20000`, `δ = 1 / 100`, equicorrelated
covariance `equicorrMatrix 2 (1 / 20000)`), verifying that all hypotheses of
`harper_normal_comparison` are jointly inhabited on a genuine correlated bivariate Gaussian. -/
private theorem harper_normal_comparison_fin_two_witness :
    (multivariateGaussian 0 (equicorrMatrix 2 (1 / 20000))).real
        {x | ∀ i : Fin 2, x i ≤ Real.sqrt ((2 - (1 / 100 : ℝ)) * Real.log 2)} ≤
      Real.exp (-(1 / 12 : ℝ) * (2 : ℝ) ^ ((1 / 100 : ℝ) / 20) / Real.sqrt (Real.log 2)) +
        (2 : ℝ) ^ (-((1 / 100 : ℝ) ^ 2 / (50 * (1 / 20000)))) := by
  have hX : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (equicorrMatrix 2 (1 / 20000)))
      (multivariateGaussian 0 (equicorrMatrix 2 (1 / 20000))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa using harper_normal_comparison (n := 2) (by decide)
    (ε := 1 / 20000) (δ := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
    (posSemidef_equicorrMatrix (by norm_num) (by norm_num))
    (fun i ↦ by simp) (fun i j hij ↦ by simp [hij]) hX

end HarperNormalComparison

end ProbabilityTheory

end
