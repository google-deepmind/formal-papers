module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.Marginal

/-!
# Extreme-Eigenvalue Tail Bounds for Standard Real Wishart Matrices

Under standard Lean axioms, sharp non-asymptotic upper- and lower-tail bounds for the smallest,
largest, and intermediate ascending eigenvalues of standard real nonsingular Wishart matrices
(`TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) 1`), together with scaling-congruence
and `wishartMaxEigenvalue` API:

1. **`wishartMaxEigenvalue` and scaling API**: defines `ProbabilityTheory.wishartMaxEigenvalue`
   via Mathlib's decreasing spectral enumeration `Matrix.IsHermitian.eigenvalues₀` at index `0`
   in positive dimension (and `0` in dimension `0`), proves continuity, Borel measurability,
   Rayleigh-quotient characterization, identification with the Euclidean operator norm on positive
   semidefinite matrices, and positive-scalar homogeneity of both `wishartMaxEigenvalue` and
   `TauCeti.Probability.wishartMinEigenvalue`.
2. **Edelman smallest-eigenvalue upper and lower tails**: for all `d ≥ 1`,
   * `P(λ_min(W) ≤ x / d) ≤ e √x` for all `x ≥ 0`
     (`measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure_le`);
   * `(1 / 8) √x ≤ P(λ_min(W) < x / d)` for `0 < x ≤ 1` and
     `(1 / 8) √x ≤ P(λ_min(W) ≤ x / d)` for `0 ≤ x ≤ 1`
     (`le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure`,
     `le_measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure`), proved from the exact
     Householder–stereographic marginal formula via a Bernoulli determinant lower bound and the
     `m`-dimensional Wishart inverse-trace expectation.
3. **Vershynin largest-eigenvalue upper tail**: for all `d ≥ 1` and all `t : ℝ`,
   `P(λ_max(W) ≥ 9 d (1 + t)) ≤ 2 exp(-d t)`
   (`measureReal_wishartMaxEigenvalue_ge_nonsingularWishartMeasure_le`).
4. **Cauchy-interlacing intermediate-eigenvalue lower tail**: for all `d ≥ 1`, `j : Fin d`, and
   `α > 0`, `P(λ_{j↑}(W) < α² (j + 1)² / d) ≤ (e α) ^ (j + 1)`
   (`measureReal_eigenvaluesInc_lt_nonsingularWishartMeasure_le`), obtained by marginalizing onto
   a principal `(d - j) × (d - j)` submatrix and applying Cauchy interlacing.
5. **Scale congruence and `d = 1` witness**: pushing `nonsingularWishartMeasure n 1` forward by
   `c • ·` (`c > 0`) gives `nonsingularWishartMeasure n (c • 1)`
   (`map_smul_nonsingularWishartMeasure`), and `exists_wishartExtremeEigenvalues_witness_finOne`
   verifies joint non-vacuity at `d = 1`, `x = 1 / 4`, `t = 1`.

## Main declarations

* `ProbabilityTheory.wishartMaxEigenvalue`, `ProbabilityTheory.wishartMaxEigenvalue_zero`,
  `ProbabilityTheory.wishartMaxEigenvalue_succ`, `ProbabilityTheory.wishartMaxEigenvalue_finOne`,
  `ProbabilityTheory.continuous_wishartMaxEigenvalue`,
  `ProbabilityTheory.measurable_wishartMaxEigenvalue`,
  `ProbabilityTheory.eigenvalues₀_le_wishartMaxEigenvalue`,
  `ProbabilityTheory.eigenvaluesInc_le_wishartMaxEigenvalue`,
  `ProbabilityTheory.wishartMinEigenvalue_le_wishartMaxEigenvalue`,
  `ProbabilityTheory.dotProduct_mulVec_le_wishartMaxEigenvalue`,
  `ProbabilityTheory.wishartMaxEigenvalue_le_iff`,
  `ProbabilityTheory.wishartMaxEigenvalue_posSemidef_eq_opNorm`,
  `ProbabilityTheory.wishartMaxEigenvalue_smul`,
  `ProbabilityTheory.wishartMinEigenvalue_smul`.
* `ProbabilityTheory.measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure_le`,
  `ProbabilityTheory.le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure`,
  `ProbabilityTheory.le_measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure`.
* `ProbabilityTheory.measureReal_wishartMaxEigenvalue_ge_nonsingularWishartMeasure_le`.
* `ProbabilityTheory.measureReal_eigenvaluesInc_lt_nonsingularWishartMeasure_le`.
* `ProbabilityTheory.map_smul_nonsingularWishartMeasure`,
  `ProbabilityTheory.nonsingularWishartMeasure_smul_one`,
  `ProbabilityTheory.exists_wishartExtremeEigenvalues_witness_finOne`.

## References

* Shi Jie Yu, *Lower bounds for trace estimation via Block Krylov and other methods*,
  arXiv:2506.22701 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Real Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

/-! ### 1. Largest eigenvalue of a real symmetric matrix and scaling identities -/

section MaxEigenvalue

/-- The **largest real eigenvalue** of a real symmetric `k × k` matrix, defined via Mathlib's
decreasing spectral enumeration `Matrix.IsHermitian.eigenvalues₀` at index `0` for `k = m + 1`
and `0` for `k = 0`. -/
def wishartMaxEigenvalue {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 =>
      (selfAdjoint.isHermitian_coe W).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm ⟨0, Nat.succ_pos m⟩)

/-- In dimension zero `wishartMaxEigenvalue` vanishes. -/
@[simp]
theorem wishartMaxEigenvalue_zero
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ)) :
    wishartMaxEigenvalue W = 0 := (rfl)

/-- Definitional unfolding of `ProbabilityTheory.wishartMaxEigenvalue` in positive dimension. -/
theorem wishartMaxEigenvalue_succ {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    wishartMaxEigenvalue W =
      (selfAdjoint.isHermitian_coe W).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm ⟨0, Nat.succ_pos m⟩) := (rfl)

/-- `wishartMaxEigenvalue` is continuous on the symmetric subspace. -/
@[fun_prop]
theorem continuous_wishartMaxEigenvalue (k : ℕ) : Continuous (wishartMaxEigenvalue (k := k)) := by
  cases k with
  | zero => exact continuous_const
  | succ m =>
      exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
        (continuous_subtypeVal.subtype_mk fun W ↦ selfAdjoint.isHermitian_coe W))

/-- `wishartMaxEigenvalue` is Borel measurable on the symmetric subspace. -/
@[fun_prop]
theorem measurable_wishartMaxEigenvalue (k : ℕ) : Measurable (wishartMaxEigenvalue (k := k)) :=
  (continuous_wishartMaxEigenvalue k).measurable

/-- In positive dimension, every decreasingly ordered eigenvalue of `W` is at most
`wishartMaxEigenvalue W`. -/
theorem eigenvalues₀_le_wishartMaxEigenvalue {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    (selfAdjoint.isHermitian_coe W).eigenvalues₀ i ≤ wishartMaxEigenvalue W := by
  rw [wishartMaxEigenvalue_succ]
  exact (selfAdjoint.isHermitian_coe W).eigenvalues₀_antitone (Fin.zero_le _)

/-- In positive dimension, every increasingly ordered eigenvalue of `W` is at most
`wishartMaxEigenvalue W`. -/
theorem eigenvaluesInc_le_wishartMaxEigenvalue {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    (selfAdjoint.isHermitian_coe W).eigenvaluesInc i ≤ wishartMaxEigenvalue W := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  exact eigenvalues₀_le_wishartMaxEigenvalue W i.rev

/-- For every dimension `k`, `wishartMinEigenvalue W ≤ wishartMaxEigenvalue W`. -/
theorem wishartMinEigenvalue_le_wishartMaxEigenvalue {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
    TauCeti.Probability.wishartMinEigenvalue W ≤ wishartMaxEigenvalue W := by
  cases k with
  | zero => simp
  | succ m =>
      rw [TauCeti.Probability.wishartMinEigenvalue_succ]
      exact eigenvalues₀_le_wishartMaxEigenvalue W _

/-- Every Rayleigh quotient numerator `x ⬝ᵥ W *ᵥ x` is bounded above by
`wishartMaxEigenvalue W * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_wishartMaxEigenvalue {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (x : Fin (m + 1) → ℝ) :
    dotProduct x ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x) ≤
      wishartMaxEigenvalue W * dotProduct x x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [wishartMaxEigenvalue_succ, ← Matrix.rayleighQuotient_le_iff hx]
    have hlast := (selfAdjoint.isHermitian_coe W).rayleighQuotient_le_eigenvaluesInc_last hx
    rw [Matrix.IsHermitian.eigenvaluesInc_def] at hlast
    refine hlast.trans_eq (congrArg (selfAdjoint.isHermitian_coe W).eigenvalues₀ ?_)
    ext
    simp [Fintype.card_fin]

/-- Attainment of `wishartMaxEigenvalue W` by a Euclidean unit eigenvector. -/
private lemma exists_unit_eigenvector_wishartMaxEigenvalue {m : ℕ}
    (W : Sym (m + 1)) :
    ∃ v : Fin (m + 1) → ℝ, dotProduct v v = 1 ∧
      (W : Mat (m + 1)) *ᵥ v = wishartMaxEigenvalue W • v := by
  let hH := selfAdjoint.isHermitian_coe W
  let j : Fin (m + 1) := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    (Fin.cast (Fintype.card_fin (m + 1)).symm ⟨0, Nat.succ_pos m⟩)
  refine ⟨⇑(hH.eigenvectorBasis j), ?_, ?_⟩
  · rw [show dotProduct ⇑(hH.eigenvectorBasis j) ⇑(hH.eigenvectorBasis j) =
        ∑ i, (hH.eigenvectorBasis j i) ^ 2 by simp [dotProduct, sq],
      ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 j, one_pow]
  · rw [hH.mulVec_eigenvectorBasis j, wishartMaxEigenvalue_succ]
    congr 1; exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH _

/-- Variational characterization: `wishartMaxEigenvalue W` is the least real upper bound on the
Rayleigh quotient of `W`. -/
theorem wishartMaxEigenvalue_le_iff {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (c : ℝ) :
    wishartMaxEigenvalue W ≤ c ↔
      ∀ x : Fin (m + 1) → ℝ,
        dotProduct x ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x) ≤ c * dotProduct x x := by
  refine ⟨fun hc x ↦ (dotProduct_mulVec_le_wishartMaxEigenvalue W x).trans
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))),
    fun h ↦ ?_⟩
  obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_wishartMaxEigenvalue W
  have hv := h v
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hv

/-- In dimension one, `wishartMaxEigenvalue W` is the single entry `W 0 0`. -/
@[simp]
theorem wishartMaxEigenvalue_finOne
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :
    wishartMaxEigenvalue W = (W : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have hle := wishartMinEigenvalue_le_wishartMaxEigenvalue W
  rw [TauCeti.Probability.wishartMinEigenvalue_finOne] at hle
  have h0 : wishartMaxEigenvalue W ≤ (W : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    rw [wishartMaxEigenvalue_le_iff]
    intro x
    have hdot : dotProduct x ((W : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) =
        (W : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * dotProduct x x := by
      simp [dotProduct, Matrix.mulVec]
      ring
    exact hdot.le
  exact le_antisymm h0 hle

/-- On a positive semidefinite matrix, `wishartMaxEigenvalue W` equals the Euclidean operator norm
`‖(W : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖`. -/
theorem wishartMaxEigenvalue_posSemidef_eq_opNorm {k : ℕ}
    {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)}
    (hW : (W : Matrix (Fin k) (Fin k) ℝ).PosSemidef) :
    wishartMaxEigenvalue W =
      ‖(W : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ := by
  cases k with
  | zero =>
      rw [wishartMaxEigenvalue_zero]
      symm
      rw [norm_eq_zero]
      ext v i
      exact Fin.elim0 i
  | succ m =>
      rw [wishartMaxEigenvalue_succ]
      open scoped Matrix.Norms.L2Operator in
      have hop := hW.l2_opNorm_eq_eigenvalues₀_zero
      change ‖(W : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap‖ =
        hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ at hop
      rw [hop]
      rfl

/-- Positive (nonnegative) scalar homogeneity of `wishartMaxEigenvalue`: for `0 ≤ c`,
`wishartMaxEigenvalue (c • W) = c * wishartMaxEigenvalue W`. -/
theorem wishartMaxEigenvalue_smul {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
    wishartMaxEigenvalue (c • W) = c * wishartMaxEigenvalue W := by
  cases k with
  | zero => simp
  | succ m =>
      rw [wishartMaxEigenvalue_succ, wishartMaxEigenvalue_succ]
      exact Matrix.eigenvalues₀_smul_of_nonneg (selfAdjoint.isHermitian_coe W) hc _

/-- Positive (nonnegative) scalar homogeneity of `TauCeti.Probability.wishartMinEigenvalue`:
for `0 ≤ c`, `wishartMinEigenvalue (c • W) = c * wishartMinEigenvalue W`. -/
theorem wishartMinEigenvalue_smul {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
    TauCeti.Probability.wishartMinEigenvalue (c • W) =
      c * TauCeti.Probability.wishartMinEigenvalue W := by
  cases k with
  | zero => simp
  | succ m =>
      rw [TauCeti.Probability.wishartMinEigenvalue_succ,
        TauCeti.Probability.wishartMinEigenvalue_succ]
      exact Matrix.eigenvalues₀_smul_of_nonneg (selfAdjoint.isHermitian_coe W) hc _

end MaxEigenvalue

/-! ### 2. Edelman smallest-eigenvalue upper and lower tails -/

section EdelmanSmallestEigenvalue

/-- **Edelman smallest-eigenvalue upper tail for standard Wishart matrices.**
For all `d ≥ 1` and `x ≥ 0`,
`P(λ_min(W) ≤ x / d) ≤ e * √x` under `nonsingularWishartMeasure d 1`. -/
theorem measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure_le
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
        {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / (d : ℝ)} ≤
      Real.exp 1 * Real.sqrt x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set μ := TauCeti.Probability.nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ))
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  have hcast : (((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + (0 : ℕ) := by ring
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by linarith)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hzero : μ {W | TauCeti.Probability.wishartMinEigenvalue W ≤ 0 / ((m + 1 : ℕ) : ℝ)} =
        0 := by
      rw [zero_div, show {W : Sym (m + 1) | TauCeti.Probability.wishartMinEigenvalue W ≤ 0} =
        {W : Sym (m + 1) | ¬ 0 < TauCeti.Probability.wishartMinEigenvalue W} by
          ext W; simp [not_lt], ← ae_iff]
      filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure
        (((m + 1 : ℕ) : ℝ)) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)] with W hW
      exact TauCeti.Probability.wishartMinEigenvalue_pos hW
    rw [Measure.real, hzero, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero]
  · let ε : ℕ → ℝ := fun n ↦ x / ((m + 1 : ℕ) : ℝ) + 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
    let S : ℕ → Set (Sym (m + 1)) :=
      fun n ↦ {W | TauCeti.Probability.wishartMinEigenvalue W < ε n}
    let A : Set (Sym (m + 1)) :=
      {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / ((m + 1 : ℕ) : ℝ)}
    have hA_eq : A = ⋂ n : ℕ, S n := by
      ext W
      simp only [A, S, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hW n
        exact hW.trans_lt (lt_add_of_pos_right _ (by positivity))
      · intro hW
        have ht0 : Tendsto (fun n : ℕ ↦ x / ((m + 1 : ℕ) : ℝ) + 1 / ((n : ℝ) + 1)) atTop
            (𝓝 (x / ((m + 1 : ℕ) : ℝ) + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        have ht : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (x / ((m + 1 : ℕ) : ℝ))) := by
          simpa [ε, add_zero] using ht0
        exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ (hW n).le)
    have hS_meas : ∀ n : ℕ, NullMeasurableSet (S n) μ := fun n ↦
      (measurableSet_lt (TauCeti.Probability.measurable_wishartMinEigenvalue (m + 1))
        measurable_const).nullMeasurableSet
    have hS_anti : Antitone S := by
      intro i j hij W hW
      refine lt_of_lt_of_le (show TauCeti.Probability.wishartMinEigenvalue W < ε j from hW) ?_
      simp only [ε]
      gcongr
    have hfin : ∃ n : ℕ, μ (S n) ≠ ⊤ := ⟨0, measure_ne_top μ (S 0)⟩
    have htend_lhs : Tendsto (fun n : ℕ ↦ μ.real (S n)) atTop (𝓝 (μ.real A)) := by
      rw [hA_eq]
      have ht := MeasureTheory.tendsto_measure_iInter_atTop hS_meas hS_anti hfin
      have htR := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht
      simpa [Function.comp_def, Measure.real] using htR
    have hbound : ∀ n : ℕ,
        μ.real (S n) ≤ Real.exp 1 * Real.sqrt (x + ((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
      intro n
      have hcd := TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
        (k := m + 1) (p := 0) (Nat.succ_pos m) (hε_pos n)
      have hpow1 : ∀ r : ℝ, r ^ (0 + 1 : ℕ) = r := fun r ↦ pow_one r
      rw [Nat.cast_zero, add_zero, zero_add, hpow1] at hcd
      have hsub_ae : μ (S n) ≤
          μ {W | (W : Mat (m + 1)).PosDef ∧ TauCeti.Probability.wishartMinEigenvalue W < ε n} := by
        refine measure_mono_ae ?_
        filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure
          (((m + 1 : ℕ) : ℝ)) (1 : Mat (m + 1))] with W hW hmem
        exact ⟨hW, hmem⟩
      have hreal_le : μ.real (S n) ≤
          μ.real {W | (W : Mat (m + 1)).PosDef ∧
            TauCeti.Probability.wishartMinEigenvalue W < ε n} :=
        (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr hsub_ae
      have hrhs_eq :
          Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) / 1 * Real.sqrt (ε n) =
            Real.exp 1 * Real.sqrt (x + ((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
        rw [div_one, mul_assoc, ← Real.sqrt_mul hm_pos.le]
        congr 2
        simp only [ε]
        field_simp [hm_pos.ne']
      exact (hreal_le.trans hcd).trans_eq hrhs_eq
    have htend_rhs : Tendsto
        (fun n : ℕ ↦ Real.exp 1 * Real.sqrt (x + ((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 (Real.exp 1 * Real.sqrt x)) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (((m + 1 : ℕ) : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      have hdiv : Tendsto (fun n : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_zero] using hdiv0
      have harg : Tendsto (fun n : ℕ ↦ x + ((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add hdiv
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp harg).const_mul (Real.exp 1)
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hbound)

/-- Finite-product Bernoulli inequality: `1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)` whenever
`a i ∈ [0, 1]` for all `i ∈ s`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have ha0_s : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
      have ha1_s : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
      have hih := ih ha0_s ha1_s
      have hprod_nn : 0 ≤ ∏ j ∈ s, (1 - a j) :=
        Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (ha1_s j hj)
      have hi0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
      have hi1 : 0 ≤ 1 - a i := sub_nonneg.mpr (ha1 i (Finset.mem_insert_self i s))
      have hsum_nn : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha0_s
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hmul : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
        mul_le_mul_of_nonneg_left hih hi1
      nlinarith

/-- Two-step strong induction lower bound for the Gamma ratio `(Γ((d + 1)/2) / Γ(d/2)) ^ 2 ≥ d / 4`
valid for all `d ≥ 1`. -/
private lemma sq_gamma_div_gamma_ge {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / 4 ≤ (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2 := by
  have hmain : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / 4 ≤
      (Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        match n with
        | 0 =>
            have hG1 : Real.Gamma (((1 : ℝ) + 1) / 2) = 1 := by norm_num
            have hGhalf : Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
            push_cast
            rw [hG1, hGhalf, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
            exact div_le_div_of_nonneg_left zero_le_one Real.pi_pos Real.pi_le_four
        | 1 =>
            have hG2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
            have hG32 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
              rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
                Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
            rw [show (((1 + 1 : ℕ) : ℝ)) = 2 by norm_num, hG2, hG32, div_one, mul_pow,
              Real.sq_sqrt Real.pi_pos.le]
            linarith [Real.pi_gt_three]
        | k + 2 =>
            have hih := ih k (by omega)
            set q : ℕ := k + 1
            have hq : 1 ≤ q := Nat.succ_pos k
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq
            have hcast : ((k + 2 + 1 : ℕ) : ℝ) = (q : ℝ) + 2 := by simp only [q]; push_cast; ring
            have hqcast : ((k + 1 : ℕ) : ℝ) = q := by simp [q]
            rw [hqcast] at hih
            have hGnum : Real.Gamma ((((q : ℝ) + 2) + 1) / 2) =
                (((q : ℝ) + 1) / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
              rw [show (((q : ℝ) + 2) + 1) / 2 = ((q : ℝ) + 1) / 2 + 1 by ring,
                Real.Gamma_add_one (by positivity)]
            have hGden : Real.Gamma (((q : ℝ) + 2) / 2) =
                ((q : ℝ) / 2) * Real.Gamma ((q : ℝ) / 2) := by
              rw [show ((q : ℝ) + 2) / 2 = (q : ℝ) / 2 + 1 by ring,
                Real.Gamma_add_one (by positivity)]
            have hratio : Real.Gamma ((((q : ℝ) + 2) + 1) / 2) / Real.Gamma (((q : ℝ) + 2) / 2) =
                (((q : ℝ) + 1) / (q : ℝ)) *
                  (Real.Gamma (((q : ℝ) + 1) / 2) / Real.Gamma ((q : ℝ) / 2)) := by
              rw [hGnum, hGden]
              have hGpos : Real.Gamma ((q : ℝ) / 2) ≠ 0 :=
                (Real.Gamma_pos_of_pos (by positivity)).ne'
              field_simp [hqR.ne', hGpos]
            rw [hcast, hratio, mul_pow]
            have hmul : (((q : ℝ) + 1) / (q : ℝ)) ^ 2 * ((q : ℝ) / 4) ≤
                (((q : ℝ) + 1) / (q : ℝ)) ^ 2 *
                  (Real.Gamma (((q : ℝ) + 1) / 2) / Real.Gamma ((q : ℝ) / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hih (sq_nonneg _)
            have halg : ((q : ℝ) + 2) / 4 ≤ (((q : ℝ) + 1) / (q : ℝ)) ^ 2 * ((q : ℝ) / 4) := by
              rw [div_pow]
              rw [show ((q : ℝ) + 1) ^ 2 / (q : ℝ) ^ 2 * ((q : ℝ) / 4) =
                (((q : ℝ) + 1) ^ 2 * ((q : ℝ) / 4)) / (q : ℝ) ^ 2 by ring]
              rw [le_div_iff₀ (by positivity)]
              calc ((q : ℝ) + 2) / 4 * (q : ℝ) ^ 2
                  = (q : ℝ) ^ 3 / 4 + (q : ℝ) ^ 2 / 2 := by ring
                _ ≤ (q : ℝ) ^ 3 / 4 + (q : ℝ) ^ 2 / 2 + (q : ℝ) / 4 := by
                    linarith [show (0 : ℝ) ≤ (q : ℝ) / 4 by positivity]
                _ = ((q : ℝ) + 1) ^ 2 * ((q : ℝ) / 4) := by ring
            exact halg.trans hmul
  simpa [Nat.sub_add_cancel hd] using hmain (d - 1)

/-- Spectral determinant-and-positivity lower bound: if `B` is positive definite and
`lam * tr(B⁻¹) < 1` (with `0 < lam`), then `B - lam • 1` is positive definite and
`1 - lam * tr(B⁻¹) ≤ det(B - lam • 1) / det B`. -/
private lemma posDef_sub_smul_and_one_sub_trace_inv_le_det_div {m : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {B : Sym m} (hB : (B : Mat m).PosDef)
    (htr : lam * (B : Mat m)⁻¹.trace < 1) :
    ((B : Mat m) - lam • 1).PosDef ∧
      1 - lam * (B : Mat m)⁻¹.trace ≤ ((B : Mat m) - lam • 1).det / (B : Mat m).det := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : Mat m := (hH.eigenvectorUnitary : Mat m)
  let β : Fin m → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.2
  have hUU' : Uᴴ * U = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.1
  have hspec : (B : Mat m) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      star_eq_conjTranspose] using hH.spectral_theorem
  have hBsub : (B : Mat m) - lam • 1 = U * Matrix.diagonal (fun i ↦ β i - lam) * Uᴴ := by
    have h1 : lam • (1 : Mat m) = U * Matrix.diagonal (fun _ ↦ lam) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hβ_pos : ∀ i, 0 < β i := hB.eigenvalues_pos
  have hinv_eq : (B : Mat m)⁻¹ = U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (B : Mat m) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ)
        = U * Matrix.diagonal β * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal β * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ β i * (β i)⁻¹) = fun _ ↦ (1 : ℝ) from
              funext fun i ↦ mul_inv_cancel₀ (hβ_pos i).ne', Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have htr_inv : (B : Mat m)⁻¹.trace = ∑ i, (β i)⁻¹ := by
    rw [hinv_eq, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
  have hsum_inv_lt : ∑ i : Fin m, lam * (β i)⁻¹ < 1 := by
    rwa [← Finset.mul_sum, ← htr_inv]
  have hterm_lt : ∀ i : Fin m, lam / β i < 1 := fun i ↦ by
    have hle : lam * (β i)⁻¹ ≤ ∑ j : Fin m, lam * (β j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg hlam.le (inv_nonneg.mpr (hβ_pos j).le))
        (Finset.mem_univ i)
    rw [div_eq_mul_inv]
    exact hle.trans_lt hsum_inv_lt
  have hβ_gt : ∀ i : Fin m, lam < β i := fun i ↦ by
    have h1 := hterm_lt i
    rwa [div_lt_one (hβ_pos i)] at h1
  have hBlam_pd : ((B : Mat m) - lam • 1).PosDef := by
    have hdiag_pd : (Matrix.diagonal (fun i ↦ β i - lam)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun i ↦ sub_pos.mpr (hβ_gt i)
    have hU_inj : Function.Injective U.vecMul := by
      have hdetU : IsUnit U.det := by
        rw [isUnit_iff_ne_zero]
        intro h0
        have h1 : (U * Uᴴ).det = 1 := by rw [hUU, Matrix.det_one]
        rw [Matrix.det_mul, h0, zero_mul] at h1
        exact zero_ne_one h1
      exact Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det U).mpr hdetU)
    rw [hBsub]
    exact hdiag_pd.mul_mul_conjTranspose_same hU_inj
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hdet_B : (B : Mat m).det = ∏ i, β i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, β i) * hdetU
  have hdet_sub : ((B : Mat m) - lam • 1).det = ∏ i, (β i - lam) := by
    rw [hBsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, (β i - lam)) * hdetU
  refine ⟨hBlam_pd, ?_⟩
  rw [hdet_sub, hdet_B, ← Finset.prod_div_distrib]
  have hprod_eq : ∏ i : Fin m, (β i - lam) / β i = ∏ i : Fin m, (1 - lam / β i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [sub_div, div_self (hβ_pos i).ne']
  rw [hprod_eq, htr_inv, Finset.mul_sum]
  have hsum_eq : ∑ i : Fin m, lam * (β i)⁻¹ = ∑ i : Fin m, lam / β i :=
    Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv lam (β i)).symm
  rw [hsum_eq]
  exact one_sub_sum_le_prod_one_sub Finset.univ
    (fun i _ ↦ div_nonneg hlam.le (hβ_pos i).le) (fun i _ ↦ (hterm_lt i).le)

/-- Inner Householder integral lower bound: for `0 < lam ≤ 1 / (2 * (m + 1))`, the `m × m`
Wishart expectation of `(det (B - lam • 1) / det B) * 1_{B - lam • 1 ≻ 0}` is at least `1 / 2`. -/
private lemma half_le_lintegral_det_sub_div_det (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_le : lam ≤ 1 / (2 * ((m : ℝ) + 1))) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
        ∂(TauCeti.Probability.nonsingularWishartMeasure (((m : ℝ) + 1 + (0 : ℕ)) + 1)
          (1 : Mat m)) := by
  have hν_eq : (((m : ℝ) + 1 + ((0 : ℕ) : ℝ)) + 1) = (m : ℝ) + 2 := by ring
  rw [hν_eq]
  set ν := TauCeti.Probability.nonsingularWishartMeasure ((m : ℝ) + 2) (1 : Mat m)
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by linarith)
  let A : Set (Sym m) := {B : Sym m | ((B : Mat m) - lam • 1).PosDef}
  have hms : MeasurableSet A :=
    ((isOpen_posDefMatrix m).preimage (continuous_id.sub (continuous_const : Continuous fun _ ↦
      lam • (⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp
        Matrix.isHermitian_one⟩ : Sym m)))).measurableSet
  have hpt : ∀ᵐ B : Sym m ∂ν,
      ENNReal.ofReal (1 - lam * (B : Mat m)⁻¹.trace) ≤
        A.indicator (fun B : Sym m ↦
          ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)) B := by
    have hpd : ∀ᵐ B : Sym m ∂ν, (B : Mat m).PosDef :=
      TauCeti.Probability.ae_posDef_nonsingularWishartMeasure ((m : ℝ) + 2) (1 : Mat m)
    filter_upwards [hpd] with B hB
    by_cases htr : lam * (B : Mat m)⁻¹.trace < 1
    · obtain ⟨hBlam, hdet_ge⟩ := posDef_sub_smul_and_one_sub_trace_inv_le_det_div hlam hB htr
      rw [Set.indicator_of_mem hBlam]
      exact ENNReal.ofReal_le_ofReal hdet_ge
    · have hle : 1 - lam * (B : Mat m)⁻¹.trace ≤ 0 := sub_nonpos.mpr (not_lt.mp htr)
      rw [ENNReal.ofReal_of_nonpos hle]
      exact zero_le
  have hadd_ge : (1 : ℝ≥0∞) ≤
      (∫⁻ B, A.indicator (fun B : Sym m ↦
          ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)) B ∂ν) +
        (∫⁻ B, ENNReal.ofReal (lam * (B : Mat m)⁻¹.trace) ∂ν) := by
    have hpt_sum : ∀ B : Sym m,
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - lam * (B : Mat m)⁻¹.trace) +
          ENNReal.ofReal (lam * (B : Mat m)⁻¹.trace) := fun B ↦ by
      set y : ℝ := lam * (B : Mat m)⁻¹.trace
      by_cases hy0 : 0 ≤ y
      · by_cases hy1 : y ≤ 1
        · rw [← ENNReal.ofReal_add (sub_nonneg.mpr hy1) hy0, sub_add_cancel, ENNReal.ofReal_one]
        · have h1y : (1 : ℝ) ≤ y := (not_le.mp hy1).le
          exact le_add_of_nonneg_of_le zero_le
            ((ENNReal.ofReal_one).symm.trans_le (ENNReal.ofReal_le_ofReal h1y))
      · have hy_lt : y < 0 := not_le.mp hy0
        have h1_le : (1 : ℝ) ≤ 1 - y := by linarith
        exact le_add_of_le_of_nonneg
          ((ENNReal.ofReal_one).symm.trans_le (ENNReal.ofReal_le_ofReal h1_le)) zero_le
    have htr_meas : Measurable fun B : Sym m ↦ (B : Mat m)⁻¹.trace := by
      have h1 : Measurable fun B : Sym m ↦ (B : Mat m).trace :=
        Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
      simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv
    calc (1 : ℝ≥0∞) = ∫⁻ _B, (1 : ℝ≥0∞) ∂ν := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ B, ENNReal.ofReal (1 - lam * (B : Mat m)⁻¹.trace) +
            ENNReal.ofReal (lam * (B : Mat m)⁻¹.trace) ∂ν := lintegral_mono hpt_sum
      _ = (∫⁻ B, ENNReal.ofReal (1 - lam * (B : Mat m)⁻¹.trace) ∂ν) +
            ∫⁻ B, ENNReal.ofReal (lam * (B : Mat m)⁻¹.trace) ∂ν :=
          lintegral_add_right _ ((htr_meas.const_mul lam).ennreal_ofReal)
      _ ≤ (∫⁻ B, A.indicator (fun B : Sym m ↦
              ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)) B ∂ν) +
            ∫⁻ B, ENNReal.ofReal (lam * (B : Mat m)⁻¹.trace) ∂ν :=
          add_le_add_left (lintegral_mono_ae hpt) _
  have htr_int_eq : ∫⁻ B, ENNReal.ofReal (lam * (B : Mat m)⁻¹.trace) ∂ν =
      ENNReal.ofReal (lam * (m : ℝ)) := by
    let trL : Sym m →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin m) ℝ ℝ ∘ₗ (Sym m).subtype).toContinuousLinearMap
    have hi_inv : Integrable (fun B : Sym m ↦ B)
        (TauCeti.Probability.inverseWishartMeasure ((m : ℝ) + 2) (1 : Mat m)) :=
      TauCeti.Probability.integrable_id_inverseWishartMeasure Matrix.PosDef.one (by linarith)
    have htr_int : Integrable (fun B : Sym m ↦ (B : Mat m)⁻¹.trace) ν := by
      have hi := trL.integrable_comp hi_inv
      rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one,
        integrable_map_measure trL.continuous.aestronglyMeasurable
          measurable_symmetricInv.aemeasurable] at hi
      refine hi.congr (ae_of_all _ fun B ↦ ?_)
      simp [trL, coe_symmetricInv]
    have hnn : 0 ≤ᵐ[ν] fun B : Sym m ↦ lam * (B : Mat m)⁻¹.trace := by
      filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure
        ((m : ℝ) + 2) (1 : Mat m)] with B hB
      have hdiag : 0 ≤ (B : Mat m)⁻¹.trace :=
        Finset.sum_nonneg fun _ _ ↦ hB.inv.posSemidef.diag_nonneg
      exact mul_nonneg hlam.le hdiag
    have hval : ∫ B, (B : Mat m)⁻¹.trace ∂ν = (m : ℝ) := by
      have h0 := TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one m (p := 2)
        le_rfl
      have hm2 : (m : ℝ) + ((2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [hm2] at h0
      rw [h0]
      norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal (htr_int.const_mul lam) hnn,
      integral_const_mul, hval]
  rw [lintegral_indicator hms, htr_int_eq, ← ENNReal.ofReal_one] at hadd_ge
  have hm_prod_le : lam * (m : ℝ) ≤ 1 / 2 := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm_le : lam * (m : ℝ) ≤ (1 / (2 * ((m : ℝ) + 1))) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hlam_le hm_nn
    have hfrac : (1 / (2 * ((m : ℝ) + 1))) * (m : ℝ) ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    exact hm_le.trans hfrac
  have hsub_le : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (lam * (m : ℝ)) ≤
      (∫⁻ B in A, ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det) ∂ν) +
        ENNReal.ofReal (lam * (m : ℝ)) := by
    calc ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (lam * (m : ℝ))
        = ENNReal.ofReal (1 / 2 + lam * (m : ℝ)) :=
          (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := hadd_ge
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsub_le

/-- Elementary integral `∫⁻ λ ∈ (0, a), λ ^ (-1 / 2) = 2 * √a` for `a > 0`. -/
private lemma lintegral_Ioo_rpow_neg_half {a : ℝ} (ha : 0 < a) :
    ∫⁻ lam in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (lam ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal (2 * Real.sqrt a) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioc 0 a) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 a)] fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) + 1 ≠ 0),
    sub_zero, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  congr 1
  ring

/-- **Edelman smallest-eigenvalue lower tail (strict inequality form).**
For all `d ≥ 1` and `0 < x ≤ 1`,
`(1 / 8) * √x ≤ P(λ_min(W) < x / d)` under `nonsingularWishartMeasure d 1`. -/
theorem le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 / 8 : ℝ) * Real.sqrt x ≤
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
          (1 : Matrix (Fin d) (Fin d) ℝ)).real
          {W | TauCeti.Probability.wishartMinEigenvalue W < x / (d : ℝ)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set dR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd_pos : 0 < dR := by positivity
  set a : ℝ := x / (2 * dR)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    simp only [a, dR]
    push_cast
    exact div_le_div_of_nonneg_right hx1 (by positivity)
  have ha_half : a ≤ 1 / 2 := by
    refine ha_le.trans ?_
    rw [one_div_le_one_div (by positivity) two_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  set μ := TauCeti.Probability.nonsingularWishartMeasure dR (1 : Mat (m + 1))
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by simp only [dR]; push_cast; linarith)
  have hsub : {W : Sym (m + 1) |
      TauCeti.Probability.wishartMinEigenvalue W ∈ Set.Ioo (0 : ℝ) a} ⊆
      {W | TauCeti.Probability.wishartMinEigenvalue W < x / dR} := by
    intro W hW
    have ha_lt : a < x / dR := by
      simp only [a]
      exact div_lt_div_of_pos_left hx0 hd_pos (by linarith)
    exact hW.2.trans ha_lt
  have hmeas_lt :
      ENNReal.ofReal ((1 / 8 : ℝ) * Real.sqrt x) ≤
        μ {W | TauCeti.Probability.wishartMinEigenvalue W < x / dR} := by
    have hμ_Ioo :
        μ {W | TauCeti.Probability.wishartMinEigenvalue W ∈ Set.Ioo (0 : ℝ) a} =
          ∫⁻ W : Sym (m + 1),
            (Set.Ioo (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (TauCeti.Probability.wishartMinEigenvalue W) ∂μ := by
      let S0 : Set (Sym (m + 1)) :=
        {W : Sym (m + 1) | TauCeti.Probability.wishartMinEigenvalue W ∈ Set.Ioo (0 : ℝ) a}
      have hmset : MeasurableSet S0 :=
        measurableSet_Ioo.preimage (TauCeti.Probability.measurable_wishartMinEigenvalue (m + 1))
      change μ S0 = _
      rw [← lintegral_indicator_one hmset]
      refine lintegral_congr fun W ↦ ?_
      by_cases h : TauCeti.Probability.wishartMinEigenvalue W ∈ Set.Ioo (0 : ℝ) a
      · have hW : W ∈ S0 := h
        rw [Set.indicator_of_mem hW, Set.indicator_of_mem h, Pi.one_apply]
      · have hW : W ∉ S0 := h
        rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem h]
    have hhouse := TauCeti.Probability.lintegral_minEigenvalue_nonsingularWishartMeasure_eq
      (m := m) (p := 0) (g := (Set.Ioo (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator measurableSet_Ioo)
    have hd_cast : (m : ℝ) + 1 = dR := by simp only [dR]; push_cast; ring
    have hconst_lb : ENNReal.ofReal (Real.sqrt dR / (2 * Real.sqrt 2)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
          Real.Gamma ((((m : ℝ) + 1 + ((0 : ℕ) : ℝ)) + 1) / 2) /
          (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hsqG := sq_gamma_div_gamma_ge (d := m + 1) (Nat.succ_pos m)
      have hG_pos : 0 < Real.Gamma (dR / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hG1_pos : 0 < Real.Gamma ((dR + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hratio_lb : Real.sqrt dR / 2 ≤ Real.Gamma ((dR + 1) / 2) / Real.Gamma (dR / 2) := by
        have hsq_eq : (Real.sqrt dR / 2) ^ 2 = dR / 4 := by
          rw [div_pow, Real.sq_sqrt hd_pos.le]; norm_num
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt dR / 2),
          ← Real.sqrt_sq (div_nonneg hG1_pos.le hG_pos.le)]
        exact Real.sqrt_le_sqrt (by simpa only [hsq_eq, dR] using hsqG)
      have h2m : (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) = (Real.sqrt 2)⁻¹ := by
        rw [Nat.cast_zero, zero_sub, Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le]
        congr 1; norm_num
      rw [h2m, Nat.cast_zero, add_zero, zero_add, Real.Gamma_one, mul_one, hd_cast]
      calc Real.sqrt dR / (2 * Real.sqrt 2)
          = (Real.sqrt 2)⁻¹ * (Real.sqrt dR / 2) := by ring
        _ ≤ (Real.sqrt 2)⁻¹ * (Real.Gamma ((dR + 1) / 2) / Real.Gamma (dR / 2)) :=
            mul_le_mul_of_nonneg_left hratio_lb (by positivity)
        _ = (Real.sqrt 2)⁻¹ * Real.Gamma ((dR + 1) / 2) / Real.Gamma (dR / 2) := by ring
    have hexp_lb : ∀ lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) a →
        (1 / 2 : ℝ) ≤ Real.exp (-lam / 2) := fun lam hlam ↦ by
      have hle14 : lam / 2 ≤ 1 / 4 := by linarith [hlam.2]
      have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have hpow4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
          rw [← exp_natCast_mul]
          norm_num
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        by_contra hlt
        push Not at hlt
        have hlt4 : (2 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
        linarith
      calc (1 / 2 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ :=
            (inv_anti₀ (Real.exp_pos _) hexp14).trans_eq' (by norm_num)
        _ = Real.exp (-(1 / 4 : ℝ)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-lam / 2) := Real.exp_le_exp.mpr (by linarith)
    have hinner_integrand : ∀ lam ∈ Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) a).indicator (fun lam ↦
          ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (lam ^ (-1 / 2 : ℝ))) lam ≤
          (Set.Ioo (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
            ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
            ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
              ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
              ∂TauCeti.Probability.nonsingularWishartMeasure (((m : ℝ) + 1 + (0 : ℕ)) + 1)
                (1 : Mat m) := by
      intro lam hlam
      by_cases hmem : lam ∈ Set.Ioo (0 : ℝ) a
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul]
        have hlam_le : lam ≤ 1 / (2 * ((m : ℝ) + 1)) := hmem.2.le.trans ha_le
        have hdet := half_le_lintegral_det_sub_div_det m hmem.1 hlam_le
        have hexp := hexp_lb lam hmem
        have hpow_eq : (((0 : ℕ) : ℝ) - 1) / 2 = (-1 / 2 : ℝ) := by norm_num
        have hrhs_ge : ENNReal.ofReal (lam ^ (-1 / 2 : ℝ) * (1 / 2 : ℝ)) ≤
            ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) := by
          rw [hpow_eq]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hmem.1.le _))
        have hhalf_mul : ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (lam ^ (-1 / 2 : ℝ)) =
            ENNReal.ofReal (lam ^ (-1 / 2 : ℝ) * (1 / 2 : ℝ)) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hmem.1.le _) (by norm_num))]
          congr 1; ring
        rw [hhalf_mul]
        exact mul_le_mul' hrhs_ge hdet
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul, zero_mul]
    have houter : ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (2 * Real.sqrt a) ≤
        ∫⁻ lam in Set.Ioi (0 : ℝ),
          (Set.Ioo (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
            ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
            ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
              ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
              ∂TauCeti.Probability.nonsingularWishartMeasure (((m : ℝ) + 1 + (0 : ℕ)) + 1)
                (1 : Mat m) := by
      have hinter_eq : Set.Ioo (0 : ℝ) a ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) a :=
        Set.inter_eq_left.mpr fun _ hz ↦ hz.1
      calc ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (2 * Real.sqrt a)
          = ENNReal.ofReal (1 / 4 : ℝ) *
              ∫⁻ lam in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (lam ^ (-1 / 2 : ℝ)) := by
            rw [lintegral_Ioo_rpow_neg_half ha_pos]
        _ = ∫⁻ lam in Set.Ioo (0 : ℝ) a,
              ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (lam ^ (-1 / 2 : ℝ)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ∫⁻ lam in Set.Ioi (0 : ℝ),
              (Set.Ioo (0 : ℝ) a).indicator (fun lam ↦
                ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (lam ^ (-1 / 2 : ℝ))) lam := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              hinter_eq]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ hinner_integrand lam hlam
    calc ENNReal.ofReal ((1 / 8 : ℝ) * Real.sqrt x)
        = ENNReal.ofReal (Real.sqrt dR / (2 * Real.sqrt 2)) *
            (ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (2 * Real.sqrt a)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsqrt_a : Real.sqrt a = Real.sqrt x / (Real.sqrt 2 * Real.sqrt dR) := by
            simp only [a]
            rw [Real.sqrt_div hx0.le, Real.sqrt_mul two_pos.le]
          rw [hsqrt_a]
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
          rw [Real.sq_sqrt two_pos.le]
          norm_num
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
              Real.Gamma ((((m : ℝ) + 1 + ((0 : ℕ) : ℝ)) + 1) / 2) /
              (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1))) *
            ∫⁻ lam in Set.Ioi (0 : ℝ),
              (Set.Ioo (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
                ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
                ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
                  ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
                  ∂TauCeti.Probability.nonsingularWishartMeasure (((m : ℝ) + 1 + (0 : ℕ)) + 1)
                    (1 : Mat m) := mul_le_mul' hconst_lb houter
      _ = μ {W | TauCeti.Probability.wishartMinEigenvalue W ∈ Set.Ioo (0 : ℝ) a} := by
          rw [hμ_Ioo]
          simpa [μ, dR, Nat.cast_zero] using hhouse.symm
      _ ≤ μ {W | TauCeti.Probability.wishartMinEigenvalue W < x / dR} := measure_mono hsub
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).mpr hmeas_lt
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- **Edelman smallest-eigenvalue lower tail (non-strict inequality form).**
For all `d ≥ 1` and `0 ≤ x ≤ 1`,
`(1 / 8) * √x ≤ P(λ_min(W) ≤ x / d)` under `nonsingularWishartMeasure d 1`. -/
theorem le_measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 8 : ℝ) * Real.sqrt x ≤
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
          (1 : Matrix (Fin d) (Fin d) ℝ)).real
          {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / (d : ℝ)} := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by linarith)
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.sqrt_zero, mul_zero]
    exact MeasureTheory.measureReal_nonneg
  · exact (le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure hd hx_pos hx1).trans
      (measureReal_mono fun _ (h : _ < _) ↦ le_of_lt h)

end EdelmanSmallestEigenvalue

/-! ### 3. Vershynin largest-eigenvalue upper tail -/

section VershyninLargestEigenvalue

/-- **Vershynin largest-eigenvalue upper tail for standard Wishart matrices.**
For all `d ≥ 1` and all `t : ℝ`,
`P(9 d (1 + t) ≤ λ_max(W)) ≤ 2 exp(-d t)` under `nonsingularWishartMeasure d 1`. -/
theorem measureReal_wishartMaxEigenvalue_ge_nonsingularWishartMeasure_le
    {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
        {W | 9 * (d : ℝ) * (1 + t) ≤ wishartMaxEigenvalue W} ≤
      2 * Real.exp (-(d : ℝ) * t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set dR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd_pos : 0 < dR := by positivity
  set μ := TauCeti.Probability.nonsingularWishartMeasure dR (1 : Mat (m + 1))
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by simp only [dR]; push_cast; linarith)
  rcases le_or_gt t 0 with ht | ht
  · have hexp : 1 ≤ Real.exp (-dR * t) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd_pos.le) ht)
    calc μ.real {W | 9 * dR * (1 + t) ≤ wishartMaxEigenvalue W}
        ≤ 1 := measureReal_le_one
      _ ≤ 2 * Real.exp (-dR * t) := by linarith
  · have hmap : (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)).map
        TauCeti.Probability.gramSym = μ :=
      TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
        (k := m + 1) (n := m + 1) le_rfl
    have hpre_meas : MeasurableSet {W : Sym (m + 1) | 9 * dR * (1 + t) ≤ wishartMaxEigenvalue W} :=
      measurableSet_le measurable_const (measurable_wishartMaxEigenvalue (m + 1))
    have hpre_eq : μ.real {W | 9 * dR * (1 + t) ≤ wishartMaxEigenvalue W} =
        (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)).real
          {G | 9 * dR * (1 + t) ≤ wishartMaxEigenvalue (TauCeti.Probability.gramSym G)} := by
      rw [← hmap, Measure.real, Measure.map_apply (TauCeti.Probability.measurable_gramSym _ _)
        hpre_meas]
      rfl
    have hnorm_one : ‖(1 : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
      have hid : (1 : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
        ext v i
        simp
      rw [hid, ContinuousLinearMap.norm_id]
    have htr_one : Real.sqrt (((1 : Mat (m + 1))ᵀ * (1 : Mat (m + 1))).trace) = Real.sqrt dR := by
      simp [Matrix.trace, dR]
    set u : ℝ := Real.sqrt (2 * dR * t)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hthresh_lt : 2 * Real.sqrt dR + u < Real.sqrt (9 * dR * (1 + t)) := by
      have hsq_pos : 0 < 9 * dR * (1 + t) := by positivity
      rw [Real.lt_sqrt (by positivity)]
      have h2t : 4 * Real.sqrt (2 * t) ≤ 4 + 2 * t := by
        nlinarith [sq_nonneg (Real.sqrt (2 * t) - 2), Real.sq_sqrt (by linarith : 0 ≤ 2 * t)]
      have hmul_u : 4 * Real.sqrt dR * u = dR * (4 * Real.sqrt (2 * t)) := by
        simp only [u]
        rw [show 2 * dR * t = dR * (2 * t) by ring, Real.sqrt_mul hd_pos.le]
        calc 4 * Real.sqrt dR * (Real.sqrt dR * Real.sqrt (2 * t))
            = 4 * (Real.sqrt dR * Real.sqrt dR) * Real.sqrt (2 * t) := by ring
          _ = 4 * dR * Real.sqrt (2 * t) := by rw [Real.mul_self_sqrt hd_pos.le]
          _ = dR * (4 * Real.sqrt (2 * t)) := by ring
      calc (2 * Real.sqrt dR + u) ^ 2
          = 4 * (Real.sqrt dR) ^ 2 + 4 * Real.sqrt dR * u + u ^ 2 := by ring
        _ = 4 * dR + dR * (4 * Real.sqrt (2 * t)) + 2 * dR * t := by
            rw [Real.sq_sqrt hd_pos.le, hmul_u, Real.sq_sqrt (by positivity)]
        _ ≤ 4 * dR + dR * (4 + 2 * t) + 2 * dR * t := by
            gcongr
        _ = 8 * dR + 4 * dR * t := by ring
        _ < 9 * dR * (1 + t) := by nlinarith
    have hsub : {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ |
        9 * dR * (1 + t) ≤ wishartMaxEigenvalue (TauCeti.Probability.gramSym G)} ⊆
        {G | ‖(1 : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((1 : Mat (m + 1))ᵀ * 1).trace) +
            Real.sqrt (((1 : Mat (m + 1))ᵀ * 1).trace) *
              ‖(1 : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap‖ +
            u * ‖(1 : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap‖ *
              ‖(1 : Mat (m + 1)).toEuclideanLin.toContinuousLinearMap‖ <
          ‖((1 : Mat (m + 1)) * G * (1 : Mat (m + 1))).toEuclideanLin.toContinuousLinearMap‖} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hpsd : (TauCeti.Probability.gramSym G : Mat (m + 1)).PosSemidef := by
        rw [TauCeti.Probability.coe_gramSym]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose G
      have hmax_eq : wishartMaxEigenvalue (TauCeti.Probability.gramSym G) =
          ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        rw [wishartMaxEigenvalue_posSemidef_eq_opNorm hpsd, TauCeti.Probability.coe_gramSym]
        open scoped Matrix.Norms.L2Operator in
        have hcs : ‖G * Gᴴ‖ = ‖G‖ * ‖G‖ := by
          have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Gᴴ
          rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h1
          exact h1
        change ‖(G * Gᵀ).toEuclideanLin.toContinuousLinearMap‖ =
          ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, sq]
        exact hcs
      rw [hmax_eq] at hG
      have hnorm_ge : Real.sqrt (9 * dR * (1 + t)) ≤
          ‖G.toEuclideanLin.toContinuousLinearMap‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hG⟩
      have hlt_norm : 2 * Real.sqrt dR + u <
          ‖((1 : Mat (m + 1)) * G * (1 : Mat (m + 1))).toEuclideanLin.toContinuousLinearMap‖ := by
        simpa only [Matrix.one_mul, Matrix.mul_one] using hthresh_lt.trans_le hnorm_ge
      rw [hnorm_one, htr_one]
      linarith
    have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
      (1 : Mat (m + 1)) (1 : Mat (m + 1)) hu_nn
    have hexp_eq : Real.exp (-u ^ 2 / 2) = Real.exp (-dR * t) := by
      simp only [u]
      rw [Real.sq_sqrt (by positivity)]
      congr 1
      ring
    rw [hpre_eq]
    calc (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)).real _
        ≤ (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)).real _ :=
          measureReal_mono hsub
      _ ≤ Real.exp (-u ^ 2 / 2) := htail
      _ = Real.exp (-dR * t) := hexp_eq
      _ ≤ 2 * Real.exp (-dR * t) := by linarith [Real.exp_pos (-dR * t)]

end VershyninLargestEigenvalue

/-! ### 4. Cauchy-interlacing intermediate-eigenvalue lower tail -/

section InterlacingEigenvalueTail

/-- **Cauchy-interlacing lower tail for the `j`-th smallest eigenvalue of a Wishart matrix.**
For all `d ≥ 1`, `j : Fin d`, and `α > 0`,
`P(λ_{j↑}(W) < α² (j + 1)² / d) ≤ (e * α) ^ (j + 1)` under `nonsingularWishartMeasure d 1`. -/
theorem measureReal_eigenvaluesInc_lt_nonsingularWishartMeasure_le
    {d : ℕ} (hd : 1 ≤ d) (j : Fin d) {α : ℝ} (hα : 0 < α) :
    (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ)).real
        {W | (selfAdjoint.isHermitian_coe W).eigenvaluesInc
            (Fin.cast (Fintype.card_fin d).symm j) <
          α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ)} ≤
      (Real.exp 1 * α) ^ ((j : ℕ) + 1) := by
  let k0 : ℕ := d - (j : ℕ)
  have hk_pos : 1 ≤ k0 := by have := j.isLt; simp only [k0]; omega
  let m : ℕ := k0 - 1
  let k : ℕ := m + 1
  have hk_eq : k = k0 := Nat.sub_add_cancel hk_pos
  have hkd : k + (j : ℕ) = d := by have := j.isLt; simp only [k, hk_eq, k0]; omega
  let f : Fin k ↪ Fin d := Fin.castLEEmb (by omega)
  let M : Matrix (Fin k) (Fin d) ℝ := (1 : Mat d).submatrix f id
  let S : Sym d →ₗ[ℝ] Sym k := Matrix.symmetricCongruenceLinearMap M
  have hS_cont : Continuous S := LinearMap.continuous_of_finiteDimensional S
  have hS_meas : Measurable S := hS_cont.measurable
  have hmarg : (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).map S =
      TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k) := by
    have hn : (d : ℝ) - 1 < (d : ℝ) := by linarith
    have hsub1 : (1 : Mat d).submatrix f f = (1 : Mat k) := Matrix.submatrix_one f f.injective
    simpa [S, M, hsub1] using
      TauCeti.Probability.map_symmetricCongruenceLinearMap_submatrix_one_nonsingularWishartMeasure
        (p := d) (q := k) (n := (d : ℝ)) (S := (1 : Mat d)) f f.injective Matrix.PosDef.one hn
  set ε : ℝ := α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hε_pos : 0 < ε := by positivity
  have hsub_eig : ∀ W : Sym d,
      TauCeti.Probability.wishartMinEigenvalue (S W) ≤
        (selfAdjoint.isHermitian_coe W).eigenvaluesInc
          (Fin.cast (Fintype.card_fin d).symm j) := fun W ↦ by
    have hSW_mat : (S W : Mat k) = (W : Mat d).submatrix f f := by
      simp [S, M, Matrix.coe_symmetricCongruenceLinearMap_apply,
        Matrix.transpose_submatrix, Matrix.transpose_one,
        Matrix.submatrix_one_mul_mul_submatrix_one]
    have hinter := Matrix.Interlaces.submatrix (selfAdjoint.isHermitian_coe W) f
    have hmin_eq : TauCeti.Probability.wishartMinEigenvalue (S W) =
        ((selfAdjoint.isHermitian_coe W).submatrix f).eigenvaluesInc
          ⟨0, by simp [k]⟩ := by
      have h1 : TauCeti.Probability.wishartMinEigenvalue (S W) =
          (selfAdjoint.isHermitian_coe (S W)).eigenvaluesInc ⟨0, by simp [k]⟩ := by
        rw [TauCeti.Probability.wishartMinEigenvalue_succ (m := m) (S W),
          Matrix.IsHermitian.eigenvaluesInc_def]
        exact congrArg (selfAdjoint.isHermitian_coe (S W)).eigenvalues₀
          (Fin.ext (by simp [k]))
      exact h1.trans (congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hSW_mat
        (selfAdjoint.isHermitian_coe (S W)) ((selfAdjoint.isHermitian_coe W).submatrix f)) _)
    have hinc_le := hinter.eigenvaluesInc_le ⟨0, by simp [k]⟩
    have hidx : (⟨0 + (Fintype.card (Fin d) - Fintype.card (Fin k)),
        by simp [Fintype.card_fin, k]; have := j.isLt; omega⟩ : Fin (Fintype.card (Fin d))) =
        Fin.cast (Fintype.card_fin d).symm j := by
      ext
      simp only [Fintype.card_fin, zero_add, Fin.val_cast]
      omega
    rw [hidx] at hinc_le
    exact hmin_eq.symm ▸ hinc_le
  let E : Set (Sym k) := {U | TauCeti.Probability.wishartMinEigenvalue U < ε}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (TauCeti.Probability.measurable_wishartMinEigenvalue k) measurable_const
  have hsub_set : {W : Sym d | (selfAdjoint.isHermitian_coe W).eigenvaluesInc
      (Fin.cast (Fintype.card_fin d).symm j) < ε} ⊆ S ⁻¹' E := by
    intro W hW
    exact (hsub_eig W).trans_lt hW
  have hcd := TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
    (k := k) (p := (j : ℕ)) (by simp [k]) hε_pos
  have hdk : (k : ℝ) + ((j : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hkd
  rw [hdk] at hcd
  have hprob_d : IsProbabilityMeasure
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by linarith)
  have hE_ae_le : (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k)).real E ≤
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k)).real
        {U : Sym k | (U : Mat k).PosDef ∧ TauCeti.Probability.wishartMinEigenvalue U < ε} := by
    have hm_le : TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k) E ≤
        TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k)
          {U : Sym k | (U : Mat k).PosDef ∧ TauCeti.Probability.wishartMinEigenvalue U < ε} := by
      refine measure_mono_ae ?_
      filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (d : ℝ) (1 : Mat k)]
        with U hU hmem
      exact ⟨hU, hmem⟩
    have hn_k : (k : ℝ) - 1 < (d : ℝ) := by
      have : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
      linarith
    have hprob_k : IsProbabilityMeasure
        (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k)) :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn_k
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hm_le
  have hrhs_eq :
      (Real.exp 1 * Real.sqrt (d : ℝ) / (((j : ℕ) : ℝ) + 1) * Real.sqrt ε) ^ ((j : ℕ) + 1) =
        (Real.exp 1 * α) ^ ((j : ℕ) + 1) := by
    congr 1
    have hsqrt_ε : Real.sqrt ε = α * (((j : ℕ) : ℝ) + 1) / Real.sqrt (d : ℝ) := by
      simp only [ε]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg α),
        Real.sqrt_sq hα.le, Real.sqrt_sq (by positivity)]
    rw [hsqrt_ε]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne', show ((j : ℕ) : ℝ) + 1 ≠ 0 by positivity]
  calc (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).real
          {W | (selfAdjoint.isHermitian_coe W).eigenvaluesInc
              (Fin.cast (Fintype.card_fin d).symm j) < ε}
      ≤ (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).real (S ⁻¹' E) :=
        measureReal_mono hsub_set
    _ = ((TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).map S).real E := by
        rw [Measure.real, Measure.real, Measure.map_apply hS_meas hE_meas]
    _ = (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k)).real E := by
        rw [hmarg]
    _ ≤ (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat k)).real
          {U : Sym k | (U : Mat k).PosDef ∧ TauCeti.Probability.wishartMinEigenvalue U < ε} :=
        hE_ae_le
    _ ≤ (Real.exp 1 * Real.sqrt (d : ℝ) / (((j : ℕ) : ℝ) + 1) * Real.sqrt ε) ^ ((j : ℕ) + 1) :=
        hcd
    _ = (Real.exp 1 * α) ^ ((j : ℕ) + 1) := hrhs_eq

end InterlacingEigenvalueTail

/-! ### 5. Positive-scalar congruence and `d = 1` non-vacuity witness -/

section ScalingAndWitness

/-- Pushing `nonsingularWishartMeasure n S` forward by positive scalar multiplication `c • ·`
(`c > 0`) scales the Wishart scale matrix to `c • S`. -/
theorem map_smul_nonsingularWishartMeasure {k : ℕ} (n : ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) {c : ℝ} (hc : 0 < c) :
    (TauCeti.Probability.nonsingularWishartMeasure n S).map (fun W ↦ c • W) =
      TauCeti.Probability.nonsingularWishartMeasure n (c • S) := by
  let C : Mat k := Real.sqrt c • 1
  have hC_det : C.det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero _ (Real.sqrt_pos.mpr hc).ne'
  have hfun : (fun W : Sym k ↦ c • W) = ⇑(Matrix.symmetricCongruenceLinearMap C) := by
    funext W
    refine Subtype.ext ?_
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply]
    simp only [C, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc.le, Submodule.coe_smul]
  have hscale : C * S * Cᵀ = c • S := by
    simp only [C, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc.le]
  rw [hfun]
  rw [TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
    n S hC_det, hscale]

/-- Specialization of `map_smul_nonsingularWishartMeasure` to standard identity scale `S = 1`. -/
theorem nonsingularWishartMeasure_smul_one {k : ℕ} (n : ℝ) {c : ℝ} (hc : 0 < c) :
    TauCeti.Probability.nonsingularWishartMeasure n (c • (1 : Matrix (Fin k) (Fin k) ℝ)) =
      (TauCeti.Probability.nonsingularWishartMeasure n 1).map (fun W ↦ c • W) :=
  (map_smul_nonsingularWishartMeasure n 1 hc).symm

/-- **One-dimensional non-vacuity witness** (`d = 1`, `x = 1 / 4`, `t = 1`):
in dimension `1`, the identity matrix has `wishartMaxEigenvalue = 1` and
`wishartMinEigenvalue = 1`, and the Edelman smallest-eigenvalue upper/lower tails and the
Vershynin largest-eigenvalue upper tail hold jointly and nontrivially for
`nonsingularWishartMeasure 1 1`. -/
theorem exists_wishartExtremeEigenvalues_witness_finOne :
    ∃ (W0 : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)),
      wishartMaxEigenvalue W0 = 1 ∧
      TauCeti.Probability.wishartMinEigenvalue W0 = 1 ∧
      ((TauCeti.Probability.nonsingularWishartMeasure (1 : ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {W | TauCeti.Probability.wishartMinEigenvalue W ≤ (1 / 4 : ℝ) / 1} ≤
        Real.exp 1 * Real.sqrt (1 / 4 : ℝ)) ∧
      ((1 / 8 : ℝ) * Real.sqrt (1 / 4 : ℝ) ≤
        (TauCeti.Probability.nonsingularWishartMeasure (1 : ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {W | TauCeti.Probability.wishartMinEigenvalue W < (1 / 4 : ℝ) / 1}) ∧
      ((TauCeti.Probability.nonsingularWishartMeasure (1 : ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {W | 9 * (1 : ℝ) * (1 + 1) ≤ wishartMaxEigenvalue W} ≤
        2 * Real.exp (-(1 : ℝ) * 1)) := by
  let W0 : Sym 1 := ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_one⟩
  refine ⟨W0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W0]
  · simp [W0]
  · simpa using measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure_le (d := 1) le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
  · simpa using le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure (d := 1) le_rfl
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  · simpa using measureReal_wishartMaxEigenvalue_ge_nonsingularWishartMeasure_le (d := 1) le_rfl 1

end ScalingAndWitness

end ProbabilityTheory
