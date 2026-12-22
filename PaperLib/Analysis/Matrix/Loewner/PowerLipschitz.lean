module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Loewner Power Lipschitz Bounds, Furuta Ratio Inequality, and Strict Power Monotonicity

For Hermitian positive definite and positive semidefinite matrices over an `RCLike` scalar field
`𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module develops reusable Loewner-order and
unitarily-invariant norm estimates for real matrix powers:

1. **Bhatia multiplicative inequality for unitarily invariant matrix seminorms**:
   `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_mul_mul_le`, proving
   `N (B * A * C).toEuclideanLin ≤ ‖B‖ * N A.toEuclideanLin * ‖C‖` with respect to the Euclidean
   `ℓ²` operator norm.
2. **Bhatia Lipschitz bounds for fractional and negative matrix powers**:
   for `θ ∈ (0, 1]`, `b > 0`, and `b • 1 ≤ P, Q`,
   `N (P ^ θ - Q ^ θ).toEuclideanLin ≤ θ * b ^ (θ - 1) * N (P - Q).toEuclideanLin` and
   `N (P ^ (-θ) - Q ^ (-θ)).toEuclideanLin ≤ θ * b ^ (-(θ + 1)) * N (P - Q).toEuclideanLin`,
   together with Euclidean spectral operator-norm specializations and arbitrary positive exponents
   `t > 0`.
3. **Furuta's condition-number power ratio inequality (1998)**:
   for `0 < A ≤ B` with `m₁ • 1 ≤ A ≤ M₁ • 1` and `m₂ • 1 ≤ B ≤ M₂ • 1` and `r ≥ 1`,
   `A ^ r ≤ (M₁ / m₁) ^ (r - 1) • B ^ r ∧ A ^ r ≤ (M₂ / m₂) ^ (r - 1) • B ^ r`.
4. **Strict Loewner power monotonicity/antitonicity and commuting superlinear monotonicity**:
   `Matrix.PosDef.rpow_posDef_sub_rpow`, `Matrix.PosDef.rpow_neg_posDef_sub_rpow_neg`,
   `Matrix.PosDef.rpow_strictMono`, `Matrix.PosDef.rpow_strictAnti`, and
   `Matrix.PosSemidef.rpow_le_rpow_of_commute`.

## Main declarations

- `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_mul_mul_le`.
- `Matrix.PosDef.rpow_sub_rpow_unitarilyInvariant_le`,
  `Matrix.PosDef.rpow_neg_sub_rpow_neg_unitarilyInvariant_le`,
  `Matrix.PosDef.rpow_neg_sub_rpow_neg_unitarilyInvariant_le_of_pos`,
  `Matrix.PosDef.rpow_sub_rpow_norm_le`, `Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le`,
  `Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le_of_pos`.
- `Matrix.PosDef.rpow_le_cond_mul_rpow`.
- `Matrix.PosDef.rpow_posDef_sub_rpow`, `Matrix.PosDef.rpow_neg_posDef_sub_rpow_neg`,
  `Matrix.PosDef.rpow_strictMono`, `Matrix.PosDef.rpow_strictAnti`,
  `Matrix.PosSemidef.rpow_le_rpow_of_commute`.

## References

* Samik Pakhira, Snehasish Bose, Sk Monowar Hossein, *Solutions of a class of nonlinear matrix
  equations*, arXiv:1907.08408 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace TauCeti.UnitarilyInvariantSeminorm

section MatrixMul

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Bhatia's multiplicative inequality for unitarily invariant matrix seminorms:
`N (B * A * C).toEuclideanLin ≤ ‖B‖ * N A.toEuclideanLin * ‖C‖` with respect to the Euclidean
`ℓ²` operator norm. -/
theorem map_toEuclideanLin_mul_mul_le
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (B A C : Matrix n n 𝕜) :
    N (B * A * C).toEuclideanLin ≤ ‖B‖ * N A.toEuclideanLin * ‖C‖ := by
  have hmul : (B * A * C).toEuclideanLin =
      B.toEuclideanLin ∘ₗ A.toEuclideanLin ∘ₗ C.toEuclideanLin := by
    change Matrix.toLpLin 2 2 (B * A * C) =
      Matrix.toLpLin 2 2 B ∘ₗ (Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 C)
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]
  have hB : ∀ y : EuclideanSpace 𝕜 n, ‖B.toEuclideanLin y‖ ≤ ‖B‖ * ‖y‖ := fun y ↦ by
    have h := (Matrix.toEuclideanCLM (𝕜 := 𝕜) B).le_opNorm y
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h
    exact h
  have hC : ∀ x : EuclideanSpace 𝕜 n, ‖C.toEuclideanLin x‖ ≤ ‖C‖ * ‖x‖ := fun x ↦ by
    have h := (Matrix.toEuclideanCLM (𝕜 := 𝕜) C).le_opNorm x
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h
    exact h
  calc N (B * A * C).toEuclideanLin
      = N (B.toEuclideanLin ∘ₗ (A.toEuclideanLin ∘ₗ C.toEuclideanLin)) := by rw [hmul]
    _ ≤ ‖B‖ * N (A.toEuclideanLin ∘ₗ C.toEuclideanLin) :=
        N.map_comp_le_left B.toEuclideanLin (A.toEuclideanLin ∘ₗ C.toEuclideanLin) hB
    _ ≤ ‖B‖ * (‖C‖ * N A.toEuclideanLin) := by
        gcongr
        exact N.map_comp_le_right A.toEuclideanLin C.toEuclideanLin hC
    _ = ‖B‖ * N A.toEuclideanLin * ‖C‖ := by ring

end MatrixMul

end TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

section PowerLipschitz

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inv_sub_inv_eq_inv_mul_sub_mul_inv {P Q : Matrix n n 𝕜}
    (hP : IsUnit P) (hQ : IsUnit Q) : P⁻¹ - Q⁻¹ = P⁻¹ * (Q - P) * Q⁻¹ := by
  let _ : Invertible P := hP.invertible
  let _ : Invertible Q := hQ.invertible
  calc P⁻¹ - Q⁻¹
      = P⁻¹ * (Q * Q⁻¹) - (P⁻¹ * P) * Q⁻¹ := by
        rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
          Matrix.mul_one, Matrix.one_mul]
    _ = P⁻¹ * Q * Q⁻¹ - P⁻¹ * P * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = P⁻¹ * (Q - P) * Q⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]

private lemma l2_opNorm_inv_le_inv_of_smul_one_le {b : ℝ} (hb : 0 < b)
    {P : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P) : ‖P⁻¹‖ ≤ b⁻¹ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim P⁻¹ 0, inv_nonneg.mpr hb.le]
  · have hPpos : P.PosDef := posDef_of_smul_one_le hb hP
    rw [hPpos.l2_opNorm_inv_eq_inv_minEigenvalue]
    refine inv_anti₀ hb ?_
    have hspec := (hPpos.isHermitian.smul_one_le_iff_le_spectrum b).mp hP
    obtain ⟨i, hi⟩ := hPpos.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hi]
    exact hspec _ (hPpos.isHermitian.eigenvalues_mem_spectrum_real i)

private lemma l2_opNorm_inv_sub_inv_le_of_smul_one_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {b : ℝ} (hb : 0 < b) {P Q : Matrix n n 𝕜}
    (hP : b • (1 : Matrix n n 𝕜) ≤ P) (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    N (P⁻¹ - Q⁻¹).toEuclideanLin ≤ b ^ (-2 : ℝ) * N (P - Q).toEuclideanLin := by
  have hPpos := posDef_of_smul_one_le hb hP
  have hQpos := posDef_of_smul_one_le hb hQ
  have heq : P⁻¹ - Q⁻¹ = P⁻¹ * (Q - P) * Q⁻¹ :=
    inv_sub_inv_eq_inv_mul_sub_mul_inv hPpos.isUnit hQpos.isUnit
  have hsub : (Q - P).toEuclideanLin = -(P - Q).toEuclideanLin := by
    rw [← neg_sub P Q, map_neg]
  calc N (P⁻¹ - Q⁻¹).toEuclideanLin
      = N (P⁻¹ * (Q - P) * Q⁻¹).toEuclideanLin := by rw [heq]
    _ ≤ ‖P⁻¹‖ * N (Q - P).toEuclideanLin * ‖Q⁻¹‖ :=
        N.map_toEuclideanLin_mul_mul_le P⁻¹ (Q - P) Q⁻¹
    _ = ‖P⁻¹‖ * N (P - Q).toEuclideanLin * ‖Q⁻¹‖ := by
        rw [hsub, map_neg_eq_map]
    _ ≤ b⁻¹ * N (P - Q).toEuclideanLin * b⁻¹ := by
        have hP_le := l2_opNorm_inv_le_inv_of_smul_one_le hb hP
        have hQ_le := l2_opNorm_inv_le_inv_of_smul_one_le hb hQ
        have hN0 : 0 ≤ N (P - Q).toEuclideanLin := apply_nonneg N _
        exact mul_le_mul (mul_le_mul_of_nonneg_right hP_le hN0) hQ_le (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hb.le) hN0)
    _ = b ^ (-2 : ℝ) * N (P - Q).toEuclideanLin := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hb.le, Real.rpow_natCast]
        ring

private lemma matrix_seminorm_le_const_mul_l2_opNorm
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Matrix n n 𝕜, N A.toEuclideanLin ≤ C * ‖A‖ := by
  have hid : (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id :=
    Matrix.toLpLin_one 2
  refine ⟨N (LinearMap.id : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n),
    apply_nonneg N _, fun A ↦ ?_⟩
  have hmul : A = A * (1 : Matrix n n 𝕜) * 1 := by simp
  have h := N.map_toEuclideanLin_mul_mul_le A 1 1
  rw [← hmul, hid] at h
  calc N A.toEuclideanLin
      ≤ ‖A‖ * N LinearMap.id * ‖(1 : Matrix n n 𝕜)‖ := h
    _ ≤ ‖A‖ * N LinearMap.id * 1 := by
        gcongr
        exact Matrix.l2_opNorm_one_le
    _ = N LinearMap.id * ‖A‖ := by ring

private lemma continuous_matrix_seminorm
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    Continuous (fun A : Matrix n n 𝕜 ↦ N A.toEuclideanLin) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  obtain ⟨C, _, hbd⟩ := matrix_seminorm_le_const_mul_l2_opNorm N
  refine continuous_iff_continuousAt.mpr fun A ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun {B} hBA ↦ ?_⟩
  have h1 : N B.toEuclideanLin - N A.toEuclideanLin ≤ N (B - A).toEuclideanLin := by
    have hadd := map_add_le_add N (B - A).toEuclideanLin A.toEuclideanLin
    rw [← map_add, sub_add_cancel] at hadd
    linarith
  have h2 : N A.toEuclideanLin - N B.toEuclideanLin ≤ N (B - A).toEuclideanLin := by
    have hadd := map_add_le_add N (A - B).toEuclideanLin B.toEuclideanLin
    rw [← map_add, sub_add_cancel, ← neg_sub B A, map_neg, map_neg_eq_map] at hadd
    linarith
  rw [Real.dist_eq, abs_lt]
  have hdist : ‖B - A‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hBA
  have hle : N (B - A).toEuclideanLin < ε := by
    calc N (B - A).toEuclideanLin
        ≤ C * ‖B - A‖ := hbd (B - A)
      _ ≤ (C + 1) * ‖B - A‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma real_smul_toEuclideanLin_seminorm
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {r : ℝ} (hr : 0 ≤ r) (A : Matrix n n 𝕜) :
    N (r • A).toEuclideanLin = r * N A.toEuclideanLin := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r A, map_smul, map_smul_eq_mul,
    RCLike.norm_ofReal, abs_of_nonneg hr]

section IntegralLipschitz

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma integrable_matrix_seminorm {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {φ : α → Matrix n n 𝕜} (hφ : Integrable φ μ) :
    Integrable (fun t ↦ N (φ t).toEuclideanLin) μ := by
  obtain ⟨C, _, hbd⟩ := matrix_seminorm_le_const_mul_l2_opNorm N
  refine (hφ.norm.const_mul C).mono'
    ((continuous_matrix_seminorm N).comp_aestronglyMeasurable hφ.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (apply_nonneg N _)]
  exact hbd (φ t)

private lemma norm_integral_seminorm_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {f : α → Matrix n n 𝕜} (hf : Integrable f μ) :
    N (∫ t, f t ∂μ).toEuclideanLin ≤ ∫ t, N (f t).toEuclideanLin ∂μ := by
  obtain ⟨C, _, hbd⟩ := matrix_seminorm_le_const_mul_l2_opNorm N
  have hcontN := continuous_matrix_seminorm N
  have hindN : ∀ {φ : α → Matrix n n 𝕜}, Integrable φ μ →
      Integrable (fun t ↦ N (φ t).toEuclideanLin) μ :=
    fun hφ ↦ integrable_matrix_seminorm N hφ
  refine Integrable.induction
    (P := fun φ : α → Matrix n n 𝕜 ↦
      N (∫ t, φ t ∂μ).toEuclideanLin ≤ ∫ t, N (φ t).toEuclideanLin ∂μ)
    ?_ ?_ ?_ ?_ hf
  · intro c s hs hμs
    have hfx : (fun t ↦ N ((s.indicator fun _ ↦ c) t).toEuclideanLin) =
        s.indicator fun _ ↦ N c.toEuclideanLin := by
      ext t
      by_cases ht : t ∈ s <;> simp [ht]
    rw [integral_indicator_const c hs, hfx, integral_indicator_const (N c.toEuclideanLin) hs,
      smul_eq_mul, Measure.real_def,
      real_smul_toEuclideanLin_seminorm N ENNReal.toReal_nonneg]
  · intro φ ψ hdisj hφ hψ hPφ hPψ
    have hadd_pt : ∀ t, N ((φ + ψ) t).toEuclideanLin =
        N (φ t).toEuclideanLin + N (ψ t).toEuclideanLin := by
      intro t
      by_cases hφ0 : φ t = 0
      · simp [Pi.add_apply, hφ0]
      · have hψ0 : ψ t = 0 := by
          by_contra hne
          exact (Set.disjoint_left.mp hdisj hφ0) hne
        simp [Pi.add_apply, hψ0]
    have hadd_int : ∫ t, (φ + ψ) t ∂μ = (∫ t, φ t ∂μ) + (∫ t, ψ t ∂μ) := by
      simp only [Pi.add_apply]
      exact integral_add hφ hψ
    rw [hadd_int, map_add]
    calc N ((∫ t, φ t ∂μ).toEuclideanLin + (∫ t, ψ t ∂μ).toEuclideanLin)
        ≤ N (∫ t, φ t ∂μ).toEuclideanLin + N (∫ t, ψ t ∂μ).toEuclideanLin :=
            map_add_le_add N _ _
      _ ≤ (∫ t, N (φ t).toEuclideanLin ∂μ) + (∫ t, N (ψ t).toEuclideanLin ∂μ) :=
            add_le_add hPφ hPψ
      _ = ∫ t, (N (φ t).toEuclideanLin + N (ψ t).toEuclideanLin) ∂μ :=
            (integral_add (hindN hφ) (hindN hψ)).symm
      _ = ∫ t, N ((φ + ψ) t).toEuclideanLin ∂μ :=
            integral_congr_ae (.of_forall fun t ↦ (hadd_pt t).symm)
  · have hcontL : Continuous (fun φ : α →₁[μ] Matrix n n 𝕜 ↦
        N (∫ t, φ t ∂μ).toEuclideanLin) :=
      hcontN.comp continuous_integral
    have hcontR : Continuous (fun φ : α →₁[μ] Matrix n n 𝕜 ↦
        ∫ t, N (φ t).toEuclideanLin ∂μ) := by
      refine continuous_iff_continuousAt.mpr fun φ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun {ψ} hψφ ↦ ?_⟩
      have hsub_int := integral_sub (hindN (L1.integrable_coeFn ψ))
        (hindN (L1.integrable_coeFn φ))
      have hdiff_ae : ∀ᵐ t ∂μ,
          |N (ψ t).toEuclideanLin - N (φ t).toEuclideanLin| ≤ C * ‖(ψ - φ) t‖ := by
        filter_upwards [Lp.coeFn_sub ψ φ] with t ht
        have h1 : N (ψ t).toEuclideanLin - N (φ t).toEuclideanLin ≤
            N (ψ t - φ t).toEuclideanLin := by
          have h := map_add_le_add N (ψ t - φ t).toEuclideanLin (φ t).toEuclideanLin
          rw [← map_add, sub_add_cancel] at h
          linarith
        have h2 : N (φ t).toEuclideanLin - N (ψ t).toEuclideanLin ≤
            N (ψ t - φ t).toEuclideanLin := by
          have h := map_add_le_add N (φ t - ψ t).toEuclideanLin (ψ t).toEuclideanLin
          rw [← map_add, sub_add_cancel, ← neg_sub (ψ t) (φ t), map_neg, map_neg_eq_map] at h
          linarith
        have habs : |N (ψ t).toEuclideanLin - N (φ t).toEuclideanLin| ≤
            N (ψ t - φ t).toEuclideanLin := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |N (ψ t).toEuclideanLin - N (φ t).toEuclideanLin|
            ≤ N (ψ t - φ t).toEuclideanLin := habs
          _ ≤ C * ‖ψ t - φ t‖ := hbd _
          _ = C * ‖(ψ - φ) t‖ := by rw [ht, Pi.sub_apply]
      have hdist_eq : ∫ t, C * ‖(ψ - φ) t‖ ∂μ = C * dist ψ φ := by
        rw [integral_const_mul, ← L1.norm_eq_integral_norm (ψ - φ), dist_eq_norm]
      rw [Real.dist_eq]
      calc |∫ t, N (ψ t).toEuclideanLin ∂μ - ∫ t, N (φ t).toEuclideanLin ∂μ|
          = ‖∫ t, (N (ψ t).toEuclideanLin - N (φ t).toEuclideanLin) ∂μ‖ := by
              rw [hsub_int, Real.norm_eq_abs]
        _ ≤ ∫ t, ‖N (ψ t).toEuclideanLin - N (φ t).toEuclideanLin‖ ∂μ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ t, C * ‖(ψ - φ) t‖ ∂μ := by
              refine integral_mono_ae
                ((hindN (L1.integrable_coeFn ψ)).sub (hindN (L1.integrable_coeFn φ))).norm
                ((L1.integrable_coeFn (ψ - φ)).norm.const_mul C) ?_
              filter_upwards [hdiff_ae] with t ht
              simpa only [Real.norm_eq_abs] using ht
        _ = C * dist ψ φ := hdist_eq
        _ ≤ (C + 1) * dist ψ φ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hψφ (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact isClosed_le hcontL hcontR
  · intro φ ψ hfg _ hPφ
    have hfg_N : (fun t ↦ N (φ t).toEuclideanLin) =ᵐ[μ] fun t ↦ N (ψ t).toEuclideanLin :=
      hfg.mono fun t ht ↦ by dsimp only; rw [ht]
    have heq1 := integral_congr_ae hfg
    have heq2 := integral_congr_ae hfg_N
    rwa [← heq1, ← heq2]

private lemma integrableOn_rpow_mul_add_const_neg_two {θ b : ℝ} (hθ : θ ∈ Ioo 0 1) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ θ * (u + b) ^ (-2 : ℝ)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine ⟨?_, ?_⟩
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hθ.1.le).mul ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (by linarith [hx.1])
    · refine HasFiniteIntegral.mono' (g := fun _ : ℝ ↦ b ^ (-2 : ℝ))
        (integrableOn_const measure_Ioc_lt_top.ne).hasFiniteIntegral ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have hpos : 0 ≤ u ^ θ * (u + b) ^ (-2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_of_nonneg hpos]
      have hp1 : u ^ θ ≤ 1 := Real.rpow_le_one hu0 hu1 hθ.1.le
      have hp2 : (u + b) ^ (-2 : ℝ) ≤ b ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg hb.le, Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_pos hb) (by nlinarith)
      simpa using mul_le_mul hp1 hp2 (Real.rpow_nonneg (by linarith) _) zero_le_one
  · refine ⟨?_, ?_⟩
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
        Or.inl (by linarith [mem_Ioi.mp hx])).mul ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
        Or.inl (by linarith [mem_Ioi.mp hx])
    · refine HasFiniteIntegral.mono' (g := fun u : ℝ ↦ u ^ (θ - 2))
        (integrableOn_Ioi_rpow_of_lt (by linarith [hθ.2]) zero_lt_one).hasFiniteIntegral ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans hu
      have hpos : 0 ≤ u ^ θ * (u + b) ^ (-2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_of_nonneg hpos]
      have hinv : (u + b) ^ (-2 : ℝ) ≤ u ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg hu_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_pos hu_pos) (by nlinarith)
      calc u ^ θ * (u + b) ^ (-2 : ℝ)
          ≤ u ^ θ * u ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (θ - 2) := by rw [← Real.rpow_add hu_pos, sub_eq_add_neg]

private lemma integral_rpow_mul_add_neg_two_unit {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∫ u in Ioi (0 : ℝ), u ^ θ * (u + 1) ^ (-2 : ℝ) =
      θ * ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ u 1 := by
  let F : ℝ → ℝ := fun u ↦ -(u ^ θ / (u + 1))
  let f' : ℝ → ℝ := fun u ↦ u ^ θ * (u + 1) ^ (-2 : ℝ) - θ * Real.rpowIntegrand₀₁ θ u 1
  have hcont0 : ContinuousWithinAt F (Ici 0) 0 := by
    have hcont : ContinuousOn F (Ici 0) := by
      refine ContinuousOn.neg (ContinuousOn.div ?_ (by fun_prop) ?_)
      · exact ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hθ.1.le
      · intro u hu; linarith [mem_Ici.mp hu]
    exact hcont.continuousWithinAt self_mem_Ici
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f' u) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu1_pos : 0 < u + 1 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ θ) (θ * u ^ (θ - 1)) u := by
      simpa only [mul_one] using Real.hasDerivAt_rpow_const (p := θ) (Or.inl hu_pos.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 u := (hasDerivAt_id u).add_const 1
    have hquot := (hd1.div hd2 hu1_pos.ne').neg
    convert hquot using 1
    dsimp only [f']
    rw [Real.rpowIntegrand₀₁_eq_pow_div hθ hu_pos.le zero_le_one, mul_one]
    have hu_pow : u ^ θ * (u + 1) ^ (-2 : ℝ) = u ^ θ / (u + 1) ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hu1_pos.le, Real.rpow_natCast,
        div_eq_mul_inv]
    rw [hu_pow]
    field_simp [hu1_pos.ne']
    ring
  have hf'_int : IntegrableOn f' (Ioi 0) :=
    (integrableOn_rpow_mul_add_const_neg_two hθ zero_lt_one).sub
      ((Real.integrableOn_rpowIntegrand₀₁_Ioi hθ zero_le_one).const_mul θ)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbd : ∀ᶠ u in atTop, ‖F u‖ ≤ u ^ (θ - 1) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
      have hu_pos : 0 < u := hu
      have hpos : 0 ≤ u ^ θ / (u + 1) := div_nonneg (Real.rpow_nonneg hu_pos.le _) (by linarith)
      rw [Real.norm_eq_abs, show F u = -(u ^ θ / (u + 1)) from rfl, abs_neg, abs_of_nonneg hpos]
      calc u ^ θ / (u + 1)
          ≤ u ^ θ / u := div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hu_pos
            (by linarith)
        _ = u ^ (θ - 1) := (Real.rpow_sub_one hu_pos.ne' θ).symm
    have hlim : Tendsto (fun u : ℝ ↦ u ^ (θ - 1)) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith [hθ.2] : 0 < -(θ - 1))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      hbd hlim)
  have hzero : ∫ u in Ioi (0 : ℝ), f' u = 0 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hf'_int htend
    simpa [F, Real.zero_rpow hθ.1.ne'] using hftc
  have hsub := integral_sub (integrableOn_rpow_mul_add_const_neg_two hθ zero_lt_one)
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi hθ zero_le_one).const_mul θ)
  have hsub_eq : ∫ u in Ioi (0 : ℝ), f' u =
      (∫ u in Ioi (0 : ℝ), u ^ θ * (u + 1) ^ (-2 : ℝ)) -
        ∫ u in Ioi (0 : ℝ), θ * Real.rpowIntegrand₀₁ θ u 1 := hsub
  rw [hzero, integral_const_mul] at hsub_eq
  linarith

private lemma integral_rpow_mul_add_neg_two {θ b : ℝ} (hθ : θ ∈ Ioo 0 1) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ θ * (t + b) ^ (-2 : ℝ) =
      b ^ (θ - 1) * (θ * ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ u 1) := by
  let g : ℝ → ℝ := fun t ↦ t ^ θ * (t + b) ^ (-2 : ℝ)
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (ne_of_gt hx)).mul ?_
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
      Or.inl (ne_of_gt (by linarith [mem_Ioi.mp hx]))
  have hg_int : IntegrableOn g (Ici 0) :=
    integrableOn_rpow_mul_add_const_neg_two hθ hb |>.congr_set_ae Ioi_ae_eq_Ici.symm
  have heq : EqOn (fun u ↦ g (b * u) * b)
      (fun u ↦ b ^ (θ - 1) * (u ^ θ * (u + 1) ^ (-2 : ℝ))) (Ioi 0) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu1_pos : 0 < u + 1 := by linarith
    dsimp only [g]
    rw [Real.mul_rpow hb.le hu_pos.le, show b * u + b = b * (u + 1) by ring,
      Real.mul_rpow hb.le hu1_pos.le]
    have hpow : b ^ θ * b ^ (-2 : ℝ) * b = b ^ (θ - 1) := by
      calc b ^ θ * b ^ (-2 : ℝ) * b
          = b ^ (θ + -2) * b ^ (1 : ℝ) := by rw [← Real.rpow_add hb, Real.rpow_one]
        _ = b ^ ((θ + -2) + 1) := (Real.rpow_add hb _ _).symm
        _ = b ^ (θ - 1) := by congr 1; ring
    calc b ^ θ * u ^ θ * (b ^ (-2 : ℝ) * (u + 1) ^ (-2 : ℝ)) * b
        = (b ^ θ * b ^ (-2 : ℝ) * b) * (u ^ θ * (u + 1) ^ (-2 : ℝ)) := by ring
      _ = b ^ (θ - 1) * (u ^ θ * (u + 1) ^ (-2 : ℝ)) := by rw [hpow]
  have heq_Ioi : (fun u ↦ g (b * u) * b) =ᵐ[volume.restrict (Ioi 0)]
      fun u ↦ b ^ (θ - 1) * (u ^ θ * (u + 1) ^ (-2 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ heq hu)
  have hint_u : IntegrableOn (fun u ↦ (g ∘ (b * ·)) u * b) (Ici 0) := by
    refine IntegrableOn.congr_set_ae ?_ Ioi_ae_eq_Ici.symm
    have hbase : IntegrableOn (fun u ↦ b ^ (θ - 1) * (u ^ θ * (u + 1) ^ (-2 : ℝ))) (Ioi 0) :=
      (integrableOn_rpow_mul_add_const_neg_two hθ zero_lt_one).const_mul _
    exact hbase.congr_fun (fun u hu ↦ (heq hu).symm) measurableSet_Ioi
  have himg_Ioi : (b * ·) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y / b, div_pos hy hb, mul_div_cancel₀ y hb.ne'⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact mul_pos hb hx
  have himg_Ici : (b * ·) '' Ici (0 : ℝ) = Ici 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y / b, div_nonneg hy hb.le, mul_div_cancel₀ y hb.ne'⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact mul_nonneg hb.le hx
  have hcomp := integral_comp_mul_deriv_Ioi (f := fun u : ℝ ↦ b * u) (f' := fun _ ↦ b) (g := g)
    (a := 0) (continuous_const.mul continuous_id).continuousOn
    (tendsto_id.const_mul_atTop hb)
    (fun u _ ↦ by simpa using ((hasDerivWithinAt_id u (Ioi u)).const_mul b))
    (by rw [himg_Ioi]; exact hg_cont) (by rw [himg_Ici]; exact hg_int) hint_u
  rw [mul_zero] at hcomp
  rw [← hcomp]
  calc ∫ u in Ioi (0 : ℝ), (g ∘ (b * ·)) u * b
      = ∫ u in Ioi (0 : ℝ), b ^ (θ - 1) * (u ^ θ * (u + 1) ^ (-2 : ℝ)) :=
          integral_congr_ae heq_Ioi
    _ = b ^ (θ - 1) * ∫ u in Ioi (0 : ℝ), u ^ θ * (u + 1) ^ (-2 : ℝ) :=
          integral_const_mul _ _
    _ = b ^ (θ - 1) * (θ * ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ u 1) := by
          rw [integral_rpow_mul_add_neg_two_unit hθ]

private lemma cfcₙ_rpowIntegrand₀₁_eq {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {θ t : ℝ} (hθ : θ ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₀₁ θ t) M =
      t ^ (θ - 1) • (1 : Matrix n n 𝕜) - t ^ θ • (t • (1 : Matrix n n 𝕜) + M)⁻¹ := by
  have hfin : (spectrum ℝ M).Finite := M.finite_real_spectrum
  have hqfin : (quasispectrum ℝ M).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ M ▸ hfin.union (finite_singleton 0)
  have h1 : t • (1 : Matrix n n 𝕜) + M = cfc (fun r : ℝ ↦ t + r) M := by
    rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) M, cfc_id' ℝ M hM.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hinv : cfc (fun r : ℝ ↦ (t + r)⁻¹) M = (t • (1 : Matrix n n 𝕜) + M)⁻¹ := by
    rw [h1]
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← cfc_mul (fun r : ℝ ↦ t + r) (fun r : ℝ ↦ (t + r)⁻¹) M
      (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦
        mul_inv_cancel₀ (by linarith [spectrum_nonneg_of_nonneg hM.nonneg hr]),
      cfc_const (1 : ℝ) M, Algebra.algebraMap_eq_smul_one, one_smul]
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _)
      (hf0 := by simp [Real.rpowIntegrand₀₁_zero_right]),
    Real.rpowIntegrand₀₁_eq_sub hθ.2.ne ht,
    cfc_sub _ _ M (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (t ^ (θ - 1)) M, cfc_const_mul (t ^ θ) _ M (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, hinv]

private lemma rpow_eq_const_mul_integral_cfcₙ {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    IntegrableOn (fun t ↦ cfcₙ (Real.rpowIntegrand₀₁ θ t) M) (Ioi 0) volume ∧
      M ^ θ = (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ t 1)⁻¹ •
        ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₀₁ θ t) M := by
  let maxr := sSup (quasispectrum ℝ M)
  have hmaxr : 0 ≤ maxr :=
    le_csSup_of_le (b := 0) (quasispectrum.isCompact ℝ M).bddAbove (by simp) le_rfl
  let bound : ℝ → ℝ := fun t ↦ ‖Real.rpowIntegrand₀₁ θ t maxr‖
  have hf : ContinuousOn (Function.uncurry (Real.rpowIntegrand₀₁ θ))
      (Ioi (0 : ℝ) ×ˢ quasispectrum ℝ M) :=
    Real.continuousOn_rpowIntegrand₀₁_uncurry hθ (quasispectrum ℝ M) fun r hr ↦ by
      rw [quasispectrum_eq_spectrum_union_zero] at hr
      rcases hr with hr | rfl
      · exact spectrum_nonneg_of_nonneg hM.nonneg hr
      · exact le_rfl
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∀ z ∈ quasispectrum ℝ M, ‖Real.rpowIntegrand₀₁ θ t z‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hz0 : 0 ≤ z := by
      rw [quasispectrum_eq_spectrum_union_zero] at hz
      rcases hz with hz | rfl
      · exact spectrum_nonneg_of_nonneg hM.nonneg hz
      · exact le_rfl
    dsimp only [bound]
    rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hθ.1 ht.le hz0),
      Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hθ.1 ht.le hmaxr)]
    exact Real.rpowIntegrand₀₁_monotoneOn hθ ht.le hz0 hmaxr
      (le_csSup (quasispectrum.isCompact ℝ M).bddAbove hz)
  have hbound_int : HasFiniteIntegral bound (volume.restrict (Ioi 0)) := by
    dsimp only [bound]
    rw [hasFiniteIntegral_norm_iff]
    exact (Real.integrableOn_rpowIntegrand₀₁_Ioi hθ hmaxr).2
  have hmapzero : ∀ᵐ x ∂volume.restrict (Ioi 0), Real.rpowIntegrand₀₁ θ x 0 = 0 :=
    .of_forall fun _ ↦ Real.rpowIntegrand₀₁_zero_right
  refine ⟨integrableOn_cfcₙ measurableSet_Ioi _ bound M hf hmapzero hbound hbound_int, ?_⟩
  let C : ℝ := (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ t 1)⁻¹
  have hqfin : (quasispectrum ℝ M).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ M ▸ M.finite_real_spectrum.union (finite_singleton 0)
  have hrpow_cfcₙ : M ^ θ = cfcₙ (fun r : ℝ ↦ r ^ θ) M := by
    rw [CFC.rpow_eq_cfc_real hM.nonneg,
      cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := by simp [Real.zero_rpow hθ.1.ne'])]
  have hcongr :
      M ^ θ = cfcₙ (fun r : ℝ ↦ C • ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ t r) M := by
    rw [hrpow_cfcₙ]
    refine cfcₙ_congr fun r hr ↦ ?_
    have hr0 : 0 ≤ r := by
      rw [quasispectrum_eq_spectrum_union_zero] at hr
      rcases hr with hr | rfl
      · exact spectrum_nonneg_of_nonneg hM.nonneg hr
      · exact le_rfl
    simpa [smul_eq_mul] using Real.rpow_eq_const_mul_integral hθ hr0
  rw [hcongr, cfcₙ_smul (R := ℝ) C (fun r : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ t r) M
      (hqfin.continuousOn _),
    cfcₙ_setIntegral measurableSet_Ioi _ bound M hf hmapzero hbound hbound_int
      hM.isHermitian.isSelfAdjoint]

/-- **Bhatia Lipschitz bound for positive fractional matrix powers**: if `θ ∈ (0, 1]`, `b > 0`,
and `b • 1 ≤ P, Q`, then for every unitarily invariant matrix seminorm `N`,
`N (P ^ θ - Q ^ θ).toEuclideanLin ≤ θ * b ^ (θ - 1) * N (P - Q).toEuclideanLin`. -/
theorem PosDef.rpow_sub_rpow_unitarilyInvariant_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
    {P Q : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P)
    (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    N (P ^ θ - Q ^ θ).toEuclideanLin ≤ θ * b ^ (θ - 1) * N (P - Q).toEuclideanLin := by
  have hPpos : P.PosDef := posDef_of_smul_one_le hb hP
  have hQpos : Q.PosDef := posDef_of_smul_one_le hb hQ
  rcases hθ1.eq_or_lt with rfl | hθ_lt
  · simp [CFC.rpow_one P hPpos.posSemidef.nonneg, CFC.rpow_one Q hQpos.posSemidef.nonneg]
  · have hθ : θ ∈ Ioo 0 1 := ⟨hθ0, hθ_lt⟩
    let C : ℝ := (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ t 1)⁻¹
    have hCpos : 0 < C := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hθ)
    obtain ⟨hintP, hrepP⟩ := rpow_eq_const_mul_integral_cfcₙ hθ hPpos.posSemidef
    obtain ⟨hintQ, hrepQ⟩ := rpow_eq_const_mul_integral_cfcₙ hθ hQpos.posSemidef
    have hsub_eq : P ^ θ - Q ^ θ =
        C • ∫ t in Ioi (0 : ℝ),
          (cfcₙ (Real.rpowIntegrand₀₁ θ t) P - cfcₙ (Real.rpowIntegrand₀₁ θ t) Q) := by
      rw [hrepP, hrepQ, ← smul_sub, ← integral_sub hintP hintQ]
    have hnorm_sub : N (P ^ θ - Q ^ θ).toEuclideanLin =
        C * N (∫ t in Ioi (0 : ℝ),
          (cfcₙ (Real.rpowIntegrand₀₁ θ t) P -
            cfcₙ (Real.rpowIntegrand₀₁ θ t) Q)).toEuclideanLin := by
      rw [hsub_eq, real_smul_toEuclideanLin_seminorm N hCpos.le]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        N (cfcₙ (Real.rpowIntegrand₀₁ θ t) P - cfcₙ (Real.rpowIntegrand₀₁ θ t) Q).toEuclideanLin ≤
          (t ^ θ * (t + b) ^ (-2 : ℝ)) * N (P - Q).toEuclideanLin := by
      intro t ht
      have ht_pos : 0 < t := ht
      rw [cfcₙ_rpowIntegrand₀₁_eq hPpos.posSemidef hθ ht_pos,
        cfcₙ_rpowIntegrand₀₁_eq hQpos.posSemidef hθ ht_pos]
      have halg : (t ^ (θ - 1) • (1 : Matrix n n 𝕜) - t ^ θ • (t • (1 : Matrix n n 𝕜) + P)⁻¹) -
            (t ^ (θ - 1) • (1 : Matrix n n 𝕜) - t ^ θ • (t • (1 : Matrix n n 𝕜) + Q)⁻¹) =
          t ^ θ • ((t • (1 : Matrix n n 𝕜) + Q)⁻¹ - (t • (1 : Matrix n n 𝕜) + P)⁻¹) := by
        rw [smul_sub]
        abel
      rw [halg, real_smul_toEuclideanLin_seminorm N (Real.rpow_nonneg ht_pos.le θ)]
      have htb_pos : 0 < t + b := by positivity
      have htP : (t + b) • (1 : Matrix n n 𝕜) ≤ t • (1 : Matrix n n 𝕜) + P := by
        rw [add_smul]
        exact add_le_add_right hP _
      have htQ : (t + b) • (1 : Matrix n n 𝕜) ≤ t • (1 : Matrix n n 𝕜) + Q := by
        rw [add_smul]
        exact add_le_add_right hQ _
      have hinv := l2_opNorm_inv_sub_inv_le_of_smul_one_le N htb_pos htQ htP
      have hdiff : (t • (1 : Matrix n n 𝕜) + Q) - (t • (1 : Matrix n n 𝕜) + P) = -(P - Q) := by
        abel
      rw [hdiff, map_neg, map_neg_eq_map] at hinv
      calc t ^ θ * N ((t • (1 : Matrix n n 𝕜) + Q)⁻¹ -
              (t • (1 : Matrix n n 𝕜) + P)⁻¹).toEuclideanLin
          ≤ t ^ θ * ((t + b) ^ (-2 : ℝ) * N (P - Q).toEuclideanLin) :=
              mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ht_pos.le θ)
        _ = (t ^ θ * (t + b) ^ (-2 : ℝ)) * N (P - Q).toEuclideanLin := by ring
    have hint_N : IntegrableOn (fun t ↦
        N (cfcₙ (Real.rpowIntegrand₀₁ θ t) P - cfcₙ (Real.rpowIntegrand₀₁ θ t) Q).toEuclideanLin)
        (Ioi 0) volume :=
      integrable_matrix_seminorm N (hintP.sub hintQ)
    have hint_rhs : IntegrableOn
        (fun t ↦ (t ^ θ * (t + b) ^ (-2 : ℝ)) * N (P - Q).toEuclideanLin) (Ioi 0) volume :=
      (integrableOn_rpow_mul_add_const_neg_two hθ hb).mul_const _
    calc N (P ^ θ - Q ^ θ).toEuclideanLin
        = C * N (∫ t in Ioi (0 : ℝ),
            (cfcₙ (Real.rpowIntegrand₀₁ θ t) P -
              cfcₙ (Real.rpowIntegrand₀₁ θ t) Q)).toEuclideanLin := hnorm_sub
      _ ≤ C * ∫ t in Ioi (0 : ℝ),
            N (cfcₙ (Real.rpowIntegrand₀₁ θ t) P -
              cfcₙ (Real.rpowIntegrand₀₁ θ t) Q).toEuclideanLin :=
            mul_le_mul_of_nonneg_left (norm_integral_seminorm_le N (hintP.sub hintQ)) hCpos.le
      _ ≤ C * ∫ t in Ioi (0 : ℝ),
            (t ^ θ * (t + b) ^ (-2 : ℝ)) * N (P - Q).toEuclideanLin := by
            refine mul_le_mul_of_nonneg_left ?_ hCpos.le
            exact integral_mono_ae hint_N hint_rhs
              ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hpt))
      _ = (C * ∫ t in Ioi (0 : ℝ), t ^ θ * (t + b) ^ (-2 : ℝ)) *
            N (P - Q).toEuclideanLin := by
            rw [integral_mul_const, mul_assoc]
      _ = θ * b ^ (θ - 1) * N (P - Q).toEuclideanLin := by
            rw [integral_rpow_mul_add_neg_two hθ hb]
            have hC_ne : (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ u 1) ≠ 0 :=
              (Real.integral_rpowIntegrand₀₁_one_pos hθ).ne'
            have hC_prod : C * (b ^ (θ - 1) *
                (θ * ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ θ u 1)) = θ * b ^ (θ - 1) := by
              dsimp only [C]
              field_simp [hC_ne]
            rw [hC_prod]

end IntegralLipschitz

private lemma l2_opNorm_rpow_neg_le_of_smul_one_le {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s)
    {P : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P) :
    ‖P ^ (-s)‖ ≤ b ^ (-s) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hPpos : P.PosDef := posDef_of_smul_one_le hb hP
  have hPinv_le : P⁻¹ ≤ b⁻¹ • (1 : Matrix n n 𝕜) := by
    have hinv := (Matrix.PosDef.one (n := n) (R := 𝕜) |>.smul hb).inv_le_inv hP
    have hbinv : (b • (1 : Matrix n n 𝕜))⁻¹ = b⁻¹ • (1 : Matrix n n 𝕜) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hb.ne',
        one_smul]
    rwa [hbinv] at hinv
  have hbPinv_le : b • P⁻¹ ≤ 1 := by
    have hsm := smul_le_smul_of_nonneg_left hPinv_le hb.le
    rwa [smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at hsm
  have hbPinv_pos : (b • P⁻¹).PosDef := hPpos.inv.smul hb
  have hrpow_le : (b • P⁻¹) ^ s ≤ 1 := hbPinv_pos.posSemidef.rpow_le_one_of_le_one hbPinv_le hs
  have hsmul_rpow : (b • P⁻¹) ^ s = b ^ s • P ^ (-s) := by
    rw [hPpos.inv.smul_rpow hb s, ← hPpos.rpow_neg s]
  have hnorm_le : ‖b ^ s • P ^ (-s)‖ ≤ 1 := by
    rw [← hsmul_rpow]
    exact ((hbPinv_pos.rpow_posDef s).posSemidef).l2_opNorm_le_one_iff.mpr hrpow_le
  have hbs_pos : 0 < b ^ s := Real.rpow_pos_of_pos hb s
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbs_pos] at hnorm_le
  calc ‖P ^ (-s)‖ = (b ^ s)⁻¹ * (b ^ s * ‖P ^ (-s)‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hbs_pos.ne', one_mul]
    _ ≤ (b ^ s)⁻¹ * 1 := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hbs_pos.le)
    _ = b ^ (-s) := by rw [mul_one, Real.rpow_neg hb.le]

/-- **Bhatia Lipschitz bound for negative fractional matrix powers (`θ ∈ (0, 1]`)**: if
`θ ∈ (0, 1]`, `b > 0`, and `b • 1 ≤ P, Q`, then for every unitarily invariant matrix seminorm `N`,
`N (P ^ (-θ) - Q ^ (-θ)).toEuclideanLin ≤ θ * b ^ (-(θ + 1)) * N (P - Q).toEuclideanLin`. -/
theorem PosDef.rpow_neg_sub_rpow_neg_unitarilyInvariant_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
    {P Q : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P)
    (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    N (P ^ (-θ) - Q ^ (-θ)).toEuclideanLin ≤ θ * b ^ (-(θ + 1)) * N (P - Q).toEuclideanLin := by
  have hPpos : P.PosDef := posDef_of_smul_one_le hb hP
  have hQpos : Q.PosDef := posDef_of_smul_one_le hb hQ
  have hQ_mul : Q ^ (-θ) * Q ^ θ = 1 := by
    rw [← CFC.rpow_add hQpos.isUnit, neg_add_cancel, CFC.rpow_zero Q hQpos.posSemidef.nonneg]
  have hfac : P ^ (-θ) - Q ^ (-θ) = Q ^ (-θ) * (Q ^ θ - P ^ θ) * P ^ (-θ) := by
    calc P ^ (-θ) - Q ^ (-θ)
        = (Q ^ (-θ) * Q ^ θ) * P ^ (-θ) - Q ^ (-θ) * (P ^ θ * P ^ (-θ)) := by
            rw [hQ_mul, Matrix.one_mul, ← CFC.rpow_add hPpos.isUnit, add_neg_cancel,
              CFC.rpow_zero P hPpos.posSemidef.nonneg, Matrix.mul_one]
      _ = Q ^ (-θ) * (Q ^ θ - P ^ θ) * P ^ (-θ) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hsub_sym : N (Q ^ θ - P ^ θ).toEuclideanLin = N (P ^ θ - Q ^ θ).toEuclideanLin := by
    rw [← neg_sub (P ^ θ) (Q ^ θ), map_neg, map_neg_eq_map]
  have hbd_Q := l2_opNorm_rpow_neg_le_of_smul_one_le hb hθ0.le hQ
  have hbd_P := l2_opNorm_rpow_neg_le_of_smul_one_le hb hθ0.le hP
  have hpos_lip := rpow_sub_rpow_unitarilyInvariant_le N hθ0 hθ1 hb hP hQ
  have hN_diff : 0 ≤ N (Q ^ θ - P ^ θ).toEuclideanLin := apply_nonneg N _
  have hbneg_nonneg : 0 ≤ b ^ (-θ) := Real.rpow_nonneg hb.le _
  calc N (P ^ (-θ) - Q ^ (-θ)).toEuclideanLin
      = N (Q ^ (-θ) * (Q ^ θ - P ^ θ) * P ^ (-θ)).toEuclideanLin := by rw [hfac]
    _ ≤ ‖Q ^ (-θ)‖ * N (Q ^ θ - P ^ θ).toEuclideanLin * ‖P ^ (-θ)‖ :=
        N.map_toEuclideanLin_mul_mul_le (Q ^ (-θ)) (Q ^ θ - P ^ θ) (P ^ (-θ))
    _ ≤ b ^ (-θ) * N (Q ^ θ - P ^ θ).toEuclideanLin * b ^ (-θ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbd_Q hN_diff) hbd_P (norm_nonneg _)
          (mul_nonneg hbneg_nonneg hN_diff)
    _ = (b ^ (-θ) * b ^ (-θ)) * N (P ^ θ - Q ^ θ).toEuclideanLin := by rw [hsub_sym]; ring
    _ ≤ (b ^ (-θ) * b ^ (-θ)) * (θ * b ^ (θ - 1) * N (P - Q).toEuclideanLin) :=
        mul_le_mul_of_nonneg_left hpos_lip (mul_nonneg hbneg_nonneg hbneg_nonneg)
    _ = θ * (b ^ (-θ) * b ^ (θ - 1) * b ^ (-θ)) * N (P - Q).toEuclideanLin := by ring
    _ = θ * b ^ (-(θ + 1)) * N (P - Q).toEuclideanLin := by
        have hpow : b ^ (-θ) * b ^ (θ - 1) * b ^ (-θ) = b ^ (-(θ + 1)) := by
          rw [← Real.rpow_add hb, ← Real.rpow_add hb]
          congr 1
          ring
        rw [hpow]

/-- **Bhatia Lipschitz bound for arbitrary negative matrix powers (`t > 0`)**: for any `t > 0`,
`b > 0`, and `b • 1 ≤ P, Q`, and any unitarily invariant matrix seminorm `N`,
`N (P ^ (-t) - Q ^ (-t)).toEuclideanLin ≤ t * b ^ (-(t + 1)) * N (P - Q).toEuclideanLin`. -/
theorem PosDef.rpow_neg_sub_rpow_neg_unitarilyInvariant_le_of_pos
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    {P Q : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P)
    (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    N (P ^ (-t) - Q ^ (-t)).toEuclideanLin ≤ t * b ^ (-(t + 1)) * N (P - Q).toEuclideanLin := by
  have hPpos : P.PosDef := posDef_of_smul_one_le hb hP
  have hQpos : Q.PosDef := posDef_of_smul_one_le hb hQ
  suffices h : ∀ (k : ℕ) (s : ℝ), 0 < s → s ≤ (k : ℝ) →
      N (P ^ (-s) - Q ^ (-s)).toEuclideanLin ≤ s * b ^ (-(s + 1)) * N (P - Q).toEuclideanLin from
    h ⌈t⌉₊ t ht (Nat.le_ceil t)
  intro k
  induction k with
  | zero =>
    intro s hs0 hsle
    exfalso
    simp only [Nat.cast_zero] at hsle
    linarith
  | succ k ih =>
    intro s hs0 hsle
    by_cases hs1 : s ≤ 1
    · exact rpow_neg_sub_rpow_neg_unitarilyInvariant_le N hs0 hs1 hb hP hQ
    · push Not at hs1
      let u : ℝ := s - 1
      have hu0 : 0 < u := by linarith
      have huk : u ≤ (k : ℝ) := by push_cast at hsle ⊢; linarith
      have ihu := ih u hu0 huk
      have hPinv_eq : P ^ (-1 : ℝ) = P⁻¹ := by
        rw [hPpos.rpow_neg 1, CFC.rpow_one P⁻¹ hPpos.inv.posSemidef.nonneg]
      have hQinv_eq : Q ^ (-1 : ℝ) = Q⁻¹ := by
        rw [hQpos.rpow_neg 1, CFC.rpow_one Q⁻¹ hQpos.inv.posSemidef.nonneg]
      have hP_split : P ^ (-s) = P ^ (-u) * P⁻¹ := by
        rw [← hPinv_eq, ← CFC.rpow_add hPpos.isUnit]
        congr 1
        dsimp only [u]
        ring
      have hQ_split : Q ^ (-s) = Q ^ (-u) * Q⁻¹ := by
        rw [← hQinv_eq, ← CFC.rpow_add hQpos.isUnit]
        congr 1
        dsimp only [u]
        ring
      have hsplit : P ^ (-s) - Q ^ (-s) =
          P ^ (-u) * (P⁻¹ - Q⁻¹) * 1 + 1 * (P ^ (-u) - Q ^ (-u)) * Q⁻¹ := by
        rw [hP_split, hQ_split, Matrix.mul_one, Matrix.one_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul]
        abel
      have htri : N (P ^ (-s) - Q ^ (-s)).toEuclideanLin ≤
          N (P ^ (-u) * (P⁻¹ - Q⁻¹) * 1).toEuclideanLin +
            N (1 * (P ^ (-u) - Q ^ (-u)) * Q⁻¹).toEuclideanLin := by
        rw [hsplit, map_add]
        exact map_add_le_add N _ _
      have hN1 : N (P ^ (-u) * (P⁻¹ - Q⁻¹) * 1).toEuclideanLin ≤
          b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := by
        have hmul := N.map_toEuclideanLin_mul_mul_le (P ^ (-u)) (P⁻¹ - Q⁻¹) 1
        have h1 : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := Matrix.l2_opNorm_one_le
        have hP_u := l2_opNorm_rpow_neg_le_of_smul_one_le hb hu0.le hP
        have hinv_diff := l2_opNorm_inv_sub_inv_le_of_smul_one_le N hb hP hQ
        have hN_inv : 0 ≤ N (P⁻¹ - Q⁻¹).toEuclideanLin := apply_nonneg N _
        calc N (P ^ (-u) * (P⁻¹ - Q⁻¹) * 1).toEuclideanLin
            ≤ ‖P ^ (-u)‖ * N (P⁻¹ - Q⁻¹).toEuclideanLin * ‖(1 : Matrix n n 𝕜)‖ := hmul
          _ ≤ b ^ (-u) * N (P⁻¹ - Q⁻¹).toEuclideanLin * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hP_u hN_inv) h1 (norm_nonneg _)
                (mul_nonneg (Real.rpow_nonneg hb.le _) hN_inv)
          _ = b ^ (-u) * N (P⁻¹ - Q⁻¹).toEuclideanLin := by rw [mul_one]
          _ ≤ b ^ (-u) * (b ^ (-2 : ℝ) * N (P - Q).toEuclideanLin) :=
              mul_le_mul_of_nonneg_left hinv_diff (Real.rpow_nonneg hb.le _)
          _ = b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := by
              rw [← mul_assoc, ← Real.rpow_add hb]
              congr 2
              dsimp only [u]
              ring
      have hN2 : N (1 * (P ^ (-u) - Q ^ (-u)) * Q⁻¹).toEuclideanLin ≤
          u * b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := by
        have hmul := N.map_toEuclideanLin_mul_mul_le 1 (P ^ (-u) - Q ^ (-u)) Q⁻¹
        have h1 : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := Matrix.l2_opNorm_one_le
        have hQ_inv := l2_opNorm_inv_le_inv_of_smul_one_le hb hQ
        have hN_u : 0 ≤ N (P ^ (-u) - Q ^ (-u)).toEuclideanLin := apply_nonneg N _
        calc N (1 * (P ^ (-u) - Q ^ (-u)) * Q⁻¹).toEuclideanLin
            ≤ ‖(1 : Matrix n n 𝕜)‖ * N (P ^ (-u) - Q ^ (-u)).toEuclideanLin * ‖Q⁻¹‖ := hmul
          _ ≤ 1 * N (P ^ (-u) - Q ^ (-u)).toEuclideanLin * b⁻¹ :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 hN_u) hQ_inv (norm_nonneg _)
                (mul_nonneg zero_le_one hN_u)
          _ = b⁻¹ * N (P ^ (-u) - Q ^ (-u)).toEuclideanLin := by ring
          _ ≤ b⁻¹ * (u * b ^ (-(u + 1)) * N (P - Q).toEuclideanLin) :=
              mul_le_mul_of_nonneg_left ihu (inv_nonneg.mpr hb.le)
          _ = u * b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := by
              rw [← Real.rpow_neg_one b]
              calc b ^ (-1 : ℝ) * (u * b ^ (-(u + 1)) * N (P - Q).toEuclideanLin)
                  = u * (b ^ (-1 : ℝ) * b ^ (-(u + 1))) * N (P - Q).toEuclideanLin := by ring
                _ = u * b ^ (-1 + -(u + 1)) * N (P - Q).toEuclideanLin := by
                    rw [← Real.rpow_add hb]
                _ = u * b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := by
                    rw [show (-1 + -(u + 1) : ℝ) = -(s + 1) by dsimp only [u]; ring]
      calc N (P ^ (-s) - Q ^ (-s)).toEuclideanLin
          ≤ N (P ^ (-u) * (P⁻¹ - Q⁻¹) * 1).toEuclideanLin +
              N (1 * (P ^ (-u) - Q ^ (-u)) * Q⁻¹).toEuclideanLin := htri
        _ ≤ b ^ (-(s + 1)) * N (P - Q).toEuclideanLin +
              u * b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := add_le_add hN1 hN2
        _ = s * b ^ (-(s + 1)) * N (P - Q).toEuclideanLin := by
            dsimp only [u]
            ring

private lemma opNorm_toEuclideanLin_eq (A : Matrix n n 𝕜) :
    TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        A.toEuclideanLin = ‖A‖ := by
  rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
  congr 1

/-- Spectral operator-norm Lipschitz bound for positive fractional powers (`θ ∈ (0, 1]`):
`‖P ^ θ - Q ^ θ‖ ≤ θ * b ^ (θ - 1) * ‖P - Q‖` whenever `b > 0` and `b • 1 ≤ P, Q`. -/
theorem PosDef.rpow_sub_rpow_norm_le {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
    {P Q : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P)
    (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    ‖P ^ θ - Q ^ θ‖ ≤ θ * b ^ (θ - 1) * ‖P - Q‖ := by
  simpa only [opNorm_toEuclideanLin_eq] using
    rpow_sub_rpow_unitarilyInvariant_le
      (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
      hθ0 hθ1 hb hP hQ

/-- Spectral operator-norm Lipschitz bound for negative fractional powers (`θ ∈ (0, 1]`):
`‖P ^ (-θ) - Q ^ (-θ)‖ ≤ θ * b ^ (-(θ + 1)) * ‖P - Q‖` whenever `b > 0` and `b • 1 ≤ P, Q`. -/
theorem PosDef.rpow_neg_sub_rpow_neg_norm_le {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
    {P Q : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P)
    (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    ‖P ^ (-θ) - Q ^ (-θ)‖ ≤ θ * b ^ (-(θ + 1)) * ‖P - Q‖ := by
  simpa only [opNorm_toEuclideanLin_eq] using
    rpow_neg_sub_rpow_neg_unitarilyInvariant_le
      (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
      hθ0 hθ1 hb hP hQ

/-- Spectral operator-norm Lipschitz bound for arbitrary negative matrix powers (`t > 0`):
`‖P ^ (-t) - Q ^ (-t)‖ ≤ t * b ^ (-(t + 1)) * ‖P - Q‖` whenever `b > 0` and `b • 1 ≤ P, Q`. -/
theorem PosDef.rpow_neg_sub_rpow_neg_norm_le_of_pos {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    {P Q : Matrix n n 𝕜} (hP : b • (1 : Matrix n n 𝕜) ≤ P)
    (hQ : b • (1 : Matrix n n 𝕜) ≤ Q) :
    ‖P ^ (-t) - Q ^ (-t)‖ ≤ t * b ^ (-(t + 1)) * ‖P - Q‖ := by
  simpa only [opNorm_toEuclideanLin_eq] using
    rpow_neg_sub_rpow_neg_unitarilyInvariant_le_of_pos
      (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
      ht hb hP hQ

section FurutaRatio

private lemma re_inner_toEuclideanLin_eq_re_dotProduct (A : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) := by
  rw [PiLp.inner_apply, map_sum, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, toLpLin_apply, WithLp.ofLp_toLp, starRingEnd_apply, mul_comm,
    Pi.star_apply]

private lemma re_inner_toEuclideanLin_le_of_le {A B : Matrix n n 𝕜} (hAB : A ≤ B)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_eq_re_dotProduct, re_inner_toEuclideanLin_eq_re_dotProduct]
  have h := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg x.ofLp
  rw [sub_mulVec, dotProduct_sub, map_sub] at h
  linarith

private lemma re_inner_real_smul (a : ℝ) (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, (a • A).toEuclideanLin x⟫_𝕜 = a * RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) a A, map_smul, LinearMap.smul_apply,
    inner_smul_right, RCLike.re_ofReal_mul]

private lemma re_inner_one_eq_norm_sq (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, (1 : Matrix n n 𝕜).toEuclideanLin x⟫_𝕜 = ‖x‖ ^ 2 := by
  rw [re_inner_toEuclideanLin_eq_re_dotProduct, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq,
    dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private lemma scalar_rpow_tangent_le {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 1 ≤ r) {t : ℝ}
    (ht : 0 ≤ t) : (1 - r) * c ^ r + r * c ^ (r - 1) * t ≤ t ^ r := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  · have hr_pos : 0 < r := zero_lt_one.trans hlt
    have hw₁ : 0 ≤ 1 / r := by positivity
    have hw₂ : 0 ≤ (r - 1) / r := div_nonneg (sub_nonneg.mpr hlt.le) hr_pos.le
    have hw_sum : 1 / r + (r - 1) / r = 1 := by field_simp; ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (Real.rpow_nonneg ht r) (Real.rpow_nonneg hc.le r) hw_sum
    have ht_eq : (t ^ r) ^ (1 / r) = t := by
      rw [← Real.rpow_mul ht, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    have hc_eq : (c ^ r) ^ ((r - 1) / r) = c ^ (r - 1) := by
      rw [← Real.rpow_mul hc.le, mul_div_cancel₀ _ hr_pos.ne']
    rw [ht_eq, hc_eq] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm hr_pos.le
    have hrhs : r * (1 / r * t ^ r + (r - 1) / r * c ^ r) = t ^ r + (r - 1) * c ^ r := by
      field_simp
    linarith

private lemma re_inner_rpow_le_matrix {B : Matrix n n 𝕜} (hB : B.PosSemidef) {r : ℝ}
    (hr : 1 ≤ r) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) ^ r ≤
      RCLike.re ⟪x, (B ^ r).toEuclideanLin x⟫_𝕜 := by
  let c : ℝ := RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜
  have hc0 : 0 ≤ c := by
    rw [show c = RCLike.re (star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) from
      re_inner_toEuclideanLin_eq_re_dotProduct B x]
    exact hB.re_dotProduct_nonneg x.ofLp
  rcases hc0.eq_or_lt with h0 | hc_pos
  · change c ^ r ≤ _
    rw [← h0, Real.zero_rpow (zero_lt_one.trans_le hr).ne',
      re_inner_toEuclideanLin_eq_re_dotProduct]
    exact (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := r))).re_dotProduct_nonneg x.ofLp
  · have hfin : (spectrum ℝ B).Finite := B.finite_real_spectrum
    have hspec : ∀ t ∈ spectrum ℝ B, 0 ≤ t :=
      fun t ht ↦ spectrum_nonneg_of_nonneg hB.nonneg ht
    have hloew : ((1 - r) * c ^ r) • (1 : Matrix n n 𝕜) + (r * c ^ (r - 1)) • B ≤ B ^ r := by
      rw [CFC.rpow_eq_cfc_real hB.nonneg]
      have haff : ((1 - r) * c ^ r) • (1 : Matrix n n 𝕜) + (r * c ^ (r - 1)) • B =
          cfc (fun t : ℝ ↦ (1 - r) * c ^ r + (r * c ^ (r - 1)) * t) B := by
        rw [cfc_const_add _ (fun t : ℝ ↦ r * c ^ (r - 1) * t) B,
          cfc_const_mul _ (fun t : ℝ ↦ t) B (hfin.continuousOn _),
          cfc_id' ℝ B hB.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
      rw [haff]
      exact cfc_mono (fun t ht ↦ scalar_rpow_tangent_le hc_pos hr (hspec t ht))
        (hfin.continuousOn _) (hfin.continuousOn _)
    have hineq := re_inner_toEuclideanLin_le_of_le hloew x
    have h1x : RCLike.re ⟪x, (1 : Matrix n n 𝕜).toEuclideanLin x⟫_𝕜 = 1 := by
      rw [re_inner_one_eq_norm_sq, hx, one_pow]
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add, re_inner_real_smul,
      re_inner_real_smul, h1x, mul_one] at hineq
    have hcollapse : (1 - r) * c ^ r + r * c ^ (r - 1) * c = c ^ r := by
      have hmul : c ^ (r - 1) * c = c ^ r := by
        rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
      calc (1 - r) * c ^ r + r * c ^ (r - 1) * c
          = (1 - r) * c ^ r + r * (c ^ (r - 1) * c) := by ring
        _ = (1 - r) * c ^ r + r * c ^ r := by rw [hmul]
        _ = c ^ r := by ring
    change c ^ r ≤ _
    linarith

private lemma rpow_le_smul_self_of_le_smul_one {C : Matrix n n 𝕜} (hC : C.PosSemidef)
    {M r : ℝ} (_hM : 0 ≤ M) (hr : 1 ≤ r) (hCM : C ≤ M • (1 : Matrix n n 𝕜)) :
    C ^ r ≤ M ^ (r - 1) • C := by
  have hfin : (spectrum ℝ C).Finite := C.finite_real_spectrum
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hspec : ∀ t ∈ spectrum ℝ C, t ∈ Icc 0 M := fun t ht ↦ by
    refine ⟨spectrum_nonneg_of_nonneg hC.nonneg ht, ?_⟩
    have hle := (le_algebraMap_iff_spectrum_le (ha := hC.isHermitian.isSelfAdjoint)).mp
      (by simpa [Algebra.algebraMap_eq_smul_one] using hCM) t ht
    exact hle
  rw [CFC.rpow_eq_cfc_real hC.nonneg]
  conv_rhs =>
    rw [← cfc_id' ℝ C hC.isHermitian.isSelfAdjoint,
      ← cfc_const_mul (M ^ (r - 1)) (fun t : ℝ ↦ t) C (hfin.continuousOn _)]
  refine cfc_mono (fun t ht ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  obtain ⟨ht0, htM⟩ := hspec t ht
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  · have hM_pos : 0 < M := ht_pos.trans_le htM
    calc t ^ r = t * t ^ (r - 1) := by
          rw [← Real.rpow_one_add' ht0 (by linarith), add_sub_cancel]
      _ ≤ t * M ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 htM (sub_nonneg.mpr hr)) ht0
      _ = M ^ (r - 1) * t := mul_comm _ _

private lemma rpow_le_cond_mul_rpow_aux {m M r : ℝ} (hm : 0 < m) (hM : m ≤ M) (hr : 1 ≤ r)
    {A B : Matrix n n 𝕜} (_hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) (hmB : m • (1 : Matrix n n 𝕜) ≤ B)
    (hAM_rpow : A ^ r ≤ M ^ (r - 1) • A) :
    A ^ r ≤ (M / m) ^ (r - 1) • B ^ r := by
  have hM0 : 0 ≤ M := hm.le.trans hM
  have hherm : ((M / m) ^ (r - 1) • B ^ r - A ^ r).IsHermitian := by
    have hBr : (B ^ r).PosSemidef := nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := r))
    have hAr : (A ^ r).PosSemidef := nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := r))
    exact ((hBr.smul (Real.rpow_nonneg (div_nonneg hM0 hm.le) _)).isHermitian).sub hAr.isHermitian
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hherm.im_star_dotProduct_mulVec_self v⟩
  by_cases hv : v = 0
  · simp [hv]
  · set y : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
    have hy0 : y ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set x : EuclideanSpace 𝕜 n := ((‖y‖ : 𝕜)⁻¹) • y
    have hx : ‖x‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hynorm, inv_mul_cancel₀ hynorm.ne']
    have hx_quad : ∀ (P : Matrix n n 𝕜), P.IsHermitian →
        0 ≤ RCLike.re ⟪x, P.toEuclideanLin x⟫_𝕜 →
        0 ≤ RCLike.re (star v ⬝ᵥ (P *ᵥ v)) := by
      intro P _ hP
      have hv_eq : y = (‖y‖ : 𝕜) • x := by
        dsimp only [x]
        rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hynorm.ne'), one_smul]
      rw [← show y.ofLp = v from rfl, ← re_inner_toEuclideanLin_eq_re_dotProduct P y]
      rw [hv_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
      exact mul_nonneg (mul_nonneg hynorm.le hynorm.le) hP
    refine hx_quad _ hherm ?_
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, re_inner_real_smul, sub_nonneg]
    have h1x : RCLike.re ⟪x, (1 : Matrix n n 𝕜).toEuclideanLin x⟫_𝕜 = 1 := by
      rw [re_inner_one_eq_norm_sq, hx, one_pow]
    have hm_le_B : m ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 := by
      have h := re_inner_toEuclideanLin_le_of_le hmB x
      rwa [re_inner_real_smul, h1x, mul_one] at h
    have hAr_le : RCLike.re ⟪x, (A ^ r).toEuclideanLin x⟫_𝕜 ≤
        M ^ (r - 1) * RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 := by
      have h1 := re_inner_toEuclideanLin_le_of_le hAM_rpow x
      rw [re_inner_real_smul] at h1
      have h2 := re_inner_toEuclideanLin_le_of_le hAB x
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM0 _))
    have hM_fac : M ^ (r - 1) = (M / m) ^ (r - 1) * m ^ (r - 1) := by
      rw [Real.div_rpow hM0 hm.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm _).ne']
    have hpow_le : m ^ (r - 1) ≤ (RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) ^ (r - 1) :=
      Real.rpow_le_rpow hm.le hm_le_B (sub_nonneg.mpr hr)
    have hmB_pos : 0 < RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 := hm.trans_le hm_le_B
    have hhm : (RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) ^ (r - 1) *
        RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 =
        (RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) ^ r := by
      rw [← Real.rpow_add_one hmB_pos.ne', sub_add_cancel]
    have hratio_nn : 0 ≤ (M / m) ^ (r - 1) := Real.rpow_nonneg (div_nonneg hM0 hm.le) _
    calc RCLike.re ⟪x, (A ^ r).toEuclideanLin x⟫_𝕜
        ≤ M ^ (r - 1) * RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 := hAr_le
      _ = (M / m) ^ (r - 1) * (m ^ (r - 1) * RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) := by
          rw [hM_fac, mul_assoc]
      _ ≤ (M / m) ^ (r - 1) *
            ((RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) ^ (r - 1) *
              RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le hmB_pos.le) hratio_nn
      _ = (M / m) ^ (r - 1) * (RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) ^ r := by rw [hhm]
      _ ≤ (M / m) ^ (r - 1) * RCLike.re ⟪x, (B ^ r).toEuclideanLin x⟫_𝕜 :=
          mul_le_mul_of_nonneg_left (re_inner_rpow_le_matrix hB hr hx) hratio_nn

/-- **Furuta's condition-number power ratio inequality (1998)**: if `m₁ I ≤ A ≤ M₁ I`,
`m₂ I ≤ B ≤ M₂ I`, `0 < m₁`, `0 < m₂`, `A ≤ B`, and `1 ≤ r`, then
`A ^ r ≤ (M₁ / m₁) ^ (r - 1) • B ^ r` and `A ^ r ≤ (M₂ / m₂) ^ (r - 1) • B ^ r`. -/
theorem PosDef.rpow_le_cond_mul_rpow {m₁ M₁ m₂ M₂ r : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hr : 1 ≤ r) {A B : Matrix n n 𝕜}
    (hAm : m₁ • (1 : Matrix n n 𝕜) ≤ A) (hAM : A ≤ M₁ • (1 : Matrix n n 𝕜))
    (hBm : m₂ • (1 : Matrix n n 𝕜) ≤ B) (hBM : B ≤ M₂ • (1 : Matrix n n 𝕜))
    (hAB : A ≤ B) :
    A ^ r ≤ (M₁ / m₁) ^ (r - 1) • B ^ r ∧ A ^ r ≤ (M₂ / m₂) ^ (r - 1) • B ^ r := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim (A ^ r) 0, Subsingleton.elim (B ^ r) 0]
  · have hApos : A.PosDef := posDef_of_smul_one_le hm₁ hAm
    have hBpos : B.PosDef := posDef_of_smul_one_le hm₂ hBm
    obtain ⟨i₀⟩ := hNE
    have hmM₁ : m₁ ≤ M₁ := by
      have hd := (Matrix.le_iff.mp (hAm.trans hAM)).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, mul_one,
        RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_sub] at hd
      rw [RCLike.nonneg_iff, RCLike.ofReal_re] at hd
      linarith [hd.1]
    have hmM₂ : m₂ ≤ M₂ := by
      have hd := (Matrix.le_iff.mp (hBm.trans hBM)).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, mul_one,
        RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_sub] at hd
      rw [RCLike.nonneg_iff, RCLike.ofReal_re] at hd
      linarith [hd.1]
    have hM₁0 : 0 ≤ M₁ := hm₁.le.trans hmM₁
    have hM₂0 : 0 ≤ M₂ := hm₂.le.trans hmM₂
    have hAM_rpow : A ^ r ≤ M₁ ^ (r - 1) • A :=
      rpow_le_smul_self_of_le_smul_one hApos.posSemidef hM₁0 hr hAM
    have hBM_rpow : A ^ r ≤ M₂ ^ (r - 1) • A :=
      rpow_le_smul_self_of_le_smul_one hApos.posSemidef hM₂0 hr (hAB.trans hBM)
    exact ⟨rpow_le_cond_mul_rpow_aux hm₁ hmM₁ hr hApos.posSemidef hBpos.posSemidef hAB
        (hAm.trans hAB) hAM_rpow,
      rpow_le_cond_mul_rpow_aux hm₂ hmM₂ hr hApos.posSemidef hBpos.posSemidef hAB hBm hBM_rpow⟩

end FurutaRatio

section StrictOrderAndCommute

omit [Fintype n] in
private lemma posDef_diagonal_sub_of_rpow {d : n → ℝ} (hd : ∀ i, 0 < d i) {δ α : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) :
    (diagonal (fun i ↦ (((d i + δ) ^ α - d i ^ α : ℝ) : 𝕜))).PosDef := by
  refine Matrix.posDef_diagonal_iff.mpr fun i ↦ ?_
  rw [RCLike.pos_iff, RCLike.ofReal_re, RCLike.ofReal_im, sub_pos]
  exact ⟨Real.rpow_lt_rpow (hd i).le (by linarith) hα, rfl⟩

/-- Strict Loewner power monotonicity on positive-definite differences: if `B.PosDef`,
`(A - B).PosDef`, and `α ∈ (0, 1]`, then `(A ^ α - B ^ α).PosDef`. -/
theorem PosDef.rpow_posDef_sub_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {A B : Matrix n n 𝕜} (hB : B.PosDef) (hBA : (A - B).PosDef) :
    (A ^ α - B ^ α).PosDef := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨by rw [Subsingleton.elim (A ^ α - B ^ α) 0]; exact isHermitian_zero,
      fun x hx ↦ (hx (Finsupp.ext fun i ↦ hE.elim i)).elim⟩
  · set δ : ℝ := hBA.isHermitian.minEigenvalue
    have hδ : 0 < δ := hBA.minEigenvalue_pos
    have hδ_le : B + δ • (1 : Matrix n n 𝕜) ≤ A := by
      have hmin := hBA.isHermitian.minEigenvalue_smul_one_le
      rw [Matrix.le_iff] at hmin ⊢
      have heq : A - (B + δ • (1 : Matrix n n 𝕜)) = (A - B) - δ • (1 : Matrix n n 𝕜) := by abel
      exact heq ▸ hmin
    have hBδ_pos : (B + δ • (1 : Matrix n n 𝕜)).PosDef :=
      hB.add ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hδ)
    have hloew : (B + δ • (1 : Matrix n n 𝕜)) ^ α ≤ A ^ α :=
      hBδ_pos.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one ⟨hα0.le, hα1⟩ hδ_le
    set U : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    have hU : U ∈ unitaryGroup n 𝕜 := hB.isHermitian.eigenvectorUnitary.property
    have hUU : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    have hUh_inj : Function.Injective (Uᴴ *ᵥ ·) := fun x y hxy ↦ by
      simpa only [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] using congrArg (U *ᵥ ·) hxy
    have hspec : B = U * diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
      have h0 := hB.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      exact h0
    have hδ1 : δ • (1 : Matrix n n 𝕜) = diagonal fun _ ↦ (δ : 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]
    have hBδ_eq : B + δ • (1 : Matrix n n 𝕜) =
        U * diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i + δ : ℝ) : 𝕜)) * Uᴴ := by
      calc B + δ • (1 : Matrix n n 𝕜)
          = U * diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ +
              U * (δ • (1 : Matrix n n 𝕜)) * Uᴴ := by
            conv_lhs => enter [1]; rw [hspec]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        _ = U * (diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) +
              diagonal (fun _ ↦ (δ : 𝕜))) * Uᴴ := by
            rw [hδ1, ← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i + δ : ℝ) : 𝕜)) * Uᴴ := by
            rw [Matrix.diagonal_add]
            congr 2; ext i; simp [RCLike.ofReal_add]
    have hdB : (diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜))).PosSemidef :=
      PosSemidef.diagonal fun i ↦
        RCLike.nonneg_iff.mpr
          ⟨by simpa only [RCLike.ofReal_re] using (hB.eigenvalues_pos i).le, by simp⟩
    have hdBδ : (diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i + δ : ℝ) : 𝕜))).PosSemidef :=
      PosSemidef.diagonal fun i ↦
        RCLike.nonneg_iff.mpr
          ⟨by simpa only [RCLike.ofReal_re] using
              (by linarith [hB.eigenvalues_pos i] : 0 ≤ hB.isHermitian.eigenvalues i + δ),
            by simp⟩
    have hBrpow : B ^ α =
        U * diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i ^ α : ℝ) : 𝕜)) * Uᴴ := by
      conv_lhs => rw [hspec]
      rw [hdB.rpow_unitary_conj hU, rpow_diagonal_ofReal (fun i ↦ (hB.eigenvalues_pos i).le)]
    have hdiff_eq : (B + δ • (1 : Matrix n n 𝕜)) ^ α - B ^ α =
        U * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i + δ) ^ α -
          hB.isHermitian.eigenvalues i ^ α : ℝ) : 𝕜)) * Uᴴ := by
      rw [hBδ_eq, hdBδ.rpow_unitary_conj hU, rpow_diagonal_ofReal
        (fun i ↦ by linarith [hB.eigenvalues_pos i]), hBrpow]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 2; ext i; simp [RCLike.ofReal_sub]
    have hstrict_δ : ((B + δ • (1 : Matrix n n 𝕜)) ^ α - B ^ α).PosDef := by
      rw [hdiff_eq]
      have heq_conj : U * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i + δ) ^ α -
            hB.isHermitian.eigenvalues i ^ α : ℝ) : 𝕜)) * Uᴴ =
          (Uᴴ)ᴴ * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i + δ) ^ α -
            hB.isHermitian.eigenvalues i ^ α : ℝ) : 𝕜)) * Uᴴ := by
        rw [conjTranspose_conjTranspose]
      rw [heq_conj]
      exact (posDef_diagonal_sub_of_rpow hB.eigenvalues_pos hδ hα0).conjTranspose_mul_mul_same
        hUh_inj
    have hsum : A ^ α - B ^ α =
        ((B + δ • (1 : Matrix n n 𝕜)) ^ α - B ^ α) +
          (A ^ α - (B + δ • (1 : Matrix n n 𝕜)) ^ α) := by abel
    rw [hsum]
    exact hstrict_δ.add_posSemidef (Matrix.le_iff.mp hloew)

/-- Strict Loewner power antitonicity on positive-definite differences: if `B.PosDef`,
`(A - B).PosDef`, and `α ∈ [-1, 0)`, then `(B ^ α - A ^ α).PosDef`. -/
theorem PosDef.rpow_neg_posDef_sub_rpow_neg {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 0)
    {A B : Matrix n n 𝕜} (hB : B.PosDef) (hBA : (A - B).PosDef) :
    (B ^ α - A ^ α).PosDef := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨by rw [Subsingleton.elim (B ^ α - A ^ α) 0]; exact isHermitian_zero,
      fun x hx ↦ (hx (Finsupp.ext fun i ↦ hE.elim i)).elim⟩
  · have hA : A.PosDef := by
      simpa only [add_sub_cancel] using hB.add hBA
    set δ : ℝ := hBA.isHermitian.minEigenvalue
    have hδ : 0 < δ := hBA.minEigenvalue_pos
    have hδ_le : B + δ • (1 : Matrix n n 𝕜) ≤ A := by
      have hmin := hBA.isHermitian.minEigenvalue_smul_one_le
      rw [Matrix.le_iff] at hmin ⊢
      have heq : A - (B + δ • (1 : Matrix n n 𝕜)) = (A - B) - δ • (1 : Matrix n n 𝕜) := by abel
      exact heq ▸ hmin
    have hBδ_pos : (B + δ • (1 : Matrix n n 𝕜)).PosDef :=
      hB.add ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hδ)
    have hinv_le : A⁻¹ ≤ (B + δ • (1 : Matrix n n 𝕜))⁻¹ := hBδ_pos.inv_le_inv hδ_le
    set U : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    have hU : U ∈ unitaryGroup n 𝕜 := hB.isHermitian.eigenvectorUnitary.property
    have hUU : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    have hUU' : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hUh_inj : Function.Injective (Uᴴ *ᵥ ·) := fun x y hxy ↦ by
      simpa only [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] using congrArg (U *ᵥ ·) hxy
    have hspec : B = U * diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
      have h0 := hB.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      exact h0
    have hδ1 : δ • (1 : Matrix n n 𝕜) = diagonal fun _ ↦ (δ : 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]
    have hBδ_eq : B + δ • (1 : Matrix n n 𝕜) =
        U * diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i + δ : ℝ) : 𝕜)) * Uᴴ := by
      calc B + δ • (1 : Matrix n n 𝕜)
          = U * diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ +
              U * (δ • (1 : Matrix n n 𝕜)) * Uᴴ := by
            conv_lhs => enter [1]; rw [hspec]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        _ = U * (diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) +
              diagonal (fun _ ↦ (δ : 𝕜))) * Uᴴ := by
            rw [hδ1, ← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i + δ : ℝ) : 𝕜)) * Uᴴ := by
            rw [Matrix.diagonal_add]
            congr 2; ext i; simp [RCLike.ofReal_add]
    have hinv_diag : ∀ (f : n → ℝ), (∀ i, f i ≠ 0) →
        (U * diagonal (fun i ↦ (f i : 𝕜)) * Uᴴ)⁻¹ =
          U * diagonal (fun i ↦ (((f i)⁻¹ : ℝ) : 𝕜)) * Uᴴ := fun f hf ↦ by
      apply Matrix.inv_eq_right_inv
      calc (U * diagonal (fun i ↦ (f i : 𝕜)) * Uᴴ) *
            (U * diagonal (fun i ↦ (((f i)⁻¹ : ℝ) : 𝕜)) * Uᴴ)
          = U * (diagonal (fun i ↦ (f i : 𝕜)) * (Uᴴ * U) *
              diagonal (fun i ↦ (((f i)⁻¹ : ℝ) : 𝕜))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ (f i : 𝕜)) *
              diagonal (fun i ↦ (((f i)⁻¹ : ℝ) : 𝕜))) * Uᴴ := by
              rw [hUU', Matrix.mul_one]
        _ = U * 1 * Uᴴ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij
                rw [diagonal_apply_eq, one_apply_eq, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hf i),
                  RCLike.ofReal_one]
              · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    have hBinv_eq :
        B⁻¹ = U * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i)⁻¹ : ℝ) : 𝕜)) * Uᴴ := by
      calc B⁻¹ = (U * diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ)⁻¹ :=
            congrArg Inv.inv hspec
        _ = U * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i)⁻¹ : ℝ) : 𝕜)) * Uᴴ :=
            hinv_diag _ fun i ↦ (hB.eigenvalues_pos i).ne'
    have hBδinv_eq : (B + δ • (1 : Matrix n n 𝕜))⁻¹ =
        U * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i + δ)⁻¹ : ℝ) : 𝕜)) * Uᴴ := by
      calc (B + δ • (1 : Matrix n n 𝕜))⁻¹
          = (U * diagonal (fun i ↦ ((hB.isHermitian.eigenvalues i + δ : ℝ) : 𝕜)) * Uᴴ)⁻¹ :=
            congrArg Inv.inv hBδ_eq
        _ = U * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i + δ)⁻¹ : ℝ) : 𝕜)) * Uᴴ :=
            hinv_diag (fun i ↦ hB.isHermitian.eigenvalues i + δ)
              fun i ↦ (by linarith [hB.eigenvalues_pos i] :
                hB.isHermitian.eigenvalues i + δ ≠ 0)
    have hinv_diff_pos : (B⁻¹ - (B + δ • (1 : Matrix n n 𝕜))⁻¹).PosDef := by
      have heq : B⁻¹ - (B + δ • (1 : Matrix n n 𝕜))⁻¹ =
          (Uᴴ)ᴴ * diagonal (fun i ↦ (((hB.isHermitian.eigenvalues i)⁻¹ -
            (hB.isHermitian.eigenvalues i + δ)⁻¹ : ℝ) : 𝕜)) * Uᴴ := by
        rw [hBinv_eq, hBδinv_eq, conjTranspose_conjTranspose, ← Matrix.sub_mul, ← Matrix.mul_sub,
          Matrix.diagonal_sub]
        congr 2; ext i; simp [RCLike.ofReal_sub]
      rw [heq]
      refine (Matrix.posDef_diagonal_iff.mpr fun i ↦ ?_).conjTranspose_mul_mul_same hUh_inj
      rw [RCLike.pos_iff, RCLike.ofReal_re, RCLike.ofReal_im, sub_pos]
      exact ⟨inv_strictAnti₀ (hB.eigenvalues_pos i) (by linarith), rfl⟩
    have hinv_BA : (B⁻¹ - A⁻¹).PosDef := by
      have hsum : B⁻¹ - A⁻¹ =
          (B⁻¹ - (B + δ • (1 : Matrix n n 𝕜))⁻¹) + ((B + δ • (1 : Matrix n n 𝕜))⁻¹ - A⁻¹) := by
        abel
      rw [hsum]
      exact hinv_diff_pos.add_posSemidef (Matrix.le_iff.mp hinv_le)
    have hBα : B ^ α = B⁻¹ ^ (-α) := by
      simpa only [neg_neg] using hB.rpow_neg (-α)
    have hAα : A ^ α = A⁻¹ ^ (-α) := by
      simpa only [neg_neg] using hA.rpow_neg (-α)
    rw [hBα, hAα]
    exact rpow_posDef_sub_rpow (by linarith) (by linarith) hA.inv hinv_BA

/-- Strict Loewner monotonicity of `A ↦ A ^ α` (`α ∈ (0, 1]`) on `{A | A.PosDef}` for the
Loewner partial order `<`. -/
theorem PosDef.rpow_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictMonoOn (fun A : Matrix n n 𝕜 ↦ A ^ α) {A | A.PosDef} := by
  intro B hB A hA hlt
  have hle : B ^ α ≤ A ^ α :=
    hB.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one ⟨hα0.le, hα1⟩ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
  dsimp only at heq
  have hAinv := CFC.rpow_rpow A α α⁻¹ hA.isStrictlyPositive
  have hBinv := CFC.rpow_rpow B α α⁻¹ hB.isStrictlyPositive
  rw [mul_inv_cancel₀ hα0.ne', CFC.rpow_one A hA.posSemidef.nonneg] at hAinv
  rw [mul_inv_cancel₀ hα0.ne', CFC.rpow_one B hB.posSemidef.nonneg] at hBinv
  rw [← hBinv, ← hAinv, heq]

/-- Strict Loewner antitonicity of `A ↦ A ^ α` (`α ∈ [-1, 0)`) on `{A | A.PosDef}` for the
Loewner partial order `<`. -/
theorem PosDef.rpow_strictAnti {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 0) :
    StrictAntiOn (fun A : Matrix n n 𝕜 ↦ A ^ α) {A | A.PosDef} := by
  intro B hB A hA hlt
  have hle : A ^ α ≤ B ^ α := hB.rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨hα0, hα1.le⟩ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
  dsimp only at heq
  have hAinv := CFC.rpow_rpow A α α⁻¹ hA.isStrictlyPositive
  have hBinv := CFC.rpow_rpow B α α⁻¹ hB.isStrictlyPositive
  rw [mul_inv_cancel₀ hα1.ne, CFC.rpow_one A hA.posSemidef.nonneg] at hAinv
  rw [mul_inv_cancel₀ hα1.ne, CFC.rpow_one B hB.posSemidef.nonneg] at hBinv
  rw [← hBinv, ← hAinv, heq]

omit [DecidableEq n] in
private lemma posSemidef_mul_of_commute {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : Commute P Q) :
    (P * Q).PosSemidef := by
  classical
  let S : Matrix n n 𝕜 := CFC.sqrt Q
  have hS_herm : S.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg Q).isSelfAdjoint
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hcommS : Commute P S := by
    rw [show S = cfcₙ Real.sqrt Q from CFC.sqrt_eq_real_sqrt Q hQ.nonneg]
    exact (hPQ.symm.cfcₙ_real Real.sqrt).symm
  have heq : P * Q = Sᴴ * P * S := by
    rw [hS_herm.eq, ← hSS, ← Matrix.mul_assoc, hcommS.eq, Matrix.mul_assoc]
  exact heq ▸ hP.conjTranspose_mul_mul_same S

private lemma posSemidef_pow {P : Matrix n n 𝕜} (hP : P.PosSemidef) (k : ℕ) :
    (P ^ k).PosSemidef := by
  induction k with
  | zero => simp [PosSemidef.one]
  | succ k ih =>
    rw [pow_succ]
    exact posSemidef_mul_of_commute ih hP (Commute.pow_left (Commute.refl P) k)

private lemma pow_le_pow_of_commute {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPQ : P ≤ Q) (hcomm : Commute P Q) (k : ℕ) :
    P ^ k ≤ Q ^ k := by
  have hQ : Q.PosSemidef := nonneg_iff_posSemidef.mp (hP.nonneg.trans hPQ)
  induction k with
  | zero => simp
  | succ k ih =>
    have hPk : (P ^ k).PosSemidef := posSemidef_pow hP k
    have hdiff_k : (Q ^ k - P ^ k).PosSemidef := Matrix.le_iff.mp ih
    have hdiff_1 : (Q - P).PosSemidef := Matrix.le_iff.mp hPQ
    have hcomm_diff_Q : Commute (Q ^ k - P ^ k) Q :=
      (Commute.pow_left (Commute.refl Q) k).sub_left (hcomm.pow_left k)
    have hcomm_Pk_diff : Commute (P ^ k) (Q - P) :=
      (hcomm.pow_left k).sub_right (Commute.pow_left (Commute.refl P) k)
    have hsplit : Q ^ (k + 1) - P ^ (k + 1) =
        (Q ^ k - P ^ k) * Q + P ^ k * (Q - P) := by
      simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [Matrix.le_iff, hsplit]
    exact (posSemidef_mul_of_commute hdiff_k hQ hcomm_diff_Q).add
      (posSemidef_mul_of_commute hPk hdiff_1 hcomm_Pk_diff)

private lemma rpow_pow_nat_eq_rpow_mul {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {θ : ℝ} (_hθ : 0 < θ) (k : ℕ) :
    (M ^ θ) ^ k = M ^ (θ * (k : ℝ)) := by
  set U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : U ∈ unitaryGroup n 𝕜 := hM.isHermitian.eigenvectorUnitary.property
  have hUU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hspec : M = U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hd : (diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr
        ⟨by simpa only [RCLike.ofReal_re] using hM.eigenvalues_nonneg i, by simp⟩
  have hconj_pow : ∀ (D : Matrix n n 𝕜) (m : ℕ), (U * D * Uᴴ) ^ m = U * D ^ m * Uᴴ := by
    intro D m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hU).symm
    | succ m ihm =>
      rw [pow_succ, pow_succ, ihm]
      calc (U * D ^ m * Uᴴ) * (U * D * Uᴴ)
          = U * (D ^ m * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * Uᴴ := by rw [hUU', Matrix.mul_one]
  have hrpow_M : ∀ r : ℝ, M ^ r =
      U * diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)) * Uᴴ := fun r ↦ by
    calc M ^ r = (U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : 𝕜)) * Uᴴ) ^ r := by
          rw [← hspec]
      _ = U * (diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : 𝕜))) ^ r * Uᴴ :=
          hd.rpow_unitary_conj hU r
      _ = U * diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)) * Uᴴ := by
          rw [rpow_diagonal_ofReal hM.eigenvalues_nonneg]
  rw [hrpow_M θ, hconj_pow, hrpow_M (θ * k), Matrix.diagonal_pow]
  refine congrArg (fun D ↦ U * D * Uᴴ) (congrArg diagonal (funext fun i ↦ ?_))
  dsimp only [Pi.pow_apply]
  rw [← RCLike.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hM.eigenvalues_nonneg i)]

/-- Commuting Loewner power monotonicity for arbitrary nonnegative exponents `s ≥ 0`: if `B` is
positive semidefinite, `B ≤ A`, and `Commute B A`, then `B ^ s ≤ A ^ s`. -/
theorem PosSemidef.rpow_le_rpow_of_commute {s : ℝ} (hs : 0 ≤ s) {A B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) (hcomm : Commute B A) :
    B ^ s ≤ A ^ s := by
  have hA : A.PosSemidef := nonneg_iff_posSemidef.mp (hB.nonneg.trans hBA)
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [CFC.rpow_zero B hB.nonneg, CFC.rpow_zero A hA.nonneg]
  · let k : ℕ := ⌈s⌉₊ + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_pos ⌈s⌉₊
    let θ : ℝ := s / (k : ℝ)
    have hθ_pos : 0 < θ := div_pos hs_pos hk_pos
    have hθ_le : θ ≤ 1 := by
      dsimp only [θ, k]
      rw [div_le_one hk_pos]
      exact (Nat.le_ceil s).trans (by exact_mod_cast Nat.le_succ ⌈s⌉₊)
    have hle_θ : B ^ θ ≤ A ^ θ := hB.rpow_le_rpow_of_mem_Icc_zero_one ⟨hθ_pos.le, hθ_le⟩ hBA
    have hBθ : (B ^ θ).PosSemidef :=
      nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := θ))
    have hcomm_θ : Commute (B ^ θ) (A ^ θ) := by
      rw [CFC.rpow_eq_cfc_real hB.nonneg, CFC.rpow_eq_cfc_real hA.nonneg]
      exact ((hcomm.cfc_real _).symm.cfc_real _).symm
    have hpow := pow_le_pow_of_commute hBθ hle_θ hcomm_θ k
    rwa [rpow_pow_nat_eq_rpow_mul hB hθ_pos k, rpow_pow_nat_eq_rpow_mul hA hθ_pos k,
      show θ * (k : ℝ) = s from div_mul_cancel₀ s hk_pos.ne'] at hpow

end StrictOrderAndCommute

end PowerLipschitz

end Matrix
