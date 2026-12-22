module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Orthogonal Ensemble: Trace-Power Convexity, Concentration, and Moments

Reusable spectral, concentration, and moment infrastructure for the symmetric `M × M` Gaussian
Orthogonal Ensemble (GOE) matrix `ProbabilityTheory.symmetrizedGaussianMatrix W =
(1 / √2) • (W + Wᵀ)` under the standard Gaussian matrix law
`TauCeti.Probability.stdGaussianMatrix M M`, together with even trace-power convexity and Jensen's
inequality for real symmetric matrices:

1. **GOE symmetrization linearity and symmetry (`ProbabilityTheory.symmetrizedGaussianMatrix`)**:
   `Matrix.IsSymm` and `ℝ`-linearity lemmas extending `ProbabilityTheory.symmetrizedGaussianMatrix`.
2. **Even trace-power convexity and operator-norm bounds**: convexity of
   `A ↦ (A ^ (2 * p)).trace` (`p ≥ 1`) on real symmetric matrices via Schatten `2p`-norms,
   Bochner-integral Jensen inequality `Matrix.trace_pow_two_mul_integral_le`, and the two-sided
   spectral comparison `‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace ≤ M * ‖A‖ ^ (2 * p)`.
3. **Sudakov–Fernique expectation bound**: finite-net approximation of the unit sphere and
   Sudakov–Fernique comparison yield
   `∫ W, (ProbabilityTheory.symmetrizedGaussianMatrix W).lambdaMax ≤ 2 * √M`.
4. **Gaussian Lipschitz concentration and sharp `L^{2p}` moments**: Weyl's perturbation bound and
   Gross's Gaussian log-Sobolev concentration yield the tail
   `ℙ(‖ProbabilityTheory.symmetrizedGaussianMatrix W‖ ≥ 2 * √M + t) ≤ 2 * exp (-t² / 4)` and the
   sharp `L^{2p}` moment bound
   `∫ W, ‖ProbabilityTheory.symmetrizedGaussianMatrix W‖ ^ (2 * p) ≤ (2 * √M + 4 * √p) ^ (2 * p)`
   for `p ≥ 1`.
5. **Exact entrywise laws, `Sym2`-indexed mutual independence, and moment lower bounds**:
   diagonal entries follow `N(0, 2)`, off-diagonal entries follow `N(0, 1)`, entries indexed by
   `Sym2 (Fin M)` are mutually independent, odd entry moments vanish, and even entry moments
   satisfy `(2 * k - 1)‼ ≤ ∫ W, (ProbabilityTheory.symmetrizedGaussianMatrix W a b) ^ (2 * k)`.
6. **Non-vacuity and boundary witnesses**: `M = 0` boundary case and `M = 2` diagonal vs.
   off-diagonal variance separation and independence.

## Main declarations

* `ProbabilityTheory.isSymm_symmetrizedGaussianMatrix`,
  `ProbabilityTheory.symmetrizedGaussianMatrix_neg`,
  `ProbabilityTheory.symmetrizedGaussianMatrix_zero`,
  `ProbabilityTheory.symmetrizedGaussianMatrix_add`,
  `ProbabilityTheory.symmetrizedGaussianMatrix_sub`,
  `ProbabilityTheory.symmetrizedGaussianMatrix_smul`.
* `Matrix.convexOn_trace_pow_two_mul`, `Matrix.trace_pow_two_mul_integral_le`,
  `Matrix.trace_pow_two_mul_le_card_mul_opNorm_pow`, `Matrix.opNorm_pow_two_mul_le_trace`.
* `ProbabilityTheory.integral_lambdaMax_symmetrizedGaussianMatrix_le`,
  `ProbabilityTheory.measureReal_lambdaMax_symmetrizedGaussianMatrix_ge_le`,
  `ProbabilityTheory.measureReal_opNorm_symmetrizedGaussianMatrix_ge_le`,
  `ProbabilityTheory.integral_opNorm_symmetrizedGaussianMatrix_pow_le`.
* `ProbabilityTheory.iIndepFun_symmetrizedGaussianMatrix_sym2`,
  `ProbabilityTheory.map_symmetrizedGaussianMatrix_apply`,
  `ProbabilityTheory.integral_symmetrizedGaussianMatrix_pow_odd_eq_zero`,
  `ProbabilityTheory.integral_symmetrizedGaussianMatrix_pow_two_mul`,
  `ProbabilityTheory.doubleFactorial_le_integral_symmetrizedGaussianMatrix_pow_two_mul`,
  `ProbabilityTheory.one_le_integral_symmetrizedGaussianMatrix_pow_two_mul`.
* `ProbabilityTheory.symmetrizedGaussianMatrix_witness_fin_two`,
  `ProbabilityTheory.symmetrizedGaussianMatrix_boundary_zero`.

## References

* Alessio Catanzaro, Rajat Subhra Hazra, Diego Garlaschelli, *Spectra of random graphs with
  discrete scale invariance*, arXiv:2509.12407 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator Nat NNReal
open scoped RealInnerProductSpace

/-! ### 1. GOE Symmetrization Linearity and Symmetry -/

namespace ProbabilityTheory

section GoeSymm

/-- Every GOE symmetrization `ProbabilityTheory.symmetrizedGaussianMatrix W` is symmetric. -/
@[simp]
theorem isSymm_symmetrizedGaussianMatrix {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ) :
    (symmetrizedGaussianMatrix W).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_symmetrizedGaussianMatrix W)

/-- `ProbabilityTheory.symmetrizedGaussianMatrix` commutes with negation. -/
@[simp]
theorem symmetrizedGaussianMatrix_neg {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ) :
    symmetrizedGaussianMatrix (-W) = -symmetrizedGaussianMatrix W := by
  ext i j; simp [mul_add]; ring

/-- `ProbabilityTheory.symmetrizedGaussianMatrix` vanishes at `0`. -/
@[simp]
theorem symmetrizedGaussianMatrix_zero {M : ℕ} :
    symmetrizedGaussianMatrix (0 : Matrix (Fin M) (Fin M) ℝ) = 0 := by
  ext i j; simp

/-- `ProbabilityTheory.symmetrizedGaussianMatrix` is additive. -/
theorem symmetrizedGaussianMatrix_add {M : ℕ} (W₁ W₂ : Matrix (Fin M) (Fin M) ℝ) :
    symmetrizedGaussianMatrix (W₁ + W₂) =
      symmetrizedGaussianMatrix W₁ + symmetrizedGaussianMatrix W₂ := by
  ext i j; simp [mul_add]; ring

/-- `ProbabilityTheory.symmetrizedGaussianMatrix` preserves subtraction. -/
theorem symmetrizedGaussianMatrix_sub {M : ℕ} (W₁ W₂ : Matrix (Fin M) (Fin M) ℝ) :
    symmetrizedGaussianMatrix (W₁ - W₂) =
      symmetrizedGaussianMatrix W₁ - symmetrizedGaussianMatrix W₂ := by
  ext i j; simp [mul_add]; ring

/-- `ProbabilityTheory.symmetrizedGaussianMatrix` is `ℝ`-homogeneous. -/
theorem symmetrizedGaussianMatrix_smul {M : ℕ} (c : ℝ) (W : Matrix (Fin M) (Fin M) ℝ) :
    symmetrizedGaussianMatrix (c • W) = c • symmetrizedGaussianMatrix W := by
  ext i j; simp [mul_add]; ring

end GoeSymm

end ProbabilityTheory

/-! ### 2. Trace-Power Convexity, Jensen's Inequality, and Operator-Norm Bounds -/

namespace Matrix

section TracePowerConvexity

private lemma continuous_transpose_real {M : ℕ} :
    Continuous (Matrix.transpose : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin M) (Fin M) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma trace_pow_two_mul_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (p : ℕ) : 0 ≤ (A ^ (2 * p)).trace := by
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [hH.trace_pow_eq_sum_eigenvalues_pow (2 * p)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_nonneg fun j _ ↦ (even_two_mul p).pow_nonneg _

open scoped MatrixOrder in
private lemma trace_pow_two_mul_eq_schattenNorm_pow {n p : ℕ} (hp : 1 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A ^ (2 * p)).trace = schattenNorm ((2 * p : ℕ) : ℝ) A ^ (2 * p) := by
  have hq : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := by positivity
  have hsq : CFC.abs A ^ 2 = A ^ 2 := by
    rw [sq, sq, abs_mul_self A, conjTranspose_eq_transpose_of_trivial, hA.eq]
  have hpow : CFC.abs A ^ (2 * p) = A ^ (2 * p) := by
    rw [pow_mul, pow_mul, hsq]
  have hrpow : CFC.abs A ^ ((2 * p : ℕ) : ℝ) = A ^ (2 * p) := by
    rw [CFC.rpow_natCast (CFC.abs A) (2 * p) (CFC.abs_nonneg A), hpow]
  rw [schattenNorm_eq_re_trace_rpow, hrpow, RCLike.re_to_real, ← Real.rpow_natCast,
    ← Real.rpow_mul (trace_pow_two_mul_nonneg hA p), one_div_mul_cancel hq.ne', Real.rpow_one]

/-- **Convexity of even trace powers** on real symmetric matrices: for every `n : ℕ` and `p ≥ 1`,
`A ↦ (A ^ (2 * p)).trace` is convex on `{A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm}`. -/
theorem convexOn_trace_pow_two_mul (n p : ℕ) (hp : 1 ≤ p) :
    ConvexOn ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} (fun A ↦ (A ^ (2 * p)).trace) := by
  have hq1 : (1 : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by
    have h2 : 1 ≤ 2 * p := by omega
    exact_mod_cast h2
  have hq0 : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := zero_lt_one.trans_le hq1
  refine ⟨fun A hA B hB a b _ _ _ ↦ (hA.smul a).add (hB.smul b),
    fun A hA B hB a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hA hB
  have hcomb : (a • A + b • B).IsSymm := (hA.smul a).add (hB.smul b)
  dsimp only
  rw [trace_pow_two_mul_eq_schattenNorm_pow hp hcomb,
    trace_pow_two_mul_eq_schattenNorm_pow hp hA,
    trace_pow_two_mul_eq_schattenNorm_pow hp hB]
  have htri : schattenNorm ((2 * p : ℕ) : ℝ) (a • A + b • B) ≤
      a * schattenNorm ((2 * p : ℕ) : ℝ) A + b * schattenNorm ((2 * p : ℕ) : ℝ) B := by
    calc schattenNorm ((2 * p : ℕ) : ℝ) (a • A + b • B)
        ≤ schattenNorm ((2 * p : ℕ) : ℝ) (a • A) + schattenNorm ((2 * p : ℕ) : ℝ) (b • B) :=
          schattenNorm_add_le hq1 _ _
      _ = |a| * schattenNorm ((2 * p : ℕ) : ℝ) A + |b| * schattenNorm ((2 * p : ℕ) : ℝ) B := by
          rw [schattenNorm_smul hq0, schattenNorm_smul hq0, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * schattenNorm ((2 * p : ℕ) : ℝ) A + b * schattenNorm ((2 * p : ℕ) : ℝ) B := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hpow_le : schattenNorm ((2 * p : ℕ) : ℝ) (a • A + b • B) ^ (2 * p) ≤
      (a * schattenNorm ((2 * p : ℕ) : ℝ) A + b * schattenNorm ((2 * p : ℕ) : ℝ) B) ^ (2 * p) :=
    pow_le_pow_left₀ (schattenNorm_nonneg _ _) htri (2 * p)
  have hconv := (convexOn_pow (2 * p)).2
    (show schattenNorm ((2 * p : ℕ) : ℝ) A ∈ Set.Ici (0 : ℝ) from schattenNorm_nonneg _ _)
    (show schattenNorm ((2 * p : ℕ) : ℝ) B ∈ Set.Ici (0 : ℝ) from schattenNorm_nonneg _ _)
    ha hb hab
  simpa only [smul_eq_mul] using hpow_le.trans hconv

/-- **Jensen's inequality for even trace powers**: for `p ≥ 1`, if `X` is an a.e.-measurable,
a.s.-bounded, a.s.-symmetric random `n × n` real matrix on a probability space `(Ω, μ)`, then
`((∫ ω, X ω ∂μ) ^ (2 * p)).trace ≤ ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ`. -/
theorem trace_pow_two_mul_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p) {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_meas : AEMeasurable X μ) (hX_bdd : ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B)
    (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    ((∫ ω, X ω ∂μ) ^ (2 * p)).trace ≤ ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ := by
  obtain ⟨B, hB⟩ := hX_bdd
  have hX_int : Integrable X μ := Integrable.of_bound hX_meas.aestronglyMeasurable B hB
  have htr_cont : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, A i i
    fun_prop
  have hg_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (A ^ (2 * p)).trace) :=
    htr_cont.comp (continuous_pow (2 * p))
  have h2p_pos : 0 < 2 * p := by omega
  have hg_int : Integrable (fun ω ↦ ((X ω) ^ (2 * p)).trace) μ := by
    refine Integrable.of_bound
      ((hg_cont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable)
      ((n : ℝ) * (max B 0) ^ (2 * p)) ?_
    filter_upwards [hB] with ω hω
    calc ‖((X ω) ^ (2 * p)).trace‖
        ≤ (n : ℝ) * ‖(X ω) ^ (2 * p)‖ := by
          simpa only [Fintype.card_fin] using norm_trace_le_card_mul_l2_opNorm ((X ω) ^ (2 * p))
      _ ≤ (n : ℝ) * ‖X ω‖ ^ (2 * p) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' (X ω) h2p_pos) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (max B 0) ^ (2 * p) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hω.trans (le_max_left B 0)) (2 * p))
            (Nat.cast_nonneg n)
  have hs_closed : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} :=
    isClosed_eq continuous_transpose_real continuous_id
  exact (convexOn_trace_pow_two_mul n p hp).map_integral_le hg_cont.continuousOn hs_closed
    hX_symm hX_int hg_int

/-- **Upper spectral trace bound**: for any real symmetric `M × M` matrix `A` and any `p : ℕ`,
`(A ^ (2 * p)).trace ≤ M * ‖A‖ ^ (2 * p)`. -/
theorem trace_pow_two_mul_le_card_mul_opNorm_pow {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsSymm) (p : ℕ) : (A ^ (2 * p)).trace ≤ (M : ℝ) * ‖A‖ ^ (2 * p) := by
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [hH.trace_pow_eq_sum_eigenvalues_pow (2 * p)]
  calc ∑ j : Fin M, hH.eigenvalues j ^ (2 * p)
      = ∑ j : Fin M, |hH.eigenvalues j| ^ (2 * p) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_mul, pow_mul, sq_abs]
    _ ≤ ∑ _j : Fin M, ‖A‖ ^ (2 * p) := by
        refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * p)
        rw [hH.l2_opNorm_eq_norm_eigenvalues]
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j
    _ = (M : ℝ) * ‖A‖ ^ (2 * p) := by simp

/-- **Lower spectral trace bound**: for any real symmetric `M × M` matrix `A` and `p ≥ 1`,
`‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace`. -/
theorem opNorm_pow_two_mul_le_trace {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsSymm) {p : ℕ} (hp : 1 ≤ p) : ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hA0 : A = 0 := Subsingleton.elim _ _
    have h2p : 2 * p ≠ 0 := by omega
    simp [hA0, zero_pow h2p]
  · have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    have hstep {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.IsSymm) (hnorm : ‖A‖ = B.lambdaMax)
        (htr : (B ^ (2 * p)).trace = (A ^ (2 * p)).trace) :
        ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace := by
      have hH := isHermitian_iff_isSymm.mpr hB
      obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
      rw [← htr, hH.trace_pow_eq_sum_eigenvalues_pow (2 * p), hnorm, ← hi₀]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.single_le_sum (f := fun j ↦ hH.eigenvalues j ^ (2 * p))
        (fun j _ ↦ (even_two_mul p).pow_nonneg _) (Finset.mem_univ i₀)
    rcases le_total (-A).lambdaMax A.lambdaMax with hle | hle
    · exact hstep hA (by rw [hA.l2_opNorm_eq_max_lambdaMax, max_eq_left hle]) rfl
    · exact hstep hA.neg (by rw [hA.l2_opNorm_eq_max_lambdaMax, max_eq_right hle]) (by
        rw [pow_mul, neg_sq, ← pow_mul])

end TracePowerConvexity

end Matrix

/-! ### 3. Sudakov–Fernique Expectation Bound for GOE -/

namespace ProbabilityTheory

section GoeExpectation

private lemma inner_symmetrizedGaussianMatrix_toEuclideanLin {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ)
    (u : EuclideanSpace ℝ (Fin M)) :
    ⟪u, (symmetrizedGaussianMatrix W).toEuclideanLin u⟫ =
      ∑ q : Fin M × Fin M, (Real.sqrt 2 * (u q.1 * u q.2)) * W q.1 q.2 := by
  have hsqrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [h2]; linarith
  have hquad : ⟪u, (symmetrizedGaussianMatrix W).toEuclideanLin u⟫ =
      (Real.sqrt 2)⁻¹ *
        ((∑ i : Fin M, ∑ j : Fin M, u i * u j * W i j) +
          (∑ i : Fin M, ∑ j : Fin M, u i * u j * W j i)) := by
    rw [PiLp.inner_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, symmetrizedGaussianMatrix_apply,
      one_div, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i : Fin M, ∑ j : Fin M, u i * u j * W j i =
      ∑ i : Fin M, ∑ j : Fin M, u i * u j * W i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, hswap, ← two_mul, ← mul_assoc, hsqrt,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma symmetrizedGaussianMatrix_sudakov_fernique_sq_le {M : ℕ}
    {u v : EuclideanSpace ℝ (Fin M)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ q : Fin M × Fin M,
        (Real.sqrt 2 * (u q.1 * u q.2) - Real.sqrt 2 * (v q.1 * v q.2)) ^ 2 ≤
      ∑ i : Fin M, (2 * u i - 2 * v i) ^ 2 := by
  have hsq1 {w : EuclideanSpace ℝ (Fin M)} (hw : ‖w‖ = 1) : ∑ i : Fin M, w i ^ 2 = 1 := by
    simpa only [hw, one_pow, Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq w).symm
  have husq := hsq1 hu; have hvsq := hsq1 hv
  set c : ℝ := ∑ i : Fin M, u i * v i
  have hLHS : ∑ q : Fin M × Fin M,
        (Real.sqrt 2 * (u q.1 * u q.2) - Real.sqrt 2 * (v q.1 * v q.2)) ^ 2 = 4 * (1 - c ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hexp (i j : Fin M) : (Real.sqrt 2 * (u i * u j) - Real.sqrt 2 * (v i * v j)) ^ 2 =
        2 * (u i ^ 2 * u j ^ 2 + v i ^ 2 * v j ^ 2 - 2 * ((u i * v i) * (u j * v j))) := by
      linear_combination (u i * u j - v i * v j) ^ 2 * (Real.sq_sqrt zero_le_two)
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, husq, hvsq]
    change 2 * (1 * 1 + 1 * 1 - 2 * (c * c)) = 4 * (1 - c ^ 2); ring
  have hRHS : ∑ i : Fin M, (2 * u i - 2 * v i) ^ 2 = 8 * (1 - c) := by
    simp_rw [show ∀ i : Fin M, (2 * u i - 2 * v i) ^ 2 = 4 * u i ^ 2 + 4 * v i ^ 2 - 8 * (u i * v i)
      from fun _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      husq, hvsq]
    change 4 * 1 + 4 * 1 - 8 * c = 8 * (1 - c); ring
  rw [hLHS, hRHS]; nlinarith [sq_nonneg (1 - c)]

private lemma opNorm_symmetrizedGaussianMatrix_sq_le_two_mul_sum_sq {M : ℕ}
    (D : Matrix (Fin M) (Fin M) ℝ) :
    ‖symmetrizedGaussianMatrix D‖ ^ 2 ≤ 2 * ∑ i : Fin M, ∑ j : Fin M, D i j ^ 2 := by
  have hsch := Matrix.l2_opNorm_le_schattenNorm zero_lt_two (symmetrizedGaussianMatrix D)
  have htr : Matrix.schattenNorm 2 (symmetrizedGaussianMatrix D) ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, (symmetrizedGaussianMatrix D i j) ^ 2 := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, sq]
    exact Finset.sum_comm
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hsum_le : ∑ i : Fin M, ∑ j : Fin M, (symmetrizedGaussianMatrix D i j) ^ 2 ≤
      2 * ∑ i : Fin M, ∑ j : Fin M, D i j ^ 2 := by
    calc ∑ i : Fin M, ∑ j : Fin M, (symmetrizedGaussianMatrix D i j) ^ 2
        ≤ ∑ i : Fin M, ∑ j : Fin M, (D i j ^ 2 + D j i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [symmetrizedGaussianMatrix_apply, one_div, mul_pow, hsq2]
            nlinarith [sq_nonneg (D i j - D j i)]
      _ = 2 * ∑ i : Fin M, ∑ j : Fin M, D i j ^ 2 := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i j ↦ D j i ^ 2), two_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hsch 2).trans (htr.trans_le hsum_le)

private lemma opNorm_symmetrizedGaussianMatrix_le_sqrt_two_mul_euclidean {M : ℕ}
    (x y : EuclideanSpace ℝ (Fin M × Fin M)) :
    ‖symmetrizedGaussianMatrix (Matrix.of fun i j ↦ x.ofLp (i, j) - y.ofLp (i, j))‖ ≤
      Real.sqrt 2 * ‖x - y‖ := by
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j) - y.ofLp (i, j)
  have hsum : ∑ i : Fin M, ∑ j : Fin M, D i j ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [D, Real.norm_eq_abs, sq_abs]
  have hsq : ‖symmetrizedGaussianMatrix D‖ ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, ← hsum]
    exact opNorm_symmetrizedGaussianMatrix_sq_le_two_mul_sum_sq D
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma lipschitzWith_lambdaMax_symmetrizedGaussianMatrix_euclidean (M : ℕ) :
    LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
      (fun x : EuclideanSpace ℝ (Fin M × Fin M) ↦
        (symmetrizedGaussianMatrix (Matrix.of fun i j ↦ x.ofLp (i, j))).lambdaMax) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Matrix.lambdaMax_empty, dist_self]
    exact mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  · have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let W₁ : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
    let W₂ : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
    have hH₁ : (symmetrizedGaussianMatrix W₁).IsHermitian :=
      isHermitian_symmetrizedGaussianMatrix W₁
    have hH₂ : (symmetrizedGaussianMatrix W₂).IsHermitian :=
      isHermitian_symmetrizedGaussianMatrix W₂
    have hsub : symmetrizedGaussianMatrix W₁ - symmetrizedGaussianMatrix W₂ =
        symmetrizedGaussianMatrix (Matrix.of fun i j ↦ x.ofLp (i, j) - y.ofLp (i, j)) := by
      ext i j; simp [W₁, W₂, symmetrizedGaussianMatrix_apply]; ring
    calc dist (symmetrizedGaussianMatrix W₁).lambdaMax (symmetrizedGaussianMatrix W₂).lambdaMax
        = |hH₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hH₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩| := by
          rw [Real.dist_eq, hH₁.lambdaMax_eq_eigenvalues₀, hH₂.lambdaMax_eq_eigenvalues₀]
      _ ≤ ‖symmetrizedGaussianMatrix W₁ - symmetrizedGaussianMatrix W₂‖ :=
          hH₁.abs_eigenvalues₀_sub_le_norm hH₂ ⟨0, Fintype.card_pos⟩
      _ ≤ Real.sqrt 2 * ‖x - y‖ := by
          rw [hsub]; exact opNorm_symmetrizedGaussianMatrix_le_sqrt_two_mul_euclidean x y
      _ = (⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ : ℝ≥0) * dist x y := by rw [dist_eq_norm]

private lemma continuous_lambdaMax_symmetrizedGaussianMatrix (M : ℕ) :
    Continuous
      (fun W : Matrix (Fin M) (Fin M) ℝ ↦ (symmetrizedGaussianMatrix W).lambdaMax) := by
  have hcomp :
      (fun W : Matrix (Fin M) (Fin M) ℝ ↦ (symmetrizedGaussianMatrix W).lambdaMax) =
        (fun x : EuclideanSpace ℝ (Fin M × Fin M) ↦
          (symmetrizedGaussianMatrix (Matrix.of fun i j ↦ x.ofLp (i, j))).lambdaMax) ∘
          (fun W : Matrix (Fin M) (Fin M) ℝ ↦
            WithLp.toLp 2 fun p : Fin M × Fin M ↦ W p.1 p.2) := by
    funext W; congr 1
  rw [hcomp]
  exact (lipschitzWith_lambdaMax_symmetrizedGaussianMatrix_euclidean M).continuous.comp
    (by fun_prop)

private lemma integrable_opNorm_symmetrizedGaussianMatrix (M : ℕ) :
    Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦ ‖symmetrizedGaussianMatrix W‖)
      (stdGaussianMatrix M M) := by
  refine ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
      rw [stdGaussianMatrix_def]
      exact ((memLp_apply_matrixNormalMeasure 0 1 1 i j 1).integrable le_rfl).abs).const_mul
    (Real.sqrt 2)).mono'
    (continuous_norm.comp continuous_symmetrizedGaussianMatrix).aestronglyMeasurable
    (ae_of_all _ fun W ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hsum : ∑ i : Fin M, ∑ j : Fin M, W i j ^ 2 ≤ (∑ i : Fin M, ∑ j : Fin M, |W i j|) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j ↦ |W i j|) fun _ _ ↦ abs_nonneg _).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).mp
    ((opNorm_symmetrizedGaussianMatrix_sq_le_two_mul_sum_sq W).trans
      ((mul_le_mul_of_nonneg_left hsum zero_le_two).trans_eq
        (by rw [mul_pow, Real.sq_sqrt zero_le_two])))

private lemma integrable_lambdaMax_symmetrizedGaussianMatrix (M : ℕ) :
    Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦ (symmetrizedGaussianMatrix W).lambdaMax)
      (stdGaussianMatrix M M) := by
  refine (integrable_opNorm_symmetrizedGaussianMatrix M).mono'
    (continuous_lambdaMax_symmetrizedGaussianMatrix M).aestronglyMeasurable (ae_of_all _ fun W ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Matrix.lambdaMax_empty]
  · have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    have hH := isHermitian_symmetrizedGaussianMatrix W
    obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
    rw [← hi₀, hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i₀

private lemma integrable_eval_abs_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun g : ι → ℝ ↦ |g a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_sup'_linear_pi_gaussianReal_local {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (C : I → ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * g a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hlin (i : I) : Integrable (fun g : ι → ℝ ↦ |∑ a : ι, C i a * g a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_eval_abs_pi_gaussianReal a).const_mul |C i a|).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hlin i).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ ∑ a : ι, C i a * g a)
  rw [Real.norm_eq_abs, hi₀]
  exact Finset.single_le_sum (f := fun i ↦ |∑ a : ι, C i a * g a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)

private lemma integrable_norm_toLp_pi_gaussianReal (M : ℕ) :
    Integrable (fun g : Fin M → ℝ ↦ ‖WithLp.toLp 2 g‖)
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) :=
  (integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_abs_pi_gaussianReal i).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), EuclideanSpace.norm_eq]
      have hle : ∑ i : Fin M, ‖g i‖ ^ 2 ≤ (∑ i : Fin M, |g i|) ^ 2 := by
        simpa only [Real.norm_eq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |g i|)
            (fun _ _ ↦ abs_nonneg _)
      exact (Real.sqrt_le_sqrt hle).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))

/-- **Expected largest eigenvalue of GOE via Sudakov–Fernique**: under `stdGaussianMatrix M M`,
`∫ W, (ProbabilityTheory.symmetrizedGaussianMatrix W).lambdaMax ≤ 2 * √M`. -/
theorem integral_lambdaMax_symmetrizedGaussianMatrix_le (M : ℕ) :
    ∫ W, (symmetrizedGaussianMatrix W).lambdaMax ∂(stdGaussianMatrix M M) ≤ 2 * Real.sqrt M := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Matrix.lambdaMax_empty]
  · have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    set μ := stdGaussianMatrix M M
    have hnet (η : ℝ≥0) (hη : 0 < η) :
        ∫ W, (symmetrizedGaussianMatrix W).lambdaMax ∂μ ≤
          2 * Real.sqrt M + 2 * (η : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ := by
      obtain ⟨U, hU_sub, hU_cov, _⟩ :=
        TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin M)) hη.ne'
      have hU_ne : U.Nonempty := by
        obtain ⟨u, hu, _⟩ := hU_cov
          (by simp : EuclideanSpace.single (⟨0, hM⟩ : Fin M) (1 : ℝ) ∈ Metric.sphere 0 1)
        exact ⟨u, Finset.mem_coe.mp hu⟩
      let I := ↥U
      have : Nonempty I := hU_ne.coe_sort
      let A : I → Fin M × Fin M → ℝ := fun u q ↦ Real.sqrt 2 * (u.val q.1 * u.val q.2)
      let B : I → Fin M → ℝ := fun u i ↦ 2 * u.val i
      have hpt (W : Matrix (Fin M) (Fin M) ℝ) :
          (symmetrizedGaussianMatrix W).lambdaMax ≤
            (Finset.univ.sup' Finset.univ_nonempty fun u : I ↦
              ∑ q : Fin M × Fin M, A u q * W q.1 q.2) +
              2 * (η : ℝ) * ‖symmetrizedGaussianMatrix W‖ := by
        have hH := isHermitian_symmetrizedGaussianMatrix W
        obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
        let u := hH.eigenvectorBasis i₀
        have hu1 : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i₀
        have hlam_eq :
            (symmetrizedGaussianMatrix W).lambdaMax =
              ⟪u, (symmetrizedGaussianMatrix W).toEuclideanLin u⟫ := by
          rw [hH.toEuclideanLin_eigenvectorBasis, hi₀, RCLike.ofReal_real_eq_id, id_eq,
            inner_smul_right, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
        obtain ⟨u₀, hu₀U, hdist_ed⟩ := hU_cov (mem_sphere_zero_iff_norm.mpr hu1)
        have hdist : ‖u - u₀‖ ≤ (η : ℝ) := by
          have hed : edist u u₀ ≤ ENNReal.ofReal (η : ℝ) := by
            simpa only [ENNReal.ofReal_coe_nnreal] using
              (show edist u u₀ ≤ (η : ℝ≥0∞) from hdist_ed)
          rwa [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff η.coe_nonneg] at hed
        have hu₀1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hU_sub hu₀U)
        have hdiff : ⟪u, (symmetrizedGaussianMatrix W).toEuclideanLin u⟫ -
            ⟪u₀, (symmetrizedGaussianMatrix W).toEuclideanLin u₀⟫ =
            ⟪u - u₀, (symmetrizedGaussianMatrix W).toEuclideanLin u⟫ +
              ⟪u₀, (symmetrizedGaussianMatrix W).toEuclideanLin (u - u₀)⟫ := by
          rw [map_sub, inner_sub_left, inner_sub_right]; ring
        have hbound1 : ⟪u - u₀, (symmetrizedGaussianMatrix W).toEuclideanLin u⟫ ≤
            (η : ℝ) * ‖symmetrizedGaussianMatrix W‖ :=
          (real_inner_le_norm _ _).trans ((mul_le_mul hdist (by
            simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetrizedGaussianMatrix W)).le_opNorm u)
            (norm_nonneg _) η.coe_nonneg).trans_eq (by rw [hu1, mul_one]))
        have hbound2 : ⟪u₀, (symmetrizedGaussianMatrix W).toEuclideanLin (u - u₀)⟫ ≤
            (η : ℝ) * ‖symmetrizedGaussianMatrix W‖ := by
          have hop : ‖(symmetrizedGaussianMatrix W).toEuclideanLin (u - u₀)‖ ≤
              ‖symmetrizedGaussianMatrix W‖ * ‖u - u₀‖ := by
            simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetrizedGaussianMatrix W)).le_opNorm (u - u₀)
          have hcs :=
            real_inner_le_norm u₀ ((symmetrizedGaussianMatrix W).toEuclideanLin (u - u₀))
          rw [hu₀1, one_mul] at hcs
          linarith [mul_le_mul_of_nonneg_left hdist (norm_nonneg (symmetrizedGaussianMatrix W))]
        have hsup : ⟪u₀, (symmetrizedGaussianMatrix W).toEuclideanLin u₀⟫ ≤
            Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
              ∑ q : Fin M × Fin M, A p q * W q.1 q.2 :=
          inner_symmetrizedGaussianMatrix_toEuclideanLin W u₀ ▸
            Finset.le_sup' (f := fun p : I ↦ ∑ q : Fin M × Fin M, A p q * W q.1 q.2)
              (Finset.mem_univ (⟨u₀, hu₀U⟩ : I))
        linarith
      have hmp := measurePreserving_entry_stdGaussianMatrix M M
      have hcontA : Continuous (fun g : Fin M × Fin M → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q : Fin M × Fin M, A p q * g q) :=
        Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦ by fun_prop
      have hsupA_int : Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
            ∑ q : Fin M × Fin M, A p q * W q.1 q.2) μ :=
        (hmp.integrable_comp hcontA.aestronglyMeasurable).mpr
          (integrable_sup'_linear_pi_gaussianReal_local A)
      have hstep1 : ∫ W, (symmetrizedGaussianMatrix W).lambdaMax ∂μ ≤
          (∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
              ∑ q : Fin M × Fin M, A p q * g q)
            ∂(Measure.pi fun _ : Fin M × Fin M ↦ gaussianReal 0 1)) +
            2 * (η : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ := by
        calc ∫ W, (symmetrizedGaussianMatrix W).lambdaMax ∂μ
            ≤ ∫ W, ((Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
                  ∑ q : Fin M × Fin M, A p q * W q.1 q.2) +
                2 * (η : ℝ) * ‖symmetrizedGaussianMatrix W‖) ∂μ :=
              integral_mono (integrable_lambdaMax_symmetrizedGaussianMatrix M)
                (hsupA_int.add ((integrable_opNorm_symmetrizedGaussianMatrix M).const_mul _)) hpt
          _ = (∫ W, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
                  ∑ q : Fin M × Fin M, A p q * W q.1 q.2) ∂μ) +
                2 * (η : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ := by
              rw [integral_add hsupA_int
                ((integrable_opNorm_symmetrizedGaussianMatrix M).const_mul _),
                integral_const_mul]
          _ = _ := by
              congr 1
              rw [← hmp.map_eq,
                integral_map hmp.measurable.aemeasurable hcontA.aestronglyMeasurable]
      have hSF := integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B fun p₁ p₂ ↦
        symmetrizedGaussianMatrix_sudakov_fernique_sq_le
          (mem_sphere_zero_iff_norm.mp (hU_sub p₁.property))
          (mem_sphere_zero_iff_norm.mp (hU_sub p₂.property))
      have hB_pt (g : Fin M → ℝ) :
          (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ i : Fin M, B p i * g i) ≤
            2 * ‖WithLp.toLp 2 g‖ := by
        refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
        have hp1 : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hU_sub p.property)
        have hinner : ∑ i : Fin M, B p i * g i = 2 * ⟪p.val, WithLp.toLp 2 g⟫ := by
          rw [PiLp.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [B, RCLike.inner_apply, conj_trivial]; ring
        rw [hinner]
        exact mul_le_mul_of_nonneg_left
          ((real_inner_le_norm p.val (WithLp.toLp 2 g)).trans_eq (by rw [hp1, one_mul])) zero_le_two
      have hstep2 : ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
            ∑ i : Fin M, B p i * g i) ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) ≤
          2 * Real.sqrt M := by
        calc _ ≤ ∫ g, 2 * ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) :=
              integral_mono (integrable_sup'_linear_pi_gaussianReal_local B)
                ((integrable_norm_toLp_pi_gaussianReal M).const_mul 2) hB_pt
          _ = 2 * ∫ g, ‖(1 : Matrix (Fin M) (Fin M) ℝ).toEuclideanLin (WithLp.toLp 2 g)‖
                ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
              rw [integral_const_mul]; congr 1
              refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
              simp [Matrix.toEuclideanLin]
          _ ≤ 2 * Real.sqrt ((1 : Matrix (Fin M) (Fin M) ℝ)ᵀ * 1).trace :=
              mul_le_mul_of_nonneg_left
                (integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace
                  (1 : Matrix (Fin M) (Fin M) ℝ)) zero_le_two
          _ = 2 * Real.sqrt M := by simp
      linarith
    have hnorm_nn : 0 ≤ ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ≥0 := ⟨ε / (2 * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ + 1), by positivity⟩
    have hη_coe : (η : ℝ) = ε / (2 * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ + 1) := rfl
    have hη_pos : 0 < η := div_pos hε (by linarith)
    have h2η : 2 * (η : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ ≤ ε := by
      have hden : 0 < 2 * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ + 1 := by linarith
      calc 2 * (η : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ
          = ε * ((2 * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ) /
              (2 * ∫ W, ‖symmetrizedGaussianMatrix W‖ ∂μ + 1)) := by
            rw [hη_coe]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    linarith [hnet η hη_pos]

end GoeExpectation

/-! ### 4. Gaussian Lipschitz Concentration and Sharp `L^{2p}` Operator-Norm Moments -/

section GoeConcentrationAndMoments

private lemma map_neg_stdGaussianMatrix (M : ℕ) :
    (stdGaussianMatrix M M).map (fun W : Matrix (Fin M) (Fin M) ℝ ↦ -W) =
      stdGaussianMatrix M M := by
  have hneg : (fun W : Matrix (Fin M) (Fin M) ℝ ↦ -W) = fun W ↦ (-1 : ℝ) • W := by
    funext W; simp
  rw [hneg, ← scaledGaussianMatrix_def, scaledGaussianMatrix_neg, scaledGaussianMatrix_one]

/-- **One-sided Gaussian Lipschitz tail bound for the largest eigenvalue of GOE**: for every
`M : ℕ` and `0 ≤ t`,
`(stdGaussianMatrix M M).real {W | 2 * √M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} ≤
exp (-t ^ 2 / 4)`. -/
theorem measureReal_lambdaMax_symmetrizedGaussianMatrix_ge_le (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix M M).real
      {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} ≤
      Real.exp (-t ^ 2 / 4) := by
  set μ := stdGaussianMatrix M M
  set ν := Measure.pi fun _ : Fin M × Fin M ↦ gaussianReal 0 1
  let f : (Fin M × Fin M → ℝ) → ℝ :=
    fun x ↦ (symmetrizedGaussianMatrix (Matrix.of fun i j ↦ x (i, j))).lambdaMax
  have hlip : LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
      (fun x : EuclideanSpace ℝ (Fin M × Fin M) ↦ f x.ofLp) :=
    lipschitzWith_lambdaMax_symmetrizedGaussianMatrix_euclidean M
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith hlip ht
  have hmp := measurePreserving_entry_stdGaussianMatrix M M
  have hf_cont : Continuous f := by
    have hcomp : f = (fun x : EuclideanSpace ℝ (Fin M × Fin M) ↦ f x.ofLp) ∘ (WithLp.toLp 2) := rfl
    rw [hcomp]
    exact hlip.continuous.comp (by fun_prop)
  have hint_eq : ∫ y, f y ∂ν = ∫ W, (symmetrizedGaussianMatrix W).lambdaMax ∂μ := by
    dsimp only [ν, μ]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  have hsub :
      {W : Matrix (Fin M) (Fin M) ℝ |
          2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} ⊆
        (fun W p ↦ W p.1 p.2) ⁻¹' {x | t ≤ f x - ∫ y, f y ∂ν} := by
    intro W hW
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hW ⊢
    rw [hint_eq]
    have hmean := integral_lambdaMax_symmetrizedGaussianMatrix_le M
    have hfeq : f (fun p ↦ W p.1 p.2) = (symmetrizedGaussianMatrix W).lambdaMax := rfl
    rw [hfeq]; linarith
  have hmeas_set : MeasurableSet {x : Fin M × Fin M → ℝ | t ≤ f x - ∫ y, f y ∂ν} :=
    measurableSet_Ici.preimage (hf_cont.sub continuous_const).measurable
  have hpre : μ.real ((fun W p ↦ W p.1 p.2) ⁻¹' {x | t ≤ f x - ∫ y, f y ∂ν}) =
      ν.real {x | t ≤ f x - ∫ y, f y ∂ν} := by
    rw [Measure.real, Measure.real, hmp.measure_preimage hmeas_set.nullMeasurableSet]
  have hdenom : 2 * ((⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ : ℝ≥0) : ℝ) ^ 2 = 4 := by
    simp only [Real.sq_sqrt zero_le_two]; norm_num
  calc μ.real {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax}
      ≤ μ.real ((fun W p ↦ W p.1 p.2) ⁻¹' {x | t ≤ f x - ∫ y, f y ∂ν}) := measureReal_mono hsub
    _ = ν.real {x | t ≤ f x - ∫ y, f y ∂ν} := hpre
    _ ≤ Real.exp (-t ^ 2 / (2 * ((⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ : ℝ≥0) : ℝ) ^ 2)) := htail
    _ = Real.exp (-t ^ 2 / 4) := by rw [hdenom]

/-- **Two-sided Gaussian Lipschitz tail bound for the operator norm of GOE**: for every `M : ℕ`
and `0 ≤ t`,
`(stdGaussianMatrix M M).real {W | 2 * √M + t ≤ ‖symmetrizedGaussianMatrix W‖} ≤
2 * exp (-t ^ 2 / 4)`. -/
theorem measureReal_opNorm_symmetrizedGaussianMatrix_ge_le (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix M M).real {W | 2 * Real.sqrt M + t ≤ ‖symmetrizedGaussianMatrix W‖} ≤
      2 * Real.exp (-t ^ 2 / 4) := by
  set μ := stdGaussianMatrix M M
  have hpos := measureReal_lambdaMax_symmetrizedGaussianMatrix_ge_le M ht
  have hmeas_pos : MeasurableSet
      {W : Matrix (Fin M) (Fin M) ℝ |
        2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} :=
    measurableSet_Ici.preimage (continuous_lambdaMax_symmetrizedGaussianMatrix M).measurable
  have hneg_eq :
      μ.real {W | 2 * Real.sqrt M + t ≤ (-symmetrizedGaussianMatrix W).lambdaMax} =
        μ.real {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} := by
    have hpre :
        {W : Matrix (Fin M) (Fin M) ℝ |
            2 * Real.sqrt M + t ≤ (-symmetrizedGaussianMatrix W).lambdaMax} =
          (fun W ↦ -W) ⁻¹'
            {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} := by
      ext W; simp [symmetrizedGaussianMatrix_neg]
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply continuous_neg.measurable hmeas_pos, map_neg_stdGaussianMatrix]
  have hsub :
      {W : Matrix (Fin M) (Fin M) ℝ | 2 * Real.sqrt M + t ≤ ‖symmetrizedGaussianMatrix W‖} ⊆
        {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} ∪
          {W | 2 * Real.sqrt M + t ≤ (-symmetrizedGaussianMatrix W).lambdaMax} := by
    intro W hW
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hW ⊢
    rwa [(isSymm_symmetrizedGaussianMatrix W).l2_opNorm_eq_max_lambdaMax, le_max_iff] at hW
  calc μ.real {W | 2 * Real.sqrt M + t ≤ ‖symmetrizedGaussianMatrix W‖}
      ≤ μ.real ({W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} ∪
          {W | 2 * Real.sqrt M + t ≤ (-symmetrizedGaussianMatrix W).lambdaMax}) :=
        measureReal_mono hsub
    _ ≤ μ.real {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} +
          μ.real {W | 2 * Real.sqrt M + t ≤ (-symmetrizedGaussianMatrix W).lambdaMax} :=
        measureReal_union_le _ _
    _ = 2 * μ.real {W | 2 * Real.sqrt M + t ≤ (symmetrizedGaussianMatrix W).lambdaMax} := by
        rw [hneg_eq, ← two_mul]
    _ ≤ 2 * Real.exp (-t ^ 2 / 4) := by gcongr

/-- **Sharp `L^{2p}` operator-norm moment bound for GOE**: for every `M : ℕ` and `p ≥ 1`,
`∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) ≤
(2 * √M + 4 * √p) ^ (2 * p)`. -/
theorem integral_opNorm_symmetrizedGaussianMatrix_pow_le (M p : ℕ) (hp : 1 ≤ p) :
    ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) ≤
      (2 * Real.sqrt M + 4 * Real.sqrt p) ^ (2 * p) := by
  set μ := stdGaussianMatrix M M
  let Z : Matrix (Fin M) (Fin M) ℝ → ℝ :=
    fun W ↦ max (‖symmetrizedGaussianMatrix W‖ - 2 * Real.sqrt M) 0
  have hZ_nn (W : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ Z W := le_max_right _ _
  have hZ_cont : Continuous Z :=
    ((continuous_norm.comp continuous_symmetrizedGaussianMatrix).sub continuous_const).max
      continuous_const
  have hZ_subW : HasSubWeibullTail Z μ 2 2 2 := by
    rw [hasSubWeibullTail_iff_measureReal]
    refine ⟨zero_lt_two, zero_lt_two, zero_lt_two, fun t ht ↦ ?_⟩
    have hexp_eq : -(t / 2) ^ (2 : ℝ) = -t ^ 2 / 4 := by
      rw [Real.rpow_two, div_pow]; ring
    rw [hexp_eq]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
      exact (measureReal_le_one (μ := μ)).trans one_le_two
    · have hset : {W : Matrix (Fin M) (Fin M) ℝ | t ≤ |Z W|} =
          {W | 2 * Real.sqrt M + t ≤ ‖symmetrizedGaussianMatrix W‖} := by
        ext W
        simp only [Set.mem_ofPred_eq, abs_of_nonneg (hZ_nn W), Z, le_max_iff]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; exact Or.inl (by linarith)
      rw [hset]
      exact measureReal_opNorm_symmetrizedGaussianMatrix_ge_le M ht_pos.le
  have h2p_pos : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := by positivity
  have hZ_int_pow : Integrable (fun W ↦ (Z W) ^ (2 * p)) μ := by
    simpa only [abs_of_nonneg (hZ_nn _)] using
      hZ_subW.integrable_abs_pow hZ_cont.measurable.aemeasurable (2 * p)
  have hZ_mom : ∫ W, (Z W) ^ (2 * p) ∂μ ≤ (4 * Real.sqrt p) ^ (2 * p) := by
    have hraw := hZ_subW.integral_abs_rpow_le hZ_cont.measurable.aemeasurable h2p_pos
    have hlhs : (fun W ↦ |Z W| ^ ((2 * p : ℕ) : ℝ)) = fun W ↦ (Z W) ^ (2 * p) :=
      funext fun W ↦ by rw [Real.rpow_natCast, abs_of_nonneg (hZ_nn W)]
    rw [hlhs, Real.rpow_natCast, show ((2 * p : ℕ) : ℝ) / 2 = (p : ℝ) by push_cast; ring,
      Real.Gamma_nat_eq_factorial] at hraw
    have hfac : (p ! : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
    have h2_le : (2 : ℝ) * (2 : ℝ) ^ (2 * p) ≤ (16 : ℝ) ^ p := by
      have h2le4 : (2 : ℝ) ≤ (4 : ℝ) ^ p :=
        (by norm_num : (2 : ℝ) ≤ 4 ^ 1).trans (pow_le_pow_right₀ (by norm_num) hp)
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
        show (16 : ℝ) ^ p = (4 : ℝ) ^ p * (4 : ℝ) ^ p by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right h2le4 (by positivity)
    have hrhs : (4 * Real.sqrt p) ^ (2 * p) = (16 : ℝ) ^ p * (p : ℝ) ^ p := by
      rw [mul_pow, pow_mul, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num,
        Real.sq_sqrt (Nat.cast_nonneg p)]
    exact hraw.trans ((mul_le_mul h2_le hfac (Nat.cast_nonneg _) (by positivity)).trans_eq
      hrhs.symm)
  let q : ℝ≥0∞ := (2 * p : ℕ)
  have hq0 : q ≠ 0 := by simp [q]; omega
  have hq_top : q ≠ ∞ := ENNReal.natCast_ne_top _
  have hq1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * p by omega)
  have hq_toReal : q.toReal = ((2 * p : ℕ) : ℝ) := ENNReal.toReal_natCast (2 * p)
  have hZ_memLp : MemLp Z q μ := by
    rw [← integrable_norm_rpow_iff hZ_cont.aestronglyMeasurable hq0 hq_top, hq_toReal]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hZ_nn _), Real.rpow_natCast] using hZ_int_pow
  let f : Matrix (Fin M) (Fin M) ℝ → ℝ := fun W ↦ ‖symmetrizedGaussianMatrix W‖
  let g : Matrix (Fin M) (Fin M) ℝ → ℝ := fun _ ↦ 2 * Real.sqrt M
  have hf_cont : Continuous f := continuous_norm.comp continuous_symmetrizedGaussianMatrix
  have hf_le (W : Matrix (Fin M) (Fin M) ℝ) : f W ≤ g W + Z W := by
    simp only [f, g, Z]; linarith [le_max_left (‖symmetrizedGaussianMatrix W‖ - 2 * Real.sqrt M) 0]
  have hlp_f_le : lpNorm f q μ ≤ lpNorm (g + Z) q μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    have hadd_memLp : MemLp (g + Z) q μ := (memLp_const (2 * Real.sqrt M)).add hZ_memLp
    refine ENNReal.toReal_mono hadd_memLp.eLpNorm_ne_top
      (eLpNorm_mono_real hf_cont.aestronglyMeasurable fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hf_le W
  have hlp_add : lpNorm (g + Z) q μ ≤ lpNorm g q μ + lpNorm Z q μ :=
    lpNorm_add_le (memLp_const (2 * Real.sqrt M)) hq1
  have hlp_g : lpNorm g q μ = 2 * Real.sqrt M := by
    simp [g, lpNorm_const' hq0 hq_top, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt M)]
  have hlp_Z : lpNorm Z q μ ≤ 4 * Real.sqrt p := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top hZ_cont.aestronglyMeasurable, hq_toReal]
    have heq : (∫ W, ‖Z W‖ ^ ((2 * p : ℕ) : ℝ) ∂μ) = ∫ W, (Z W) ^ (2 * p) ∂μ :=
      integral_congr_ae (ae_of_all _ fun W ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn W), Real.rpow_natCast])
    rw [heq]
    calc (∫ W, (Z W) ^ (2 * p) ∂μ) ^ (((2 * p : ℕ) : ℝ))⁻¹
        ≤ ((4 * Real.sqrt p) ^ (2 * p)) ^ (((2 * p : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (integral_nonneg fun W ↦ pow_nonneg (hZ_nn W) _) hZ_mom (by positivity)
      _ = 4 * Real.sqrt p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_inv_cancel₀ h2p_pos.ne', Real.rpow_one]
  have hlp_f : lpNorm f q μ ≤ 2 * Real.sqrt M + 4 * Real.sqrt p := by linarith
  have hlp_f_eq : (lpNorm f q μ) ^ (2 * p) = ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top hf_cont.aestronglyMeasurable, hq_toReal]
    have heq :
        (∫ W, ‖f W‖ ^ ((2 * p : ℕ) : ℝ) ∂μ) = ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂μ :=
      integral_congr_ae (ae_of_all _ fun W ↦ by
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.rpow_natCast])
    rw [heq, ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ h2p_pos.ne', Real.rpow_one]
  rw [← hlp_f_eq]
  exact pow_le_pow_left₀ lpNorm_nonneg hlp_f (2 * p)

end GoeConcentrationAndMoments

/-! ### 5. Mutual Independence and Exact Entrywise Moments of GOE -/

section GoeEntryLaws

private lemma entry_stdGaussianMatrix_map {M : ℕ} (i j : Fin M) :
    (stdGaussianMatrix M M).map (fun W : Matrix (Fin M) (Fin M) ℝ ↦ W i j) = gaussianReal 0 1 := by
  simpa [stdGaussianMatrix_def] using
    map_apply_matrixNormalMeasure (0 : Matrix (Fin M) (Fin M) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one i j

private lemma iIndepFun_entry_stdGaussianMatrix (M : ℕ) :
    iIndepFun (fun p : Fin M × Fin M ↦ fun W : Matrix (Fin M) (Fin M) ℝ ↦ W p.1 p.2)
      (stdGaussianMatrix M M) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun p ↦ Matrix.measurable_apply.aemeasurable]
  simpa only [entry_stdGaussianMatrix_map] using
    (measurePreserving_entry_stdGaussianMatrix M M).map_eq

/-- **Mutual independence of GOE entries up to symmetry**: under `stdGaussianMatrix M M`, the
unordered-pair entries `e ↦ Sym2.lift ⟨symmetrizedGaussianMatrix W, ...⟩ e` indexed by
`Sym2 (Fin M)` are mutually independent. -/
theorem iIndepFun_symmetrizedGaussianMatrix_sym2 (M : ℕ) :
    iIndepFun
      (fun e : Sym2 (Fin M) ↦ fun W : Matrix (Fin M) (Fin M) ℝ ↦
        Sym2.lift ⟨symmetrizedGaussianMatrix W,
          fun i j ↦ (isSymm_symmetrizedGaussianMatrix W).apply j i⟩ e)
      (stdGaussianMatrix M M) := by
  classical
  let S : Sym2 (Fin M) → Finset (Fin M × Fin M) :=
    fun e ↦ Finset.univ.filter fun p : Fin M × Fin M ↦ s(p.1, p.2) = e
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun e₁ e₂ hne ↦ by
    change Disjoint (S e₁) (S e₂); rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)
  have hblocks := (iIndepFun_entry_stdGaussianMatrix M).finsets_comp
    (fun p ↦ (Matrix.measurable_apply (i := p.1) (j := p.2)).aemeasurable) S hdisj
  have hmem₁ (e : Sym2 (Fin M)) : (e.out.1, e.out.2) ∈ S e := by
    simp [S, Sym2.mk_fst_out_snd_out]
  have hmem₂ (e : Sym2 (Fin M)) : (e.out.2, e.out.1) ∈ S e := by
    simp [S, Sym2.eq_swap, Sym2.mk_fst_out_snd_out]
  let g (e : Sym2 (Fin M)) (u : S e → ℝ) : ℝ :=
    (1 / Real.sqrt 2) * (u ⟨(e.out.1, e.out.2), hmem₁ e⟩ + u ⟨(e.out.2, e.out.1), hmem₂ e⟩)
  refine (hblocks.comp g fun _ ↦
    measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))).congr
    fun e ↦ ae_of_all _ fun W ↦ ?_
  change (1 / Real.sqrt 2) * (W e.out.1 e.out.2 + W e.out.2 e.out.1) =
    Sym2.lift ⟨symmetrizedGaussianMatrix W,
      fun i j ↦ (isSymm_symmetrizedGaussianMatrix W).apply j i⟩ e
  conv_rhs => rw [← e.mk_fst_out_snd_out]
  simp [symmetrizedGaussianMatrix_apply]

/-- **Exact entrywise law of GOE**: under `stdGaussianMatrix M M`, entry `(a, b)` of
`symmetrizedGaussianMatrix W` is centered Gaussian with variance `2` on the diagonal (`a = b`) and
variance `1` off the diagonal (`a ≠ b`). -/
theorem map_symmetrizedGaussianMatrix_apply (M : ℕ) (a b : Fin M) :
    (stdGaussianMatrix M M).map
      (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a b) =
      gaussianReal 0 (if a = b then 2 else 1) := by
  by_cases hab : a = b
  · subst hab
    have hfn : (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a a) =
        (fun t : ℝ ↦ Real.sqrt 2 * t) ∘ (fun W ↦ W a a) := by
      funext W; simp only [Function.comp_apply, symmetrizedGaussianMatrix_apply, one_div]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [h2]; rw [Real.sq_sqrt zero_le_two]; ring
    rw [ite_eq_left rfl, hfn, ← Measure.map_map (by fun_prop) Matrix.measurable_apply,
      entry_stdGaussianMatrix_map a a, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]; congr 1; ext; simp [Real.sq_sqrt zero_le_two]
  · rw [ite_eq_right hab]
    have hind : IndepFun (fun W : Matrix (Fin M) (Fin M) ℝ ↦ W a b)
        (fun W : Matrix (Fin M) (Fin M) ℝ ↦ W b a) (stdGaussianMatrix M M) :=
      (iIndepFun_entry_stdGaussianMatrix M).indepFun (i := (a, b)) (j := (b, a))
        (fun h ↦ hab (congrArg Prod.fst h))
    have hprod : (stdGaussianMatrix M M).map (fun W : Matrix (Fin M) (Fin M) ℝ ↦ (W a b, W b a)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [hind.map_prod_eq_prod_map_map Matrix.measurable_apply.aemeasurable
        Matrix.measurable_apply.aemeasurable,
        entry_stdGaussianMatrix_map a b, entry_stdGaussianMatrix_map b a]
    have hfn : (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a b) =
        (fun p : ℝ × ℝ ↦ (Real.sqrt 2)⁻¹ * p.1 + (Real.sqrt 2)⁻¹ * p.2) ∘
          (fun W ↦ (W a b, W b a)) := by
      funext W; simp [symmetrizedGaussianMatrix_apply, one_div, mul_add]
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hfn, ← Measure.map_map (by fun_prop)
      (Matrix.measurable_apply.prodMk Matrix.measurable_apply), hprod]
    exact gaussianReal_map_linear_combination _ _ hsq

/-- **Vanishing of odd moments of GOE entries**: for every `M : ℕ`, `a b : Fin M`, and `k : ℕ`,
`∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k + 1) ∂(stdGaussianMatrix M M) = 0`. -/
theorem integral_symmetrizedGaussianMatrix_pow_odd_eq_zero (M : ℕ) (a b : Fin M) (k : ℕ) :
    ∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k + 1) ∂(stdGaussianMatrix M M) = 0 := by
  have hm : Measurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a b) :=
    Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix
  have h1 := integral_map (μ := stdGaussianMatrix M M) hm.aemeasurable
    (f := fun x : ℝ ↦ x ^ (2 * k + 1)) (by fun_prop)
  rw [map_symmetrizedGaussianMatrix_apply M a b] at h1; rw [← h1]
  simpa [centralMoment, integral_id_gaussianReal] using
    centralMoment_id_two_mul_add_one_gaussianReal 0 (if a = b then 2 else 1) k

/-- **Exact even moments of GOE entries**: under `stdGaussianMatrix M M`,
`∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k) = (if a = b then 2 ^ k else 1) * (2 * k - 1)‼`. -/
theorem integral_symmetrizedGaussianMatrix_pow_two_mul (M : ℕ) (a b : Fin M) (k : ℕ) :
    ∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k) ∂(stdGaussianMatrix M M) =
      (if a = b then (2 : ℝ) ^ k else 1) * ((2 * k - 1)‼ : ℝ) := by
  have hm : Measurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a b) :=
    Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix
  have h1 := integral_map (μ := stdGaussianMatrix M M) hm.aemeasurable
    (f := fun x : ℝ ↦ x ^ (2 * k)) (by fun_prop)
  rw [map_symmetrizedGaussianMatrix_apply M a b] at h1; rw [← h1]
  have h2 := integral_sub_pow_two_mul_gaussianReal 0 (if a = b then 2 else 1) k
  simp only [sub_zero] at h2; rw [h2]; split_ifs <;> simp

/-- **Double-factorial lower bound for even GOE entry moments**: for every `M : ℕ`, `a b : Fin M`,
and `k : ℕ`, `((2 * k - 1)‼ : ℝ) ≤ ∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k)`. -/
theorem doubleFactorial_le_integral_symmetrizedGaussianMatrix_pow_two_mul
    (M : ℕ) (a b : Fin M) (k : ℕ) :
    ((2 * k - 1).doubleFactorial : ℝ) ≤
      ∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k) ∂(stdGaussianMatrix M M) := by
  rw [integral_symmetrizedGaussianMatrix_pow_two_mul M a b k]
  have h1 : (1 : ℝ) ≤ if a = b then (2 : ℝ) ^ k else 1 := by
    split_ifs
    · exact one_le_pow₀ one_le_two
    · exact le_rfl
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1

/-- **Unit lower bound for even GOE entry moments**: for every `M : ℕ`, `a b : Fin M`, and `k : ℕ`,
`1 ≤ ∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k) ∂(stdGaussianMatrix M M)`. -/
theorem one_le_integral_symmetrizedGaussianMatrix_pow_two_mul (M : ℕ) (a b : Fin M) (k : ℕ) :
    1 ≤ ∫ W, (symmetrizedGaussianMatrix W a b) ^ (2 * k) ∂(stdGaussianMatrix M M) := by
  have hpos : (1 : ℝ) ≤ ((2 * k - 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * k - 1)
  exact hpos.trans (doubleFactorial_le_integral_symmetrizedGaussianMatrix_pow_two_mul M a b k)

end GoeEntryLaws

/-! ### 6. Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- **Nontrivial `2 × 2` GOE witness**: verifies diagonal variance `2`, off-diagonal variance `1`,
and independence of diagonal and off-diagonal entries under `stdGaussianMatrix 2 2`. -/
theorem symmetrizedGaussianMatrix_witness_fin_two :
    ∫ W, (symmetrizedGaussianMatrix W 0 0) ^ 2 ∂(stdGaussianMatrix 2 2) = 2 ∧
      ∫ W, (symmetrizedGaussianMatrix W 0 1) ^ 2 ∂(stdGaussianMatrix 2 2) = 1 ∧
      IndepFun (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ symmetrizedGaussianMatrix W 0 0)
        (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ symmetrizedGaussianMatrix W 0 1)
        (stdGaussianMatrix 2 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Nat.doubleFactorial] using integral_symmetrizedGaussianMatrix_pow_two_mul 2 0 0 1
  · simpa [Nat.doubleFactorial] using integral_symmetrizedGaussianMatrix_pow_two_mul 2 0 1 1
  · have hne : s((0 : Fin 2), (0 : Fin 2)) ≠ s((0 : Fin 2), (1 : Fin 2)) := by decide
    simpa only [Sym2.lift_mk] using (iIndepFun_symmetrizedGaussianMatrix_sym2 2).indepFun hne

/-- **Boundary witness (`M = 0`)**: the `0 × 0` GOE matrix vanishes identically and its largest
eigenvalue expectation is `0`. -/
theorem symmetrizedGaussianMatrix_boundary_zero :
    ∫ W, (symmetrizedGaussianMatrix W).lambdaMax ∂(stdGaussianMatrix 0 0) = 0 ∧
      ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ 2 ∂(stdGaussianMatrix 0 0) = 0 := by
  refine ⟨by simp [Matrix.lambdaMax_empty], ?_⟩
  have hzero (W : Matrix (Fin 0) (Fin 0) ℝ) : ‖symmetrizedGaussianMatrix W‖ ^ 2 = 0 := by
    rw [Subsingleton.elim (symmetrizedGaussianMatrix W) 0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hzero]; simp

end Witnesses

end ProbabilityTheory
