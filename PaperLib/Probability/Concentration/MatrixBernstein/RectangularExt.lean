module

public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Rectangular Matrix Bernstein Inequalities

For real rectangular random matrices `Matrix m n ℝ` under `Matrix.Norms.L2Operator` and the Loewner
partial order `MatrixOrder` on `Matrix m m ℝ` and `Matrix n n ℝ`, this module establishes Tropp's
rectangular Matrix Bernstein tail, expectation, and second-moment bounds via the Jordan–Wielandt
Hermitian block dilation `Matrix.blockDilation` without doubling the ambient dimension prefactor
`Fintype.card m + Fintype.card n`:

1. **Symmetric spectral identification for `blockDilation`**:
   `isSymm_blockDilation_real`, `lambdaMax_blockDilation_eq_l2_opNorm`, and the one-sided
   trace-exponential bound `exp (θ * ‖A‖) ≤ (exp (θ • blockDilation A)).trace` on nonempty
   `m ⊕ n`, together with block-diagonal norm and second-moment identities
   `l2_opNorm_fromBlocks_diag` and `integral_blockDilation_sq`.
2. **Rectangular Matrix Bernstein tail and quantile inequalities**:
   `matrix_bernstein_rectangular_norm`, empty-safe `matrix_bernstein_rectangular_norm_of_pos`,
   and the high-probability quantile form `matrix_bernstein_rectangular_probReal_norm_le`,
   showing `μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤ (card m + card n) * exp (-(t^2/2)/(v + b*t/3))`
   under `∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁` and `∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂`
   with `max ‖V₁‖ ‖V₂‖ ≤ v`.
3. **Rectangular Matrix Bernstein expectation and second-moment bounds**:
   `integral_l2_opNorm_sum_rectangular_le` (Tropp 2015 Eq. (6.1.3) with `log (card m + card n)`
   rather than `log (2 * (card m + card n))`), `integral_l2_opNorm_sum_rectangular_le_of_norm_le`,
   and the layer-cake second-moment bound `integral_l2_opNorm_sq_sum_rectangular_le`.
4. **Concrete private witnesses**:
   An asymmetric `Fin 2 × Fin 1` Rademacher witness and a degenerate `0 = 0` witness.

## Main declarations

* `Matrix.isSymm_blockDilation_real`, `Matrix.lambdaMax_blockDilation_eq_l2_opNorm`,
  `Matrix.exp_mul_l2_opNorm_le_trace_exp_blockDilation`
* `Matrix.l2_opNorm_fromBlocks_diag`, `Matrix.integral_blockDilation_sq`
* `Matrix.matrix_bernstein_rectangular_norm`, `Matrix.matrix_bernstein_rectangular_norm_of_pos`,
  `Matrix.matrix_bernstein_rectangular_probReal_norm_le`
* `Matrix.integral_l2_opNorm_sum_rectangular_le`,
  `Matrix.integral_l2_opNorm_sum_rectangular_le_of_norm_le`,
  `Matrix.integral_l2_opNorm_sq_sum_rectangular_le`

## References

* Govinda M. Kamath, Tavor Z. Baharav, Ilan Shomorony, *Adaptive Learning of Rank-One Models for
  Efficient Pairwise Sequence Alignment*, arXiv:2011.04832 (2020) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator Topology

namespace Matrix

private lemma continuous_trace_rect {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i
  fun_prop

private lemma cfc_real_exp_eq_exp_rect {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) : cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_real_rect {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_symm_rect {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_rect hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma trace_exp_smul_eq_sum_rect {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A)).trace = ∑ i : d, Real.exp (c * hA.eigenvalues i) := by
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_rect hcA,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]

private lemma integrable_trace_exp_smul_sub_one_rect {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (exp (θ • Y ω) - 1).trace) μ := by
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M) - 1).trace :=
    (continuous_trace_rect (d := d)).comp
      (((continuous_exp_real_rect (d := d)).comp (continuous_const_smul θ)).sub continuous_const)
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * B) + (Fintype.card d : ℝ)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  have h1 : ‖(exp (θ • Y ω)).trace‖ ≤ (Fintype.card d : ℝ) * Real.exp (θ * B) :=
    (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_exp_le_of_symm_rect (hs.smul θ) (by
        simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ))
      (Nat.cast_nonneg _))
  have h2 : ‖(1 : Matrix d d ℝ).trace‖ = (Fintype.card d : ℝ) := by
    rw [trace_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2.le)

private lemma aemeasurable_finsetSum_rect {m n ι Ω : Type*} [Finite m] [Finite n]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix m n ℝ}
    (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  classical
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma isSymm_trace_sq_eq_sum_sq_rect {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) :
    (A ^ 2).trace = ∑ j : d, ∑ k : d, (A j k) ^ 2 := by
  rw [sq, trace]
  simp only [diag_apply]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  have hkj : A k j = A j k := by
    simpa only [transpose_apply] using (congrFun (congrFun hA.eq k) j).symm
  dsimp only
  rw [hkj, sq]

private lemma posSemidef_trace_nonneg_rect {d : Type*} [Fintype d] {V : Matrix d d ℝ}
    (hV : V.PosSemidef) : 0 ≤ V.trace := by
  classical
  rw [hV.isHermitian.trace_eq_sum_eigenvalues]
  exact sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i

private def blockDilationCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : Matrix m n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  LinearMap.mkContinuous
    { toFun := blockDilation
      map_add' := blockDilation_add
      map_smul' := fun r X ↦ blockDilation_smul r X }
    1 (fun X ↦ by change ‖blockDilation X‖ ≤ 1 * ‖X‖; rw [one_mul, l2_opNorm_blockDilation])

private def inlFromBlocksCLM {m n : Type*} [Fintype m] :
    Matrix m m ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ fromBlocks M 0 0 0
      map_add' := fun A B ↦ by ext (i | i) (j | j) <;> simp
      map_smul' := fun c A ↦ by ext (i | i) (j | j) <;> simp }

private def inrFromBlocksCLM {m n : Type*} [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun N ↦ fromBlocks 0 0 0 N
      map_add' := fun A B ↦ by ext (i | i) (j | j) <;> simp
      map_smul' := fun c A ↦ by ext (i | i) (j | j) <;> simp }

private lemma l2_opNorm_mul_transpose_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) : ‖A * Aᵀ‖ ≤ ‖A‖ ^ 2 :=
  (l2_opNorm_mul A Aᵀ).trans_eq (by
    rw [show Aᵀ = Aᴴ from (conjTranspose_eq_transpose_of_trivial A).symm, l2_opNorm_conjTranspose,
      sq])

private lemma l2_opNorm_transpose_mul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ * A‖ ≤ ‖A‖ ^ 2 := by
  classical
  exact (l2_opNorm_mul Aᵀ A).trans_eq (by
    rw [show Aᵀ = Aᴴ from (conjTranspose_eq_transpose_of_trivial A).symm, l2_opNorm_conjTranspose,
      sq])

/-! ### 1. Symmetric Spectral Identification and Block-Diagonal Variance -/

section BlockDilationProps

variable {m n : Type*}

/-- A real Jordan–Wielandt block dilation `blockDilation A` is symmetric. -/
theorem isSymm_blockDilation_real (A : Matrix m n ℝ) : (blockDilation A).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_blockDilation A)

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma chiral_lambdaMax_eq_neg_lambdaMax (A : Matrix m n ℝ) :
    (blockDilation A).lambdaMax = (-(blockDilation A)).lambdaMax := by
  by_cases hmn : Nonempty (m ⊕ n)
  · have : Nonempty (m ⊕ n) := hmn
    have hS : (blockDilation A).IsSymm := isSymm_blockDilation_real A
    have hquad_flip (M : Matrix (m ⊕ n) (m ⊕ n) ℝ) (t : ℝ) (z : m ⊕ n → ℝ)
        (hbd : M = blockDilation A ∨ M = -(blockDilation A)) :
        let z' : m ⊕ n → ℝ := Sum.elim (fun i ↦ z (Sum.inl i)) (fun j ↦ -z (Sum.inr j))
        star z ⬝ᵥ (t • 1 + M) *ᵥ z = star z' ⬝ᵥ (t • 1 - M) *ᵥ z' := by
      intro z'
      have hM : (∀ i j, M (Sum.inl i) (Sum.inl j) = 0) ∧
          (∀ i j, M (Sum.inr i) (Sum.inr j) = 0) := by
        rcases hbd with rfl | rfl <;> exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hnorm : star z ⬝ᵥ z = star z' ⬝ᵥ z' := by
        simp only [dotProduct, star_trivial, Fintype.sum_sum_type, z', Sum.elim_inl, Sum.elim_inr,
          neg_mul_neg]
      have hcross : star z ⬝ᵥ M *ᵥ z = -(star z' ⬝ᵥ M *ᵥ z') := by
        simp only [dotProduct, star_trivial, mulVec, Fintype.sum_sum_type, z', Sum.elim_inl,
          Sum.elim_inr, hM.1, hM.2, zero_mul, sum_const_zero, zero_add, add_zero, mul_neg,
          neg_mul, sum_neg_distrib, neg_add_rev, neg_neg, neg_zero]
        exact add_comm _ _
      rw [hnorm, hcross, sub_eq_add_neg]
    refine le_antisymm ?_ ?_
    · rw [hS.lambdaMax_le_iff_le_smul_one]
      have hneg : -(blockDilation A) ≤
          (-(blockDilation A)).lambdaMax • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) :=
        (hS.neg.lambdaMax_le_iff_le_smul_one _).mp le_rfl
      rw [Matrix.le_iff] at hneg ⊢
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub hS)) fun z ↦ ?_
      have h1 : ((-(blockDilation A)).lambdaMax • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) -
          blockDilation A) = (-(blockDilation A)).lambdaMax • 1 + -(blockDilation A) := by
        rw [sub_eq_add_neg]
      rw [h1, hquad_flip (-(blockDilation A)) _ z (Or.inr rfl), sub_neg_eq_add]
      rw [sub_neg_eq_add] at hneg
      exact hneg.re_dotProduct_nonneg _
    · rw [hS.neg.lambdaMax_le_iff_le_smul_one]
      have hpos : blockDilation A ≤ (blockDilation A).lambdaMax • (1 : Matrix (m ⊕ n) _ ℝ) :=
        (hS.lambdaMax_le_iff_le_smul_one _).mp le_rfl
      rw [Matrix.le_iff] at hpos ⊢
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub hS.neg)) fun z ↦ ?_
      rw [sub_neg_eq_add, hquad_flip (blockDilation A) _ z (Or.inl rfl)]
      exact hpos.re_dotProduct_nonneg _
  · have : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hmn
    simp

/-- For every rectangular real matrix `A`, the largest eigenvalue of its Hermitian block dilation
equals its Euclidean operator norm: `(blockDilation A).lambdaMax = ‖A‖`. -/
theorem lambdaMax_blockDilation_eq_l2_opNorm (A : Matrix m n ℝ) :
    (blockDilation A).lambdaMax = ‖A‖ := by
  have hS : (blockDilation A).IsSymm := isSymm_blockDilation_real A
  have hnorm : ‖blockDilation A‖ = max (blockDilation A).lambdaMax (-(blockDilation A)).lambdaMax :=
    hS.l2_opNorm_eq_max_lambdaMax
  rw [l2_opNorm_blockDilation, ← chiral_lambdaMax_eq_neg_lambdaMax A, max_self] at hnorm
  exact hnorm.symm

/-- **One-sided trace-exponential norm bound for rectangular matrices**: on nonempty `m ⊕ n`,
`exp (θ * ‖A‖) ≤ (exp (θ • blockDilation A)).trace` without the factor-of-2 two-sided penalty. -/
theorem exp_mul_l2_opNorm_le_trace_exp_blockDilation [Nonempty (m ⊕ n)] (A : Matrix m n ℝ)
    (θ : ℝ) : Real.exp (θ * ‖A‖) ≤ (exp (θ • blockDilation A)).trace := by
  have hH := isHermitian_blockDilation A
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  rw [← lambdaMax_blockDilation_eq_l2_opNorm A, ← hi₀, trace_exp_smul_eq_sum_rect hH θ]
  exact single_le_sum (f := fun i ↦ Real.exp (θ * hH.eigenvalues i))
    (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀)

/-- The Euclidean operator norm of a block-diagonal matrix equals `max ‖V₁‖ ‖V₂‖`. -/
theorem l2_opNorm_fromBlocks_diag (V₁ : Matrix m m ℝ) (V₂ : Matrix n n ℝ) :
    ‖fromBlocks V₁ 0 0 V₂‖ = max ‖V₁‖ ‖V₂‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg V₁)) fun z ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (norm_nonneg V₁))
          (norm_nonneg z))).mp ?_
    let u : EuclideanSpace ℝ m := WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inl i)
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j)
    have hz : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simp [u, v, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hact : ‖(fromBlocks V₁ 0 0 V₂).toEuclideanLin z‖ ^ 2 =
        ‖V₁.toEuclideanLin u‖ ^ 2 + ‖V₂.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) ?_)
        (sum_congr rfl fun j _ ↦ congrArg (‖·‖ ^ 2) ?_)
      · simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, u]
      · simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, v]
    have hu : ‖V₁.toEuclideanLin u‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖u‖ ^ 2 := by
      have h : ‖V₁.toEuclideanLin u‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖u‖ :=
        (V₁.l2_opNorm_mulVec u).trans
          (mul_le_mul_of_nonneg_right (le_max_left ‖V₁‖ ‖V₂‖) (norm_nonneg u))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
    have hv : ‖V₂.toEuclideanLin v‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖v‖ ^ 2 := by
      have h : ‖V₂.toEuclideanLin v‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖v‖ :=
        (V₂.l2_opNorm_mulVec v).trans
          (mul_le_mul_of_nonneg_right (le_max_right ‖V₁‖ ‖V₂‖) (norm_nonneg v))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
    change ‖(fromBlocks V₁ 0 0 V₂).toEuclideanLin z‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖ * ‖z‖) ^ 2
    rw [mul_pow, hz, hact, mul_add]
    exact add_le_add hu hv
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    let z : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim u.ofLp 0)
    have hz : ‖z‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hact : ‖(fromBlocks V₁ 0 0 V₂).toEuclideanLin z‖ = ‖V₁.toEuclideanLin u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
          show ∑ j : n, ‖((fromBlocks V₁ 0 0 V₂).toEuclideanLin z).ofLp (Sum.inr j)‖ ^ 2 = 0 from
            sum_eq_zero fun _ _ ↦ by
              simp [z, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type], add_zero]
        exact sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
          simp [z, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
    change ‖V₁.toEuclideanLin u‖ ≤ ‖fromBlocks V₁ 0 0 V₂‖ * ‖u‖
    rw [← hact, ← hz]
    exact (fromBlocks V₁ 0 0 V₂).l2_opNorm_mulVec z
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let z : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim 0 v.ofLp)
    have hz : ‖z‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hact : ‖(fromBlocks V₁ 0 0 V₂).toEuclideanLin z‖ = ‖V₂.toEuclideanLin v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
          show ∑ i : m, ‖((fromBlocks V₁ 0 0 V₂).toEuclideanLin z).ofLp (Sum.inl i)‖ ^ 2 = 0 from
            sum_eq_zero fun _ _ ↦ by
              simp [z, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type], zero_add]
        exact sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
          simp [z, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
    change ‖V₂.toEuclideanLin v‖ ≤ ‖fromBlocks V₁ 0 0 V₂‖ * ‖v‖
    rw [← hact, ← hz]
    exact (fromBlocks V₁ 0 0 V₂).l2_opNorm_mulVec z

/-- For a bounded a.e. measurable random rectangular matrix `Z : Ω → Matrix m n ℝ` under a finite
measure, the expectation of `(blockDilation (Z ω)) ^ 2` splits into the block-diagonal second
moment `fromBlocks (∫ ω, Z ω * (Z ω)ᵀ ∂μ) 0 0 (∫ ω, (Z ω)ᵀ * Z ω ∂μ)`. -/
theorem integral_blockDilation_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → Matrix m n ℝ} (hZm : AEMeasurable Z μ) {b : ℝ}
    (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    ∫ ω, (blockDilation (Z ω)) ^ 2 ∂μ =
      fromBlocks (∫ ω, Z ω * (Z ω)ᵀ ∂μ) 0 0 (∫ ω, (Z ω)ᵀ * Z ω ∂μ) := by
  have hcont_mul₁ : Continuous fun A : Matrix m n ℝ ↦ A * Aᵀ :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  have hcont_mul₂ : Continuous fun A : Matrix m n ℝ ↦ Aᵀ * A :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have hint₁ : Integrable (fun ω ↦ Z ω * (Z ω)ᵀ) μ := by
    refine Integrable.of_bound
      (hcont_mul₁.measurable.comp_aemeasurable hZm).aestronglyMeasurable (b ^ 2) ?_
    filter_upwards [hZb] with ω hω
    exact (l2_opNorm_mul_transpose_le (Z ω)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hint₂ : Integrable (fun ω ↦ (Z ω)ᵀ * Z ω) μ := by
    refine Integrable.of_bound
      (hcont_mul₂.measurable.comp_aemeasurable hZm).aestronglyMeasurable (b ^ 2) ?_
    filter_upwards [hZb] with ω hω
    exact (l2_opNorm_transpose_mul_le (Z ω)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hpw (ω : Ω) : (blockDilation (Z ω)) ^ 2 =
      inlFromBlocksCLM (m := m) (n := n) (Z ω * (Z ω)ᵀ) +
        inrFromBlocksCLM (m := m) (n := n) ((Z ω)ᵀ * Z ω) := by
    rw [blockDilation_sq, conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> simp [inlFromBlocksCLM, inrFromBlocksCLM]
  have hI₁ : Integrable (fun ω ↦ inlFromBlocksCLM (m := m) (n := n) (Z ω * (Z ω)ᵀ)) μ :=
    (inlFromBlocksCLM (m := m) (n := n)).integrable_comp hint₁
  have hI₂ : Integrable (fun ω ↦ inrFromBlocksCLM (m := m) (n := n) ((Z ω)ᵀ * Z ω)) μ :=
    (inrFromBlocksCLM (m := m) (n := n)).integrable_comp hint₂
  simp_rw [hpw]
  rw [integral_add hI₁ hI₂, (inlFromBlocksCLM (m := m) (n := n)).integral_comp_comm hint₁,
    (inrFromBlocksCLM (m := m) (n := n)).integral_comp_comm hint₂]
  ext (i | i) (j | j) <;> simp [inlFromBlocksCLM, inrFromBlocksCLM]

end BlockDilationProps

/-! ### 2. Rectangular Matrix Bernstein Tail, Expectation, and Second Moment -/

section RectangularConcentration

variable {m n ι Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix m n ℝ}

private lemma variance_blockDilation_le {s : Finset ι} (hZm : ∀ i, AEMeasurable (Z i) μ)
    {b : ℝ} (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂) :
    ∑ i ∈ s, ∫ ω, (blockDilation (Z i ω)) ^ 2 ∂μ ≤ fromBlocks V₁ 0 0 V₂ := by
  have heq (i : ι) (hi : i ∈ s) :
      ∫ ω, (blockDilation (Z i ω)) ^ 2 ∂μ =
        fromBlocks (∫ ω, Z i ω * (Z i ω)ᵀ ∂μ) 0 0 (∫ ω, (Z i ω)ᵀ * Z i ω ∂μ) :=
    integral_blockDilation_sq (hZm i) (hZb i hi)
  have hsum : ∑ i ∈ s, ∫ ω, (blockDilation (Z i ω)) ^ 2 ∂μ =
      fromBlocks (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ) 0 0
        (∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ) := by
    calc ∑ i ∈ s, ∫ ω, (blockDilation (Z i ω)) ^ 2 ∂μ
        = ∑ i ∈ s, fromBlocks (∫ ω, Z i ω * (Z i ω)ᵀ ∂μ) 0 0
            (∫ ω, (Z i ω)ᵀ * Z i ω ∂μ) := sum_congr rfl heq
      _ = fromBlocks (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ) 0 0
            (∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ) := by
          ext (a | a) (c | c) <;> simp [Matrix.sum_apply]
  rw [hsum]
  exact Matrix.fromBlocks_le_fromBlocks_iff.mpr ⟨hV₁_le, hV₂_le⟩

/-- **Rectangular Matrix Bernstein tail inequality** (Tropp 2012 Thm. 1.6 / Tropp 2015 Eq.
(6.1.4)): for independent centered bounded rectangular random matrices `Z i : Ω → Matrix m n ℝ`
(`i ∈ s`) with `‖Z i ω‖ ≤ b` a.e., `∑ i ∈ s, ∫ Z_i Z_iᵀ ≤ V₁`, and
`∑ i ∈ s, ∫ Z_iᵀ Z_i ≤ V₂`,
`μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤ (card m + card n) * exp (-(t^2/2)/(max ‖V₁‖ ‖V₂‖ + b*t/3))`
whenever `0 ≤ t` and `Nonempty (m ⊕ n)`. -/
theorem matrix_bernstein_rectangular_norm [Nonempty (m ⊕ n)] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3)) := by
  let W : ι → Ω → Matrix (m ⊕ n) (m ⊕ n) ℝ := fun i ω ↦ blockDilation (Z i ω)
  have hW_ind : iIndepFun W μ :=
    hZ_ind.comp (fun _ ↦ blockDilation) (fun _ ↦ blockDilationCLM.continuous.measurable)
  have hW_meas (i : ι) : AEMeasurable (W i) μ :=
    blockDilationCLM.continuous.measurable.comp_aemeasurable (hZ_meas i)
  have hW_symm (i : ι) (_ : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ isSymm_blockDilation_real (Z i ω)
  have hW_mean (i : ι) (hi : i ∈ s) : ∫ ω, W i ω ∂μ = 0 := by
    have hZint : Integrable (Z i) μ := Integrable.of_bound (hZ_meas i).aestronglyMeasurable b
      (hZ_bdd i hi)
    have heq : W i = fun ω ↦ blockDilationCLM (Z i ω) := rfl
    rw [heq, blockDilationCLM.integral_comp_comm hZint, hZ_mean i hi, map_zero]
  have hW_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ b := by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [W, l2_opNorm_blockDilation] using hω
  have hV_le := variance_blockDilation_le hZ_meas hZ_bdd hV₁_le hV₂_le
  have htail := matrix_bernstein_lambdaMax hW_ind hW_meas hb hW_symm hW_mean hW_bdd hV_le ht
  have hsum_eq (ω : Ω) : (∑ i ∈ s, W i ω).lambdaMax = ‖∑ i ∈ s, Z i ω‖ := by
    have hbd : ∑ i ∈ s, W i ω = blockDilation (∑ i ∈ s, Z i ω) :=
      (map_sum (blockDilationCLM (m := m) (n := n)) (fun i ↦ Z i ω) s).symm
    rw [hbd, lambdaMax_blockDilation_eq_l2_opNorm]
  simp_rw [hsum_eq, Fintype.card_sum, Nat.cast_add, l2_opNorm_fromBlocks_diag] at htail
  exact htail

/-- Empty-dimension-safe rectangular Matrix Bernstein tail inequality assuming `0 < t`. -/
theorem matrix_bernstein_rectangular_norm_of_pos (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3)) := by
  by_cases hmn : Nonempty (m ⊕ n)
  · exact matrix_bernstein_rectangular_norm hZ_ind hZ_meas hb hZ_mean hZ_bdd hV₁_le hV₂_le ht.le
  · have : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hmn
    have hm : IsEmpty m := isEmpty_sum.mp this |>.1
    have h0 (ω : Ω) : ∑ i ∈ s, Z i ω = 0 := Subsingleton.elim _ _
    simp only [h0, norm_zero, not_le.mpr ht, Set.ofPred_false, measureReal_empty]
    positivity

/-- **High-probability quantile form of Rectangular Matrix Bernstein**: without assuming
`[Nonempty (m ⊕ n)]`, for any `0 < δ ≤ 1` and any scalar variance upper bound
`max ‖V₁‖ ‖V₂‖ ≤ v`, letting `u = Real.log ((Fintype.card m + Fintype.card n : ℝ) / δ)`,
`1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, Z i ω‖ ≤ √(2 * v * u) + 2 / 3 * b * u}`. -/
theorem matrix_bernstein_rectangular_probReal_norm_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂)
    {v : ℝ} (hv : max ‖V₁‖ ‖V₂‖ ≤ v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, Z i ω‖ ≤
      Real.sqrt (2 * v * Real.log ((Fintype.card m + Fintype.card n : ℝ) / δ)) +
        2 / 3 * b * Real.log ((Fintype.card m + Fintype.card n : ℝ) / δ)} := by
  set d : ℕ := Fintype.card m + Fintype.card n
  have hd_cast : (Fintype.card m + Fintype.card n : ℝ) = (d : ℝ) := by simp [d]
  rw [hd_cast]
  set u : ℝ := Real.log ((d : ℝ) / δ)
  set t : ℝ := Real.sqrt (2 * v * u) + 2 / 3 * b * u
  have hv_nn : 0 ≤ v := (le_max_of_le_left (norm_nonneg V₁)).trans hv
  have ht_nn : 0 ≤ t := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hu0 : u = 0 := by simp [u, hd0]
      simp [t, hu0]
    · have h1le : (1 : ℝ) ≤ (d : ℝ) / δ := (one_le_div hδ0).mpr (by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
        linarith)
      have hu_nn : 0 ≤ u := Real.log_nonneg h1le
      exact add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hsum_meas : AEMeasurable (fun ω ↦ ‖∑ i ∈ s, Z i ω‖) μ :=
    continuous_norm.measurable.comp_aemeasurable (aemeasurable_finsetSum_rect hZ_meas s)
  have hE_null : NullMeasurableSet {ω | ‖∑ i ∈ s, Z i ω‖ ≤ t} μ :=
    hsum_meas.nullMeasurable measurableSet_Iic
  have hprob_of_ae (hae : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ t) :
      1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, Z i ω‖ ≤ t} := by
    have hcompl0 : μ.real {ω | ‖∑ i ∈ s, Z i ω‖ ≤ t}ᶜ = 0 := by
      have hnull : μ {ω | ‖∑ i ∈ s, Z i ω‖ ≤ t}ᶜ = 0 := ae_iff.mp hae
      simp [Measure.real, hnull]
    rw [probReal_compl_eq_one_sub₀ hE_null] at hcompl0
    linarith
  rcases hb.eq_or_lt with rfl | hbpos
  · refine hprob_of_ae ?_
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
    have hnorm0 : ‖∑ i ∈ s, Z i ω‖ ≤ 0 :=
      (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))
    exact hnorm0.trans ht_nn
  · by_cases hne : Nonempty m ∧ Nonempty n
    · obtain ⟨hm, hn⟩ := hne
      have hd_ge2 : 2 ≤ d := by
        have h1 : 0 < Fintype.card m := Fintype.card_pos
        have h2 : 0 < Fintype.card n := Fintype.card_pos
        omega
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have h1lt : (1 : ℝ) < (d : ℝ) / δ := (one_lt_div hδ0).mpr (by linarith)
      have hu_pos : 0 < u := Real.log_pos h1lt
      have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
      have hsub : {ω | ‖∑ i ∈ s, Z i ω‖ ≤ t}ᶜ ⊆ {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        exact hω.le
      have htail : μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
          (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3)) := by
        simpa only [hd_cast] using
          matrix_bernstein_rectangular_norm_of_pos hZ_ind hZ_meas hb hZ_mean hZ_bdd hV₁_le
            hV₂_le ht_pos
      have hdenom_pos : 0 < max ‖V₁‖ ‖V₂‖ + b * t / 3 :=
        add_pos_of_nonneg_of_pos (le_max_of_le_left (norm_nonneg V₁)) (by positivity)
      have hsq : Real.sqrt (2 * v * u) ^ 2 = 2 * v * u := Real.sq_sqrt (by positivity)
      have hu_le : u ≤ (t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3) := by
        rw [le_div_iff₀ hdenom_pos]
        have hsqrt_nn : 0 ≤ Real.sqrt (2 * v * u) := Real.sqrt_nonneg _
        have hdiff : u * (max ‖V₁‖ ‖V₂‖ + b * t / 3) ≤ u * (v + b * t / 3) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hv _) hu_pos.le
        have halg : u * (v + b * t / 3) ≤ t ^ 2 / 2 := by
          dsimp only [t]
          nlinarith [mul_nonneg (mul_nonneg hbpos.le hsqrt_nn) hu_pos.le]
        exact hdiff.trans halg
      have hexp_le : (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3)) ≤ δ := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have h1 : Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3)) ≤ Real.exp (-u) := by
          rw [neg_div]
          exact Real.exp_le_exp.mpr (neg_le_neg hu_le)
        calc (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + b * t / 3))
            ≤ (d : ℝ) * Real.exp (-u) := mul_le_mul_of_nonneg_left h1 hd_pos.le
          _ = δ := by
            rw [Real.exp_neg, Real.exp_log (div_pos hd_pos hδ0), inv_div,
              mul_div_cancel₀ _ hd_pos.ne']
      have hcompl : μ.real {ω | ‖∑ i ∈ s, Z i ω‖ ≤ t}ᶜ ≤ δ :=
        (measureReal_mono hsub).trans (htail.trans hexp_le)
      rw [probReal_compl_eq_one_sub₀ hE_null] at hcompl
      linarith
    · refine hprob_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hsub : Subsingleton (Matrix m n ℝ) := by
        rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hne
        rcases hne with hm | hn
        · infer_instance
        · infer_instance
      have hzero : ∑ i ∈ s, Z i ω = 0 := Subsingleton.elim _ _
      simp [hzero, ht_nn]

private lemma ae_eq_zero_of_rect_variance_zero {s : Finset ι}
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {b : ℝ} (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    (hV₁_0 : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ 0)
    (hV₂_0 : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ 0) :
    ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω = 0 := by
  let W : ι → Ω → Matrix (m ⊕ n) (m ⊕ n) ℝ := fun i ω ↦ blockDilation (Z i ω)
  have hW_meas (i : ι) : AEMeasurable (W i) μ :=
    blockDilationCLM.continuous.measurable.comp_aemeasurable (hZ_meas i)
  have hW_symm (i : ι) (_ : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ isSymm_blockDilation_real (Z i ω)
  have hW_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ b := by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [W, l2_opNorm_blockDilation] using hω
  have hV_le : ∑ i ∈ s, ∫ ω, (W i ω) ^ 2 ∂μ ≤ (0 : Matrix (m ⊕ n) (m ⊕ n) ℝ) := by
    simpa only [fromBlocks_zero] using variance_blockDilation_le hZ_meas hZ_bdd hV₁_0 hV₂_0
  have hWsq_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ (W i ω) ^ 2) μ :=
    Integrable.of_bound ((hW_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
      filter_upwards [hW_bdd i hi] with ω hω
      exact (norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  let trCLM : Matrix (m ⊕ n) (m ⊕ n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
  have hneg_psd : (-(∑ i ∈ s, ∫ ω, (W i ω) ^ 2 ∂μ)).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp hV_le
  have htr_nonpos : (∑ i ∈ s, ∫ ω, (W i ω) ^ 2 ∂μ).trace ≤ 0 := by
    have hnn := posSemidef_trace_nonneg_rect hneg_psd
    rw [trace_neg] at hnn
    linarith
  have hsum_tr_le : ∑ i ∈ s, ∫ ω, ((W i ω) ^ 2).trace ∂μ ≤ 0 := by
    have htr_eq : (∑ i ∈ s, ∫ ω, (W i ω) ^ 2 ∂μ).trace =
        ∑ i ∈ s, ∫ ω, ((W i ω) ^ 2).trace ∂μ := by
      rw [trace_sum]
      exact sum_congr rfl fun i hi ↦ (trCLM.integral_comp_comm (hWsq_int i hi)).symm
    rwa [← htr_eq]
  have htr_ae_nn (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, 0 ≤ ((W i ω) ^ 2).trace := by
    filter_upwards [hW_symm i hi] with ω hω
    rw [isSymm_trace_sq_eq_sum_sq_rect hω]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm_zero : ∀ i ∈ s, ∫ ω, ((W i ω) ^ 2).trace ∂μ = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i hi ↦ integral_nonneg_of_ae (htr_ae_nn i hi)).mp
      (le_antisymm hsum_tr_le (sum_nonneg fun i hi ↦ integral_nonneg_of_ae (htr_ae_nn i hi)))
  intro i hi
  have hae_tr : ∀ᵐ ω ∂μ, ((W i ω) ^ 2).trace = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (htr_ae_nn i hi)
      (trCLM.integrable_comp (hWsq_int i hi))).mp (hterm_zero i hi)
  filter_upwards [hW_symm i hi, hae_tr] with ω hω htr
  rw [isSymm_trace_sq_eq_sum_sq_rect hω] at htr
  have hrow : ∀ j ∈ (univ : Finset (m ⊕ n)), ∑ k : m ⊕ n, (W i ω j k) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr
  ext j k
  have hent := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hrow (Sum.inl j) (mem_univ _)) (Sum.inr k) (mem_univ _)
  simpa [W] using sq_eq_zero_iff.mp hent

private lemma integral_l2_opNorm_le_of_blockDilation_mgf {Y : Ω → Matrix m n ℝ}
    (hYm : AEMeasurable Y μ) {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B)
    {b v : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (hcard2 : 2 ≤ Fintype.card m + Fintype.card n)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • blockDilation (Y ω)) - 1).trace ∂μ ≤
        (Fintype.card m + Fintype.card n : ℝ) *
          (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * v) - 1)) :
    ∫ ω, ‖Y ω‖ ∂μ ≤
      Real.sqrt (2 * v * Real.log (Fintype.card m + Fintype.card n)) +
        (1 / 3 : ℝ) * b * Real.log (Fintype.card m + Fintype.card n) := by
  have hm_or_hn : Nonempty (m ⊕ n) := Fintype.card_pos_iff.mp (by rw [Fintype.card_sum]; omega)
  set K : ℝ := (Fintype.card m + Fintype.card n : ℝ)
  set L : ℝ := Real.log K
  have hK_ge : (2 : ℝ) ≤ K := by
    have : (2 : ℝ) ≤ ((Fintype.card m + Fintype.card n : ℕ) : ℝ) := by exact_mod_cast hcard2
    simpa [K] using this
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set u : ℝ := Real.sqrt (v / (2 * L))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hv (by positivity))
  set θ : ℝ := 1 / (u + b / 3)
  have hden_pos : 0 < u + b / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos zero_lt_one hden_pos
  have hθb : θ * b < 3 := by
    rw [show θ * b = b / (u + b / 3) by simp [θ, div_eq_mul_inv, mul_comm], div_lt_iff₀ hden_pos]
    linarith
  have hYnorm_int : Integrable (fun ω ↦ ‖Y ω‖) μ :=
    Integrable.of_bound hYm.norm.aestronglyMeasurable B (by
      filter_upwards [hYb] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hω)
  have h_exp_int : Integrable (fun ω ↦ Real.exp (θ * ‖Y ω‖)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable (hYm.norm.const_mul θ)).aestronglyMeasurable
      (Real.exp (θ * B)) (by
        filter_upwards [hYb] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ_pos.le))
  have hjensen : Real.exp (θ * ∫ ω, ‖Y ω‖ ∂μ) ≤ ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μ := by
    simpa only [Function.comp_def, integral_const_mul] using convexOn_exp.map_integral_le
      Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ mem_univ _) (hYnorm_int.const_mul θ) h_exp_int
  have hW_meas : AEMeasurable (fun ω ↦ blockDilation (Y ω)) μ :=
    blockDilationCLM.continuous.measurable.comp_aemeasurable hYm
  have hW_symm : ∀ᵐ ω ∂μ, (blockDilation (Y ω)).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ isSymm_blockDilation_real (Y ω)
  have hW_bdd : ∀ᵐ ω ∂μ, ‖blockDilation (Y ω)‖ ≤ B := by
    filter_upwards [hYb] with ω hω; simpa only [l2_opNorm_blockDilation] using hω
  have htr_int : Integrable (fun ω ↦ (exp (θ • blockDilation (Y ω)) - 1).trace) μ :=
    integrable_trace_exp_smul_sub_one_rect hW_meas hW_symm hW_bdd hθ_pos.le
  have hsum_int : Integrable (fun ω ↦
      (exp (θ • blockDilation (Y ω)) - 1).trace + K) μ :=
    htr_int.add (integrable_const _)
  have hae_exp : ∀ᵐ ω ∂μ, Real.exp (θ * ‖Y ω‖) ≤
      (exp (θ • blockDilation (Y ω)) - 1).trace + K := Filter.Eventually.of_forall fun ω ↦ by
    have htr := exp_mul_l2_opNorm_le_trace_exp_blockDilation (Y ω) θ
    rw [trace_sub, trace_one, Fintype.card_sum, Nat.cast_add]
    change Real.exp (θ * ‖Y ω‖) ≤ (exp (θ • blockDilation (Y ω))).trace - K + K
    linarith
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  have hbound : ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μ ≤ K * Real.exp (g * v) := by
    calc ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μ
        ≤ ∫ ω, ((exp (θ • blockDilation (Y ω)) - 1).trace + K) ∂μ :=
          integral_mono_ae h_exp_int hsum_int hae_exp
      _ = (∫ ω, (exp (θ • blockDilation (Y ω)) - 1).trace ∂μ) + K := by
          rw [integral_add htr_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ K * (Real.exp (g * v) - 1) + K := by linarith [hmgf θ hθ_pos.le hθb]
      _ = K * Real.exp (g * v) := by ring
  have hexp_L : Real.exp L = K := Real.exp_log hK_pos
  have hlin_exp : θ * ∫ ω, ‖Y ω‖ ∂μ ≤ L + g * v := by
    rw [← Real.exp_le_exp, Real.exp_add, hexp_L]
    exact hjensen.trans hbound
  have h1sub : 1 - θ * b / 3 = θ * u := by
    simp only [θ]; field_simp [hden_pos.ne']; ring
  have hv_eq : v = 2 * L * u ^ 2 := by
    rw [show u ^ 2 = v / (2 * L) from Real.sq_sqrt (div_nonneg hv.le (by positivity))]
    field_simp [hL_pos.ne']
  have hgv : g * v = θ * u * L := by
    dsimp only [g]; rw [h1sub, hv_eq]; field_simp [hθ_pos.ne', hu_pos.ne']
  rw [hgv] at hlin_exp
  have hdiv_le : ∫ ω, ‖Y ω‖ ∂μ ≤ 2 * u * L + (1 / 3 : ℝ) * b * L := by
    have hle := (le_div_iff₀' hθ_pos).mpr hlin_exp
    refine hle.trans_eq ?_
    rw [show (L + θ * u * L) / θ = (u + b / 3) * L + u * L by
      simp only [θ]; field_simp [hden_pos.ne']]
    ring
  have hsqrt : 2 * u * L = Real.sqrt (2 * v * L) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hv_eq]
    ring
  rwa [hsqrt] at hdiv_le

/-- **Tropp's rectangular Matrix Bernstein expectation inequality** (Tropp 2015 Eq. (6.1.3)):
for independent centered bounded rectangular random matrices `Z i : Ω → Matrix m n ℝ` (`i ∈ s`)
with `‖Z i ω‖ ≤ b` a.e., `∑ i ∈ s, ∫ Z_i Z_iᵀ ≤ V₁`, and `∑ i ∈ s, ∫ Z_iᵀ Z_i ≤ V₂`,
`∫ ω, ‖∑ i ∈ s, Z i ω‖ ∂μ ≤ √(2 * max ‖V₁‖ ‖V₂‖ * log (card m + card n))`
`+ (1/3) * b * log (card m + card n)`, with `log (card m + card n)` rather than
`log (2 * (card m + card n))`. -/
theorem integral_l2_opNorm_sum_rectangular_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂) :
    ∫ ω, ‖∑ i ∈ s, Z i ω‖ ∂μ ≤
      Real.sqrt (2 * max ‖V₁‖ ‖V₂‖ * Real.log (Fintype.card m + Fintype.card n)) +
        (1 / 3 : ℝ) * b * Real.log (Fintype.card m + Fintype.card n) := by
  by_cases hmn : Nonempty m ∧ Nonempty n
  · obtain ⟨hm, hn⟩ := hmn
    have hcard2 : 2 ≤ Fintype.card m + Fintype.card n := by
      have hm1 : 1 ≤ Fintype.card m := Fintype.card_pos
      have hn1 : 1 ≤ Fintype.card n := Fintype.card_pos
      omega
    have hlog_nn : 0 ≤ Real.log (Fintype.card m + Fintype.card n) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card m + Fintype.card n))
    by_cases hv0 : max ‖V₁‖ ‖V₂‖ = 0
    · have hV₁_0 : V₁ = 0 := norm_eq_zero.mp (le_antisymm (hv0 ▸ le_max_left _ _) (norm_nonneg _))
      have hV₂_0 : V₂ = 0 := norm_eq_zero.mp (le_antisymm (hv0 ▸ le_max_right _ _) (norm_nonneg _))
      subst hV₁_0; subst hV₂_0
      have hZ0 := ae_eq_zero_of_rect_variance_zero hZ_meas hZ_bdd hV₁_le hV₂_le
      have hsum0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := by
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ0] with ω hω
        exact sum_eq_zero hω
      have hlhs0 : ∫ ω, ‖∑ i ∈ s, Z i ω‖ ∂μ = 0 := by
        rw [integral_congr_ae (by filter_upwards [hsum0] with ω hω; rw [hω, norm_zero]),
          integral_zero]
      rw [hlhs0, hv0, mul_zero, zero_mul, Real.sqrt_zero, zero_add]
      exact mul_nonneg (mul_nonneg (by norm_num) hb) hlog_nn
    · have hv_pos : 0 < max ‖V₁‖ ‖V₂‖ :=
        lt_of_le_of_ne (le_max_of_le_left (norm_nonneg _)) (Ne.symm hv0)
      let W : ι → Ω → Matrix (m ⊕ n) (m ⊕ n) ℝ := fun i ω ↦ blockDilation (Z i ω)
      have hW_ind : iIndepFun W μ :=
        hZ_ind.comp (fun _ ↦ blockDilation) (fun _ ↦ blockDilationCLM.continuous.measurable)
      have hW_meas (i : ι) : AEMeasurable (W i) μ :=
        blockDilationCLM.continuous.measurable.comp_aemeasurable (hZ_meas i)
      have hW_symm (i : ι) (_ : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsSymm :=
        Filter.Eventually.of_forall fun ω ↦ isSymm_blockDilation_real (Z i ω)
      have hW_mean (i : ι) (hi : i ∈ s) : ∫ ω, W i ω ∂μ = 0 := by
        have hZint : Integrable (Z i) μ := Integrable.of_bound (hZ_meas i).aestronglyMeasurable b
          (hZ_bdd i hi)
        have heq : W i = fun ω ↦ blockDilationCLM (Z i ω) := rfl
        rw [heq, blockDilationCLM.integral_comp_comm hZint, hZ_mean i hi, map_zero]
      have hW_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ b := by
        filter_upwards [hZ_bdd i hi] with ω hω
        simpa only [W, l2_opNorm_blockDilation] using hω
      have hV_le := variance_blockDilation_le hZ_meas hZ_bdd hV₁_le hV₂_le
      have hV_psd : (fromBlocks V₁ 0 0 V₂).PosSemidef := by
        have hS_psd := posSemidef_sum_integral_sq s (fun i _ ↦ hW_meas i) hW_symm hW_bdd
        have hsum := hS_psd.add (Matrix.le_iff.mp hV_le)
        rw [add_sub_cancel] at hsum
        exact hsum
      have hB_ae : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
        exact (norm_sum_le _ _).trans ((sum_le_sum fun i hi ↦ hω i hi).trans_eq (by simp))
      refine integral_l2_opNorm_le_of_blockDilation_mgf
        (aemeasurable_finsetSum_rect hZ_meas s) hB_ae hb hv_pos hcard2 fun θ hθ hθb ↦ ?_
      have hmgf_intr := integral_trace_exp_sum_sub_one_le_intrinsicDim hW_ind hW_meas hW_symm
        hW_mean hW_bdd hV_psd hV_le hθ hθb
      have hbd_sum (ω : Ω) : blockDilation (∑ i ∈ s, Z i ω) = ∑ i ∈ s, W i ω :=
        map_sum (blockDilationCLM (m := m) (n := n)) (fun i ↦ Z i ω) s
      simp_rw [hbd_sum]
      refine hmgf_intr.trans ?_
      rw [l2_opNorm_fromBlocks_diag]
      have hg_nn : 0 ≤ (θ ^ 2 / (2 * (1 - θ * b / 3))) * max ‖V₁‖ ‖V₂‖ :=
        mul_nonneg (div_nonneg (sq_nonneg θ) (by linarith)) (le_max_of_le_left (norm_nonneg _))
      have hexp_nn : 0 ≤ Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * max ‖V₁‖ ‖V₂‖) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp hg_nn)
      have hdim := hV_psd.intrinsicDim_le_card
      rw [Fintype.card_sum, Nat.cast_add] at hdim
      exact mul_le_mul_of_nonneg_right hdim hexp_nn
  · have h_empty : IsEmpty m ∨ IsEmpty n := by
      rw [not_and_or] at hmn
      exact hmn.imp not_nonempty_iff.mp not_nonempty_iff.mp
    have h0 (ω : Ω) : ∑ i ∈ s, Z i ω = 0 := by
      rcases h_empty with hm | hn <;> exact Subsingleton.elim _ _
    simp only [h0, norm_zero, integral_zero]
    have hlog_nn : 0 ≤ Real.log (Fintype.card m + Fintype.card n) := by
      rcases Nat.eq_zero_or_pos (Fintype.card m + Fintype.card n) with hc0 | hcp
      · simp [show Fintype.card m = 0 by omega, show Fintype.card n = 0 by omega]
      · exact Real.log_nonneg (by exact_mod_cast hcp)
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hb) hlog_nn)

/-- Norm-upper-bound form of `Matrix.integral_l2_opNorm_sum_rectangular_le` taking any scalar
`v ≥ max ‖V₁‖ ‖V₂‖`. -/
theorem integral_l2_opNorm_sum_rectangular_le_of_norm_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂)
    {v : ℝ} (hv₁ : ‖V₁‖ ≤ v) (hv₂ : ‖V₂‖ ≤ v) :
    ∫ ω, ‖∑ i ∈ s, Z i ω‖ ∂μ ≤
      Real.sqrt (2 * v * Real.log (Fintype.card m + Fintype.card n)) +
        (1 / 3 : ℝ) * b * Real.log (Fintype.card m + Fintype.card n) := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card m + Fintype.card n) := by
    rcases Nat.eq_zero_or_pos (Fintype.card m + Fintype.card n) with hc0 | hcp
    · simp [show Fintype.card m = 0 by omega, show Fintype.card n = 0 by omega]
    · exact Real.log_nonneg (by exact_mod_cast hcp)
  refine (integral_l2_opNorm_sum_rectangular_le hZ_ind hZ_meas hb hZ_mean hZ_bdd
    hV₁_le hV₂_le).trans ?_
  have hmax : max ‖V₁‖ ‖V₂‖ ≤ v := max_le hv₁ hv₂
  gcongr

private lemma setIntegral_Ioi_t_mul_exp_neg_sq {K v t₀ : ℝ} (hK : 0 ≤ K) (hv : 0 < v)
    (ht₀ : 0 ≤ t₀) :
    ∫ t in Ioi t₀, K * t * Real.exp (-(t ^ 2) / (4 * v)) =
      2 * K * v * Real.exp (-(t₀ ^ 2) / (4 * v)) := by
  let g : ℝ → ℝ := fun t ↦ -2 * K * v * Real.exp (-(t ^ 2) / (4 * v))
  have hderiv : ∀ t ∈ Ioi t₀,
      HasDerivAt g (K * t * Real.exp (-(t ^ 2) / (4 * v))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (4 * v)) (-(2 * t) / (4 * v)) t := by
      simpa using ((hasDerivAt_pow 2 t).neg.div_const (4 * v))
    convert (hlin.exp.const_mul (-2 * K * v)) using 1
    field_simp [hv.ne']
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2 / (4 * v)) atTop atTop :=
      (tendsto_pow_atTop (by decide)).atTop_div_const (by positivity)
    have hpow : Tendsto (fun t : ℝ ↦ -(t ^ 2) / (4 * v)) atTop atBot := by
      have hneg := tendsto_neg_atTop_atBot.comp ht2
      refine hneg.congr fun t ↦ ?_
      dsimp only [Function.comp_def]
      ring
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2) / (4 * v))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hpow
    simpa [g] using hexp.const_mul (-2 * K * v)
  have hnonneg : ∀ t ∈ Ioi t₀, 0 ≤ K * t * Real.exp (-(t ^ 2) / (4 * v)) := fun t ht ↦ by
    have htp : 0 ≤ t := ht₀.trans ht.le
    positivity
  have hcont : ContinuousWithinAt g (Ici t₀) t₀ := (by fun_prop : Continuous g).continuousWithinAt
  simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend

private lemma setIntegral_Ioi_t_mul_exp_neg_lin {K b t₀ : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (ht₀ : 0 ≤ t₀) :
    ∫ t in Ioi t₀, K * t * Real.exp (-3 * t / (4 * b)) =
      K * (4 * b * t₀ / 3 + 16 * b ^ 2 / 9) * Real.exp (-3 * t₀ / (4 * b)) := by
  let α : ℝ := 3 / (4 * b)
  have hα : 0 < α := by positivity
  let g : ℝ → ℝ := fun t ↦ -K * (t / α + 1 / α ^ 2) * Real.exp (-α * t)
  have hderiv : ∀ t ∈ Ioi t₀,
      HasDerivAt g (K * t * Real.exp (-3 * t / (4 * b))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -K * (x / α + 1 / α ^ 2)) (-K * (1 / α)) t := by
      convert (((hasDerivAt_id t).div_const α).add_const (1 / α ^ 2)).const_mul (-K) using 1
      rfl
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
    convert h1.mul h2 using 1
    rw [show -α * t = -3 * t / (4 * b) by simp only [α]; ring]
    field_simp [hα.ne']
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have hmul_atTop : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
      tendsto_id.const_mul_atTop hα
    have h1 : Tendsto (fun t : ℝ ↦ (α * t) * Real.exp (-(α * t))) atTop (𝓝 0) := by
      simpa [Function.comp_def, pow_one] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul_atTop
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul_atTop)
    have hcomb : Tendsto (fun t : ℝ ↦
        (-K / α ^ 2) * ((α * t) * Real.exp (-(α * t))) +
          (-K / α ^ 2) * Real.exp (-(α * t))) atTop (𝓝 0) := by
      simpa using (h1.const_mul (-K / α ^ 2)).add (h2.const_mul (-K / α ^ 2))
    refine hcomb.congr fun t ↦ ?_
    simp only [g, neg_mul]
    field_simp [hα.ne']
    ring
  have hnonneg : ∀ t ∈ Ioi t₀, 0 ≤ K * t * Real.exp (-3 * t / (4 * b)) := fun t ht ↦ by
    have htp : 0 ≤ t := ht₀.trans ht.le
    positivity
  have hcont : ContinuousWithinAt g (Ici t₀) t₀ := (by fun_prop : Continuous g).continuousWithinAt
  refine (integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend).trans ?_
  simp only [g, α]
  rw [show -(3 / (4 * b)) * t₀ = -3 * t₀ / (4 * b) by ring]
  field_simp [hb.ne']
  ring

private lemma lintegral_ofReal_tail_sq_bound {K v b : ℝ} (hK : 1 ≤ K) (hv : 0 < v) (hb : 0 < b) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))) ≤
      ENNReal.ofReal (2 * v * (Real.log K + 1) +
        (8 / 9 : ℝ) * b ^ 2 * (Real.log K ^ 2 + 2 * Real.log K + 2)) := by
  have hK_pos : 0 < K := by linarith
  have hL_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  set L : ℝ := Real.log K
  set t₁ : ℝ := Real.sqrt (4 * v * L)
  set t₂ : ℝ := (4 / 3 : ℝ) * b * L
  set f1 : ℝ → ℝ := fun t ↦ if t ≤ t₁ then t else K * t * Real.exp (-(t ^ 2) / (4 * v))
  set f2 : ℝ → ℝ := fun t ↦ if t ≤ t₂ then t else K * t * Real.exp (-3 * t / (4 * b))
  have hf1_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f1 t := by
    dsimp only [f1]; split_ifs <;> positivity
  have hf2_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f2 t := by
    dsimp only [f2]; split_ifs <;> positivity
  have hptw : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))) ≤
        ENNReal.ofReal (f1 t) + ENNReal.ofReal (f2 t) := fun t ht ↦ by
    have ht_nn : 0 ≤ t := ht.le
    rw [← ENNReal.ofReal_add (hf1_nn t ht_nn) (hf2_nn t ht_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hcmp : b * t / 3 ≤ v
    · have hexp_le : K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)) ≤
          K * Real.exp (-(t ^ 2) / (4 * v)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK_pos.le
        have hd_pos : 0 < v + b * t / 3 := by positivity
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hd_pos]
        nlinarith [sq_nonneg t]
      have hf1_bound : t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))) ≤ f1 t := by
        dsimp only [f1]
        split_ifs
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ht_nn).trans_eq (mul_one t)
        · calc t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))
              ≤ t * (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) ht_nn
            _ ≤ t * (K * Real.exp (-(t ^ 2) / (4 * v))) :=
                  mul_le_mul_of_nonneg_left hexp_le ht_nn
            _ = K * t * Real.exp (-(t ^ 2) / (4 * v)) := by ring
      exact hf1_bound.trans (le_add_of_nonneg_right (hf2_nn t ht_nn))
    · push Not at hcmp
      have hexp_le : K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)) ≤
          K * Real.exp (-3 * t / (4 * b)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK_pos.le
        have hd_pos : 0 < v + b * t / 3 := by positivity
        rw [neg_div, show -3 * t / (4 * b) = -(3 * t) / (4 * b) from by ring, neg_div,
          neg_le_neg_iff, div_le_div_iff₀ (by positivity) hd_pos]
        nlinarith [ht_nn]
      have hf2_bound : t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))) ≤ f2 t := by
        dsimp only [f2]
        split_ifs
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ht_nn).trans_eq (mul_one t)
        · calc t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))
              ≤ t * (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) ht_nn
            _ ≤ t * (K * Real.exp (-3 * t / (4 * b))) :=
                  mul_le_mul_of_nonneg_left hexp_le ht_nn
            _ = K * t * Real.exp (-3 * t / (4 * b)) := by ring
      exact hf2_bound.trans (le_add_of_nonneg_left (hf1_nn t ht_nn))
  have ht₁_nn : 0 ≤ t₁ := Real.sqrt_nonneg _
  have ht₂_nn : 0 ≤ t₂ := by positivity
  have hI1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f1 t) ≤
      ENNReal.ofReal (2 * v * (L + 1)) := by
    have hspl : Ioi (0 : ℝ) = Ioc 0 t₁ ∪ Ioi t₁ := (Ioc_union_Ioi_eq_Ioi ht₁_nn).symm
    have hf1_eq1 : Set.EqOn (fun t ↦ ENNReal.ofReal (f1 t)) (fun t ↦ ENNReal.ofReal t)
        (Ioc 0 t₁) := fun t ht ↦ by simp [f1, ht.2]
    have hf1_eq2 : Set.EqOn (fun t ↦ ENNReal.ofReal (f1 t))
        (fun t ↦ ENNReal.ofReal (K * t * Real.exp (-(t ^ 2) / (4 * v)))) (Ioi t₁) :=
      fun t ht ↦ by simp [f1, not_le.mpr ht]
    rw [hspl, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have ha : ∫⁻ t in Ioc 0 t₁, ENNReal.ofReal (f1 t) = ENNReal.ofReal (t₁ ^ 2 / 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hf1_eq1]
      have hint : IntegrableOn (fun t : ℝ ↦ t) (Ioc 0 t₁) :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ht.1.le),
        ← intervalIntegral.integral_of_le ht₁_nn, integral_id]
      ring_nf
    have hb_int : ∫⁻ t in Ioi t₁, ENNReal.ofReal (f1 t) =
        ENNReal.ofReal (2 * K * v * Real.exp (-(t₁ ^ 2) / (4 * v))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hf1_eq2]
      have h_val := setIntegral_Ioi_t_mul_exp_neg_sq hK_pos.le hv ht₁_nn
      let g : ℝ → ℝ := fun t ↦ -2 * K * v * Real.exp (-(t ^ 2) / (4 * v))
      have hderiv : ∀ t ∈ Ioi t₁,
          HasDerivAt g (K * t * Real.exp (-(t ^ 2) / (4 * v))) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (4 * v)) (-(2 * t) / (4 * v)) t := by
          simpa using ((hasDerivAt_pow 2 t).neg.div_const (4 * v))
        convert (hlin.exp.const_mul (-2 * K * v)) using 1
        field_simp [hv.ne']; ring
      have htend : Tendsto g atTop (𝓝 0) := by
        have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2 / (4 * v)) atTop atTop :=
          (tendsto_pow_atTop (by decide)).atTop_div_const (by positivity)
        have hpow : Tendsto (fun t : ℝ ↦ -(t ^ 2) / (4 * v)) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp ht2).congr fun t ↦ by
            dsimp only [Function.comp_def]; ring
        simpa [g] using (Real.tendsto_exp_atBot.comp hpow).const_mul (-2 * K * v)
      have hint : IntegrableOn (fun t ↦ K * t * Real.exp (-(t ^ 2) / (4 * v))) (Ioi t₁) :=
        integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
          hderiv (fun t ht ↦ by have : 0 ≤ t := ht₁_nn.trans ht.le; positivity) htend
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ by have : 0 ≤ t := ht₁_nn.trans ht.le; positivity), h_val]
    rw [ha, hb_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht₁_sq : t₁ ^ 2 = 4 * v * L := Real.sq_sqrt (by positivity)
    rw [ht₁_sq, show -(4 * v * L) / (4 * v) = -L by field_simp [hv.ne'],
      Real.exp_neg, Real.exp_log hK_pos]
    have hK_mul : 2 * K * v * K⁻¹ = 2 * v := by field_simp [hK_pos.ne']
    rw [hK_mul]
    linarith
  have hI2 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f2 t) ≤
      ENNReal.ofReal ((8 / 9 : ℝ) * b ^ 2 * (L ^ 2 + 2 * L + 2)) := by
    have hspl : Ioi (0 : ℝ) = Ioc 0 t₂ ∪ Ioi t₂ := (Ioc_union_Ioi_eq_Ioi ht₂_nn).symm
    have hf2_eq1 : Set.EqOn (fun t ↦ ENNReal.ofReal (f2 t)) (fun t ↦ ENNReal.ofReal t)
        (Ioc 0 t₂) := fun t ht ↦ by simp [f2, ht.2]
    have hf2_eq2 : Set.EqOn (fun t ↦ ENNReal.ofReal (f2 t))
        (fun t ↦ ENNReal.ofReal (K * t * Real.exp (-3 * t / (4 * b)))) (Ioi t₂) :=
      fun t ht ↦ by simp [f2, not_le.mpr ht]
    rw [hspl, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have ha : ∫⁻ t in Ioc 0 t₂, ENNReal.ofReal (f2 t) = ENNReal.ofReal (t₂ ^ 2 / 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hf2_eq1]
      have hint : IntegrableOn (fun t : ℝ ↦ t) (Ioc 0 t₂) :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ht.1.le),
        ← intervalIntegral.integral_of_le ht₂_nn, integral_id]
      ring_nf
    have hb_int : ∫⁻ t in Ioi t₂, ENNReal.ofReal (f2 t) =
        ENNReal.ofReal (K * (4 * b * t₂ / 3 + 16 * b ^ 2 / 9) *
          Real.exp (-3 * t₂ / (4 * b))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hf2_eq2]
      have h_val := setIntegral_Ioi_t_mul_exp_neg_lin hK_pos.le hb ht₂_nn
      let α : ℝ := 3 / (4 * b)
      let g : ℝ → ℝ := fun t ↦ -K * (t / α + 1 / α ^ 2) * Real.exp (-α * t)
      have hα : 0 < α := by positivity
      have hderiv : ∀ t ∈ Ioi t₂,
          HasDerivAt g (K * t * Real.exp (-3 * t / (4 * b))) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -K * (x / α + 1 / α ^ 2)) (-K * (1 / α)) t := by
          convert (((hasDerivAt_id t).div_const α).add_const (1 / α ^ 2)).const_mul (-K) using 1
          rfl
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
        convert h1.mul h2 using 1
        rw [show -α * t = -3 * t / (4 * b) by simp only [α]; ring]
        field_simp [hα.ne']; ring
      have htend : Tendsto g atTop (𝓝 0) := by
        have hmul_atTop : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
          tendsto_id.const_mul_atTop hα
        have h1 : Tendsto (fun t : ℝ ↦ (α * t) * Real.exp (-(α * t))) atTop (𝓝 0) := by
          simpa [Function.comp_def, pow_one] using
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul_atTop
        have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul_atTop)
        have hcomb : Tendsto (fun t : ℝ ↦
            (-K / α ^ 2) * ((α * t) * Real.exp (-(α * t))) +
              (-K / α ^ 2) * Real.exp (-(α * t))) atTop (𝓝 0) := by
          simpa using (h1.const_mul (-K / α ^ 2)).add (h2.const_mul (-K / α ^ 2))
        refine hcomb.congr fun t ↦ ?_
        simp only [g, neg_mul]; field_simp [hα.ne']; ring
      have hint : IntegrableOn (fun t ↦ K * t * Real.exp (-3 * t / (4 * b))) (Ioi t₂) :=
        integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
          hderiv (fun t ht ↦ by have : 0 ≤ t := ht₂_nn.trans ht.le; positivity) htend
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ by have : 0 ≤ t := ht₂_nn.trans ht.le; positivity), h_val]
    rw [ha, hb_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -3 * t₂ / (4 * b) = -L by simp only [t₂]; field_simp [hb.ne'],
      Real.exp_neg, Real.exp_log hK_pos]
    have hK_mul : K * (4 * b * t₂ / 3 + 16 * b ^ 2 / 9) * K⁻¹ =
        4 * b * t₂ / 3 + 16 * b ^ 2 / 9 := by
      field_simp [hK_pos.ne']
    rw [hK_mul]
    simp only [t₂]
    linarith [mul_nonneg (sq_nonneg b) (sq_nonneg L)]
  have hf1_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (f1 t) :=
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id
      (by fun_prop)).ennreal_ofReal
  calc ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))))
      ≤ ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (f1 t) + ENNReal.ofReal (f2 t)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hptw)
    _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f1 t)) +
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f2 t) :=
        lintegral_add_left' hf1_meas.aemeasurable _
    _ ≤ ENNReal.ofReal (2 * v * (L + 1)) +
          ENNReal.ofReal ((8 / 9 : ℝ) * b ^ 2 * (L ^ 2 + 2 * L + 2)) := add_le_add hI1 hI2
    _ = ENNReal.ofReal (2 * v * (L + 1) + (8 / 9 : ℝ) * b ^ 2 * (L ^ 2 + 2 * L + 2)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- **Rectangular Matrix Bernstein second-moment bound** (layer-cake tail integration): under the
hypotheses of `Matrix.matrix_bernstein_rectangular_norm` and `2 ≤ card m + card n` (putting
`L = log (card m + card n)`),
`∫ ω, ‖∑ i ∈ s, Z i ω‖ ^ 2 ∂μ ≤ 4 * max ‖V₁‖ ‖V₂‖ * (L + 1) +`
`(16 / 9) * b ^ 2 * (L ^ 2 + 2 * L + 2)`. -/
theorem integral_l2_opNorm_sq_sum_rectangular_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂)
    (hcard2 : 2 ≤ Fintype.card m + Fintype.card n) :
    ∫ ω, ‖∑ i ∈ s, Z i ω‖ ^ 2 ∂μ ≤
      4 * max ‖V₁‖ ‖V₂‖ * (Real.log (Fintype.card m + Fintype.card n) + 1) +
        (16 / 9 : ℝ) * b ^ 2 *
          (Real.log (Fintype.card m + Fintype.card n) ^ 2 +
            2 * Real.log (Fintype.card m + Fintype.card n) + 2) := by
  set K : ℝ := (Fintype.card m + Fintype.card n : ℝ)
  set v : ℝ := max ‖V₁‖ ‖V₂‖
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ ((Fintype.card m + Fintype.card n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Fintype.card m + Fintype.card n)
    simpa [K] using this
  have hL_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hv0 : 0 ≤ v := le_max_of_le_left (norm_nonneg _)
  by_cases hmn_both : Nonempty m ∧ Nonempty n
  · obtain ⟨_, _⟩ := hmn_both
    by_cases hv_zero : v = 0
    · have hV₁_0 : V₁ = 0 :=
        norm_eq_zero.mp (le_antisymm (hv_zero ▸ le_max_left _ _) (norm_nonneg _))
      have hV₂_0 : V₂ = 0 :=
        norm_eq_zero.mp (le_antisymm (hv_zero ▸ le_max_right _ _) (norm_nonneg _))
      subst hV₁_0; subst hV₂_0
      have hZ0 := ae_eq_zero_of_rect_variance_zero hZ_meas hZ_bdd hV₁_le hV₂_le
      have hsum0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := by
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ0] with ω hω
        exact sum_eq_zero hω
      have hlhs0 : ∫ ω, ‖∑ i ∈ s, Z i ω‖ ^ 2 ∂μ = 0 := by
        rw [integral_congr_ae (by
          filter_upwards [hsum0] with ω hω
          rw [hω, norm_zero, zero_pow two_ne_zero]), integral_zero]
      rw [hlhs0]
      positivity
    · by_cases hb_zero : b = 0
      · subst hb_zero
        have hZ0 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω = 0 := fun i hi ↦ by
          filter_upwards [hZ_bdd i hi] with ω hω
          exact norm_le_zero_iff.mp hω
        have hsum0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := by
          filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ0] with ω hω
          exact sum_eq_zero hω
        have hlhs0 : ∫ ω, ‖∑ i ∈ s, Z i ω‖ ^ 2 ∂μ = 0 := by
          rw [integral_congr_ae (by
            filter_upwards [hsum0] with ω hω
            rw [hω, norm_zero, zero_pow two_ne_zero]), integral_zero]
        rw [hlhs0]
        positivity
      · have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_zero)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_zero)
        have hm_or_hn : Nonempty (m ⊕ n) :=
          Fintype.card_pos_iff.mp (by rw [Fintype.card_sum]; omega)
        let Y : Ω → Matrix m n ℝ := fun ω ↦ ∑ i ∈ s, Z i ω
        have hYm : AEMeasurable Y μ := aemeasurable_finsetSum_rect hZ_meas s
        have hYnorm_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
          Integrable.of_bound (hYm.norm.pow_const 2).aestronglyMeasurable
            (((s.card : ℝ) * b) ^ 2) (by
              filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
              have hB : ‖Y ω‖ ≤ (s.card : ℝ) * b :=
                (norm_sum_le _ _).trans ((sum_le_sum fun i hi ↦ hω i hi).trans_eq (by simp))
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) hB 2)
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
            hYnorm_sq_int.aestronglyMeasurable]
        have hlc : ∫⁻ ω, ENNReal.ofReal (‖Y ω‖ ^ 2) ∂μ =
            ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ ‖Y ω‖} * ENNReal.ofReal t := by
          have hpow := lintegral_rpow_eq_lintegral_meas_le_mul (μ := μ) (f := fun ω ↦ ‖Y ω‖)
            (ae_of_all _ fun ω ↦ norm_nonneg _) hYm.norm (by norm_num : (0 : ℝ) < 2)
          simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hpow
        have htail_le : ∀ t ∈ Ioi (0 : ℝ),
            μ {ω | t ≤ ‖Y ω‖} * ENNReal.ofReal t ≤
              ENNReal.ofReal (t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))) :=
          fun t ht ↦ by
            have hprob : (μ {ω | t ≤ ‖Y ω‖}).toReal ≤
                min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))) := by
              refine le_min (measureReal_le_one) ?_
              exact matrix_bernstein_rectangular_norm hZ_ind hZ_meas hb hZ_mean hZ_bdd
                hV₁_le hV₂_le ht.le
            have hmeas_lt_top : μ {ω | t ≤ ‖Y ω‖} ≠ ⊤ := measure_ne_top μ _
            calc μ {ω | t ≤ ‖Y ω‖} * ENNReal.ofReal t
                = ENNReal.ofReal (μ {ω | t ≤ ‖Y ω‖}).toReal * ENNReal.ofReal t := by
                    rw [ENNReal.ofReal_toReal hmeas_lt_top]
              _ ≤ ENNReal.ofReal (min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))) *
                    ENNReal.ofReal t := by gcongr
              _ = ENNReal.ofReal (t * min 1 (K * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)))) := by
                    rw [mul_comm, ← ENNReal.ofReal_mul ht.le]
        have hint_bnd := lintegral_ofReal_tail_sq_bound hK1 hv_pos hb_pos
        have hlin_le : ∫⁻ ω, ENNReal.ofReal (‖Y ω‖ ^ 2) ∂μ ≤
            ENNReal.ofReal (2 * (2 * v * (Real.log K + 1) +
              (8 / 9 : ℝ) * b ^ 2 * (Real.log K ^ 2 + 2 * Real.log K + 2))) := by
          rw [hlc, ENNReal.ofReal_mul (by norm_num)]
          exact mul_le_mul_of_nonneg_left ((setLIntegral_mono_ae' measurableSet_Ioi
            (ae_of_all _ htail_le)).trans hint_bnd) (by positivity)
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq ?_
        rw [ENNReal.toReal_ofReal (by positivity)]
        ring
  · have h_empty : IsEmpty m ∨ IsEmpty n := by
      rw [not_and_or] at hmn_both
      exact hmn_both.imp not_nonempty_iff.mp not_nonempty_iff.mp
    have h0 (ω : Ω) : ∑ i ∈ s, Z i ω = 0 := by
      rcases h_empty with hm | hn <;> exact Subsingleton.elim _ _
    simp only [h0, norm_zero, zero_pow two_ne_zero, integral_zero]
    positivity

end RectangularConcentration

/-! ### 3. Concrete Positive and Degenerate Witnesses -/

section Witnesses

/-- Positive `Fin 2 × Fin 1` asymmetric rectangular Rademacher witness: two independent
`2 × 1` columns `± ![3/5, 4/5]` (`‖Z_i‖ = 1`, `V₁ = 2 (v₀ v₀ᵀ)`, `V₂ = 2 I₁`, `max ‖V₁‖ ‖V₂‖ = 2`)
satisfy `∫ ‖Z₀ + Z₁‖ = 1 ≤ √(4 * log 3) + (1 / 3) * log 3`, demonstrating the `log (m + n)`
rectangular prefactor (`log 3` vs symmetric `log 6`). -/
private theorem rectangular_matrixBernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 2 → Fin 2)),
      let v₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![(4 / 5 : ℝ)]]
      let Z : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
        fun i ω ↦ if ω i = 0 then v₀ else -v₀
      let V₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (v₀ * v₀ᵀ)
      let V₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i : Fin 2, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        ∑ i : Fin 2, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁ ∧
        ∑ i : Fin 2, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂ ∧
        max ‖V₁‖ ‖V₂‖ = 2 ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = 1 ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ ≤
          Real.sqrt (2 * max ‖V₁‖ ‖V₂‖ * Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 1))) +
            (1 / 3 : ℝ) * 1 * Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 1)) := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
  have _ : IsProbabilityMeasure μ := inferInstance
  let v₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![(4 / 5 : ℝ)]]
  let X : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := ![v₀, -v₀]
  let Z : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun i ω ↦ if ω i = 0 then v₀ else -v₀
  have hZX (i : Fin 2) (ω : Fin 2 → Fin 2) : Z i ω = X (ω i) := by
    rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h <;> simp [Z, X, h]
  let σ : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun i f ↦ f i
  have hσ_ind : iIndepFun σ μ :=
    iIndepFun_pi (X := fun (_ : Fin 2) ↦ (id : Fin 2 → Fin 2)) (fun _ ↦ aemeasurable_id)
  have hσ_unif (i : Fin 2) : IsUniformFintype (σ i) μ := isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
      rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
      simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
  have hZ_ind : iIndepFun Z μ := by
    have hZ_eq : Z = fun i ω ↦ X (σ i ω) := funext fun i ↦ funext fun ω ↦ hZX i ω
    rw [hZ_eq]
    exact hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X)
  have hZ_meas (i : Fin 2) : AEMeasurable (Z i) μ :=
    (measurable_of_finite (Z i)).aemeasurable
  have hv₀_orth : v₀ᵀ * v₀ = 1 := by
    ext j k; fin_cases j; fin_cases k
    simp [v₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      have hcstar := (l2_opNorm_conjTranspose_mul_self v₀).symm
      rw [conjTranspose_eq_transpose_of_trivial, hv₀_orth,
        show ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 from by
          rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]] at hcstar
      rw [sq, ← hcstar]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v₀])
  have hZ_mean (i : Fin 2) : ∫ ω, Z i ω ∂μ = 0 := by
    simp_rw [hZX]
    change ∫ ω, X (σ i ω) ∂μ = 0
    rw [(hσ_unif i).integral_comp X, Fin.sum_univ_two]
    simp [X]
  have hZ_bdd (i : Fin 2) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h
      · simp [Z, h, hv₀_norm]
      · simp only [Z, h, Fin.isValue, one_ne_zero, ↓reduceIte, norm_neg, hv₀_norm, le_refl]
  let V₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (v₀ * v₀ᵀ)
  let V₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hV₁_le : ∑ i : Fin 2, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁ := by
    have h1 (i : Fin 2) : ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ = v₀ * v₀ᵀ := by
      have hsq (ω : Fin 2 → Fin 2) : Z i ω * (Z i ω)ᵀ = v₀ * v₀ᵀ := by
        rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h <;> simp [Z, h]
      simp_rw [hsq, integral_const, probReal_univ, one_smul]
    simp_rw [h1, Fin.sum_univ_two, ← two_smul ℝ]
    exact le_rfl
  have hV₂_le : ∑ i : Fin 2, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂ := by
    have h1 (i : Fin 2) : ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ = 1 := by
      have hsq (ω : Fin 2 → Fin 2) : (Z i ω)ᵀ * Z i ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h <;> simp [Z, h, hv₀_orth]
      simp_rw [hsq, integral_const, probReal_univ, one_smul]
    simp_rw [h1, Fin.sum_univ_two, ← two_smul ℝ]
    exact le_rfl
  have hmax : max ‖V₁‖ ‖V₂‖ = 2 := by
    have hn1 : ‖v₀ * v₀ᵀ‖ = 1 := by
      have hle : ‖v₀ * v₀ᵀ‖ ≤ 1 := by
        refine (l2_opNorm_mul v₀ v₀ᵀ).trans_eq ?_
        rw [show v₀ᵀ = v₀ᴴ from (conjTranspose_eq_transpose_of_trivial v₀).symm,
          l2_opNorm_conjTranspose, hv₀_norm, mul_one]
      have hge : 1 ≤ ‖v₀ * v₀ᵀ‖ := by
        have hidem : (v₀ * v₀ᵀ) ^ 2 = v₀ * v₀ᵀ := by
          calc (v₀ * v₀ᵀ) ^ 2 = v₀ * (v₀ᵀ * v₀) * v₀ᵀ := by simp only [sq, Matrix.mul_assoc]
            _ = v₀ * v₀ᵀ := by rw [hv₀_orth, Matrix.mul_one]
        have hsq : ‖v₀ * v₀ᵀ‖ ^ 2 = ‖v₀ * v₀ᵀ‖ := by
          have hsym : (v₀ * v₀ᵀ)ᴴ = v₀ * v₀ᵀ := by
            simp [conjTranspose_eq_transpose_of_trivial]
          calc ‖v₀ * v₀ᵀ‖ ^ 2
              = ‖(v₀ * v₀ᵀ)ᴴ * (v₀ * v₀ᵀ)‖ := by rw [l2_opNorm_conjTranspose_mul_self, sq]
            _ = ‖(v₀ * v₀ᵀ) ^ 2‖ := by rw [hsym, sq]
            _ = ‖v₀ * v₀ᵀ‖ := by rw [hidem]
        have heq1 : ‖v₀ * v₀ᵀ‖ ≠ 0 := by
          intro h0
          have h00 := norm_apply_le_l2_opNorm (v₀ * v₀ᵀ) 0 0
          rw [h0, norm_le_zero_iff] at h00
          simp [v₀, Matrix.mul_apply] at h00
        have heq : ‖v₀ * v₀ᵀ‖ = 1 := by
          have hmul : ‖v₀ * v₀ᵀ‖ * (‖v₀ * v₀ᵀ‖ - 1) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h0 | h1
          · exact absurd h0 heq1
          · linarith
        exact heq.ge
      exact le_antisymm hle hge
    have hV₁_norm : ‖V₁‖ = 2 := by simp [V₁, norm_smul, hn1]
    have hV₂_norm : ‖V₂‖ = 2 := by
      simp [V₂, norm_smul, show ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 from by
        rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]]
    rw [hV₁_norm, hV₂_norm, max_self]
  have hexp_eq : ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = 1 := by
    have hpi_unif : IsUniformFintype (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) μ :=
      IsUniformFintype.pi_of_iIndepFun hσ_ind hσ_unif
    have hid := hpi_unif.integral_comp (fun ω ↦ ‖∑ i : Fin 2, Z i ω‖)
    change ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = _ at hid
    rw [hid]
    let eProd : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by ext j; fin_cases j <;> rfl }
    rw [← Equiv.sum_comp eProd (fun ω ↦ ‖∑ i : Fin 2, Z i ω‖), Fintype.sum_prod_type]
    have h00 : ‖∑ i : Fin 2, Z i (eProd (0, 0))‖ = 2 := by
      rw [Fin.sum_univ_two]
      simp [Z, eProd, ← two_smul ℝ, norm_smul, hv₀_norm]
    have h01 : ‖∑ i : Fin 2, Z i (eProd (0, 1))‖ = 0 := by
      rw [Fin.sum_univ_two]; simp [Z, eProd]
    have h10 : ‖∑ i : Fin 2, Z i (eProd (1, 0))‖ = 0 := by
      rw [Fin.sum_univ_two]; simp [Z, eProd]
    have h11 : ‖∑ i : Fin 2, Z i (eProd (1, 1))‖ = 2 := by
      rw [Fin.sum_univ_two]
      have ha : Z 0 (eProd (1, 1)) = -v₀ := by simp [Z, eProd]
      have hb : Z 1 (eProd (1, 1)) = -v₀ := by simp [Z, eProd]
      have hneg2 : -v₀ + -v₀ = (-2 : ℝ) • v₀ := by
        rw [neg_smul, two_smul]; abel
      rw [ha, hb, hneg2, norm_smul, Real.norm_eq_abs, hv₀_norm]
      norm_num
    rw [Fin.sum_univ_two (f := fun x : Fin 2 ↦ ∑ y : Fin 2, ‖∑ i : Fin 2, Z i (eProd (x, y))‖),
      Fin.sum_univ_two (f := fun y : Fin 2 ↦ ‖∑ i : Fin 2, Z i (eProd (0, y))‖),
      Fin.sum_univ_two (f := fun y : Fin 2 ↦ ‖∑ i : Fin 2, Z i (eProd (1, y))‖),
      h00, h01, h10, h11]
    simp
    norm_num
  exact ⟨μ, inferInstance, hZ_ind, hZ_mean, hZ_bdd, hV₁_le, hV₂_le, hmax, hexp_eq,
    integral_l2_opNorm_sum_rectangular_le hZ_ind hZ_meas zero_le_one (fun i _ ↦ hZ_mean i)
      (fun i _ ↦ hZ_bdd i) hV₁_le hV₂_le⟩

/-- Degenerate zero-variance, zero-bound witness on `Fin 2 × Fin 1`: at `V₁ = 0`, `V₂ = 0`, and
`b = 0`, both sides of `Matrix.integral_l2_opNorm_sum_rectangular_le` vanish identically
(`0 = 0`). -/
private theorem rectangular_matrixBernstein_zero_witness :
    ∃ (μ : Measure (Fin 2)),
      let Z : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 0
      let V₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
      let V₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i : Fin 2, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
        ∑ i : Fin 2, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ ≤ V₁ ∧
        ∑ i : Fin 2, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ ≤ V₂ ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = 0 ∧
        Real.sqrt (2 * max ‖V₁‖ ‖V₂‖ * Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 1))) +
          (1 / 3 : ℝ) * 0 * Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 1)) = 0 ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ ≤
          Real.sqrt (2 * max ‖V₁‖ ‖V₂‖ * Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 1))) +
            (1 / 3 : ℝ) * 0 * Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 1)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have _ : IsProbabilityMeasure μ := hν.isProbabilityMeasure
  let Z : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 0
  have hZ_ind : iIndepFun Z μ := by
    rw [iIndepFun_iff]
    intro s f hf
    have hconst (i : Fin 2) (hi : i ∈ s) : f i = ∅ ∨ f i = univ := by
      obtain ⟨t, _, ht⟩ := hf i hi
      by_cases h0 : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∈ t
      · right; rw [← ht]; ext _; simp [Z, h0]
      · left; rw [← ht]; ext _; simp [Z, h0]
    by_cases hall : ∀ i ∈ s, f i = univ
    · have hinter : (⋂ i ∈ s, f i) = univ := by
        ext ω; simp only [mem_iInter, mem_univ, iff_true]
        exact fun i hi ↦ by rw [hall i hi]; trivial
      rw [hinter, measure_univ]
      exact (Finset.prod_eq_one fun i hi ↦ by rw [hall i hi, measure_univ]).symm
    · push Not at hall
      obtain ⟨i₀, hi₀, hne⟩ := hall
      have h0 : f i₀ = ∅ := (hconst i₀ hi₀).resolve_right hne
      have hinter : (⋂ i ∈ s, f i) = ∅ := by
        ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, by simp [h0]⟩
      rw [hinter, measure_empty, eq_comm]
      exact Finset.prod_eq_zero hi₀ (by simp [h0])
  exact ⟨μ, inferInstance, hZ_ind, fun _ ↦ integral_zero _ _,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp, by simp, by simp,
    by simp, by simp,
    integral_l2_opNorm_sum_rectangular_le hZ_ind (fun _ ↦ aemeasurable_const) le_rfl
      (fun _ _ ↦ integral_zero _ _) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Z])
      (by simp [Z]) (by simp [Z])⟩

end Witnesses

end Matrix
