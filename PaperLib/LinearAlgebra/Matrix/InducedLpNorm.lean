module

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Induced Matrix `ℓ_q` Operator Norms and Perron-Root Domination

This module develops the induced `ℓ_q` matrix operator norm `Matrix.lpOpNorm q A` for `1 ≤ q ≤ ∞`
via the continuous linear operator `Matrix.toPiLpCLM q A` between finite `PiLp` spaces, together
with norm identifications at `q = 1, 2, ∞`, entrywise monotonicity for nonnegative matrices, general
`ℓ_q` Perron-root domination, affine-shifted Perron-root scaling, left Perron eigenvectors, and
concrete `Fin 2` matrices:

1. **Continuous `ℓ_q` matrix operators and induced norms**: `Matrix.toPiLpCLM`, `Matrix.lpOpNorm`,
   linearity, submultiplicativity, entrywise domination `‖A i j‖ ≤ lpOpNorm q A`, and
   real-to-complex norm preservation `lpOpNorm q (A.map Complex.ofReal) = lpOpNorm q A`.
2. **Identifications with classical operator norms**: `lpOpNorm_top_eq_linftyOpNorm`,
   `lpOpNorm_top_eq_norm`, `lpOpNorm_one_eq_l1OpNorm`, and `lpOpNorm_two_eq_l2OpNorm`.
3. **Entrywise monotonicity on nonnegative matrices**: `lpOpNorm_le_of_nonneg_of_le`,
   `linftyOpNorm_le_of_nonneg_of_le`, and `l1OpNorm_le_of_nonneg_of_le`.
4. **General `ℓ_q` Perron-root upper bound and ratio existence**: `perronRoot_le_lpOpNorm` and
   `exists_Ioc_mul_lpOpNorm_eq_perronRoot`.
5. **Affine-shifted Perron root and left Perron eigenvectors**: `perronRoot_smul_one_add_smul`,
   `exists_nonneg_vecMul_eq_perronRoot`, and
   `Matrix.IsIrreducible.exists_pos_vecMul_eq_perronRoot`.
6. **Concrete `Fin 2` matrices**: `finTwoUpperPosMatrix` (positive Perron root with explicit
   scaling ratio in `(0, 1]`) and `finTwoNilpotentMatrix` (`perronRoot = 0` and `lpOpNorm q = 1`).

## Main declarations

* `Matrix.toPiLpCLM`, `Matrix.toPiLpCLM_def`, `Matrix.toPiLpCLM_apply`, `Matrix.toPiLpCLM_zero`,
  `Matrix.toPiLpCLM_one`, `Matrix.toPiLpCLM_add`, `Matrix.toPiLpCLM_smul`, `Matrix.toPiLpCLM_mul`,
  `Matrix.toPiLpCLM_pow`, `Matrix.toPiLpCLM_map_ofReal_apply`.
* `Matrix.lpOpNorm`, `Matrix.lpOpNorm_def`, `Matrix.lpOpNorm_nonneg`, `Matrix.lpOpNorm_zero`,
  `Matrix.lpOpNorm_eq_zero_iff`, `Matrix.lpOpNorm_one`, `Matrix.lpOpNorm_one_le`,
  `Matrix.lpOpNorm_smul`, `Matrix.lpOpNorm_add_le`, `Matrix.lpOpNorm_mul_le`,
  `Matrix.lpOpNorm_pow_le`, `Matrix.norm_toLp_mulVec_le`, `Matrix.norm_apply_le_lpOpNorm`,
  `Matrix.lpOpNorm_map_ofReal`.
* `Matrix.lpOpNorm_top_eq_linftyOpNorm`, `Matrix.lpOpNorm_top_eq_norm`,
  `Matrix.lpOpNorm_one_eq_l1OpNorm`, `Matrix.lpOpNorm_two_eq_l2OpNorm`.
* `Matrix.lpOpNorm_le_of_nonneg_of_le`, `Matrix.linftyOpNorm_le_of_nonneg_of_le`,
  `Matrix.l1OpNorm_le_of_nonneg_of_le`.
* `Matrix.perronRoot_le_lpOpNorm`, `Matrix.exists_Ioc_mul_lpOpNorm_eq_perronRoot`.
* `Matrix.perronRoot_smul_one_add_smul`, `Matrix.exists_nonneg_vecMul_eq_perronRoot`,
  `Matrix.IsIrreducible.exists_pos_vecMul_eq_perronRoot`.
* `Matrix.finTwoUpperPosMatrix`, `Matrix.finTwoUpperPosMatrix_properties`,
  `Matrix.finTwoNilpotentMatrix`, `Matrix.finTwoNilpotentMatrix_properties`.

## References

* Marco Coraggio, Shihao Xie, Francesco De Lellis, Giovanni Russo, Mario di Bernardo,
  *Intermittent non-pharmaceutical strategies to mitigate the COVID-19 epidemic in a network
  model of Italy via constrained optimization*, arXiv:2103.16502 (2021) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Real
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

/-! ### 1. Continuous `ℓ_q` matrix operators and induced operator norms -/

section LpOperatorNorm

private lemma piLp_norm_le_of_forall_norm_le {ι E F : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {u : PiLp q (fun _ : ι ↦ E)} {v : PiLp q (fun _ : ι ↦ F)}
    (h : ∀ i, ‖u i‖ ≤ ‖v i‖) : ‖u‖ ≤ ‖v‖ := by
  rcases q.dichotomy with rfl | hq
  · rw [← PiLp.norm_ofLp u, ← PiLp.norm_ofLp v]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    exact (h i).trans (norm_le_pi_norm (WithLp.ofLp v) i)
  · have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq
    rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hq_pos]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.mpr hq_pos.le)
    exact Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h i) hq_pos.le

private lemma piLp_norm_eq_of_forall_norm_eq {ι E F : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {u : PiLp q (fun _ : ι ↦ E)} {v : PiLp q (fun _ : ι ↦ F)}
    (h : ∀ i, ‖u i‖ = ‖v i‖) : ‖u‖ = ‖v‖ :=
  le_antisymm
    (piLp_norm_le_of_forall_norm_le q fun i ↦ (h i).le)
    (piLp_norm_le_of_forall_norm_le q fun i ↦ (h i).symm.le)

section BasicOperators

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Continuous linear map `PiLp q (fun _ : n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : m ↦ 𝕜)` induced by a
matrix `A : Matrix m n 𝕜`. -/
noncomputable def toPiLpCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) :
    PiLp q (fun _ : n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : m ↦ 𝕜) :=
  (Matrix.toLpLin q q A).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.toPiLpCLM`. -/
theorem toPiLpCLM_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) :
    toPiLpCLM q A = (Matrix.toLpLin q q A).toContinuousLinearMap := rfl

/-- Action of `Matrix.toPiLpCLM q A` on a vector in `PiLp q`. -/
@[simp]
theorem toPiLpCLM_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜)
    (x : PiLp q (fun _ : n ↦ 𝕜)) :
    toPiLpCLM q A x = WithLp.toLp q (A *ᵥ WithLp.ofLp x) := rfl

/-- `Matrix.toPiLpCLM q` maps the zero matrix to the zero continuous linear map. -/
@[simp]
theorem toPiLpCLM_zero (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    toPiLpCLM q (0 : Matrix m n 𝕜) = 0 := by
  ext x i
  simp

/-- `Matrix.toPiLpCLM q` maps the identity matrix to the identity continuous linear map. -/
@[simp]
theorem toPiLpCLM_one (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    toPiLpCLM q (1 : Matrix n n 𝕜) = ContinuousLinearMap.id 𝕜 (PiLp q (fun _ : n ↦ 𝕜)) := by
  ext x i
  simp

/-- `Matrix.toPiLpCLM q` preserves matrix addition. -/
@[simp]
theorem toPiLpCLM_add (q : ℝ≥0∞) [Fact (1 ≤ q)] (A B : Matrix m n 𝕜) :
    toPiLpCLM q (A + B) = toPiLpCLM q A + toPiLpCLM q B := by
  ext x i
  simp [add_mulVec]

/-- `Matrix.toPiLpCLM q` preserves scalar multiplication. -/
@[simp]
theorem toPiLpCLM_smul (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : 𝕜) (A : Matrix m n 𝕜) :
    toPiLpCLM q (c • A) = c • toPiLpCLM q A := by
  ext x i
  simp [smul_mulVec]

/-- `Matrix.toPiLpCLM q` maps matrix multiplication to operator composition. -/
@[simp]
theorem toPiLpCLM_mul [Fintype l] [DecidableEq l] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    toPiLpCLM q (A * B) = (toPiLpCLM q A).comp (toPiLpCLM q B) := by
  ext x i
  simp [mulVec_mulVec]

/-- `Matrix.toPiLpCLM q` preserves natural matrix powers. -/
@[simp]
theorem toPiLpCLM_pow (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix n n 𝕜) (k : ℕ) :
    toPiLpCLM q (A ^ k) = (toPiLpCLM q A) ^ k := by
  induction k with
  | zero =>
    simp
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, toPiLpCLM_mul, ih]
    rfl

/-- Coordinate evaluation of `Matrix.toPiLpCLM q (A.map Complex.ofReal)` on a complex vector. -/
theorem toPiLpCLM_map_ofReal_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n ℝ)
    (x : PiLp q (fun _ : n ↦ ℂ)) (i : m) :
    toPiLpCLM q (A.map Complex.ofReal) x i = ∑ j : n, (A i j : ℂ) * x j := by
  simp [mulVec, dotProduct]

/-- The induced `ℓ_q` matrix operator norm `‖Matrix.toPiLpCLM q A‖` for `1 ≤ q ≤ ∞`. -/
noncomputable def lpOpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) : ℝ :=
  ‖toPiLpCLM q A‖

/-- Definitional unfolding of `Matrix.lpOpNorm`. -/
theorem lpOpNorm_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) :
    lpOpNorm q A = ‖toPiLpCLM q A‖ := rfl

/-- Nonnegativity of `Matrix.lpOpNorm`. -/
@[simp]
theorem lpOpNorm_nonneg (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) :
    0 ≤ lpOpNorm q A :=
  norm_nonneg _

/-- The `ℓ_q` operator norm of the zero matrix is zero. -/
@[simp]
theorem lpOpNorm_zero (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpOpNorm q (0 : Matrix m n 𝕜) = 0 := by
  simp [lpOpNorm_def]

/-- On a nonempty finite index type, the `ℓ_q` operator norm of the identity matrix is `1`. -/
@[simp]
theorem lpOpNorm_one [Nonempty n] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpOpNorm q (1 : Matrix n n 𝕜) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hnt : Nontrivial (PiLp q (fun _ : n ↦ 𝕜)) := by
    refine ⟨⟨0, PiLp.single q i₀ (1 : 𝕜), fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : PiLp q (fun _ : n ↦ 𝕜) ↦ v i₀) h
    simp at h0
  rw [lpOpNorm_def, toPiLpCLM_one]
  exact ContinuousLinearMap.norm_id

/-- On any finite index type, the `ℓ_q` operator norm of the identity matrix is at most `1`. -/
theorem lpOpNorm_one_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpOpNorm q (1 : Matrix n n 𝕜) ≤ 1 := by
  rw [lpOpNorm_def, toPiLpCLM_one]
  exact ContinuousLinearMap.norm_id_le

/-- Absolute homogeneity of `Matrix.lpOpNorm`. -/
@[simp]
theorem lpOpNorm_smul (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : 𝕜) (A : Matrix m n 𝕜) :
    lpOpNorm q (c • A) = ‖c‖ * lpOpNorm q A := by
  simp [lpOpNorm_def, norm_smul]

/-- Subadditivity (triangle inequality) of `Matrix.lpOpNorm`. -/
theorem lpOpNorm_add_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (A B : Matrix m n 𝕜) :
    lpOpNorm q (A + B) ≤ lpOpNorm q A + lpOpNorm q B := by
  simp only [lpOpNorm_def, toPiLpCLM_add]
  exact norm_add_le _ _

/-- Submultiplicativity of `Matrix.lpOpNorm` under matrix multiplication. -/
theorem lpOpNorm_mul_le [Fintype l] [DecidableEq l] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    lpOpNorm q (A * B) ≤ lpOpNorm q A * lpOpNorm q B := by
  simp only [lpOpNorm_def, toPiLpCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Submultiplicativity of `Matrix.lpOpNorm` on matrix powers. -/
theorem lpOpNorm_pow_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix n n 𝕜) (k : ℕ) :
    lpOpNorm q (A ^ k) ≤ lpOpNorm q A ^ k := by
  cases k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact lpOpNorm_one_le q
  | succ k =>
    simp only [lpOpNorm_def, toPiLpCLM_pow]
    exact norm_pow_le' _ (Nat.succ_pos k)

/-- Operator-norm bound for matrix-vector multiplication in `ℓ_q`. -/
theorem norm_toLp_mulVec_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) (x : n → 𝕜) :
    ‖WithLp.toLp q (A *ᵥ x)‖ ≤ lpOpNorm q A * ‖WithLp.toLp q x‖ :=
  (toPiLpCLM q A).le_opNorm (WithLp.toLp q x)

/-- Every matrix entry has norm bounded above by `lpOpNorm q A`. -/
theorem norm_apply_le_lpOpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ lpOpNorm q A := by
  let e : PiLp q (fun _ : n ↦ 𝕜) := PiLp.single q j (1 : 𝕜)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hentry : (toPiLpCLM q A e) i = A i j := by
    simp [e]
  calc ‖A i j‖
      = ‖(toPiLpCLM q A e) i‖ := by rw [hentry]
    _ ≤ ‖toPiLpCLM q A e‖ := PiLp.norm_apply_le _ i
    _ ≤ lpOpNorm q A * ‖e‖ := (toPiLpCLM q A).le_opNorm e
    _ = lpOpNorm q A := by rw [he_norm, mul_one]

/-- The `ℓ_q` operator norm of `A` vanishes if and only if `A = 0`. -/
@[simp]
theorem lpOpNorm_eq_zero_iff (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) :
    lpOpNorm q A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := norm_apply_le_lpOpNorm q A i j
  rw [h] at hle
  exact norm_le_zero_iff.mp hle

end BasicOperators

section RealToComplex

private lemma exists_exp_mul_I_eq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, Complex.exp (α * Complex.I) = u := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, hu, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  have hre_le : |u.re| ≤ 1 := by
    rw [abs_le]
    have h1 : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    constructor <;> nlinarith
  let θ : ℝ := Real.arccos u.re
  have hcos : Real.cos θ = u.re := Real.cos_arccos (abs_le.mp hre_le).1 (abs_le.mp hre_le).2
  have hsin_sq : Real.sin θ ^ 2 = u.im ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin θ := by
    dsimp [θ]
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  rcases le_total 0 u.im with him | him
  · refine ⟨θ, Complex.ext ?_ ?_⟩
    · simp [Complex.exp_ofReal_mul_I_re, hcos]
    · simp only [Complex.exp_ofReal_mul_I_im]
      nlinarith [sq_nonneg (Real.sin θ - u.im)]
  · refine ⟨-θ, Complex.ext ?_ ?_⟩
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      nlinarith [sq_nonneg (Real.sin θ + u.im)]

private lemma exists_theta_re_exp_mul_eq_norm (w : ℂ) :
    ∃ θ : ℝ, (Complex.exp (θ * Complex.I) * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    exact ⟨0, by simp⟩
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : ℂ := star w / (‖w‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, hnorm_pos.ne']
    obtain ⟨θ, hθ⟩ := exists_exp_mul_I_eq_of_norm_eq_one hu
    refine ⟨θ, ?_⟩
    rw [hθ]
    have hmul : (star w / (‖w‖ : ℂ)) * w = (‖w‖ : ℂ) := by
      have hww : star w * w = (‖w‖ : ℂ) ^ 2 := by
        rw [mul_comm (star w) w]
        change w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, hww, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
    rw [hmul]
    simp

private lemma intervalIntegral_abs_re_exp_mul_rpow (w : ℂ) {p : ℝ} (hp : 0 < p) :
    (∫ θ in (0 : ℝ)..(2 * π), |(Complex.exp (θ * Complex.I) * w).re| ^ p) =
      ‖w‖ ^ p * ∫ θ in (0 : ℝ)..(2 * π), |Real.cos θ| ^ p := by
  by_cases hw : w = 0
  · subst hw
    simp [Real.zero_rpow hp.ne']
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : ℂ := w / (‖w‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, hnorm_pos.ne']
    obtain ⟨α, hα⟩ := exists_exp_mul_I_eq_of_norm_eq_one hu
    have hw_eq : w = (‖w‖ : ℂ) * Complex.exp (α * Complex.I) := by
      rw [hα]
      simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
    have hfun : ∀ θ : ℝ,
        |(Complex.exp (θ * Complex.I) * w).re| ^ p = ‖w‖ ^ p * |Real.cos (θ + α)| ^ p := by
      intro θ
      have hexp : Complex.exp (θ * Complex.I) * w =
          (‖w‖ : ℂ) * Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [hw_eq]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      have hre : (Complex.exp (θ * Complex.I) * w).re = ‖w‖ * Real.cos (θ + α) := by
        rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rw [hre, abs_mul, abs_of_pos hnorm_pos, Real.mul_rpow hnorm_pos.le (abs_nonneg _)]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right (fun θ ↦ |Real.cos θ| ^ p) α]
    have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ| ^ p) (2 * π) := by
      intro θ
      simp [Real.cos_periodic θ]
    simpa [zero_add, add_comm] using (hper.intervalIntegral_add_eq 0 α).symm

private lemma continuous_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun θ ↦ ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_apply s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Complexification of a real matrix preserves its induced `ℓ_q` operator norm for all
`1 ≤ q ≤ ∞`. -/
theorem lpOpNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n ℝ) :
    lpOpNorm q (A.map Complex.ofReal) = lpOpNorm q A := by
  refine le_antisymm ?_ ?_
  · rw [lpOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (lpOpNorm_nonneg q A) fun z ↦ ?_
    let u : ℝ → PiLp q (fun _ : n ↦ ℝ) :=
      fun θ ↦ WithLp.toLp q (fun j ↦ (Complex.exp (θ * Complex.I) * z j).re)
    have hu_apply : ∀ (θ : ℝ) (i : m),
        (toPiLpCLM q A (u θ)) i =
          (Complex.exp (θ * Complex.I) * (toPiLpCLM q (A.map Complex.ofReal) z) i).re := by
      intro θ i
      rw [toPiLpCLM_map_ofReal_apply, Finset.mul_sum]
      simp only [toPiLpCLM_apply, PiLp.toLp_apply, mulVec, dotProduct, u]
      symm
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : Complex.exp (θ * Complex.I) * ((A i j : ℂ) * z j) =
          (A i j : ℂ) * (Complex.exp (θ * Complex.I) * z j) := by ring
      rw [hmul, Complex.re_ofReal_mul]
    rcases q.dichotomy with rfl | hq
    · rw [← PiLp.norm_ofLp (toPiLpCLM ⊤ (A.map Complex.ofReal) z)]
      refine (pi_norm_le_iff_of_nonneg
        (mul_nonneg (lpOpNorm_nonneg ⊤ A) (norm_nonneg z))).mpr fun i ↦ ?_
      obtain ⟨θ, hθ⟩ := exists_theta_re_exp_mul_eq_norm ((toPiLpCLM ⊤ (A.map Complex.ofReal) z) i)
      have hu_norm : ‖u θ‖ ≤ ‖z‖ := by
        refine piLp_norm_le_of_forall_norm_le ⊤ fun j ↦ ?_
        calc ‖(u θ) j‖
            = |(Complex.exp (θ * Complex.I) * z j).re| := rfl
          _ ≤ ‖Complex.exp (θ * Complex.I) * z j‖ := Complex.abs_re_le_norm _
          _ = ‖Complex.exp (θ * Complex.I)‖ * ‖z j‖ := norm_mul _ _
          _ = ‖z j‖ := by simp [Complex.norm_exp_ofReal_mul_I]
      calc ‖(WithLp.ofLp (toPiLpCLM ⊤ (A.map Complex.ofReal) z)) i‖
          = (Complex.exp (θ * Complex.I) * (toPiLpCLM ⊤ (A.map Complex.ofReal) z) i).re := hθ.symm
        _ = (toPiLpCLM ⊤ A (u θ)) i := (hu_apply θ i).symm
        _ ≤ ‖(toPiLpCLM ⊤ A (u θ)) i‖ := Real.le_norm_self _
        _ ≤ ‖toPiLpCLM ⊤ A (u θ)‖ := PiLp.norm_apply_le _ i
        _ ≤ lpOpNorm ⊤ A * ‖u θ‖ := (toPiLpCLM ⊤ A).le_opNorm (u θ)
        _ ≤ lpOpNorm ⊤ A * ‖z‖ :=
            mul_le_mul_of_nonneg_left hu_norm (lpOpNorm_nonneg ⊤ A)
    · have hp : 0 < q.toReal := zero_lt_one.trans_le hq
      let p : ℝ := q.toReal
      let w : PiLp q (fun _ : m ↦ ℂ) := toPiLpCLM q (A.map Complex.ofReal) z
      have hpoint : ∀ θ : ℝ,
          ∑ i : m, |(Complex.exp (θ * Complex.I) * w i).re| ^ p ≤
            lpOpNorm q A ^ p * ∑ j : n, |(Complex.exp (θ * Complex.I) * z j).re| ^ p := by
        intro θ
        have hle : ‖toPiLpCLM q A (u θ)‖ ≤ lpOpNorm q A * ‖u θ‖ :=
          (toPiLpCLM q A).le_opNorm (u θ)
        have hrpow := Real.rpow_le_rpow (norm_nonneg _) hle hp.le
        rw [Real.mul_rpow (lpOpNorm_nonneg q A) (norm_nonneg (u θ))] at hrpow
        have hL : ‖toPiLpCLM q A (u θ)‖ ^ p =
            ∑ i : m, |(Complex.exp (θ * Complex.I) * w i).re| ^ p := by
          rw [PiLp.norm_eq_sum hp, ← Real.rpow_mul
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hp.ne', Real.rpow_one]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hu_apply θ i, Real.norm_eq_abs]
        have hR : ‖u θ‖ ^ p = ∑ j : n, |(Complex.exp (θ * Complex.I) * z j).re| ^ p := by
          rw [PiLp.norm_eq_sum hp, ← Real.rpow_mul
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hp.ne', Real.rpow_one]
          exact Finset.sum_congr rfl fun j _ ↦ rfl
        rwa [hL, hR] at hrpow
      have hint_term : ∀ c : ℂ,
          Continuous fun θ : ℝ ↦ |(Complex.exp (θ * Complex.I) * c).re| ^ p := by
        intro c
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hp.le)
        exact (Complex.continuous_re.comp
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
            continuous_const)).abs
      have hintL : IntervalIntegrable
          (fun θ : ℝ ↦ ∑ i : m, |(Complex.exp (θ * Complex.I) * w i).re| ^ p)
          volume 0 (2 * π) :=
        (continuous_sum_apply Finset.univ _ fun i _ ↦ hint_term (w i)).intervalIntegrable
          0 (2 * π)
      have hintR : IntervalIntegrable
          (fun θ : ℝ ↦ lpOpNorm q A ^ p * ∑ j : n, |(Complex.exp (θ * Complex.I) * z j).re| ^ p)
          volume 0 (2 * π) :=
        (continuous_const.mul
          (continuous_sum_apply Finset.univ _ fun j _ ↦ hint_term (z j))).intervalIntegrable
          0 (2 * π)
      have hint_mono :
          (∫ θ in (0 : ℝ)..(2 * π), ∑ i : m, |(Complex.exp (θ * Complex.I) * w i).re| ^ p) ≤
            ∫ θ in (0 : ℝ)..(2 * π),
              lpOpNorm q A ^ p * ∑ j : n, |(Complex.exp (θ * Complex.I) * z j).re| ^ p :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le hintL hintR fun θ _ ↦ hpoint θ
      have hsumL :
          (∫ θ in (0 : ℝ)..(2 * π), ∑ i : m, |(Complex.exp (θ * Complex.I) * w i).re| ^ p) =
            (∑ i : m, ‖w i‖ ^ p) * ∫ θ in (0 : ℝ)..(2 * π), |Real.cos θ| ^ p := by
        rw [intervalIntegral_sum_apply Finset.univ _ 0 (2 * π)
          fun i _ ↦ (hint_term (w i)).intervalIntegrable 0 _]
        rw [Finset.sum_congr rfl fun i _ ↦ intervalIntegral_abs_re_exp_mul_rpow (w i) hp,
          ← Finset.sum_mul]
      have hsumR :
          (∫ θ in (0 : ℝ)..(2 * π),
              lpOpNorm q A ^ p * ∑ j : n, |(Complex.exp (θ * Complex.I) * z j).re| ^ p) =
            (lpOpNorm q A ^ p * ∑ j : n, ‖z j‖ ^ p) *
              ∫ θ in (0 : ℝ)..(2 * π), |Real.cos θ| ^ p := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_sum_apply Finset.univ _ 0 (2 * π)
            fun j _ ↦ (hint_term (z j)).intervalIntegrable 0 _]
        rw [Finset.sum_congr rfl fun j _ ↦ intervalIntegral_abs_re_exp_mul_rpow (z j) hp,
          ← Finset.sum_mul]
        ring
      have hIp_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), |Real.cos θ| ^ p := by
        refine intervalIntegral.integral_pos Real.two_pi_pos ?_
          (fun θ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simp⟩
        exact Real.continuous_cos.abs.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le
      rw [hsumL, hsumR] at hint_mono
      have hsum_le : ∑ i : m, ‖w i‖ ^ p ≤ lpOpNorm q A ^ p * ∑ j : n, ‖z j‖ ^ p :=
        le_of_mul_le_mul_right hint_mono hIp_pos
      rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
      have hrpow_le := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsum_le (one_div_nonneg.mpr hp.le)
      rw [Real.mul_rpow (Real.rpow_nonneg (lpOpNorm_nonneg q A) p)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (lpOpNorm_nonneg q A), mul_one_div_cancel hp.ne', Real.rpow_one]
        at hrpow_le
      exact hrpow_le
  · rw [lpOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (lpOpNorm_nonneg q (A.map Complex.ofReal))
      fun x ↦ ?_
    let z : PiLp q (fun _ : n ↦ ℂ) := WithLp.toLp q (fun j ↦ (x j : ℂ))
    have hz_norm : ‖z‖ = ‖x‖ :=
      piLp_norm_eq_of_forall_norm_eq q fun j ↦ by simp [z]
    have hAz_norm : ‖toPiLpCLM q (A.map Complex.ofReal) z‖ = ‖toPiLpCLM q A x‖ := by
      refine piLp_norm_eq_of_forall_norm_eq q fun i ↦ ?_
      rw [toPiLpCLM_map_ofReal_apply]
      have hsum : (∑ j : n, (A i j : ℂ) * z j) = (((toPiLpCLM q A x) i : ℝ) : ℂ) := by
        simp [z, mulVec, dotProduct]
      rw [hsum, Complex.norm_real]
    calc ‖toPiLpCLM q A x‖
        = ‖toPiLpCLM q (A.map Complex.ofReal) z‖ := hAz_norm.symm
      _ ≤ lpOpNorm q (A.map Complex.ofReal) * ‖z‖ :=
          (toPiLpCLM q (A.map Complex.ofReal)).le_opNorm z
      _ = lpOpNorm q (A.map Complex.ofReal) * ‖x‖ := by rw [hz_norm]

end RealToComplex

end LpOperatorNorm

/-! ### 2. Identifications with `ℓ_∞`, `ℓ¹`, and Euclidean `ℓ²` operator norms -/

section NormIdentifications

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- At `q = ⊤`, `Matrix.lpOpNorm ⊤ A` coincides with `Matrix.linftyOpNorm A`. -/
theorem lpOpNorm_top_eq_linftyOpNorm (A : Matrix m n ℝ) :
    lpOpNorm ⊤ A = linftyOpNorm A := by
  refine le_antisymm ?_ ?_
  · rw [lpOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (linftyOpNorm_nonneg A) fun x ↦ ?_
    rw [← PiLp.norm_ofLp (toPiLpCLM ⊤ A x)]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (linftyOpNorm_nonneg A) (norm_nonneg x))).mpr
      fun i ↦ ?_
    have hm : Nonempty m := ⟨i⟩
    have hrow_le : ∑ j : n, |A i j| ≤ linftyOpNorm A := by
      rw [linftyOpNorm_eq_sup'_rowSum]
      exact Finset.le_sup' (fun r : m ↦ ∑ j : n, |A r j|) (Finset.mem_univ i)
    calc ‖(WithLp.ofLp (toPiLpCLM ⊤ A x)) i‖
        = |∑ j : n, A i j * x j| := by simp [Real.norm_eq_abs, mulVec, dotProduct]
      _ ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : n, |A i j| * ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
      _ = (∑ j : n, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ linftyOpNorm A * ‖x‖ := mul_le_mul_of_nonneg_right hrow_le (norm_nonneg x)
  · rcases isEmpty_or_nonempty m with _ | _
    · simp [linftyOpNorm_def]
    · rw [linftyOpNorm_eq_sup'_rowSum]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      let x : PiLp ⊤ (fun _ : n ↦ ℝ) :=
        WithLp.toLp ⊤ (fun j ↦ if 0 ≤ A i j then (1 : ℝ) else -1)
      have hx_norm : ‖x‖ ≤ 1 := by
        rw [← PiLp.norm_ofLp x]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        dsimp [x]
        split_ifs <;> norm_num
      have hrow_eq : ∑ j : n, |A i j| = (toPiLpCLM ⊤ A x) i := by
        simp only [toPiLpCLM_apply, PiLp.toLp_apply, mulVec, dotProduct, x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (not_le.mp h), mul_neg_one]
      calc ∑ j : n, |A i j|
          = (toPiLpCLM ⊤ A x) i := hrow_eq
        _ ≤ ‖(toPiLpCLM ⊤ A x) i‖ := Real.le_norm_self _
        _ ≤ ‖toPiLpCLM ⊤ A x‖ := PiLp.norm_apply_le _ i
        _ ≤ lpOpNorm ⊤ A * ‖x‖ := (toPiLpCLM ⊤ A).le_opNorm x
        _ ≤ lpOpNorm ⊤ A * 1 := mul_le_mul_of_nonneg_left hx_norm (lpOpNorm_nonneg ⊤ A)
        _ = lpOpNorm ⊤ A := mul_one _

/-- At `q = ⊤`, `Matrix.lpOpNorm ⊤ A` coincides with `‖A‖` under
`Matrix.linftyOpNormedAddCommGroup`. -/
theorem lpOpNorm_top_eq_norm (A : Matrix m n ℝ) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
    lpOpNorm ⊤ A = ‖A‖ := by
  dsimp only
  rw [lpOpNorm_top_eq_linftyOpNorm, linftyOpNorm_eq_norm]

/-- At `q = 1`, `Matrix.lpOpNorm 1 A` coincides with `Matrix.l1OpNorm A`. -/
theorem lpOpNorm_one_eq_l1OpNorm (A : Matrix m n ℝ) :
    lpOpNorm 1 A = l1OpNorm A := by
  refine le_antisymm ?_ ?_
  · rw [lpOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (l1OpNorm_nonneg A) fun x ↦ ?_
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    calc ∑ i : m, ‖(toPiLpCLM 1 A x) i‖
        = ∑ i : m, |∑ j : n, A i j * x j| := by simp [Real.norm_eq_abs, mulVec, dotProduct]
      _ ≤ ∑ i : m, ∑ j : n, |A i j * x j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : m, ∑ j : n, |A i j| * |x j| :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ = ∑ j : n, (∑ i : m, |A i j|) * |x j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : n, l1OpNorm A * |x j| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hn : Nonempty n := ⟨j⟩
          rw [l1OpNorm_eq_sup'_colSum]
          exact Finset.le_sup' (fun c : n ↦ ∑ i : m, |A i c|) (Finset.mem_univ j)
      _ = l1OpNorm A * ∑ j : n, ‖x j‖ := by
          simp_rw [← Finset.mul_sum, Real.norm_eq_abs]
  · rcases isEmpty_or_nonempty n with _ | _
    · simp [l1OpNorm_def, linftyOpNorm_def]
    · rw [l1OpNorm_eq_sup'_colSum]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      let e : PiLp 1 (fun _ : n ↦ ℝ) := PiLp.single 1 j (1 : ℝ)
      have he_norm : ‖e‖ = 1 := by simp [e]
      have hcol : ∑ i : m, |A i j| = ‖toPiLpCLM 1 A e‖ := by
        rw [PiLp.norm_eq_of_L1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [e, Real.norm_eq_abs]
      calc ∑ i : m, |A i j|
          = ‖toPiLpCLM 1 A e‖ := hcol
        _ ≤ lpOpNorm 1 A * ‖e‖ := (toPiLpCLM 1 A).le_opNorm e
        _ = lpOpNorm 1 A := by rw [he_norm, mul_one]

/-- At `q = 2`, `Matrix.lpOpNorm 2 A` coincides with `‖A‖` under
`Matrix.instL2OpNormedAddCommGroup`. -/
theorem lpOpNorm_two_eq_l2OpNorm (A : Matrix m n ℝ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℝ)
    lpOpNorm 2 A = ‖A‖ := by
  dsimp only
  rw [lpOpNorm_def, Matrix.l2_opNorm_def]
  rfl

end NormIdentifications

/-! ### 3. Entrywise monotonicity on nonnegative matrices -/

section NonnegMonotonicity

variable {m n : Type*}

/-- Entrywise monotonicity of `Matrix.lpOpNorm q` for entrywise nonnegative matrices. -/
theorem lpOpNorm_le_of_nonneg_of_le [Fintype m] [Fintype n] [DecidableEq n]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {B₁ B₂ : Matrix m n ℝ}
    (hB₁ : ∀ i j, 0 ≤ B₁ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) :
    lpOpNorm q B₁ ≤ lpOpNorm q B₂ := by
  rw [lpOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (lpOpNorm_nonneg q B₂) fun x ↦ ?_
  let absX : PiLp q (fun _ : n ↦ ℝ) := WithLp.toLp q (fun j ↦ |x j|)
  have habsX_norm : ‖absX‖ = ‖x‖ :=
    piLp_norm_eq_of_forall_norm_eq q fun j ↦ by simp [absX, Real.norm_eq_abs]
  have hcomp : ∀ i : m, ‖(toPiLpCLM q B₁ x) i‖ ≤ ‖(toPiLpCLM q B₂ absX) i‖ := fun i ↦ by
    have hB₂ : ∀ i j, 0 ≤ B₂ i j := fun a b ↦ (hB₁ a b).trans (hB a b)
    have hsum2_nn : 0 ≤ (toPiLpCLM q B₂ absX) i := by
      simp only [toPiLpCLM_apply, PiLp.toLp_apply, mulVec, dotProduct, absX]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB₂ i j) (abs_nonneg _)
    calc ‖(toPiLpCLM q B₁ x) i‖
        = |∑ j : n, B₁ i j * x j| := by simp [Real.norm_eq_abs, mulVec, dotProduct]
      _ ≤ ∑ j : n, |B₁ i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, B₁ i j * |x j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hB₁ i j)]
      _ ≤ ∑ j : n, B₂ i j * |x j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB i j) (abs_nonneg _)
      _ = (toPiLpCLM q B₂ absX) i := by simp [mulVec, dotProduct, absX]
      _ ≤ ‖(toPiLpCLM q B₂ absX) i‖ := Real.le_norm_self _
  calc ‖toPiLpCLM q B₁ x‖
      ≤ ‖toPiLpCLM q B₂ absX‖ := piLp_norm_le_of_forall_norm_le q hcomp
    _ ≤ lpOpNorm q B₂ * ‖absX‖ := (toPiLpCLM q B₂).le_opNorm absX
    _ = lpOpNorm q B₂ * ‖x‖ := by rw [habsX_norm]

/-- Entrywise monotonicity of `Matrix.linftyOpNorm` for entrywise nonnegative matrices. -/
theorem linftyOpNorm_le_of_nonneg_of_le [Fintype m] [Fintype n] {B₁ B₂ : Matrix m n ℝ}
    (hB₁ : ∀ i j, 0 ≤ B₁ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) :
    linftyOpNorm B₁ ≤ linftyOpNorm B₂ := by
  classical
  rw [← lpOpNorm_top_eq_linftyOpNorm, ← lpOpNorm_top_eq_linftyOpNorm]
  exact lpOpNorm_le_of_nonneg_of_le ⊤ hB₁ hB

/-- Entrywise monotonicity of `Matrix.l1OpNorm` for entrywise nonnegative matrices. -/
theorem l1OpNorm_le_of_nonneg_of_le [Fintype m] [Fintype n] {B₁ B₂ : Matrix m n ℝ}
    (hB₁ : ∀ i j, 0 ≤ B₁ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) :
    l1OpNorm B₁ ≤ l1OpNorm B₂ :=
  linftyOpNorm_le_of_nonneg_of_le (fun j i ↦ hB₁ i j) (fun j i ↦ hB i j)

end NonnegMonotonicity

/-! ### 4. General `ℓ_q` Perron-root upper bound and ratio existence -/

section PerronBound

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any real square matrix `A` and any `1 ≤ q ≤ ∞`, `perronRoot A ≤ lpOpNorm q A`. -/
theorem perronRoot_le_lpOpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix n n ℝ) :
    perronRoot A ≤ lpOpNorm q A := by
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal (lpOpNorm q A) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨v, hv0, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    let x : PiLp q (fun _ : n ↦ ℂ) := WithLp.toLp q v
    have hx_ne : x ≠ 0 := fun h ↦ hv0 (by simpa [x] using congrArg WithLp.ofLp h)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hAx : toPiLpCLM q (A.map Complex.ofReal) x = μ • x := by
      ext i
      simp [x, hAv]
    have hle : ‖μ‖ * ‖x‖ ≤ lpOpNorm q A * ‖x‖ := by
      calc ‖μ‖ * ‖x‖
          = ‖μ • x‖ := (norm_smul μ x).symm
        _ = ‖toPiLpCLM q (A.map Complex.ofReal) x‖ := by rw [hAx]
        _ ≤ lpOpNorm q (A.map Complex.ofReal) * ‖x‖ :=
            (toPiLpCLM q (A.map Complex.ofReal)).le_opNorm x
        _ = lpOpNorm q A * ‖x‖ := by rw [lpOpNorm_map_ofReal]
    have hμ_le : ‖μ‖ ≤ lpOpNorm q A := le_of_mul_le_mul_right hle hx_pos
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hμ_le
  rw [perronRoot_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hspec).trans_eq
    (ENNReal.toReal_ofReal (lpOpNorm_nonneg q A))

/-- For an entrywise nonnegative square matrix `A` with `0 < perronRoot A` or `A = 0`, there
exists a scaling factor `p ∈ (0, 1]` such that `p * lpOpNorm q A = perronRoot A`. -/
theorem exists_Ioc_mul_lpOpNorm_eq_perronRoot (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix n n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hpos : 0 < perronRoot A ∨ A = 0) :
    ∃ p : ℝ, p ∈ Set.Ioc (0 : ℝ) 1 ∧ p * lpOpNorm q A = perronRoot A := by
  rcases hpos with hρ_pos | rfl
  · have hle : perronRoot A ≤ lpOpNorm q A := perronRoot_le_lpOpNorm q A
    have hnorm_pos : 0 < lpOpNorm q A := hρ_pos.trans_le hle
    refine ⟨perronRoot A / lpOpNorm q A, ⟨div_pos hρ_pos hnorm_pos, (div_le_one hnorm_pos).mpr hle⟩,
      div_mul_cancel₀ _ hnorm_pos.ne'⟩
  · have hρ0 : perronRoot (0 : Matrix n n ℝ) = 0 := by
      rcases isEmpty_or_nonempty n with _ | _
      · have hle := perronRoot_le_lpOpNorm q (0 : Matrix n n ℝ)
        rw [lpOpNorm_zero] at hle
        exact le_antisymm hle (perronRoot_nonneg _)
      · obtain ⟨r, hr0, hspec, v, _, hv0, h0v⟩ := exists_mulVec_eq_smul_of_nonneg hA
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
        have hi := congrFun h0v i₀
        simp only [zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
        have hr_eq0 : r = 0 := (mul_eq_zero.mp hi.symm).resolve_right hi₀
        rw [perronRoot_def, hspec, hr_eq0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    exact ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [hρ0]⟩

end PerronBound

/-! ### 5. Affine-shifted Perron root and left Perron eigenvectors -/

section AffineShiftAndLeftEigenvector

variable {n : Type*} [Fintype n]

/-- Affine shift-scale identity `perronRoot (a • 1 + b • A) = a + b * perronRoot A` for
entrywise nonnegative `A` and nonnegative scalars `a, b ≥ 0`. -/
theorem perronRoot_smul_one_add_smul [DecidableEq n] [Nonempty n] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    perronRoot (a • (1 : Matrix n n ℝ) + b • A) = a + b * perronRoot A := by
  set M : Matrix n n ℝ := a • (1 : Matrix n n ℝ) + b • A
  obtain ⟨r, hr0, hspec, v, _, hvne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : perronRoot A = r := by
    rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hMv : M *ᵥ v = (a + b * r) • v := by
    simp only [M, add_mulVec, smul_mulVec, one_mulVec, hAv]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hM_map : M.map Complex.ofReal =
      (a : ℂ) • (1 : Matrix n n ℂ) + (b : ℂ) • A.map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [M, hij]
  have hradM : spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal (a + b * r) := by
    refine spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hvne hMv fun μ z hz hMz ↦ ?_
    set ν : ℂ := μ - a
    have hAz : (b : ℂ) • (A.map Complex.ofReal *ᵥ z) = ν • z := by
      rw [hM_map, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at hMz
      ext i
      have hi := congrFun hMz i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hν_norm : ‖ν‖ ≤ b * r := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp only [Complex.ofReal_zero, zero_smul] at hAz
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
        rcases mul_eq_zero.mp (by simpa using (congrFun hAz i₀).symm : ν * z i₀ = 0) with
          hν0 | hzi
        · simp [hν0]
        · exact absurd hzi hi₀
      · have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
        have hA_eig : A.map Complex.ofReal *ᵥ z = (ν / b) • z := by
          ext i
          have hi := congrFun hAz i
          simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
          rw [div_mul_eq_mul_div, eq_div_iff hbC]
          linear_combination hi
        have hmem := mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hA_eig⟩
        have hle : (‖ν / b‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r := by
          rw [← hspec, spectralRadius_eq_of_unital]
          exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖k‖₊ : ℝ≥0∞))
            (ν / b) hmem
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hr0,
          norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_le_iff₀ hb_pos] at hle
        linarith
    calc ‖μ‖
        = ‖(a : ℂ) + ν‖ := by simp [ν]
      _ ≤ ‖(a : ℂ)‖ + ‖ν‖ := norm_add_le _ _
      _ = a + ‖ν‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
      _ ≤ a + b * r := by linarith
  rw [perronRoot_def, hradM, ENNReal.toReal_ofReal (by positivity), hr_eq]

/-- Every entrywise nonnegative real square matrix on a nonempty finite index type admits a
nonzero entrywise nonnegative left Perron eigenvector for `perronRoot A`. -/
theorem exists_nonneg_vecMul_eq_perronRoot [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : n → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ v ᵥ* A = perronRoot A • v := by
  obtain ⟨r, hr0, hspec, v, hv_nn, hv0, hAv⟩ :=
    exists_mulVec_eq_smul_of_nonneg (A := Aᵀ) (fun i j ↦ hA j i)
  have hr_eq : perronRoot A = r := by
    rw [← perronRoot_transpose, perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  refine ⟨v, hv_nn, hv0, ?_⟩
  rwa [← mulVec_transpose, hr_eq]

/-- Every irreducible real square matrix on a nonempty finite index type admits an entrywise
strictly positive left Perron eigenvector for `perronRoot A`. -/
theorem IsIrreducible.exists_pos_vecMul_eq_perronRoot {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ v ᵥ* A = perronRoot A • v :=
  ⟨perronVec Aᵀ, perronVec_pos hA.transpose, vecMul_perronVec_transpose hA⟩

end AffineShiftAndLeftEigenvector

/-! ### 6. Concrete `Fin 2` examples -/

section Examples

/-- Reducible upper-triangular `2 × 2` nonnegative matrix `[[1, 1], [0, 1]]` with positive Perron
root `1` strictly below its `ℓ¹` and `ℓ_∞` operator norms. -/
def finTwoUpperPosMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![0, 1]]

private lemma finTwoUpperPosMatrix_nonneg (i j : Fin 2) :
    0 ≤ finTwoUpperPosMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [finTwoUpperPosMatrix]

private lemma finTwoUpperPosMatrix_isUpperTriangular :
    finTwoUpperPosMatrix.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [finTwoUpperPosMatrix]

/-- Properties of `Matrix.finTwoUpperPosMatrix`: `perronRoot = 1 > 0`, `lpOpNorm ⊤ = 2` and
`lpOpNorm 1 = 2` with explicit scaling factor `1 / 2 ∈ (0, 1]`, and universal scaling factor
`(lpOpNorm q finTwoUpperPosMatrix)⁻¹ ∈ (0, 1]` for all `1 ≤ q ≤ ∞`. -/
theorem finTwoUpperPosMatrix_properties :
    perronRoot finTwoUpperPosMatrix = 1 ∧
    lpOpNorm ⊤ finTwoUpperPosMatrix = 2 ∧
    lpOpNorm 1 finTwoUpperPosMatrix = 2 ∧
    ((1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) * lpOpNorm ⊤ finTwoUpperPosMatrix = perronRoot finTwoUpperPosMatrix) ∧
    ((1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) * lpOpNorm 1 finTwoUpperPosMatrix = perronRoot finTwoUpperPosMatrix) ∧
    ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
      (lpOpNorm q finTwoUpperPosMatrix)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 ∧
        (lpOpNorm q finTwoUpperPosMatrix)⁻¹ * lpOpNorm q finTwoUpperPosMatrix =
          perronRoot finTwoUpperPosMatrix := by
  have hρ : perronRoot finTwoUpperPosMatrix = 1 := by
    rw [perronRoot_of_isUpperTriangular finTwoUpperPosMatrix_nonneg
      finTwoUpperPosMatrix_isUpperTriangular]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [finTwoUpperPosMatrix]
    · refine le_trans (by norm_num [finTwoUpperPosMatrix])
        (Finset.le_sup' (fun i : Fin 2 ↦ finTwoUpperPosMatrix i i) (Finset.mem_univ 0))
  have htop : lpOpNorm ⊤ finTwoUpperPosMatrix = 2 := by
    rw [lpOpNorm_top_eq_linftyOpNorm, linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [Fin.sum_univ_two, finTwoUpperPosMatrix]
    · refine le_trans (by norm_num [Fin.sum_univ_two, finTwoUpperPosMatrix])
        (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |finTwoUpperPosMatrix i j|)
          (Finset.mem_univ 0))
  have hone : lpOpNorm 1 finTwoUpperPosMatrix = 2 := by
    rw [lpOpNorm_one_eq_l1OpNorm, l1OpNorm_eq_sup'_colSum]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> norm_num [Fin.sum_univ_two, finTwoUpperPosMatrix]
    · refine le_trans (by norm_num [Fin.sum_univ_two, finTwoUpperPosMatrix])
        (Finset.le_sup' (fun j : Fin 2 ↦ ∑ i : Fin 2, |finTwoUpperPosMatrix i j|)
          (Finset.mem_univ 1))
  have hp_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hρ, htop, hone, ⟨hp_mem, by rw [htop, hρ]; norm_num⟩,
    ⟨hp_mem, by rw [hone, hρ]; norm_num⟩, fun q _ ↦ ?_⟩
  have hle : 1 ≤ lpOpNorm q finTwoUpperPosMatrix := by
    simpa [hρ] using perronRoot_le_lpOpNorm q finTwoUpperPosMatrix
  have hpos : 0 < lpOpNorm q finTwoUpperPosMatrix := zero_lt_one.trans_le hle
  exact ⟨⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ hle⟩, by rw [inv_mul_cancel₀ hpos.ne', hρ]⟩

/-- Nilpotent `2 × 2` matrix `[[0, 1], [0, 0]]` witnessing `perronRoot = 0`, `lpOpNorm q = 1`
for all `1 ≤ q ≤ ∞`, and nonexistence of `p ∈ (0, 1]` with
`p * lpOpNorm q finTwoNilpotentMatrix = perronRoot finTwoNilpotentMatrix`. -/
def finTwoNilpotentMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![0, 0]]

private lemma finTwoNilpotentMatrix_nonneg (i j : Fin 2) :
    0 ≤ finTwoNilpotentMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [finTwoNilpotentMatrix]

private lemma finTwoNilpotentMatrix_isUpperTriangular :
    finTwoNilpotentMatrix.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [finTwoNilpotentMatrix]

/-- Properties of `Matrix.finTwoNilpotentMatrix`: for every `1 ≤ q ≤ ∞`, `perronRoot = 0`,
`lpOpNorm q = 1`, and no `p ∈ (0, 1]` satisfies `p * lpOpNorm q = perronRoot`. -/
theorem finTwoNilpotentMatrix_properties (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    perronRoot finTwoNilpotentMatrix = 0 ∧
    lpOpNorm q finTwoNilpotentMatrix = 1 ∧
    ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      p * lpOpNorm q finTwoNilpotentMatrix = perronRoot finTwoNilpotentMatrix := by
  have hρ : perronRoot finTwoNilpotentMatrix = 0 := by
    rw [perronRoot_of_isUpperTriangular finTwoNilpotentMatrix_nonneg
      finTwoNilpotentMatrix_isUpperTriangular]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [finTwoNilpotentMatrix]
    · refine le_trans (by norm_num [finTwoNilpotentMatrix])
        (Finset.le_sup' (fun i : Fin 2 ↦ finTwoNilpotentMatrix i i) (Finset.mem_univ 0))
  have hnorm : lpOpNorm q finTwoNilpotentMatrix = 1 := by
    refine le_antisymm ?_ ?_
    · rw [lpOpNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hsingle : toPiLpCLM q finTwoNilpotentMatrix x = PiLp.single q (0 : Fin 2) (x 1) := by
        ext i
        fin_cases i <;> simp [finTwoNilpotentMatrix, dotProduct, Fin.sum_univ_two]
      rw [hsingle, PiLp.norm_single, one_mul]
      exact PiLp.norm_apply_le x 1
    · have h01 : ‖finTwoNilpotentMatrix 0 1‖ ≤ lpOpNorm q finTwoNilpotentMatrix :=
        norm_apply_le_lpOpNorm q finTwoNilpotentMatrix 0 1
      simpa [finTwoNilpotentMatrix] using h01
  refine ⟨hρ, hnorm, ?_⟩
  rintro ⟨p, hp_mem, hp_eq⟩
  rw [hnorm, hρ, mul_one] at hp_eq
  linarith [hp_mem.1]

end Examples

end Matrix
