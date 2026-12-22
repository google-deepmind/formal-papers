module

public import PaperLib.Topology.MetricSpace.IsolatedLimit
public import PaperLib.Analysis.Matrix.UnitaryPolarExt

/-!
# Sum-of-Coupled-Traces Optimization on the Stiefel Manifold via Polar Iteration

This module develops the general sum-of-coupled-traces optimization model on the rectangular
unitary-column Stiefel manifold `Matrix.unitaryColsSet 𝕜 n k` over arbitrary `[RCLike 𝕜]` scalar
fields (`ℝ` and `ℂ`) inside `namespace Matrix`:

1. **Column-selection matrices and coupled-trace functional (`Matrix.colSelection`,
   `Matrix.coupledTraceObj`, `Matrix.coupledTraceGrad`)**: algebraic evaluation and conjugate
   transpose identities for column-selection matrices `J_i`, nonnegativity under `PosSemidef`,
   continuity, boundedness on `unitaryColsSet`, and linearity of the Euclidean gradient `ℋ(X)`.
2. **Exact quadratic expansion, Fréchet derivative, and convexity inequality**: the trace identity
   `tr(Xᴴ ℋ(X)) = 2 * f(X)`, exact second-order expansion `f(X̂) - f(X) = re tr((X̂ - X)ᴴ ℋ(X)) +
   f(X̂ - X)`, real Fréchet differentiability `HasFDerivAt (coupledTraceObj A J)
   (coupledTraceFDerivCLM A J X) X` under `Matrix.Norms.Frobenius`, and the first-order comparison
   inequality for `PosSemidef` matrices `A i`.
3. **KKT optimality, global attainment, and SCF convergence (`Matrix.IsCoupledTraceKKT`,
   `Matrix.IsCoupledTraceSCFSeq`)**: polar-factor optimality at global maximizers, global attainment
   on compact Stiefel manifolds, single-step strict ascent even at rank-deficient gradients,
   monotonicity and convergence of objective values, polar-factor characterization of cluster
   points, isolated full-rank full-sequence convergence via `IsolatedLimit`, and summability of the
   `σ_min * ‖sin Θ‖_F^2` and normalized KKT projection residual series.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses over `ℂ` and `ℝ`, including
   a rank-deficient gradient SCF step with two distinct unitary polar factors and strict ascent.

## Main declarations

* `Matrix.colSelection`, `Matrix.colSelection_def`, `Matrix.colSelection_apply`,
  `Matrix.mul_colSelection_apply`, `Matrix.conjTranspose_colSelection`,
  `Matrix.conjTranspose_colSelection_eq_transpose`,
  `Matrix.isUnitaryCols_colSelection_of_injective`.
* `Matrix.coupledTraceObj`, `Matrix.coupledTraceObj_def`, `Matrix.coupledTraceObj_nonneg`,
  `Matrix.continuous_coupledTraceObj`, `Matrix.coupledTraceObj_bddAbove_on_unitaryColsSet`.
* `Matrix.coupledTraceGrad`, `Matrix.coupledTraceGrad_def`, `Matrix.continuous_coupledTraceGrad`,
  `Matrix.coupledTraceGrad_zero`, `Matrix.coupledTraceGrad_add`, `Matrix.coupledTraceGrad_neg`,
  `Matrix.coupledTraceGrad_sub`, `Matrix.coupledTraceGrad_smul`.
* `Matrix.trace_conjTranspose_mul_coupledTraceGrad`,
  `Matrix.re_trace_conjTranspose_mul_coupledTraceGrad`,
  `Matrix.coupledTraceObj_sub_eq_re_trace_add`, `Matrix.coupledTraceFDerivCLM`,
  `Matrix.coupledTraceFDerivCLM_def`, `Matrix.coupledTraceFDerivCLM_apply`,
  `Matrix.hasFDerivAt_coupledTraceObj`, `Matrix.coupledTraceObj_ge_of_re_trace_ge`.
* `Matrix.IsCoupledTraceKKT`, `Matrix.isCoupledTraceKKT_def`, `Matrix.isCoupledTraceKKT_iff`,
  `Matrix.IsCoupledTraceKKT.isUnitaryCols`, `Matrix.IsCoupledTraceKKT.eq_mul_conjTranspose_mul`,
  `Matrix.IsCoupledTraceKKT.isHermitian_conjTranspose_mul`,
  `Matrix.IsUnitaryPolarFactor.isCoupledTraceKKT`,
  `Matrix.isUnitaryPolarFactor_coupledTraceGrad_of_isMaxOn`,
  `Matrix.isCoupledTraceKKT_of_isMaxOn`, `Matrix.exists_isMaxOn_coupledTraceObj`.
* `Matrix.IsCoupledTraceSCFSeq`, `Matrix.isCoupledTraceSCFSeq_def`,
  `Matrix.isCoupledTraceSCFSeq_iff`, `Matrix.IsCoupledTraceSCFSeq.isUnitaryCols`,
  `Matrix.IsCoupledTraceSCFSeq.mem_unitaryColsSet`,
  `Matrix.IsCoupledTraceSCFSeq.isUnitaryPolarFactor`, `Matrix.exists_isCoupledTraceSCFSeq`,
  `Matrix.coupledTraceSCF_step_ascent`, `Matrix.coupledTraceSCF_monotone`,
  `Matrix.coupledTraceSCF_tendsto_obj`,
  `Matrix.coupledTraceSCF_isUnitaryPolarFactor_of_mapClusterPt`,
  `Matrix.coupledTraceSCF_isCoupledTraceKKT_of_mapClusterPt`,
  `Matrix.coupledTraceSCF_tendsto_of_isIsolatedClusterPt`, `Matrix.coupledTraceSCF_summable_gap`,
  `Matrix.coupledTraceSCF_summable_sq_sinThetaFrobenius`,
  `Matrix.coupledTraceSCF_summable_proj_residual`.
* `Matrix.coupledTrace_rankDeficient_scf_fin_two_complex`,
  `Matrix.coupledTrace_globalMax_and_kkt_fin_two_real`,
  `Matrix.coupledTrace_nonmax_kkt_fin_two_real`.

## References

* Ren-Cang Li, Li Wang, Mei Yang, *An NPDo Approach for Tensor Block-Diagonalization*,
  arXiv:2605.12932 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Column Selection Matrices and Coupled-Trace Definitions -/

section ColSelect

/-- The `k × r` column-selection matrix associated to an index map `idx : r → k`, whose `(a, b)`
entry is `1` if `a = idx b` and `0` otherwise. Right-multiplying `X` by `colSelection idx`
extracts the columns `(X · (idx b))`. -/
@[expose]
def colSelection {𝕜 k r : Type*} [Semiring 𝕜] [DecidableEq k] (idx : r → k) :
    Matrix k r 𝕜 :=
  Matrix.of fun a b ↦ if a = idx b then 1 else 0

/-- Definitional expansion of `Matrix.colSelection`. -/
theorem colSelection_def {𝕜 k r : Type*} [Semiring 𝕜] [DecidableEq k] (idx : r → k) :
    (colSelection idx : Matrix k r 𝕜) = Matrix.of fun a b ↦ if a = idx b then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.colSelection`. -/
@[simp, grind =]
theorem colSelection_apply {𝕜 k r : Type*} [Semiring 𝕜] [DecidableEq k] (idx : r → k)
    (a : k) (b : r) : (colSelection idx : Matrix k r 𝕜) a b = if a = idx b then 1 else 0 := rfl

/-- Right-multiplying `X` by `colSelection idx` selects column `idx b` at column index `b`. -/
@[simp, grind =]
theorem mul_colSelection_apply {𝕜 n k r : Type*} [Fintype k] [Semiring 𝕜] [DecidableEq k]
    (X : Matrix n k 𝕜) (idx : r → k) (a : n) (b : r) :
    (X * (colSelection idx : Matrix k r 𝕜)) a b = X a (idx b) := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (idx b) (fun c _ hc ↦ by simp [colSelection_apply, hc])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [colSelection_apply])

/-- Conjugate transpose of `Matrix.colSelection`. -/
theorem conjTranspose_colSelection {𝕜 k r : Type*} [Semiring 𝕜] [StarRing 𝕜] [DecidableEq k]
    (idx : r → k) :
    (colSelection (𝕜 := 𝕜) idx)ᴴ = Matrix.of fun b a ↦ if a = idx b then 1 else 0 := by
  ext b a; simp only [conjTranspose_apply, colSelection_apply, of_apply]; split_ifs <;> simp

/-- For `colSelection`, the conjugate transpose coincides with the ordinary transpose. -/
theorem conjTranspose_colSelection_eq_transpose {𝕜 k r : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [DecidableEq k] (idx : r → k) :
    (colSelection (𝕜 := 𝕜) idx)ᴴ = (colSelection (𝕜 := 𝕜) idx)ᵀ := by
  ext b a
  simp only [conjTranspose_apply, transpose_apply, colSelection_apply]
  split_ifs <;> simp

/-- An injective column-index map yields a column-selection matrix with unitary columns. -/
theorem isUnitaryCols_colSelection_of_injective {𝕜 k r : Type*} [Fintype k] [DecidableEq k]
    [DecidableEq r] [Semiring 𝕜] [StarRing 𝕜] {idx : r → k} (hidx : Function.Injective idx) :
    (colSelection (𝕜 := 𝕜) idx).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext b₁ b₂
  rw [Matrix.mul_apply, Matrix.one_apply]; simp only [conjTranspose_apply, colSelection_apply]
  refine (Finset.sum_eq_single (idx b₂) (fun c _ hc ↦ by simp [hc])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  by_cases h12 : b₁ = b₂
  · subst h12; simp
  · have hne : idx b₂ ≠ idx b₁ := fun heq ↦ h12 (hidx heq.symm)
    simp [hne, h12]

end ColSelect

section CoupledTraceDefs

variable {𝕜 ι n k : Type*} {r : ι → Type*}

/-- The sum-of-coupled-traces objective on `Matrix n k 𝕜`:
`coupledTraceObj A J X = ∑ i, RCLike.re (((X * J i)ᴴ * A i * (X * J i)).trace)`. -/
@[expose]
def coupledTraceObj [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) : ℝ :=
  ∑ i : ι, RCLike.re (((X * J i)ᴴ * A i * (X * J i)).trace)

/-- Definitional expansion of `Matrix.coupledTraceObj`. -/
theorem coupledTraceObj_def [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) :
    coupledTraceObj A J X = ∑ i : ι, RCLike.re (((X * J i)ᴴ * A i * (X * J i)).trace) := rfl

/-- At `X = 0`, `Matrix.coupledTraceObj` vanishes. -/
@[simp]
theorem coupledTraceObj_zero [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) :
    coupledTraceObj A J 0 = 0 := by simp [coupledTraceObj_def]

/-- When every `A i` is positive semidefinite, `Matrix.coupledTraceObj A J X` is nonnegative for
all `X`. -/
theorem coupledTraceObj_nonneg [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k]
    [∀ i, Fintype (r i)] {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) : 0 ≤ coupledTraceObj A J X := by
  rw [coupledTraceObj_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hM : ((X * J i)ᴴ * A i * (X * J i)).PosSemidef :=
    (hA i).conjTranspose_mul_mul_same (X * J i)
  exact (RCLike.nonneg_iff.mp hM.trace_nonneg).1

/-- `Matrix.coupledTraceObj A J` is continuous on `Matrix n k 𝕜`. -/
theorem continuous_coupledTraceObj [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k]
    [∀ i, Fintype (r i)] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) :
    Continuous (coupledTraceObj A J) := by
  unfold coupledTraceObj
  refine continuous_finsetSum _ fun i _ ↦ RCLike.continuous_re.comp (continuous_finsetSum _
    fun a _ ↦ (continuous_apply a).comp ((continuous_apply a).comp
      ((((continuous_id.matrix_mul continuous_const).matrix_conjTranspose).matrix_mul
        continuous_const).matrix_mul (continuous_id.matrix_mul continuous_const))))

/-- `Matrix.coupledTraceObj A J` is bounded above on the Stiefel manifold `unitaryColsSet 𝕜 n k`.
-/
theorem coupledTraceObj_bddAbove_on_unitaryColsSet [RCLike 𝕜] [Fintype ι] [Fintype n]
    [Fintype k] [∀ i, Fintype (r i)] [DecidableEq k]
    (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) :
    BddAbove (coupledTraceObj A J '' unitaryColsSet 𝕜 n k) :=
  (isCompact_unitaryColsSet 𝕜 n k).bddAbove_image (continuous_coupledTraceObj A J).continuousOn

/-- The Euclidean gradient of the sum-of-coupled-traces objective:
`coupledTraceGrad A J X = ∑ i, (2 : 𝕜) • (A i * (X * J i) * (J i)ᴴ)`. -/
@[expose]
def coupledTraceGrad [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [Semiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X : Matrix n k 𝕜) : Matrix n k 𝕜 :=
  ∑ i : ι, (2 : 𝕜) • (A i * (X * J i) * (J i)ᴴ)

/-- Definitional expansion of `Matrix.coupledTraceGrad`. -/
theorem coupledTraceGrad_def [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [Semiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X : Matrix n k 𝕜) :
    coupledTraceGrad A J X = ∑ i : ι, (2 : 𝕜) • (A i * (X * J i) * (J i)ᴴ) := rfl

/-- `Matrix.coupledTraceGrad A J` is continuous on `Matrix n k 𝕜`. -/
theorem continuous_coupledTraceGrad [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k]
    [∀ i, Fintype (r i)] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) :
    Continuous (coupledTraceGrad A J) := by
  unfold coupledTraceGrad
  refine continuous_finsetSum _ fun i _ ↦ Continuous.const_smul ?_ (2 : 𝕜)
  exact (continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const)).matrix_mul
    continuous_const

/-- `Matrix.coupledTraceGrad A J` vanishes at `0`. -/
@[simp]
theorem coupledTraceGrad_zero [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [Semiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) :
    coupledTraceGrad A J 0 = 0 := by simp [coupledTraceGrad_def]

/-- `Matrix.coupledTraceGrad A J` is additive in `X`. -/
@[simp]
theorem coupledTraceGrad_add [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [Semiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X Y : Matrix n k 𝕜) :
    coupledTraceGrad A J (X + Y) = coupledTraceGrad A J X + coupledTraceGrad A J Y := by
  simp only [coupledTraceGrad_def, Matrix.add_mul, Matrix.mul_add, smul_add, Finset.sum_add_distrib]

/-- `Matrix.coupledTraceGrad A J` respects negation in `X`. -/
@[simp]
theorem coupledTraceGrad_neg [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [Ring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X : Matrix n k 𝕜) : coupledTraceGrad A J (-X) = -coupledTraceGrad A J X := by
  simp only [coupledTraceGrad_def, Matrix.neg_mul, Matrix.mul_neg, smul_neg, Finset.sum_neg_distrib]

/-- `Matrix.coupledTraceGrad A J` respects subtraction in `X`. -/
@[simp]
theorem coupledTraceGrad_sub [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [Ring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X Y : Matrix n k 𝕜) :
    coupledTraceGrad A J (X - Y) = coupledTraceGrad A J X - coupledTraceGrad A J Y := by
  rw [sub_eq_add_neg, coupledTraceGrad_add, coupledTraceGrad_neg, ← sub_eq_add_neg]

/-- `Matrix.coupledTraceGrad A J` is homogeneous with respect to scalar multiplication. -/
@[simp]
theorem coupledTraceGrad_smul [Fintype ι] [Fintype n] [Fintype k] [∀ i, Fintype (r i)]
    [CommSemiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (c : 𝕜) (X : Matrix n k 𝕜) :
    coupledTraceGrad A J (c • X) = c • coupledTraceGrad A J X := by
  simp only [coupledTraceGrad_def, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm (2 : 𝕜) c (A i * (X * J i) * (J i)ᴴ)

end CoupledTraceDefs

/-! ### 2. Exact Quadratic Expansion, Fréchet Derivative, and Convexity Inequality -/

section QuadraticAndFDeriv

variable {𝕜 ι n k : Type*} {r : ι → Type*} [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k]
  [∀ i, Fintype (r i)]

private lemma re_trace_conjTranspose_mul_grad_term {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {s : Type*} [Fintype s] (J : Matrix k s 𝕜) (E X : Matrix n k 𝕜) :
    RCLike.re (Eᴴ * ((2 : 𝕜) • (A * (X * J) * Jᴴ))).trace =
      RCLike.re (((X * J)ᴴ * A * (E * J)).trace + ((E * J)ᴴ * A * (X * J)).trace) := by
  have hswap : ((X * J)ᴴ * A * (E * J)).trace = star ((E * J)ᴴ * A * (X * J)).trace := by
    rw [← Matrix.trace_conjTranspose]; congr 1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hre : RCLike.re (((X * J)ᴴ * A * (E * J)).trace) =
      RCLike.re (((E * J)ᴴ * A * (X * J)).trace) := by rw [hswap]; exact RCLike.conj_re _
  have hcyc : (Eᴴ * (A * (X * J) * Jᴴ)).trace = ((E * J)ᴴ * A * (X * J)).trace := by
    calc (Eᴴ * (A * (X * J) * Jᴴ)).trace
        = ((Eᴴ * (A * (X * J))) * Jᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Jᴴ * (Eᴴ * (A * (X * J)))).trace := Matrix.trace_mul_comm _ _
      _ = ((E * J)ᴴ * A * (X * J)).trace := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [map_add, hre, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hcyc,
    show (2 : 𝕜) * ((E * J)ᴴ * A * (X * J)).trace =
      (((2 : ℝ) : 𝕜) * ((E * J)ᴴ * A * (X * J)).trace) by norm_cast, RCLike.re_ofReal_mul]; ring

/-- When every `A i` is Hermitian, `(Xᴴ * coupledTraceGrad A J X).trace` is purely real and
equals `2 * coupledTraceObj A J X`. -/
theorem trace_conjTranspose_mul_coupledTraceGrad {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).IsHermitian) (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) :
    (Xᴴ * coupledTraceGrad A J X).trace = ((2 * coupledTraceObj A J X : ℝ) : 𝕜) := by
  rw [coupledTraceGrad_def, coupledTraceObj_def, Matrix.mul_sum, Matrix.trace_sum]
  push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hcyc : (Xᴴ * (A i * (X * J i) * (J i)ᴴ)).trace =
      ((X * J i)ᴴ * A i * (X * J i)).trace := by
    calc (Xᴴ * (A i * (X * J i) * (J i)ᴴ)).trace
        = ((Xᴴ * (A i * (X * J i))) * (J i)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((J i)ᴴ * (Xᴴ * (A i * (X * J i)))).trace := Matrix.trace_mul_comm _ _
      _ = ((X * J i)ᴴ * A i * (X * J i)).trace := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hM : ((X * J i)ᴴ * A i * (X * J i)).IsHermitian :=
    isHermitian_conjTranspose_mul_mul (X * J i) (hA i)
  have hreal : ((RCLike.re ((X * J i)ᴴ * A i * (X * J i)).trace : ℝ) : 𝕜) =
      ((X * J i)ᴴ * A i * (X * J i)).trace := by
    rw [← RCLike.conj_eq_iff_re, ← RCLike.star_def, ← Matrix.trace_conjTranspose, hM.eq]
  rw [hcyc, ← hreal]; push_cast; rfl

/-- Real-part form of `Matrix.trace_conjTranspose_mul_coupledTraceGrad`:
`RCLike.re (Xᴴ * coupledTraceGrad A J X).trace = 2 * coupledTraceObj A J X`. -/
theorem re_trace_conjTranspose_mul_coupledTraceGrad {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).IsHermitian) (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) :
    RCLike.re (Xᴴ * coupledTraceGrad A J X).trace = 2 * coupledTraceObj A J X := by
  rw [trace_conjTranspose_mul_coupledTraceGrad hA J X, RCLike.ofReal_re]

/-- Exact quadratic expansion of `Matrix.coupledTraceObj` around `X` when every `A i` is
Hermitian:
`coupledTraceObj A J X_hat - coupledTraceObj A J X =
  RCLike.re ((X_hat - X)ᴴ * coupledTraceGrad A J X).trace + coupledTraceObj A J (X_hat - X)`. -/
theorem coupledTraceObj_sub_eq_re_trace_add {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).IsHermitian) (J : (i : ι) → Matrix k (r i) 𝕜) (X X_hat : Matrix n k 𝕜) :
    coupledTraceObj A J X_hat - coupledTraceObj A J X =
      RCLike.re ((X_hat - X)ᴴ * coupledTraceGrad A J X).trace +
        coupledTraceObj A J (X_hat - X) := by
  let E : Matrix n k 𝕜 := X_hat - X; have hXhat : X_hat = X + E := by simp [E]
  rw [hXhat, coupledTraceObj_def, coupledTraceObj_def, coupledTraceObj_def, coupledTraceGrad_def,
    Matrix.mul_sum, Matrix.trace_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdecomp :
      (((X + E) * J i)ᴴ * A i * ((X + E) * J i)).trace - ((X * J i)ᴴ * A i * (X * J i)).trace =
        ((X * J i)ᴴ * A i * (E * J i)).trace + ((E * J i)ᴴ * A i * (X * J i)).trace +
          ((E * J i)ᴴ * A i * (E * J i)).trace := by
    simp only [Matrix.add_mul, conjTranspose_add, Matrix.mul_add, trace_add]; ring
  simp only [add_sub_cancel_left]
  rw [← map_sub, hdecomp, map_add, re_trace_conjTranspose_mul_grad_term (hA i) (J i) E X]

section Frechet

open scoped Matrix.Norms.Frobenius

/-- The `ℝ`-continuous linear functional `E ↦ RCLike.re (Eᴴ * coupledTraceGrad A J X).trace`,
representing the Fréchet derivative of `Matrix.coupledTraceObj A J` at `X` under the Frobenius
norm. -/
@[expose]
noncomputable def coupledTraceFDerivCLM (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X : Matrix n k 𝕜) : Matrix n k 𝕜 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun E ↦ RCLike.re (Eᴴ * coupledTraceGrad A J X).trace
      map_add' := fun E₁ E₂ ↦ by rw [conjTranspose_add, Matrix.add_mul, trace_add, map_add]
      map_smul' := fun c E ↦ by
        have hsmul : (c • E)ᴴ = (c : 𝕜) • Eᴴ := by
          ext a b
          simp only [conjTranspose_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
            smul_eq_mul, star_mul', RCLike.star_def, RCLike.conj_ofReal]
        rw [hsmul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RCLike.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul] }
    ‖coupledTraceGrad A J X‖
    fun E ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← frobenius_inner_eq_trace_conjTranspose_mul]
      exact (RCLike.norm_re_le_norm _).trans
        ((norm_inner_le_norm E (coupledTraceGrad A J X)).trans_eq (mul_comm _ _))

/-- Definitional expansion of `Matrix.coupledTraceFDerivCLM` as a function on `Matrix n k 𝕜`. -/
theorem coupledTraceFDerivCLM_def (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X : Matrix n k 𝕜) :
    (coupledTraceFDerivCLM A J X : Matrix n k 𝕜 → ℝ) =
      fun E ↦ RCLike.re (Eᴴ * coupledTraceGrad A J X).trace := rfl

/-- Pointwise evaluation of `Matrix.coupledTraceFDerivCLM`. -/
@[simp, grind =]
theorem coupledTraceFDerivCLM_apply (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    (X E : Matrix n k 𝕜) :
    coupledTraceFDerivCLM A J X E = RCLike.re (Eᴴ * coupledTraceGrad A J X).trace := rfl

/-- **Fréchet derivative of `Matrix.coupledTraceObj`**: when every `A i` is Hermitian, the real
Fréchet derivative of `coupledTraceObj A J` at `X` under the Frobenius norm is
`coupledTraceFDerivCLM A J X`. -/
theorem hasFDerivAt_coupledTraceObj {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).IsHermitian)
    (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) :
    HasFDerivAt (coupledTraceObj A J) (coupledTraceFDerivCLM A J X) X := by
  have hiff := @hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix n k 𝕜)
    frobeniusNormedAddCommGroup frobeniusNormedSpace ℝ _ _
    (coupledTraceObj A J) (coupledTraceFDerivCLM A J X) X
  let C : ℝ := ∑ i : ι, (Fintype.card (r i) : ℝ) * (‖J i‖ ^ 2 * ‖A i‖)
  have hbound : ∀ E : Matrix n k 𝕜, ‖coupledTraceObj A J E‖ ≤ C * ‖E‖ ^ 2 := fun E ↦ by
    rw [Real.norm_eq_abs, coupledTraceObj_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    let M : Matrix (r i) (r i) 𝕜 := (E * J i)ᴴ * A i * (E * J i)
    have htr : |RCLike.re M.trace| ≤ (Fintype.card (r i) : ℝ) * ‖M‖ := by
      refine (RCLike.abs_re_le_norm M.trace).trans ?_
      change ‖∑ a : r i, M a a‖ ≤ (Fintype.card (r i) : ℝ) * ‖M‖
      refine (norm_sum_le _ _).trans ?_
      calc ∑ _ : r i, ‖M _ _‖ ≤ ∑ _ : r i, ‖M‖ :=
            Finset.sum_le_sum fun a _ ↦ norm_apply_le_frobenius_norm M a a
        _ = (Fintype.card (r i) : ℝ) * ‖M‖ := by simp
    have hM_norm : ‖M‖ ≤ ‖J i‖ ^ 2 * ‖A i‖ * ‖E‖ ^ 2 := by
      calc ‖(E * J i)ᴴ * A i * (E * J i)‖
          ≤ ‖(E * J i)ᴴ * A i‖ * ‖E * J i‖ := frobenius_norm_mul _ _
        _ ≤ (‖(E * J i)ᴴ‖ * ‖A i‖) * (‖E‖ * ‖J i‖) :=
            mul_le_mul (frobenius_norm_mul _ _) (frobenius_norm_mul _ _)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖E * J i‖ * ‖A i‖) * (‖E‖ * ‖J i‖) := by rw [frobenius_norm_conjTranspose]
        _ ≤ (‖E‖ * ‖J i‖ * ‖A i‖) * (‖E‖ * ‖J i‖) := by
            have hEJ : ‖E * J i‖ ≤ ‖E‖ * ‖J i‖ := frobenius_norm_mul E (J i); gcongr
        _ = ‖J i‖ ^ 2 * ‖A i‖ * ‖E‖ ^ 2 := by ring
    calc |RCLike.re M.trace| ≤ (Fintype.card (r i) : ℝ) * ‖M‖ := htr
      _ ≤ (Fintype.card (r i) : ℝ) * (‖J i‖ ^ 2 * ‖A i‖ * ‖E‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hM_norm (Nat.cast_nonneg _)
      _ = (Fintype.card (r i) : ℝ) * (‖J i‖ ^ 2 * ‖A i‖) * ‖E‖ ^ 2 := by ring
  have hmain : (fun E : Matrix n k 𝕜 ↦ coupledTraceObj A J E) =o[𝓝 0] (fun E ↦ E) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hcont : ContinuousAt (fun E : Matrix n k 𝕜 ↦ C * ‖E‖) 0 :=
      (continuous_const.mul continuous_norm).continuousAt
    have hlt : C * ‖(0 : Matrix n k 𝕜)‖ < c := by simpa using hc
    filter_upwards [hcont.eventually_lt continuousAt_const hlt] with E hE
    calc ‖coupledTraceObj A J E‖ ≤ C * ‖E‖ ^ 2 := hbound E
      _ = (C * ‖E‖) * ‖E‖ := by ring
      _ ≤ c * ‖E‖ := mul_le_mul_of_nonneg_right hE.le (norm_nonneg E)
  refine hiff.mpr (hmain.congr_left fun E ↦ ?_)
  have hexp := coupledTraceObj_sub_eq_re_trace_add hA J X (X + E)
  simp only [add_sub_cancel_left] at hexp
  change coupledTraceObj A J E =
    coupledTraceObj A J (X + E) - coupledTraceObj A J X -
      RCLike.re (Eᴴ * coupledTraceGrad A J X).trace
  linarith

end Frechet

/-- **First-order convexity inequality for sum of coupled traces**: when every `A i` is positive
semidefinite, for arbitrary matrices `X X_hat : Matrix n k 𝕜`, any gain `η` in the linearized
inner product `RCLike.re (X_hatᴴ * coupledTraceGrad A J X).trace ≥
  RCLike.re (Xᴴ * coupledTraceGrad A J X).trace + η`
transfers unconditionally to at least `η` gain in `coupledTraceObj`. -/
theorem coupledTraceObj_ge_of_re_trace_ge {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    (J : (i : ι) → Matrix k (r i) 𝕜) {X X_hat : Matrix n k 𝕜} {η : ℝ}
    (hlin : RCLike.re (Xᴴ * coupledTraceGrad A J X).trace + η ≤
      RCLike.re (X_hatᴴ * coupledTraceGrad A J X).trace) :
    coupledTraceObj A J X + η ≤ coupledTraceObj A J X_hat := by
  have hHerm : ∀ i, (A i).IsHermitian := fun i ↦ (hA i).isHermitian
  have hexp := coupledTraceObj_sub_eq_re_trace_add hHerm J X X_hat
  have hre : RCLike.re ((X_hat - X)ᴴ * coupledTraceGrad A J X).trace =
      RCLike.re (X_hatᴴ * coupledTraceGrad A J X).trace -
        RCLike.re (Xᴴ * coupledTraceGrad A J X).trace := by
    rw [conjTranspose_sub, Matrix.sub_mul, trace_sub, map_sub]
  linarith [coupledTraceObj_nonneg hA J (X_hat - X)]

end QuadraticAndFDeriv

/-! ### 3. KKT / Polar Optimality and Global Attainment -/

section KKTOptimality

section KKTBasic

variable {𝕜 ι n k : Type*} {r : ι → Type*} [Fintype ι] [Fintype n] [Fintype k]
  [∀ i, Fintype (r i)] [DecidableEq k]

/-- First-order KKT stationarity predicate for maximizing `coupledTraceObj A J` over
`unitaryColsSet 𝕜 n k`: `X.IsUnitaryCols` and there exists Hermitian `Λ` with
`coupledTraceGrad A J X = X * Λ`. -/
@[expose]
def IsCoupledTraceKKT [Semiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜)
    (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) : Prop :=
  X.IsUnitaryCols ∧ ∃ Λ : Matrix k k 𝕜, Λ.IsHermitian ∧ coupledTraceGrad A J X = X * Λ

/-- Definitional expansion of `Matrix.IsCoupledTraceKKT`. -/
theorem isCoupledTraceKKT_def [Semiring 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜)
    (J : (i : ι) → Matrix k (r i) 𝕜) (X : Matrix n k 𝕜) :
    IsCoupledTraceKKT A J X ↔
      X.IsUnitaryCols ∧ ∃ Λ : Matrix k k 𝕜, Λ.IsHermitian ∧ coupledTraceGrad A J X = X * Λ :=
  Iff.rfl

/-- Characterization of `Matrix.IsCoupledTraceKKT`. -/
theorem isCoupledTraceKKT_iff [Semiring 𝕜] [StarRing 𝕜] {A : ι → Matrix n n 𝕜}
    {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜} :
    IsCoupledTraceKKT A J X ↔
      X.IsUnitaryCols ∧ ∃ Λ : Matrix k k 𝕜, Λ.IsHermitian ∧ coupledTraceGrad A J X = X * Λ :=
  Iff.rfl

/-- A KKT point has unitary columns (`Xᴴ * X = 1`). -/
theorem IsCoupledTraceKKT.isUnitaryCols [Semiring 𝕜] [StarRing 𝕜] {A : ι → Matrix n n 𝕜}
    {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜} (h : IsCoupledTraceKKT A J X) :
    X.IsUnitaryCols := h.1

/-- At a KKT point, the Lagrange multiplier matrix `Λ` equals `Xᴴ * coupledTraceGrad A J X`,
so `coupledTraceGrad A J X = X * (Xᴴ * coupledTraceGrad A J X)`. -/
theorem IsCoupledTraceKKT.eq_mul_conjTranspose_mul [Semiring 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜}
    (h : IsCoupledTraceKKT A J X) :
    coupledTraceGrad A J X = X * (Xᴴ * coupledTraceGrad A J X) := by
  obtain ⟨hX, _, _, hgrad⟩ := h; rwa [hX.conjTranspose_mul_of_eq_mul hgrad]

/-- At a KKT point, `Xᴴ * coupledTraceGrad A J X` is Hermitian. -/
theorem IsCoupledTraceKKT.isHermitian_conjTranspose_mul [Semiring 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜}
    (h : IsCoupledTraceKKT A J X) : (Xᴴ * coupledTraceGrad A J X).IsHermitian := by
  obtain ⟨hX, _, hΛ, hgrad⟩ := h; rwa [hX.conjTranspose_mul_of_eq_mul hgrad]

/-- Every unitary polar-factor fixed point `(coupledTraceGrad A J X).IsUnitaryPolarFactor X` is a
coupled-trace KKT point. -/
theorem IsUnitaryPolarFactor.isCoupledTraceKKT [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜}
    (h : (coupledTraceGrad A J X).IsUnitaryPolarFactor X) : IsCoupledTraceKKT A J X :=
  ⟨h.isUnitaryCols, Xᴴ * coupledTraceGrad A J X,
    h.posSemidef_conjTranspose_mul.isHermitian, h.eq_mul_conjTranspose_mul⟩

end KKTBasic

section GlobalMax

variable {𝕜 ι n k : Type*} {r : ι → Type*} [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k]
  [∀ i, Fintype (r i)] [DecidableEq k]

/-- **Polar optimality at a global maximizer**: if every `A i` is positive semidefinite and
`X ∈ unitaryColsSet 𝕜 n k` maximizes `coupledTraceObj A J` globally over `unitaryColsSet 𝕜 n k`,
then `X` is a unitary polar factor of `coupledTraceGrad A J X` (and in particular a KKT point). -/
theorem isUnitaryPolarFactor_coupledTraceGrad_of_isMaxOn {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜}
    (hX : X ∈ unitaryColsSet 𝕜 n k)
    (hmax : IsMaxOn (coupledTraceObj A J) (unitaryColsSet 𝕜 n k) X) :
    (coupledTraceGrad A J X).IsUnitaryPolarFactor X := by
  have hXu : X.IsUnitaryCols := mem_unitaryColsSet_iff.mp hX
  let H := coupledTraceGrad A J X
  obtain ⟨P, hP⟩ := exists_isUnitaryPolarFactor hXu.card_le H
  have hP_mem : P ∈ unitaryColsSet 𝕜 n k := mem_unitaryColsSet_iff.mpr hP.isUnitaryCols
  let η : ℝ := schattenNorm 1 H - RCLike.re (Xᴴ * H).trace
  have hlin : RCLike.re (Xᴴ * H).trace + η ≤ RCLike.re (Pᴴ * H).trace := by
    rw [hP.re_trace_conjTranspose_mul_eq]; dsimp only [η]; linarith
  have hobj_ge : coupledTraceObj A J X + η ≤ coupledTraceObj A J P :=
    coupledTraceObj_ge_of_re_trace_ge hA J hlin
  have hobj_le : coupledTraceObj A J P ≤ coupledTraceObj A J X := hmax hP_mem
  have hη_nonneg : 0 ≤ η := sub_nonneg.mpr (re_trace_conjTranspose_mul_le_schattenNorm_one hXu H)
  have hη_zero : η = 0 := le_antisymm (by linarith) hη_nonneg
  exact (re_trace_conjTranspose_mul_eq_schattenNorm_one_iff hXu H).mp (sub_eq_zero.mp hη_zero).symm

/-- Any global maximizer of `coupledTraceObj A J` on `unitaryColsSet 𝕜 n k` (with `PosSemidef`
matrices `A i`) satisfies `IsCoupledTraceKKT A J X`. -/
theorem isCoupledTraceKKT_of_isMaxOn {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    {J : (i : ι) → Matrix k (r i) 𝕜} {X : Matrix n k 𝕜} (hX : X ∈ unitaryColsSet 𝕜 n k)
    (hmax : IsMaxOn (coupledTraceObj A J) (unitaryColsSet 𝕜 n k) X) : IsCoupledTraceKKT A J X :=
  (isUnitaryPolarFactor_coupledTraceGrad_of_isMaxOn hA hX hmax).isCoupledTraceKKT

/-- **Existence of a global maximizer**: whenever `Fintype.card k ≤ Fintype.card n`,
`coupledTraceObj A J` attains its global maximum on `unitaryColsSet 𝕜 n k`. -/
theorem exists_isMaxOn_coupledTraceObj (hcard : Fintype.card k ≤ Fintype.card n)
    (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜) :
    ∃ X ∈ unitaryColsSet 𝕜 n k, IsMaxOn (coupledTraceObj A J) (unitaryColsSet 𝕜 n k) X :=
  (isCompact_unitaryColsSet 𝕜 n k).exists_isMaxOn
    ((unitaryColsSet_nonempty_iff 𝕜 n k).mpr hcard)
    (continuous_coupledTraceObj A J).continuousOn

end GlobalMax

end KKTOptimality

/-! ### 4. Self-Consistent-Field (SCF) Polar Iteration and Global Convergence -/

section SCFIteration

section SCFDef

variable {𝕜 ι n k : Type*} {r : ι → Type*} [Fintype ι] [Fintype n] [Fintype k]
  [∀ i, Fintype (r i)] [DecidableEq k]

/-- Predicate asserting that `X : ℕ → Matrix n k 𝕜` is an SCF polar-decomposition iteration sequence
for `(A, J)`: `X 0` has unitary columns and each `X (j + 1)` is a unitary polar factor of
`coupledTraceGrad A J (X j)`. -/
@[expose]
def IsCoupledTraceSCFSeq [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜)
    (J : (i : ι) → Matrix k (r i) 𝕜) (X : ℕ → Matrix n k 𝕜) : Prop :=
  (X 0).IsUnitaryCols ∧ ∀ j : ℕ, (coupledTraceGrad A J (X j)).IsUnitaryPolarFactor (X (j + 1))

/-- Definitional expansion of `Matrix.IsCoupledTraceSCFSeq`. -/
theorem isCoupledTraceSCFSeq_def [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] (A : ι → Matrix n n 𝕜)
    (J : (i : ι) → Matrix k (r i) 𝕜) (X : ℕ → Matrix n k 𝕜) :
    IsCoupledTraceSCFSeq A J X ↔
      (X 0).IsUnitaryCols ∧
        ∀ j : ℕ, (coupledTraceGrad A J (X j)).IsUnitaryPolarFactor (X (j + 1)) := Iff.rfl

/-- Characterization of `Matrix.IsCoupledTraceSCFSeq`. -/
theorem isCoupledTraceSCFSeq_iff [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜} :
    IsCoupledTraceSCFSeq A J X ↔
      (X 0).IsUnitaryCols ∧
        ∀ j : ℕ, (coupledTraceGrad A J (X j)).IsUnitaryPolarFactor (X (j + 1)) := Iff.rfl

/-- Every iterate of an SCF sequence has unitary columns. -/
theorem IsCoupledTraceSCFSeq.isUnitaryCols [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (h : IsCoupledTraceSCFSeq A J X) (j : ℕ) : (X j).IsUnitaryCols := by
  cases j with | zero => exact h.1 | succ m => exact (h.2 m).isUnitaryCols

/-- Every iterate of an SCF sequence lies in `Matrix.unitaryColsSet`. -/
theorem IsCoupledTraceSCFSeq.mem_unitaryColsSet [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (h : IsCoupledTraceSCFSeq A J X) (j : ℕ) : X j ∈ unitaryColsSet 𝕜 n k :=
  mem_unitaryColsSet_iff.mpr (h.isUnitaryCols j)

/-- Step `j + 1` of an SCF sequence is a unitary polar factor of `coupledTraceGrad A J (X j)`. -/
theorem IsCoupledTraceSCFSeq.isUnitaryPolarFactor [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {A : ι → Matrix n n 𝕜} {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (h : IsCoupledTraceSCFSeq A J X) (j : ℕ) :
    (coupledTraceGrad A J (X j)).IsUnitaryPolarFactor (X (j + 1)) := h.2 j

end SCFDef

section SCFConvergence

variable {𝕜 ι n k : Type*} {r : ι → Type*} [RCLike 𝕜] [Fintype ι] [Fintype n] [Fintype k]
  [∀ i, Fintype (r i)] [DecidableEq k]

/-- From any starting matrix `X₀` with unitary columns, there exists an SCF polar-decomposition
sequence starting at `X₀`. -/
theorem exists_isCoupledTraceSCFSeq (A : ι → Matrix n n 𝕜) (J : (i : ι) → Matrix k (r i) 𝕜)
    {X₀ : Matrix n k 𝕜} (hX₀ : X₀.IsUnitaryCols) :
    ∃ X : ℕ → Matrix n k 𝕜, X 0 = X₀ ∧ IsCoupledTraceSCFSeq A J X := by
  have hcard : Fintype.card k ≤ Fintype.card n := hX₀.card_le
  let step : Matrix n k 𝕜 → Matrix n k 𝕜 :=
    fun Y ↦ (exists_isUnitaryPolarFactor hcard (coupledTraceGrad A J Y)).choose
  let X : ℕ → Matrix n k 𝕜 := Nat.rec X₀ fun _ prev ↦ step prev
  exact ⟨X, rfl, hX₀, fun j ↦
    (exists_isUnitaryPolarFactor hcard (coupledTraceGrad A J (X j))).choose_spec⟩

/-- **Single-step SCF ascent**: for any unitary polar factor `X_next` of
`H = coupledTraceGrad A J X_prev` (regardless of polar non-uniqueness when `H` is
rank-deficient), the trace gap `η = ‖H‖_1 - re tr(X_prevᴴ H)` satisfies `0 ≤ η`,
`η = 0 ↔ H.IsUnitaryPolarFactor X_prev`, and
`coupledTraceObj A J X_next ≥ coupledTraceObj A J X_prev + η`. -/
theorem coupledTraceSCF_step_ascent {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    {J : (i : ι) → Matrix k (r i) 𝕜} {X_prev X_next : Matrix n k 𝕜}
    (hprev : X_prev.IsUnitaryCols)
    (hnext : (coupledTraceGrad A J X_prev).IsUnitaryPolarFactor X_next) :
    0 ≤ schattenNorm 1 (coupledTraceGrad A J X_prev) -
          RCLike.re (X_prevᴴ * coupledTraceGrad A J X_prev).trace ∧
      (schattenNorm 1 (coupledTraceGrad A J X_prev) -
          RCLike.re (X_prevᴴ * coupledTraceGrad A J X_prev).trace = 0 ↔
        (coupledTraceGrad A J X_prev).IsUnitaryPolarFactor X_prev) ∧
      coupledTraceObj A J X_prev +
          (schattenNorm 1 (coupledTraceGrad A J X_prev) -
            RCLike.re (X_prevᴴ * coupledTraceGrad A J X_prev).trace) ≤
        coupledTraceObj A J X_next := by
  let H := coupledTraceGrad A J X_prev
  let η : ℝ := schattenNorm 1 H - RCLike.re (X_prevᴴ * H).trace
  have hη_nonneg : 0 ≤ η := sub_nonneg.mpr (re_trace_conjTranspose_mul_le_schattenNorm_one hprev H)
  have hη_zero : η = 0 ↔ H.IsUnitaryPolarFactor X_prev := by
    rw [show η = 0 ↔ RCLike.re (X_prevᴴ * H).trace = schattenNorm 1 H from
      sub_eq_zero.trans eq_comm]
    exact re_trace_conjTranspose_mul_eq_schattenNorm_one_iff hprev H
  have hlin : RCLike.re (X_prevᴴ * H).trace + η ≤ RCLike.re (X_nextᴴ * H).trace := by
    rw [hnext.re_trace_conjTranspose_mul_eq]; dsimp only [η]; linarith
  exact ⟨hη_nonneg, hη_zero, coupledTraceObj_ge_of_re_trace_ge hA J hlin⟩

/-- **SCF monotonicity**: along any SCF sequence for positive-semidefinite `A i`, the objective
`coupledTraceObj A J (X j)` is monotonically increasing. -/
theorem coupledTraceSCF_monotone {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) :
    Monotone (fun j ↦ coupledTraceObj A J (X j)) :=
  monotone_nat_of_le_succ fun j ↦ by
    obtain ⟨hη_nonneg, _, hasc⟩ :=
      coupledTraceSCF_step_ascent hA (hSCF.isUnitaryCols j) (hSCF.isUnitaryPolarFactor j)
    linarith

/-- **SCF objective convergence**: along any SCF sequence for positive-semidefinite `A i`,
`coupledTraceObj A J (X j)` converges to `⨆ j, coupledTraceObj A J (X j)`. -/
theorem coupledTraceSCF_tendsto_obj {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) :
    Filter.Tendsto (fun j ↦ coupledTraceObj A J (X j)) Filter.atTop
      (𝓝 (⨆ j, coupledTraceObj A J (X j))) := by
  obtain ⟨M, hM⟩ := coupledTraceObj_bddAbove_on_unitaryColsSet A J
  refine tendsto_atTop_ciSup (coupledTraceSCF_monotone hA hSCF) ?_
  exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨X j, hSCF.mem_unitaryColsSet j, rfl⟩⟩

/-- **Accumulation-point polar optimality**: any cluster point `X_star` of an SCF sequence `X`
(for positive-semidefinite `A i`) satisfies `(coupledTraceGrad A J X_star).IsUnitaryPolarFactor
X_star`. -/
theorem coupledTraceSCF_isUnitaryPolarFactor_of_mapClusterPt {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) {X_star : Matrix n k 𝕜}
    (hcluster : MapClusterPt X_star Filter.atTop X) :
    (coupledTraceGrad A J X_star).IsUnitaryPolarFactor X_star := by
  have hX_star_mem : X_star ∈ unitaryColsSet 𝕜 n k :=
    (isClosed_unitaryColsSet 𝕜 n k).mem_of_mapClusterPt hcluster
      (Eventually.of_forall hSCF.mem_unitaryColsSet)
  have hX_star : X_star.IsUnitaryCols := mem_unitaryColsSet_iff.mp hX_star_mem
  obtain ⟨u, hu_le, hu_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hu_mem1 : unitaryColsSet 𝕜 n k ∈ u.map (fun j ↦ X (j + 1)) :=
    Filter.mem_map.mpr (Eventually.of_forall fun j ↦ hSCF.mem_unitaryColsSet (j + 1))
  obtain ⟨X_next_star, _, hnext_lim⟩ :=
    (isCompact_unitaryColsSet 𝕜 n k).ultrafilter_le_nhds' (u.map (fun j ↦ X (j + 1))) hu_mem1
  have hgrad_lim : Tendsto (fun j ↦ coupledTraceGrad A J (X j)) u
      (𝓝 (coupledTraceGrad A J X_star)) :=
    (continuous_coupledTraceGrad A J).continuousAt.tendsto.comp hu_lim
  have hpol_next : (coupledTraceGrad A J X_star).IsUnitaryPolarFactor X_next_star :=
    IsUnitaryPolarFactor.of_tendsto hgrad_lim hnext_lim hSCF.isUnitaryPolarFactor
  have hobj_lim := coupledTraceSCF_tendsto_obj hA hSCF
  have hobj_star : coupledTraceObj A J X_star = ⨆ j, coupledTraceObj A J (X j) :=
    tendsto_nhds_unique ((continuous_coupledTraceObj A J).continuousAt.tendsto.comp hu_lim)
      (hobj_lim.mono_left hu_le)
  have hobj_next_star : coupledTraceObj A J X_next_star = ⨆ j, coupledTraceObj A J (X j) :=
    tendsto_nhds_unique ((continuous_coupledTraceObj A J).continuousAt.tendsto.comp hnext_lim)
      ((hobj_lim.comp (tendsto_add_atTop_nat 1)).mono_left hu_le)
  obtain ⟨hη_nonneg, hη_zero, hasc⟩ := coupledTraceSCF_step_ascent hA hX_star hpol_next
  rw [hobj_star, hobj_next_star] at hasc; exact hη_zero.mp (le_antisymm (by linarith) hη_nonneg)

/-- Every cluster point of an SCF sequence satisfies `IsCoupledTraceKKT`. -/
theorem coupledTraceSCF_isCoupledTraceKKT_of_mapClusterPt {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) {X_star : Matrix n k 𝕜}
    (hcluster : MapClusterPt X_star Filter.atTop X) : IsCoupledTraceKKT A J X_star :=
  (coupledTraceSCF_isUnitaryPolarFactor_of_mapClusterPt hA hSCF hcluster).isCoupledTraceKKT

open scoped Matrix.Norms.Frobenius in
/-- **Full-sequence convergence from an isolated full-rank accumulation point**: if `X_star` is an
isolated cluster point of an SCF sequence `X` (under `Matrix.Norms.Frobenius`) and
`(coupledTraceGrad A J X_star).rank = Fintype.card k`, then `X` converges to `X_star`. -/
theorem coupledTraceSCF_tendsto_of_isIsolatedClusterPt {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) {X_star : Matrix n k 𝕜}
    (hiso : Metric.IsIsolatedClusterPt X X_star)
    (hrank : (coupledTraceGrad A J X_star).rank = Fintype.card k) :
    Filter.Tendsto X Filter.atTop (𝓝 X_star) := by
  have : FirstCountableTopology (Matrix n k 𝕜) :=
    inferInstanceAs (FirstCountableTopology (n → k → 𝕜))
  have hpol_star := coupledTraceSCF_isUnitaryPolarFactor_of_mapClusterPt hA hSCF hiso.mapClusterPt
  have hsub := (subsingleton_isUnitaryPolarFactor_iff_rank_eq
    hpol_star.isUnitaryCols.card_le (coupledTraceGrad A J X_star)).mpr hrank
  refine Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_range_subseq
    ⟨unitaryColsSet 𝕜 n k, isCompact_unitaryColsSet 𝕜 n k, hSCF.mem_unitaryColsSet⟩ hiso ?_
  intro φ _ hφ_lim
  obtain ⟨X_next_star, _, ψ, hψ_strict, hψ_lim⟩ :=
    (isCompact_unitaryColsSet 𝕜 n k).tendsto_subseq fun m ↦ hSCF.mem_unitaryColsSet (φ m + 1)
  have hφψ_lim : Tendsto (fun m ↦ X (φ (ψ m))) atTop (𝓝 X_star) :=
    hφ_lim.comp hψ_strict.tendsto_atTop
  have hgrad_lim : Tendsto (fun m ↦ coupledTraceGrad A J (X (φ (ψ m)))) atTop
      (𝓝 (coupledTraceGrad A J X_star)) :=
    (continuous_coupledTraceGrad A J).continuousAt.tendsto.comp hφψ_lim
  have hpol_next : (coupledTraceGrad A J X_star).IsUnitaryPolarFactor X_next_star :=
    IsUnitaryPolarFactor.of_tendsto hgrad_lim hψ_lim fun m ↦ hSCF.isUnitaryPolarFactor (φ (ψ m))
  have hnext_eq : X_next_star = X_star := hsub hpol_next hpol_star
  have hψ_lim' : Tendsto (fun m ↦ X (φ (ψ m) + 1)) atTop (𝓝 X_star) := hnext_eq ▸ hψ_lim
  refine ⟨ψ, hψ_strict, ?_⟩
  simpa [dist_self] using hφψ_lim.dist hψ_lim'

/-- **Summability of the trace-duality ascent gaps** along any SCF sequence. -/
theorem coupledTraceSCF_summable_gap {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef)
    {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) :
    Summable fun j ↦
      schattenNorm 1 (coupledTraceGrad A J (X j)) -
        RCLike.re ((X j)ᴴ * coupledTraceGrad A J (X j)).trace := by
  obtain ⟨M, hM⟩ := coupledTraceObj_bddAbove_on_unitaryColsSet A J
  have hgap : ∀ j,
      0 ≤ schattenNorm 1 (coupledTraceGrad A J (X j)) -
          RCLike.re ((X j)ᴴ * coupledTraceGrad A J (X j)).trace ∧
        schattenNorm 1 (coupledTraceGrad A J (X j)) -
            RCLike.re ((X j)ᴴ * coupledTraceGrad A J (X j)).trace ≤
          coupledTraceObj A J (X (j + 1)) - coupledTraceObj A J (X j) := fun j ↦ by
    obtain ⟨hnn, _, hasc⟩ :=
      coupledTraceSCF_step_ascent hA (hSCF.isUnitaryCols j) (hSCF.isUnitaryPolarFactor j)
    exact ⟨hnn, by linarith⟩
  refine summable_of_sum_range_le (c := M - coupledTraceObj A J (X 0))
    (fun j ↦ (hgap j).1) fun N ↦ ?_
  calc ∑ j ∈ Finset.range N,
        (schattenNorm 1 (coupledTraceGrad A J (X j)) -
          RCLike.re ((X j)ᴴ * coupledTraceGrad A J (X j)).trace)
      ≤ ∑ j ∈ Finset.range N, (coupledTraceObj A J (X (j + 1)) - coupledTraceObj A J (X j)) :=
          Finset.sum_le_sum fun j _ ↦ (hgap j).2
    _ = coupledTraceObj A J (X N) - coupledTraceObj A J (X 0) :=
          Finset.sum_range_sub (fun j ↦ coupledTraceObj A J (X j)) N
    _ ≤ M - coupledTraceObj A J (X 0) :=
          sub_le_sub_right (hM ⟨X N, hSCF.mem_unitaryColsSet N, rfl⟩) _

/-- **Summability of weighted squared subspace `sin Θ` steps**: along any SCF sequence for
positive-semidefinite `A i`,
`∑ j, σ_min(ℋ(X j)) * ‖sin Θ(range (X (j + 1)), range (X j))‖_F^2 < ∞`. -/
theorem coupledTraceSCF_summable_sq_sinThetaFrobenius {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) :
    Summable fun j ↦
      (coupledTraceGrad A J (X j)).toEuclideanLin.minimalStretch *
        ((LinearMap.range (X (j + 1)).toEuclideanLin).sinThetaFrobenius
          (LinearMap.range (X j).toEuclideanLin)) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (LinearMap.minimalStretch_nonneg _) (sq_nonneg _))
    (fun j ↦ (hSCF.isUnitaryPolarFactor j).minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul
      (hSCF.isUnitaryCols j))
    ((coupledTraceSCF_summable_gap hA hSCF).mul_left 2)

open scoped Matrix.Norms.Frobenius in
/-- **Summability of normalized KKT projection residuals**: along any SCF sequence for
positive-semidefinite `A i`,
`∑ j, σ_min(ℋ(X j)) * ‖ℋ(X j) - X j * ((X j)ᴴ * ℋ(X j))‖_F^2 / ‖ℋ(X j)‖_F^2 < ∞`. -/
theorem coupledTraceSCF_summable_proj_residual {A : ι → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) {J : (i : ι) → Matrix k (r i) 𝕜} {X : ℕ → Matrix n k 𝕜}
    (hSCF : IsCoupledTraceSCFSeq A J X) :
    Summable fun j ↦
      (coupledTraceGrad A J (X j)).toEuclideanLin.minimalStretch *
        (‖coupledTraceGrad A J (X j) -
            X j * ((X j)ᴴ * coupledTraceGrad A J (X j))‖ ^ 2 /
          ‖coupledTraceGrad A J (X j)‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (LinearMap.minimalStretch_nonneg _)
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun j ↦ mul_le_mul_of_nonneg_left
      ((hSCF.isUnitaryPolarFactor j).frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius
        (hSCF.isUnitaryCols j))
      (LinearMap.minimalStretch_nonneg _))
    (coupledTraceSCF_summable_sq_sinThetaFrobenius hA hSCF)

end SCFConvergence

end SCFIteration

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` over `ℂ` and `ℝ` -/

section Witnesses

private lemma isUnitaryCols_fin_two_of_cols {v₀ v₁ : Fin 2 → ℂ}
    (h0 : star v₀ 0 * v₀ 0 + star v₀ 1 * v₀ 1 = 1)
    (h1 : star v₁ 0 * v₁ 0 + star v₁ 1 * v₁ 1 = 1)
    (h01 : star v₀ 0 * v₁ 0 + star v₀ 1 * v₁ 1 = 0) :
    (Matrix.of fun i j : Fin 2 ↦ if j = 0 then v₀ i else v₁ i).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext a b
  have h10 : star v₁ 0 * v₀ 0 + star v₁ 1 * v₀ 1 = 0 := by
    simpa [mul_comm] using congrArg star h01
  fin_cases a <;> fin_cases b <;>
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using
      (by first | exact h0 | exact h01 | exact h10 | exact h1)

/-- **Rank-deficient SCF strict-ascent witness on `Fin 2` over `ℂ`**: with rank-1 complex Hermitian
PSD matrix `A 0 = v vᴴ` (`v = ![3, 4 * I]`), `A 1 = diagonal ![0, 2]`, and shared column selector
`colSelection (fun _ : Fin 1 ↦ 0)`, starting at `X_prev = 1` yields a rank-1 gradient `H`
(`H.rank = 1 < 2`) admitting two distinct unitary polar factors `P₁ ≠ P₂`, exact trace gap `η = 12`,
and strict objective ascent `coupledTraceObj A J P₁ = 25 + 32 / 25 ≥ 9 + 12`. -/
theorem coupledTrace_rankDeficient_scf_fin_two_complex :
    let v : Fin 2 → ℂ := ![3, 4 * Complex.I]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![vecMulVec v (star v), diagonal ![0, 2]]
    let J : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
      fun _ ↦ colSelection (fun _ : Fin 1 ↦ (0 : Fin 2))
    let X_prev : Matrix (Fin 2) (Fin 2) ℂ := 1
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if j = 0 then ![3 / 5, 4 / 5 * Complex.I] i else ![-4 / 5 * Complex.I, -3 / 5] i
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if j = 0 then ![3 / 5, 4 / 5 * Complex.I] i else ![4 / 5 * Complex.I, 3 / 5] i
    let H := coupledTraceGrad A J X_prev
    (∀ i, (A i).PosSemidef) ∧ X_prev.IsUnitaryCols ∧ H.rank < 2 ∧
      H.IsUnitaryPolarFactor P₁ ∧ H.IsUnitaryPolarFactor P₂ ∧ P₁ ≠ P₂ ∧
      schattenNorm 1 H - RCLike.re (X_prevᴴ * H).trace = 12 ∧
      coupledTraceObj A J X_prev = 9 ∧ coupledTraceObj A J P₁ = 25 + 32 / 25 ∧
      coupledTraceObj A J X_prev + (schattenNorm 1 H - RCLike.re (X_prevᴴ * H).trace) ≤
        coupledTraceObj A J P₁ := by
  extract_lets v A J X_prev P₁ P₂ H
  have hA : ∀ i, (A i).PosSemidef := fun i ↦ by
    fin_cases i
    · simpa [A] using posSemidef_vecMulVec_self_star v
    · exact posSemidef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hP₁_cols : P₁.IsUnitaryCols := isUnitaryCols_fin_two_of_cols
    (Complex.ext (by simp; norm_num) (by simp)) (Complex.ext (by simp; norm_num) (by simp))
    (Complex.ext (by simp) (by simp; norm_num))
  have hP₂_cols : P₂.IsUnitaryCols := isUnitaryCols_fin_two_of_cols
    (Complex.ext (by simp; norm_num) (by simp)) (Complex.ext (by simp; norm_num) (by simp))
    (Complex.ext (by simp) (by simp; norm_num))
  let Λ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![30, 0]
  have hΛ : Λ.PosSemidef := posSemidef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hH_eq : H = Matrix.of ![![18, 0], ![24 * Complex.I, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [H, coupledTraceGrad_def, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, colSelection_apply,
        vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply, A, J, X_prev, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, of_apply, smul_eq_mul, RCLike.star_def] <;>
      first | exact Complex.ext (by simp; norm_num) (by simp)
            | exact Complex.ext (by simp) (by simp; norm_num)
            | simp
  have hH_P₁ : H = P₁ * Λ := by
    rw [hH_eq]; ext a b; fin_cases a <;> fin_cases b <;>
      simp only [P₁, Λ, Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      first | exact Complex.ext (by simp; norm_num) (by simp)
            | exact Complex.ext (by simp) (by simp; norm_num)
            | simp
  have hP₁ : H.IsUnitaryPolarFactor P₁ := ⟨hP₁_cols, Λ, hΛ, hH_P₁⟩
  have hP₂ : H.IsUnitaryPolarFactor P₂ := by
    refine ⟨hP₂_cols, Λ, hΛ, ?_⟩
    rw [hH_eq]; ext a b; fin_cases a <;> fin_cases b <;>
      simp only [P₂, Λ, Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      first | exact Complex.ext (by simp; norm_num) (by simp)
            | exact Complex.ext (by simp) (by simp; norm_num)
            | simp
  have hne : P₁ ≠ P₂ := fun heq ↦ by
    have h11 := congrFun (congrFun heq 1) 1; simp [P₁, P₂] at h11; norm_num at h11
  have hrank : H.rank < 2 := by
    have hmul_zero : H *ᵥ ![0, 1] = 0 := by
      ext a; fin_cases a <;> simp [hH_eq, mulVec, dotProduct, Fin.sum_univ_two]
    have hadd := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hadd
    by_contra hge
    have hker0 : Module.finrank ℂ (LinearMap.ker H.mulVecLin) = 0 := by omega
    have h01 : (![0, 1] : Fin 2 → ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp ((Submodule.finrank_eq_zero.mp hker0) ▸ hmul_zero)
    have h1 := congrFun h01 1; simp at h1
  have hsch : schattenNorm 1 H = 30 := by
    rw [← hP₁.re_trace_conjTranspose_mul_eq, hP₁_cols.conjTranspose_mul_of_eq_mul hH_P₁]
    simp [Λ, Matrix.trace, Fin.sum_univ_two]
  have hXtr : RCLike.re (X_prevᴴ * H).trace = 18 := by
    simp [X_prev, hH_eq, Matrix.trace, Fin.sum_univ_two]
  have hobj_prev : coupledTraceObj A J X_prev = 9 := by
    simp only [coupledTraceObj_def, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      colSelection_apply, vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply, A, J,
      X_prev, v, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def]; norm_num
  have hobj_P₁ : coupledTraceObj A J P₁ = 25 + 32 / 25 := by
    have htr0 : ((P₁ * J 0)ᴴ * A 0 * (P₁ * J 0)).trace = (25 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Fin.sum_univ_two, conjTranspose_apply, colSelection_apply, vecMulVec_apply, P₁, J, A, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, of_apply, RCLike.star_def]
      exact Complex.ext (by simp [map_ofNat]; norm_num) (by simp [map_ofNat])
    have htr1 : ((P₁ * J 1)ᴴ * A 1 * (P₁ * J 1)).trace = (32 / 25 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Fin.sum_univ_two, conjTranspose_apply, colSelection_apply, Matrix.diagonal_apply, P₁, J,
        A, Matrix.cons_val_zero, Matrix.cons_val_one, of_apply, RCLike.star_def]
      exact Complex.ext (by simp [map_ofNat]; norm_num) (by simp [map_ofNat])
    rw [coupledTraceObj_def, Fin.sum_univ_two, htr0, htr1]; norm_num
  have hη : schattenNorm 1 H - RCLike.re (X_prevᴴ * H).trace = 12 := by linarith
  obtain ⟨_, _, hasc⟩ := coupledTraceSCF_step_ascent hA isUnitaryCols_one hP₁
  exact ⟨hA, isUnitaryCols_one, hrank, hP₁, hP₂, hne, hη, hobj_prev, hobj_P₁, hasc⟩

/-- **Global maximizer and KKT witness on `Fin 2 × Fin 1` over `ℝ`**: `A 0 = diagonal ![4, 1]`
attains its maximum `4` on `unitaryColsSet ℝ (Fin 2) (Fin 1)` at `[1, 0]ᵀ`, which is a unitary
polar factor of `coupledTraceGrad A J X_star` and satisfies `IsCoupledTraceKKT`. -/
theorem coupledTrace_globalMax_and_kkt_fin_two_real :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagonal ![4, 1]
    let J : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    (∀ i, (A i).PosSemidef) ∧ X_star ∈ unitaryColsSet ℝ (Fin 2) (Fin 1) ∧
      IsMaxOn (coupledTraceObj A J) (unitaryColsSet ℝ (Fin 2) (Fin 1)) X_star ∧
      (coupledTraceGrad A J X_star).IsUnitaryPolarFactor X_star ∧ IsCoupledTraceKKT A J X_star := by
  extract_lets A J X_star
  have hA : ∀ i, (A i).PosSemidef := fun _ ↦
    posSemidef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hX_star : X_star ∈ unitaryColsSet ℝ (Fin 2) (Fin 1) :=
    mem_unitaryColsSet_iff.mpr <| isUnitaryCols_iff.mpr <| Matrix.ext fun a b ↦ by
      fin_cases a; fin_cases b; simp [X_star, Matrix.mul_apply]
  have hobj_star : coupledTraceObj A J X_star = 4 := by
    simp [coupledTraceObj_def, A, J, Matrix.trace, Matrix.mul_apply, X_star]
  have hmax : IsMaxOn (coupledTraceObj A J) (unitaryColsSet ℝ (Fin 2) (Fin 1)) X_star := by
    intro Y hY
    have hY_cols : Yᴴ * Y = 1 := isUnitaryCols_iff.mp (mem_unitaryColsSet_iff.mp hY)
    have hnorm1 : Y 0 0 ^ 2 + Y 1 0 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congrFun (congrFun hY_cols 0) 0
    have hY_val : coupledTraceObj A J Y = 4 * Y 0 0 ^ 2 + Y 1 0 ^ 2 := by
      simp [coupledTraceObj_def, A, J, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    change coupledTraceObj A J Y ≤ coupledTraceObj A J X_star
    rw [hobj_star, hY_val]; nlinarith [sq_nonneg (Y 1 0)]
  exact ⟨hA, hX_star, hmax, isUnitaryPolarFactor_coupledTraceGrad_of_isMaxOn hA hX_star hmax,
    isCoupledTraceKKT_of_isMaxOn hA hX_star hmax⟩

/-- **Stationary non-maximizer witness on `Fin 2 × Fin 1` over `ℝ`**: `[0, 1]ᵀ` satisfies both
`IsCoupledTraceKKT` and `IsUnitaryPolarFactor` for `diagonal ![4, 1]`, yet fails to maximize
`coupledTraceObj`. -/
theorem coupledTrace_nonmax_kkt_fin_two_real :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagonal ![4, 1]
    let J : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X_sad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    X_sad ∈ unitaryColsSet ℝ (Fin 2) (Fin 1) ∧
      (coupledTraceGrad A J X_sad).IsUnitaryPolarFactor X_sad ∧ IsCoupledTraceKKT A J X_sad ∧
      ¬ IsMaxOn (coupledTraceObj A J) (unitaryColsSet ℝ (Fin 2) (Fin 1)) X_sad := by
  extract_lets A J X_sad
  have hX_sad_u : X_sad.IsUnitaryCols := isUnitaryCols_iff.mpr <| Matrix.ext fun a b ↦ by
    fin_cases a; fin_cases b; simp [X_sad, Matrix.mul_apply]
  have hX_sad : X_sad ∈ unitaryColsSet ℝ (Fin 2) (Fin 1) := mem_unitaryColsSet_iff.mpr hX_sad_u
  have hgrad : coupledTraceGrad A J X_sad = X_sad * diagonal ![(2 : ℝ)] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [coupledTraceGrad_def, A, J, X_sad, Matrix.mul_apply]
  have h2_psd : (diagonal ![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hpol : (coupledTraceGrad A J X_sad).IsUnitaryPolarFactor X_sad :=
    ⟨hX_sad_u, diagonal ![(2 : ℝ)], h2_psd, hgrad⟩
  refine ⟨hX_sad, hpol, hpol.isCoupledTraceKKT, fun hmax ↦ ?_⟩
  let X_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hX_star : X_star ∈ unitaryColsSet ℝ (Fin 2) (Fin 1) :=
    mem_unitaryColsSet_iff.mpr <| isUnitaryCols_iff.mpr <| Matrix.ext fun a b ↦ by
      fin_cases a; fin_cases b; simp [X_star, Matrix.mul_apply]
  have hle := hmax hX_star
  simp [coupledTraceObj_def, A, J, X_star, X_sad, Matrix.trace, Matrix.mul_apply] at hle

end Witnesses

end Matrix
