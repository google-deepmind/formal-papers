module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Random-Rounding Orthonormal Frame Nets, Tensorization, and Integer Box Coverings

Reusable random-matrix and anti-concentration infrastructure

## Main declarations

* `Matrix.IsOrthonormalFrame`, `Matrix.lowSingularSubspace`,
  `Matrix.singularValues_mul_norm_starProjection_orthogonal_lowSingularSubspace_le`,
  `Matrix.norm_starProjection_orthogonal_lowSingularSubspace_le_div`,
  `Matrix.exists_orthonormalFrame_frobeniusNorm_le_of_singularValues_le`.
* `ProbabilityTheory.levyConcVec_mul_le`, `ProbabilityTheory.IdentDistrib.levyConcVec_eq`,
  `ProbabilityTheory.measureReal_frobeniusNorm_mul_le_of_indep_rows_le`,
  `ProbabilityTheory.measureReal_frobeniusNorm_mul_le_of_indep_rows`.
* `ProbabilityTheory.card_int_sq_sum_le`, `Matrix.exists_random_rounding_orthonormalFrame_net`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Frobenius norm decompositions, orthonormal frames, and singular-value projection -/

namespace Matrix

section FrobeniusAndFrames

variable {m n k : Type*} [Fintype m] [Fintype n]

/-- Entrywise sum-of-squares expansion of `Matrix.matrixFrobNorm A ^ 2` for a real matrix. -/
theorem matrixFrobNorm_sq_real (A : Matrix m n ℝ) :
    matrixFrobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using matrixFrobNorm_sq A

/-- Trace formula `‖A‖_F = √(trace (Aᵀ * A))` for real matrices. -/
theorem matrixFrobNorm_eq_sqrt_trace_transpose_mul (A : Matrix m n ℝ) :
    matrixFrobNorm A = Real.sqrt (Aᵀ * A).trace := by
  rw [← Real.sqrt_sq (matrixFrobNorm_nonneg A), matrixFrobNorm_sq_real, Finset.sum_comm]
  congr 1; simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Columnwise squared decomposition of `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_sq_eq_sum_norm_col {m' n' : ℕ} (A : Matrix (Fin m') (Fin n') ℝ) :
    matrixFrobNorm A ^ 2 = ∑ j : Fin n', ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  rw [matrixFrobNorm_sq_real, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.col_apply, Real.norm_eq_abs]

/-- Rowwise squared decomposition of `matrixFrobNorm (H * W)` via `Wᵀ *ᵥ H.row i`. -/
theorem matrixFrobNorm_mul_sq_eq_sum_norm_transpose_mulVec {r m' ℓ : ℕ}
    (H : Matrix (Fin r) (Fin m') ℝ) (W : Matrix (Fin m') (Fin ℓ) ℝ) :
    matrixFrobNorm (H * W) ^ 2 = ∑ i : Fin r, ‖WithLp.toLp 2 (Wᵀ *ᵥ H.row i)‖ ^ 2 := by
  rw [matrixFrobNorm_sq_real]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row_apply, mul_comm,
      Real.norm_eq_abs]

/-- Columnwise squared decomposition of `matrixFrobNorm (H * U)` via `H.toEuclideanLin`. -/
theorem matrixFrobNorm_mul_sq_eq_sum_norm_toEuclideanLin {r m' k' : ℕ}
    (H : Matrix (Fin r) (Fin m') ℝ) (U : Matrix (Fin m') (Fin k') ℝ) :
    matrixFrobNorm (H * U) ^ 2 =
      ∑ j : Fin k', ‖H.toEuclideanLin (WithLp.toLp 2 (U.col j))‖ ^ 2 := by
  rw [matrixFrobNorm_sq_eq_sum_norm_col]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun v ↦ ‖v‖ ^ 2) ?_
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.col_apply]

/-- A real matrix `U : Matrix m k ℝ` is an **orthonormal frame** if `Uᵀ * U = 1`. -/
def IsOrthonormalFrame [DecidableEq k] (U : Matrix m k ℝ) : Prop := Uᵀ * U = 1

/-- Definitional expansion of `Matrix.IsOrthonormalFrame`. -/
theorem isOrthonormalFrame_def [DecidableEq k] (U : Matrix m k ℝ) :
    U.IsOrthonormalFrame ↔ Uᵀ * U = 1 := Iff.rfl

@[simp, grind =]
theorem isOrthonormalFrame_iff [DecidableEq k] {U : Matrix m k ℝ} :
    U.IsOrthonormalFrame ↔ Uᵀ * U = 1 := Iff.rfl

/-- `Uᵀ * U = 1` from `U.IsOrthonormalFrame`. -/
theorem IsOrthonormalFrame.transpose_mul_self [DecidableEq k] {U : Matrix m k ℝ}
    (hU : U.IsOrthonormalFrame) : Uᵀ * U = 1 := hU

/-- The identity matrix is an orthonormal frame. -/
theorem isOrthonormalFrame_one (m' : Type*) [Fintype m'] [DecidableEq m'] :
    (1 : Matrix m' m' ℝ).IsOrthonormalFrame := by simp

/-- A zero matrix with at least one column is not an orthonormal frame. -/
theorem not_isOrthonormalFrame_zero [DecidableEq k] [Nonempty k] :
    ¬ (0 : Matrix m k ℝ).IsOrthonormalFrame := fun h ↦ by
  obtain ⟨j⟩ := ‹Nonempty k›; simpa using congrFun (congrFun h j) j

/-- Pairwise Euclidean inner products of the columns of an orthonormal frame. -/
theorem IsOrthonormalFrame.inner_col {m' k' : ℕ} {U : Matrix (Fin m') (Fin k') ℝ}
    (hU : U.IsOrthonormalFrame) (i j : Fin k') :
    ⟪(WithLp.toLp 2 (U.col i) : EuclideanSpace ℝ (Fin m')),
      (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin m'))⟫_ℝ = if i = j then 1 else 0 := by
  have hij := congrFun (congrFun hU.transpose_mul_self i) j
  rw [Matrix.one_apply] at hij; rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.col_apply, mul_comm] using hij

/-- Every column of an orthonormal frame has unit Euclidean norm. -/
theorem IsOrthonormalFrame.norm_col {m' k' : ℕ} {U : Matrix (Fin m') (Fin k') ℝ}
    (hU : U.IsOrthonormalFrame) (j : Fin k') :
    ‖(WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin m'))‖ = 1 := by
  let v : EuclideanSpace ℝ (Fin m') := WithLp.toLp 2 (U.col j)
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq v]; simpa [v] using hU.inner_col j j
  nlinarith [norm_nonneg v]

/-- Column-orthonormality characterization of `Matrix.IsOrthonormalFrame`. -/
theorem isOrthonormalFrame_iff_orthonormal_col {m' k' : ℕ} {U : Matrix (Fin m') (Fin k') ℝ} :
    U.IsOrthonormalFrame ↔
      Orthonormal ℝ (fun j : Fin k' ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin m'))) := by
  rw [orthonormal_iff_ite]; refine ⟨fun hU i j ↦ hU.inner_col i j, fun horth ↦ ?_⟩
  ext i j; have hij := horth i j; rw [PiLp.inner_apply] at hij
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.col_apply, mul_comm] using hij

/-- An orthonormal frame `U : Matrix (Fin m') (Fin k') ℝ` satisfies `k' ≤ m'`. -/
theorem IsOrthonormalFrame.le_rows {m' k' : ℕ} {U : Matrix (Fin m') (Fin k') ℝ}
    (hU : U.IsOrthonormalFrame) : k' ≤ m' := by
  simpa [finrank_euclideanSpace_fin] using
    (isOrthonormalFrame_iff_orthonormal_col.mp hU).linearIndependent.fintype_card_le_finrank

/-- Every orthonormal frame has Frobenius norm `√|k|`. -/
theorem IsOrthonormalFrame.frobeniusNorm_eq [Fintype k] [DecidableEq k] {U : Matrix m k ℝ}
    (hU : U.IsOrthonormalFrame) : matrixFrobNorm U = Real.sqrt (Fintype.card k) := by
  rw [matrixFrobNorm_eq_sqrt_trace_transpose_mul, hU.transpose_mul_self, Matrix.trace_one]

/-- An orthonormal frame acts isometrically on `EuclideanSpace`. -/
theorem IsOrthonormalFrame.norm_toEuclideanLin {m' k' : ℕ} {U : Matrix (Fin m') (Fin k') ℝ}
    (hU : U.IsOrthonormalFrame) (x : EuclideanSpace ℝ (Fin k')) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcomp : Uᵀ.toEuclideanLin (U.toEuclideanLin x) = x := by
    simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hU.transpose_mul_self]
  rw [hcomp, real_inner_self_eq_norm_sq]

/-- Every orthonormal frame has Euclidean `ℓ²` operator norm at most `1`. -/
theorem IsOrthonormalFrame.l2_opNorm_le_one {m' k' : ℕ} {U : Matrix (Fin m') (Fin k') ℝ}
    (hU : U.IsOrthonormalFrame) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [hU.norm_toEuclideanLin]

/-- Perturbation stability for an approximation `W` of an orthonormal frame `U`. -/
theorem IsOrthonormalFrame.l2_opNorm_le_two_and_frobeniusNorm_ge_of_sub_le {m' k' : ℕ}
    {U W : Matrix (Fin m') (Fin k') ℝ} (hU : U.IsOrthonormalFrame) {δ : ℝ} (hδ8 : δ ≤ 1 / 8)
    (hfrob : matrixFrobNorm (W - U) ≤ δ * Real.sqrt k') (hop : ‖W - U‖ ≤ 8 * δ) :
    ‖W‖ ≤ 2 ∧ (1 - δ) * Real.sqrt k' ≤ matrixFrobNorm W := by
  refine ⟨?_, ?_⟩
  · rw [show W = U + (W - U) from (add_sub_cancel U W).symm]
    exact (norm_add_le U (W - U)).trans (by linarith [hU.l2_opNorm_le_one])
  · have hU_eq : matrixFrobNorm U = Real.sqrt k' := by simpa using hU.frobeniusNorm_eq
    have htri := matrixFrobNorm_add_le W (U - W)
    rw [add_sub_cancel, hU_eq, ← matrixFrobNorm_neg (U - W), neg_sub] at htri
    linarith [show (1 - δ) * Real.sqrt k' + δ * Real.sqrt k' = Real.sqrt k' by ring]

/-- The subspace of `EuclideanSpace ℝ (Fin m')` spanned by the right singular vectors of `H` at
indices `m' - k' ≤ i` (the `k'` smallest singular values when `k' ≤ m'`). -/
def lowSingularSubspace {r m' : ℕ} (H : Matrix (Fin r) (Fin m') ℝ) (k' : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m')) :=
  (H.toEuclideanLin).rightSingularBasis.spanIndices {i | m' - k' ≤ (i : ℕ)}

/-- Definitional expansion of `Matrix.lowSingularSubspace`. -/
theorem lowSingularSubspace_def {r m' : ℕ} (H : Matrix (Fin r) (Fin m') ℝ) (k' : ℕ) :
    H.lowSingularSubspace k' =
      (H.toEuclideanLin).rightSingularBasis.spanIndices {i | m' - k' ≤ (i : ℕ)} := by rfl

/-- Dimension of `H.lowSingularSubspace k'` when `k' ≤ m'`. -/
theorem finrank_lowSingularSubspace {r m' k' : ℕ} (H : Matrix (Fin r) (Fin m') ℝ) (hk : k' ≤ m') :
    Module.finrank ℝ (H.lowSingularSubspace k') = k' := by
  let b := (H.toEuclideanLin).rightSingularBasis
  let s : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m')))) :=
    Finset.univ.filter fun i ↦ m' - k' ≤ (i : ℕ)
  have hs_coe : (↑s : Set (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m'))))) =
      {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m'))) | m' - k' ≤ (i : ℕ)} := by
    ext i; simp [s]
  rw [lowSingularSubspace_def, ← hs_coe, b.finrank_spanIndices]
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m'))) ≃ Fin m' :=
    finCongr finrank_euclideanSpace_fin
  have hcard : s.card = (Finset.univ.filter fun j : Fin m' ↦ m' - k' ≤ (j : ℕ)).card :=
    Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa [s, e] using hi)
      (fun _ _ _ _ h ↦ e.injective h) fun j hj ↦ ⟨e.symm j, by simpa [s, e] using hj, by simp⟩
  have hcompl : (Finset.univ.filter fun j : Fin m' ↦ m' - k' ≤ (j : ℕ)) =
      (Finset.univ.filter fun j : Fin m' ↦ (j : ℕ) < m' - k')ᶜ := by ext j; simp [not_lt]
  rw [hcard, hcompl, Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt]; omega

/-- **Low-singular-value projection inequality** ( (a), multiplicative
form): for `k' < m'`, `σ_{m' - 1 - k'}(H) * ‖P_{Vᗮ} x‖₂ ≤ ‖H x‖₂`. -/
theorem singularValues_mul_norm_starProjection_orthogonal_lowSingularSubspace_le
    {r m' k' : ℕ} (H : Matrix (Fin r) (Fin m') ℝ) (hkm : k' < m')
    (x : EuclideanSpace ℝ (Fin m')) :
    (H.toEuclideanLin).singularValues (m' - 1 - k') *
        ‖(H.lowSingularSubspace k')ᗮ.starProjection x‖ ≤ ‖H.toEuclideanLin x‖ := by
  set T := H.toEuclideanLin; set b := T.rightSingularBasis
  set s : Set (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m')))) := {i | m' - k' ≤ (i : ℕ)}
  set V := H.lowSingularSubspace k' with hV; set u := Vᗮ.starProjection x
  have hu_span : u ∈ b.spanIndices sᶜ := by
    have hu_mem : u ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ x
    rwa [hV, lowSingularSubspace_def, b.orthogonal_spanIndices] at hu_mem
  have hsc_sub : sᶜ ⊆ {i | (i : ℕ) ≤ m' - 1 - k'} := fun i hi ↦ by
    simp only [s, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hi ⊢; omega
  have hu_le : T.singularValues (m' - 1 - k') * ‖u‖ ≤ ‖T u‖ :=
    T.singularValues_mul_norm_le_norm_apply (b.spanIndices_mono hsc_sub hu_span)
  have hv_mem : x - u ∈ V := by
    have hsub : x - Vᗮ.starProjection x ∈ Vᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at hsub
  have horth_T : ∀ w ∈ V, ⟪T w, T u⟫_ℝ = 0 := fun w hw ↦ by
    rw [hV, lowSingularSubspace_def, b.spanIndices_eq_span] at hw
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ hy hz ↦ by rw [map_add, inner_add_left, hy, hz, add_zero])
      (fun _ _ _ hy ↦ by rw [map_smul, real_inner_smul_left, hy, mul_zero]) hw
    rcases hy with ⟨i, hi, rfl⟩
    have hinner : ⟪b i, u⟫_ℝ = 0 := by
      simpa [OrthonormalBasis.repr_apply_apply] using
        b.repr_eq_zero_of_mem_spanIndices hu_span (fun hnot ↦ hnot hi)
    change ⟪T (b i), T u⟫_ℝ = 0
    rw [T.inner_apply_rightSingularBasis i u, hinner, mul_zero]
  have hpyth : ‖T u‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [show T x = T (x - u) + T u by rw [← map_add, sub_add_cancel], norm_add_sq_real,
      horth_T (x - u) hv_mem, mul_zero, add_zero]
    linarith [sq_nonneg ‖T (x - u)‖]
  exact hu_le.trans (le_of_sq_le_sq hpyth (norm_nonneg _))

/-- **Low-singular-value projection inequality** ( (a), divided form). -/
theorem norm_starProjection_orthogonal_lowSingularSubspace_le_div
    {r m' k' : ℕ} (H : Matrix (Fin r) (Fin m') ℝ) (hkm : k' < m')
    (hpos : 0 < (H.toEuclideanLin).singularValues (m' - 1 - k'))
    (x : EuclideanSpace ℝ (Fin m')) :
    ‖(H.lowSingularSubspace k')ᗮ.starProjection x‖ ≤
      ‖H.toEuclideanLin x‖ / (H.toEuclideanLin).singularValues (m' - 1 - k') := by
  rw [le_div_iff₀ hpos, mul_comm]
  exact singularValues_mul_norm_starProjection_orthogonal_lowSingularSubspace_le H hkm x

/-- **Orthonormal frame extraction from a small singular value**:
if `k' ≤ m'` and `σ_{m' - k'}(H) ≤ x`, there exists an orthonormal frame `U` whose columns satisfy
`‖H u_j‖₂ ≤ x` and `matrixFrobNorm (H * U) ≤ x * √k'`. -/
theorem exists_orthonormalFrame_frobeniusNorm_le_of_singularValues_le
    {r m' k' : ℕ} (H : Matrix (Fin r) (Fin m') ℝ) (hkm : k' ≤ m')
    {x : ℝ} (hx : (H.toEuclideanLin).singularValues (m' - k') ≤ x) :
    ∃ U : Matrix (Fin m') (Fin k') ℝ, U.IsOrthonormalFrame ∧
      (∀ j : Fin k', ‖H.toEuclideanLin (WithLp.toLp 2 (U.col j))‖ ≤ x) ∧
      matrixFrobNorm (H * U) ≤ x * Real.sqrt k' := by
  have hx_nn : 0 ≤ x := ((H.toEuclideanLin).singularValues_nonneg (m' - k')).trans hx
  set T := H.toEuclideanLin; set b := T.rightSingularBasis
  let idx : Fin k' → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m'))) :=
    fun j ↦ ⟨m' - k' + j.val, by rw [finrank_euclideanSpace_fin]; omega⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
    ext; have hv := congrArg Fin.val h; dsimp only [idx] at hv; omega
  let U : Matrix (Fin m') (Fin k') ℝ := Matrix.of fun i j ↦ (b (idx j)).ofLp i
  have hcol (j : Fin k') : (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin m')) = b (idx j) := by
    ext i; simp [U, Matrix.col_apply]
  have hU_orth : U.IsOrthonormalFrame := by
    rw [isOrthonormalFrame_iff_orthonormal_col, show (fun j : Fin k' ↦
      (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin m'))) = ⇑b ∘ idx from funext hcol]
    exact b.orthonormal.comp idx hidx_inj
  have hcol_le (j : Fin k') : ‖T (WithLp.toLp 2 (U.col j))‖ ≤ x := by
    rw [hcol, T.norm_apply_rightSingularBasis (idx j)]
    exact (T.singularValues_antitone (by dsimp [idx]; omega)).trans hx
  refine ⟨U, hU_orth, hcol_le, le_of_sq_le_sq ?_ (mul_nonneg hx_nn (Real.sqrt_nonneg k'))⟩
  rw [matrixFrobNorm_mul_sq_eq_sum_norm_toEuclideanLin]
  exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol_le j) 2).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k'), mul_comm])

end FrobeniusAndFrames

end Matrix

/-! ### 2. Row-wise Hilbert--Schmidt tensorization (`lem:tensor`) -/

namespace ProbabilityTheory

section RowTensorization

private lemma five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h0 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  simp [Finset.sum_range_succ] at h0; linarith

private lemma exp_neg_one_le_two_fifths' : Real.exp (-1) ≤ 2 / 5 := by
  rw [Real.exp_neg, show (2 / 5 : ℝ) = (5 / 2)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) five_halves_le_exp_one

/-- **Submultiplicativity of the vector Lévy concentration function** via ball covering. -/
theorem levyConcVec_mul_le {Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ} (Y : Ω → Fin ℓ → ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    levyConcVec Y P (s * t) ≤ (1 + 2 * s) ^ ℓ * levyConcVec Y P t := by
  classical
  refine levyConcVec_le_of_forall fun x₀ ↦ ?_
  obtain ⟨N, _, hcov, hcard⟩ := exists_net_closedBall_euclidean ℓ (mul_pos hs ht) ht
  have hsub : {ω | ‖WithLp.toLp 2 (Y ω - x₀)‖ ≤ s * t} ⊆
      ⋃ y ∈ N, {ω | ‖WithLp.toLp 2 (Y ω - (x₀ + y.ofLp))‖ ≤ t} := fun ω hω ↦ by
    obtain ⟨y, hy, hdist⟩ := hcov (WithLp.toLp 2 (Y ω - x₀)) hω
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    have heq : (WithLp.toLp 2 (Y ω - (x₀ + y.ofLp)) : EuclideanSpace ℝ (Fin ℓ)) =
        WithLp.toLp 2 (Y ω - x₀) - y := by ext j; simp [sub_sub]
    change ‖(WithLp.toLp 2 (Y ω - (x₀ + y.ofLp)) : EuclideanSpace ℝ (Fin ℓ))‖ ≤ t; rwa [heq]
  set L := levyConcVec Y P t; have hL_nn : 0 ≤ L := levyConcVec_nonneg Y P t
  have hP_le : P {ω | ‖WithLp.toLp 2 (Y ω - x₀)‖ ≤ s * t} ≤ ENNReal.ofReal ((N.card : ℝ) * L) :=
    ((measure_mono hsub).trans (measure_biUnion_finset_le N _)).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal L) fun y _ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (measureReal_norm_sub_le_levyConcVec Y P t _)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast])
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hL_nn))
  rw [← measureReal_def] at hreal
  rw [show 1 + 2 * (s * t) / t = 1 + 2 * s by field_simp [ht.ne']] at hcard
  exact hreal.trans (mul_le_mul_of_nonneg_right hcard hL_nn)

/-- Identically distributed random vectors have equal `levyConcVec` at every radius. -/
theorem IdentDistrib.levyConcVec_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ℓ : ℕ} {X : Ω → Fin ℓ → ℝ} {Y : Ω' → Fin ℓ → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    (h : IdentDistrib X Y P P') (r : ℝ) : levyConcVec X P r = levyConcVec Y P' r := by
  rw [levyConcVec_def, levyConcVec_def]; congr 1; ext x
  have hcont : Continuous (fun v : Fin ℓ → ℝ ↦ ‖WithLp.toLp 2 (v - x)‖) := by
    have : Continuous (WithLp.toLp 2 : (Fin ℓ → ℝ) → EuclideanSpace ℝ (Fin ℓ)) :=
      (EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous
    fun_prop
  exact congrArg ENNReal.toReal
    (h.measure_mem_eq (isClosed_le hcont continuous_const).measurableSet)

private lemma two_mul_add_three_le_exp_two_sq {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) + 3 ≤ Real.exp (2 * (m : ℝ) ^ 2) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h52 := five_halves_le_exp_one
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← exp_natCast_mul]; norm_num
    norm_num; nlinarith
  · have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    exact (by nlinarith : 2 * (m : ℝ) + 3 ≤ 2 * (m : ℝ) ^ 2 + 1).trans
      (by linarith [Real.add_one_le_exp (2 * (m : ℝ) ^ 2)])

private lemma sum_tensor_shell_weights_le (k M : ℕ) (hM : 2 ≤ M) :
    (1 : ℝ) + ∑ m ∈ Finset.Ico 1 M,
      (2 * (m : ℝ) + 3) ^ (k + 2) * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) ≤ 11 / 2 := by
  have he1 : Real.exp (-1) ≤ 2 / 5 := exp_neg_one_le_two_fifths'
  have hk_drop : ∀ m ∈ Finset.Ico 1 M,
      (2 * (m : ℝ) + 3) ^ (k + 2) * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) ≤
        (2 * (m : ℝ) + 3) ^ 2 * Real.exp (-2 * (m : ℝ) ^ 2) := fun m hm ↦ by
    have hbase := pow_le_pow_left₀ (by positivity)
      (two_mul_add_three_le_exp_two_sq (Finset.mem_Ico.mp hm).1) k
    rw [← exp_natCast_mul] at hbase
    have hexp_split : Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) =
        Real.exp (-((k : ℝ) * (2 * (m : ℝ) ^ 2))) * Real.exp (-2 * (m : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hprod : (2 * (m : ℝ) + 3) ^ k * Real.exp (-((k : ℝ) * (2 * (m : ℝ) ^ 2))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [pow_add, hexp_split]
    exact (by ring : ((2 * (m : ℝ) + 3) ^ k * (2 * (m : ℝ) + 3) ^ 2) *
        (Real.exp (-((k : ℝ) * (2 * (m : ℝ) ^ 2))) * Real.exp (-2 * (m : ℝ) ^ 2)) =
      ((2 * (m : ℝ) + 3) ^ 2 * Real.exp (-2 * (m : ℝ) ^ 2)) *
        ((2 * (m : ℝ) + 3) ^ k * Real.exp (-((k : ℝ) * (2 * (m : ℝ) ^ 2))))).le.trans
      ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (mul_one _))
  have hm1 : (2 * ((1 : ℕ) : ℝ) + 3) ^ 2 * Real.exp (-2 * ((1 : ℕ) : ℝ) ^ 2) ≤ 4 := by
    rw [show Real.exp (-2 * ((1 : ℕ) : ℝ) ^ 2) = Real.exp (-1) ^ 2 by
      rw [← exp_natCast_mul]; norm_num]
    push_cast; nlinarith [pow_le_pow_left₀ (by positivity) he1 2]
  have hgeo_term : ∀ m ∈ Finset.Ico 2 M, (2 * (m : ℝ) + 3) ^ 2 *
      Real.exp (-2 * (m : ℝ) ^ 2) ≤ 25 * (64 / 625 : ℝ) ^ m := fun m hm ↦ by
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hexp_m : Real.exp (-2 * (m : ℝ) ^ 2) ≤ (16 / 625 : ℝ) ^ m := by
      refine (Real.exp_le_exp.mpr (by nlinarith : -2 * (m : ℝ) ^ 2 ≤ -(4 * (m : ℝ)))).trans ?_
      rw [show Real.exp (-(4 * (m : ℝ))) = (Real.exp (-1) ^ 4) ^ m by
        rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring]
      exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he1 4) m).trans_eq
        (by norm_num)
    have hlt_pow : (m : ℝ) < (2 : ℝ) ^ m := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr m.lt_two_pow_self
    have hm_pow : 2 * (m : ℝ) + 3 ≤ 5 * (2 : ℝ) ^ m := by
      linarith [(one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ m)]
    have hsq_pow : (2 * (m : ℝ) + 3) ^ 2 ≤ 25 * (4 : ℝ) ^ m :=
      (pow_le_pow_left₀ (by positivity) hm_pow 2).trans_eq
        (by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num)
    exact (mul_le_mul hsq_pow hexp_m (by positivity) (by positivity)).trans_eq
      (by rw [mul_assoc, ← mul_pow]; norm_num)
  have htel : ∀ n : ℕ, 2 ≤ n → (561 / 625 : ℝ) * ∑ m ∈ Finset.Ico 2 n, (64 / 625 : ℝ) ^ m =
      (64 / 625 : ℝ) ^ 2 - (64 / 625 : ℝ) ^ n :=
    Nat.le_induction (by simp) fun n hn ih ↦ by rw [Finset.sum_Ico_succ_top hn, mul_add, ih]; ring
  have hgeo_sum : ∑ m ∈ Finset.Ico 2 M, (2 * (m : ℝ) + 3) ^ 2 * Real.exp (-2 * (m : ℝ) ^ 2) ≤
      1 / 2 := by
    refine (Finset.sum_le_sum hgeo_term).trans ?_
    rw [← Finset.mul_sum]; nlinarith [htel M hM, (by positivity : (0 : ℝ) ≤ (64 / 625 : ℝ) ^ M)]
  refine (add_le_add_right (Finset.sum_le_sum hk_drop) 1).trans ?_
  rw [show Finset.Ico 1 M = insert 1 (Finset.Ico 2 M) by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  exact (add_le_add_right (add_le_add hm1 hgeo_sum) 1).trans_eq (by norm_num)

private lemma lintegral_exp_neg_two_div_beta_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ k : ℕ} (hℓ : ℓ ≤ k + 2)
    {Y : Ω → Fin ℓ → ℝ} (hY : Measurable Y) {β L : ℝ} (hβ : 0 < β) (hL0 : 0 ≤ L)
    (hlevy : levyConcVec Y P (β * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ L) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(2 / β ^ 2) * ‖WithLp.toLp 2 (Y ω)‖ ^ 2)) ∂P ≤
      ENNReal.ofReal (6 * L) := by
  set t : ℝ := β * Real.sqrt ((k + 1 : ℕ) : ℝ)
  have ht_pos : 0 < t := mul_pos hβ (Real.sqrt_pos.mpr (by positivity))
  let Z : Ω → ℝ := fun ω ↦ ‖WithLp.toLp 2 (Y ω)‖
  have hZ_meas : Measurable Z :=
    continuous_norm.measurable.comp
      (((EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous).measurable.comp hY)
  let B : ℕ → Set Ω := fun m ↦ {ω | Z ω ≤ ((m + 1 : ℕ) : ℝ) * t}
  let w : ℕ → ℝ≥0∞ :=
    fun m ↦ ENNReal.ofReal (Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2))
  have hB_meas (m : ℕ) : MeasurableSet (B m) := measurableSet_le hZ_meas measurable_const
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-(2 / β ^ 2) * (Z ω) ^ 2)) ≤
      ∑' m : ℕ, (B m).indicator (fun _ ↦ w m) ω := fun ω ↦ by
    rw [show -(2 / β ^ 2) * (Z ω) ^ 2 = -2 * ((k + 1 : ℕ) : ℝ) * (Z ω / t) ^ 2 by
      rw [div_pow, show t ^ 2 = β ^ 2 * ((k + 1 : ℕ) : ℝ) by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]; field_simp [hβ.ne']]
    let m : ℕ := ⌊Z ω / t⌋₊
    have hm_le : (m : ℝ) ≤ Z ω / t := Nat.floor_le (div_nonneg (norm_nonneg _) ht_pos.le)
    have hω_Bm : ω ∈ B m :=
      (div_le_iff₀ ht_pos).mp ((Nat.lt_floor_add_one (Z ω / t)).le.trans_eq (by push_cast; rfl))
    have hexp_m : ENNReal.ofReal (Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (Z ω / t) ^ 2)) ≤ w m :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2,
          (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ))]))
    exact hexp_m.trans ((by simp [hω_Bm] : w m = (B m).indicator (fun _ ↦ w m) ω).le.trans
      (le_tsum (fun j : ℕ ↦ (B j).indicator (fun _ ↦ w j) ω) m))
  let c : ℕ → ℝ := fun m ↦ if m = 0 then L else (2 * (m : ℝ) + 3) ^ (k + 2) * L
  have hc_nn (m : ℕ) : 0 ≤ c m := by dsimp [c]; split_ifs <;> positivity
  have hBc_le (m : ℕ) : P (B m) ≤ ENNReal.ofReal (c m) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (B m))]
    refine ENNReal.ofReal_le_ofReal ?_; rw [← measureReal_def]
    rcases eq_or_ne m 0 with rfl | hm0
    · have h0_eq : B 0 = {ω | ‖WithLp.toLp 2 (Y ω - 0)‖ ≤ t} := by ext ω; simp [B, Z]
      simpa [c, h0_eq] using (measureReal_norm_sub_le_levyConcVec Y P t 0).trans hlevy
    · have hm_eq : B m = {ω | ‖WithLp.toLp 2 (Y ω - 0)‖ ≤ ((m + 1 : ℕ) : ℝ) * t} := by
        ext ω; simp [B, Z]
      have h1 := (measureReal_norm_sub_le_levyConcVec Y P (((m + 1 : ℕ) : ℝ) * t) 0).trans
        (levyConcVec_mul_le Y P (by positivity) ht_pos)
      have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpow_le : (1 + 2 * ((m + 1 : ℕ) : ℝ)) ^ ℓ ≤ (2 * (m : ℝ) + 3) ^ (k + 2) :=
        (pow_le_pow_right₀ (by linarith) hℓ).trans_eq (by congr 1; push_cast; ring)
      simpa [c, hm0, hm_eq] using
        h1.trans (mul_le_mul hpow_le hlevy (levyConcVec_nonneg Y P t) (by positivity))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hB_meas m)).aemeasurable,
    tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let M : ℕ := max 2 (s.sup id + 1)
  have hs_sub : s ⊆ Finset.range M := fun m hm ↦ Finset.mem_range.mpr
    ((Finset.le_sup (f := id) hm).trans_lt (by dsimp [M]; omega))
  refine (Finset.sum_le_sum_of_subset hs_sub).trans ?_
  refine (Finset.sum_le_sum (g := fun m : ℕ ↦ ENNReal.ofReal
      (Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) * c m)) fun m _ ↦ ?_).trans ?_
  · rw [lintegral_indicator (hB_meas m), lintegral_const, Measure.restrict_apply_univ,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hBc_le m) zero_le
  · rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (Real.exp_pos _).le (hc_nn m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show Finset.range M = insert 0 (Finset.Ico 1 M) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    have h0 : Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) ^ 2) * c 0 = L := by
      dsimp [c]; norm_num
    have hIco : ∑ m ∈ Finset.Ico 1 M,
          Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) * c m =
        L * ∑ m ∈ Finset.Ico 1 M,
          (2 * (m : ℝ) + 3) ^ (k + 2) * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
      simp only [c, hm0, ↓reduceIte]; ring
    rw [h0, hIco]; nlinarith [sum_tensor_shell_weights_le k M (le_max_left 2 _)]

/-- **Row-wise Hilbert--Schmidt tensorization** (general column count `ℓ ≤ k + 2` and uniform
row concentration bound `L`). -/
theorem measureReal_frobeniusNorm_mul_le_of_indep_rows_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r m ℓ : ℕ} (k : ℕ) (hℓ : ℓ ≤ k + 2)
    (W : Matrix (Fin m) (Fin ℓ) ℝ) (H : Ω → Matrix (Fin r) (Fin m) ℝ)
    (hindep : iIndepFun (fun i ω ↦ (H ω).row i) P)
    (hmeas : ∀ i : Fin r, Measurable (fun ω ↦ (H ω).row i))
    {β L : ℝ} (hβ0 : 0 < β) (hβ8 : β < 1 / 8) (hL0 : 0 ≤ L)
    (hlevy : ∀ i : Fin r,
      levyConcVec (fun ω ↦ Wᵀ *ᵥ (H ω).row i) P (β * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ L) :
    P.real {ω | Matrix.matrixFrobNorm (H ω * W) ≤ β ^ 2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * r)} ≤
      (2 ^ 5 * Real.exp (2 * β ^ 2 * k) * L) ^ r := by
  let Y : Fin r → Ω → Fin ℓ → ℝ := fun i ω ↦ Wᵀ *ᵥ (H ω).row i
  have hW_meas : Measurable (fun v : Fin m → ℝ ↦ Wᵀ *ᵥ v) := measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)
  have hY_meas (i : Fin r) : Measurable (Y i) := hW_meas.comp (hmeas i)
  have hY_ind : iIndepFun Y P := hindep.comp (fun _ v ↦ Wᵀ *ᵥ v) (fun _ ↦ hW_meas)
  let X : Fin r → Ω → ℝ := fun i ω ↦ ‖WithLp.toLp 2 (Y i ω)‖
  have hLP_meas : Measurable (fun u : Fin ℓ → ℝ ↦ ‖WithLp.toLp 2 u‖) :=
    continuous_norm.measurable.comp (EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous.measurable
  have hX_meas (i : Fin r) : Measurable (X i) := hLP_meas.comp (hY_meas i)
  have hX_ind : iIndepFun X P := hY_ind.comp (fun _ u ↦ ‖WithLp.toLp 2 u‖) (fun _ ↦ hLP_meas)
  set r_th : ℝ := β ^ 4 * ((k + 1 : ℕ) : ℝ)
  let E : Set Ω := {ω | ∑ i : Fin r, (X i ω) ^ 2 ≤ r_th * (r : ℝ)}
  have hevent_eq : {ω | Matrix.matrixFrobNorm (H ω * W) ≤
        β ^ 2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * r)} = E := by
    ext ω; simp only [E, Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (by positivity),
      Matrix.matrixFrobNorm_mul_sq_eq_sum_norm_transpose_mulVec, mul_pow,
      Real.sq_sqrt (by positivity)]
    dsimp only [X, Y, r_th]
    rw [show (β ^ 2) ^ 2 * (((k + 1 : ℕ) : ℝ) * (r : ℝ)) =
      β ^ 4 * ((k + 1 : ℕ) : ℝ) * (r : ℝ) by ring]
  rw [hevent_eq]; set lam : ℝ := 2 / β ^ 2
  have hmom (i : Fin r) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * (X i ω) ^ 2)) ∂P ≤ ENNReal.ofReal (6 * L) :=
    lintegral_exp_neg_two_div_beta_sq_le hℓ (hY_meas i) hβ0 hL0 (hlevy i)
  let g : Fin r → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (Real.exp (-lam * (X i ω) ^ 2))
  have hg_meas (i : Fin r) : Measurable (g i) := by have := hX_meas i; fun_prop
  have hg_ind : iIndepFun g P :=
    hX_ind.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (-lam * x ^ 2))) fun _ ↦ by fun_prop
  have hE_meas : MeasurableSet E :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ (hX_meas i).pow_const 2) measurable_const
  have hprod_ge : ∀ ω ∈ E, ENNReal.ofReal (Real.exp (-lam * (r_th * (r : ℝ)))) ≤
      ∏ i : Fin r, g i ω := fun ω hω ↦ by
    rw [show ∏ i : Fin r, g i ω = ENNReal.ofReal (Real.exp (-lam * ∑ i : Fin r, (X i ω) ^ 2)) by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
        ← Finset.mul_sum]]
    have hlam_pos : 0 < lam := by positivity
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred.mp hω]))
  have hmarkov : ENNReal.ofReal (Real.exp (-lam * (r_th * (r : ℝ)))) * P E ≤
      (ENNReal.ofReal (6 * L)) ^ r := by
    calc ENNReal.ofReal (Real.exp (-lam * (r_th * (r : ℝ)))) * P E
        = ∫⁻ _ in E, ENNReal.ofReal (Real.exp (-lam * (r_th * (r : ℝ)))) ∂P := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω, ∏ i : Fin r, g i ω ∂P :=
          (setLIntegral_mono' hE_meas hprod_ge).trans
            (lintegral_mono' Measure.restrict_le_self le_rfl)
      _ = ∏ i : Fin r, ∫⁻ ω, g i ω ∂P :=
          lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ g hg_ind hg_meas
      _ ≤ (ENNReal.ofReal (6 * L)) ^ r := (Finset.prod_le_prod fun i _ ↦ hmom i).trans_eq (by simp)
  have hreal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hexp_pow : (Real.exp (lam * r_th)) ^ r * Real.exp (-lam * (r_th * (r : ℝ))) = 1 := by
    rw [← exp_natCast_mul, ← Real.exp_add,
      show (r : ℝ) * (lam * r_th) + -lam * (r_th * (r : ℝ)) = 0 by ring, Real.exp_zero]
  have hbase_markov : P.real E ≤ (Real.exp (lam * r_th) * (6 * L)) ^ r := by
    rw [show P.real E =
      (Real.exp (lam * r_th)) ^ r * (Real.exp (-lam * (r_th * (r : ℝ))) * P.real E) by
      rw [← mul_assoc, hexp_pow, one_mul]]
    exact (mul_le_mul_of_nonneg_left hreal (pow_nonneg (Real.exp_pos _).le r)).trans_eq
      (mul_pow _ _ _).symm
  refine hbase_markov.trans (pow_le_pow_left₀ (by positivity) ?_ r)
  have hlam_rth : lam * r_th = 2 * β ^ 2 + 2 * β ^ 2 * (k : ℝ) := by
    dsimp [lam, r_th]; push_cast; field_simp [hβ0.ne']; ring
  have hexp_2beta : Real.exp (2 * β ^ 2) ≤ 2 := by
    have hpos_inv : (1 / 2 : ℝ) ≤ (Real.exp (2 * β ^ 2))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(2 * β ^ 2)), show 2 * β ^ 2 ≤ 1 / 2 by nlinarith]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos_inv
  rw [hlam_rth, Real.exp_add]
  nlinarith [mul_nonneg (Real.exp_pos (2 * β ^ 2 * (k : ℝ))).le hL0]

/-- **Row-wise Hilbert--Schmidt tensorization** for a random matrix `H`
with independent rows matching `τ: Ω' → Fin m → ℝ` and `W: Matrix (Fin m) (Fin (k + 2)) ℝ`. -/
theorem measureReal_frobeniusNorm_mul_le_of_indep_rows
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {r m k : ℕ} (W : Matrix (Fin m) (Fin (k + 2)) ℝ)
    (H : Ω → Matrix (Fin r) (Fin m) ℝ) (τ : Ω' → Fin m → ℝ)
    (hindep : iIndepFun (fun i ω ↦ (H ω).row i) P)
    (hrow : ∀ i : Fin r, IdentDistrib (fun ω ↦ (H ω).row i) τ P P')
    {β : ℝ} (hβ0 : 0 < β) (hβ8 : β < 1 / 8) :
    P.real {ω | Matrix.matrixFrobNorm (H ω * W) ≤
        β ^ 2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * r)} ≤
      (2 ^ 5 * Real.exp (2 * β ^ 2 * k) *
        levyConcVec (fun ω' ↦ Wᵀ *ᵥ τ ω') P' (β * Real.sqrt ((k + 1 : ℕ) : ℝ))) ^ r := by
  have hW_meas : Measurable (fun v : Fin m → ℝ ↦ Wᵀ *ᵥ v) := measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)
  let row_mk : Fin r → Ω → Fin m → ℝ := fun i ↦ (hrow i).aemeasurable_fst.mk _
  have hmk_meas (i : Fin r) : Measurable (row_mk i) := (hrow i).aemeasurable_fst.measurable_mk
  have hmk_ae (i : Fin r) : (fun ω ↦ (H ω).row i) =ᵐ[P] row_mk i :=
    (hrow i).aemeasurable_fst.ae_eq_mk
  let H_mk : Ω → Matrix (Fin r) (Fin m) ℝ := fun ω ↦ Matrix.of fun i j ↦ row_mk i ω j
  have hH_ae : H =ᵐ[P] H_mk := by
    filter_upwards [ae_all_iff.mpr hmk_ae] with ω hω; ext i j; exact congrFun (hω i) j
  have hevent_ae : {ω | Matrix.matrixFrobNorm (H ω * W) ≤
        β ^ 2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * r)} =ᵐ[P]
      {ω | Matrix.matrixFrobNorm (H_mk ω * W) ≤
        β ^ 2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * r)} := by
    filter_upwards [hH_ae] with ω hω; simp [hω]
  rw [measureReal_congr hevent_ae]
  refine measureReal_frobeniusNorm_mul_le_of_indep_rows_le k le_rfl W H_mk
    (hindep.congr fun i ↦ hmk_ae i) (fun i ↦ hmk_meas i) hβ0 hβ8 (levyConcVec_nonneg _ _ _)
    fun i ↦ ?_
  have hid_mk : IdentDistrib (fun ω ↦ (H_mk ω).row i) τ P P' :=
    (IdentDistrib.of_ae_eq (hmk_meas i).aemeasurable (hmk_ae i).symm).trans (hrow i)
  exact ((hid_mk.comp hW_meas).levyConcVec_eq _).le

end RowTensorization

/-! ### 3. Gaussian hypercube packing and Livshyts random-rounding frame net (`lem:basis-net`) -/

section LatticePacking

/-- **Gaussian hypercube-packing bound for integer lattice balls**: any finite subset
`S ⊆ ι → ℤ` whose points satisfy `∑ i, (z i : ℝ) ^ 2 ≤ A * |ι|` (`0 < A`) has cardinality
at most `(√(48 * A + 12)) ^ |ι|`. -/
theorem card_int_sq_sum_le {ι : Type*} [Fintype ι] {A : ℝ} (hA : 0 < A) (S : Finset (ι → ℤ))
    (hS : ∀ z ∈ S, ∑ i : ι, (z i : ℝ) ^ 2 ≤ A * (Fintype.card ι : ℝ)) :
    (S.card : ℝ) ≤ (Real.sqrt (48 * A + 12)) ^ Fintype.card ι := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [Fintype.card_eq_zero, pow_zero]; exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp)
  set n : ℕ := Fintype.card ι; set b : ℝ := 1 / (4 * A + 1)
  have hb_pos : 0 < b := by positivity
  set c : ℝ := Real.sqrt (b / Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hb_pos Real.pi_pos)
  let dens : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (c * Real.exp (-b * t ^ 2))
  let μ : Measure ℝ := volume.withDensity dens
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb_pos).const_mul c)
        (ae_of_all _ fun _ ↦ by positivity), integral_const_mul, integral_gaussian b]
    have hmul_one : c * Real.sqrt (Real.pi / b) = 1 := by
      dsimp [c]; rw [← Real.sqrt_mul (div_nonneg hb_pos.le Real.pi_pos.le),
        div_mul_div_cancel₀ Real.pi_pos.ne', div_self hb_pos.ne', Real.sqrt_one]
    rw [hmul_one, ENNReal.ofReal_one]⟩
  let P_G : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ μ
  have h1D_lb (z : ℤ) : ENNReal.ofReal (c * Real.exp (-b * (2 * (z : ℝ) ^ 2 + 1 / 2))) ≤
      μ (Set.Ioo ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2)) := by
    rw [withDensity_apply _ measurableSet_Ioo]
    have hpt : ∀ t ∈ Set.Ioo ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2),
        ENNReal.ofReal (c * Real.exp (-b * (2 * (z : ℝ) ^ 2 + 1 / 2))) ≤ dens t := fun t ht ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have ht_sq : t ^ 2 ≤ 2 * (z : ℝ) ^ 2 + 1 / 2 := by
          nlinarith [ht.1, ht.2, sq_nonneg (t - 2 * (z : ℝ)), sq_nonneg ((z : ℝ) - t)]
        nlinarith)) hc_pos.le)
    refine (?_ : _ = ∫⁻ _ in Set.Ioo ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2),
      ENNReal.ofReal (c * Real.exp (-b * (2 * (z : ℝ) ^ 2 + 1 / 2))) ∂volume).trans_le
      (setLIntegral_mono' measurableSet_Ioo hpt)
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]; ring_nf; simp
  let cube : (ι → ℤ) → Set (ι → ℝ) :=
    fun z ↦ Set.pi Set.univ fun i ↦ Set.Ioo ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)
  have hcube_meas (z : ι → ℤ) : MeasurableSet (cube z) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hcube_disj : (S : Set (ι → ℤ)).PairwiseDisjoint cube := fun z₁ _ z₂ _ hz ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have h1 := hx₁ i (Set.mem_univ i); have h2 := hx₂ i (Set.mem_univ i)
      have hint_ge : (1 : ℝ) ≤ |(z₁ i : ℝ) - (z₂ i : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
      rcases le_or_gt (z₁ i : ℝ) (z₂ i : ℝ) with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hint_ge; linarith [h1.2, h2.1]
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hint_ge; linarith [h1.1, h2.2]
  set q : ℝ := c * Real.exp (-1 / 2); have hq_pos : 0 < q := mul_pos hc_pos (Real.exp_pos _)
  have hcube_lb : ∀ z ∈ S, ENNReal.ofReal (q ^ n) ≤ P_G (cube z) := fun z hz ↦ by
    rw [show P_G (cube z) = ∏ i : ι, μ (Set.Ioo ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)) from
      Measure.pi_pi _ _]
    refine le_trans ?_ (Finset.prod_le_prod fun i _ ↦ h1D_lb (z i))
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, mul_pow,
      ← exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hc_pos.le n)
    rw [show (∑ i : ι, -b * (2 * (z i : ℝ) ^ 2 + 1 / 2)) =
        -b * (2 * ∑ i : ι, (z i : ℝ) ^ 2 + (n : ℝ) / 2) by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; ring]
    have hb_def : b * (2 * (A * (n : ℝ)) + (n : ℝ) / 2) = (n : ℝ) / 2 := by
      dsimp [b]; field_simp; ring
    nlinarith [hS z hz]
  have hsum_le_one : ENNReal.ofReal ((S.card : ℝ) * q ^ n) ≤ 1 := by
    calc ENNReal.ofReal ((S.card : ℝ) * q ^ n)
        = ∑ _z ∈ S, ENNReal.ofReal (q ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ P_G (⋃ z ∈ S, cube z) := (Finset.sum_le_sum hcube_lb).trans_eq
          (measure_biUnion_finset hcube_disj fun z _ ↦ hcube_meas z).symm
      _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hreal_le : (S.card : ℝ) * q ^ n ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le_one
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le n)),
      ENNReal.toReal_one] at h
  have hq_inv : q⁻¹ ≤ Real.sqrt (48 * A + 12) := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hq_sq : q ^ 2 = b / (Real.pi * Real.exp 1) := by
      dsimp [q, c]; rw [mul_pow, Real.sq_sqrt (div_nonneg hb_pos.le Real.pi_pos.le),
        ← exp_natCast_mul]; norm_num
      rw [Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have heq : (q⁻¹) ^ 2 = Real.pi * Real.exp 1 * (4 * A + 1) := by
      rw [inv_pow, hq_sq]; dsimp [b]; field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
    refine le_sqrt_of_sq_le (heq.le.trans ?_)
    have hpe : Real.pi * Real.exp 1 ≤ 12 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    nlinarith
  rw [show (S.card : ℝ) = ((S.card : ℝ) * q ^ n) * (q⁻¹) ^ n by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, mul_one]]
  exact (mul_le_mul hreal_le (pow_le_pow_left₀ (inv_nonneg.mpr hq_pos.le) hq_inv n)
    (pow_nonneg (inv_nonneg.mpr hq_pos.le) n) zero_le_one).trans_eq (one_mul _)

end LatticePacking

end ProbabilityTheory

namespace Matrix

section RandomRoundingNet

private lemma l2_opNorm_le_of_quarter_nets {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    {S₁ : Finset (EuclideanSpace ℝ (Fin m))} (hS₁_le : ∀ x ∈ S₁, ‖x‖ ≤ 1)
    (hS₁_cov : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ x' ∈ S₁, ‖x - x'‖ ≤ 1 / 4)
    {S₂ : Finset (EuclideanSpace ℝ (Fin k))}
    (hS₂_cov : ∀ y : EuclideanSpace ℝ (Fin k), ‖y‖ ≤ 1 → ∃ y' ∈ S₂, ‖y - y'‖ ≤ 1 / 4)
    (hnet : ∀ x' ∈ S₁, ∀ y' ∈ S₂, |⟪x', M.toEuclideanLin y'⟫_ℝ| ≤ B) : ‖M‖ ≤ 2 * B := by
  rw [Matrix.l2_opNorm_def]
  set L := (toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin k)).trans
    LinearMap.toContinuousLinearMap M
  suffices hhalf : ‖L‖ ≤ (1 / 2) * ‖L‖ + B by linarith
  have hunit : ∀ y : EuclideanSpace ℝ (Fin k), ‖y‖ ≤ 1 → ‖L y‖ ≤ (1 / 2) * ‖L‖ + B := fun y hy ↦ by
    by_cases hLy : L y = 0
    · rw [hLy, norm_zero]; positivity
    · let x : EuclideanSpace ℝ (Fin m) := (‖L y‖)⁻¹ • L y
      have hx_norm : ‖x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLy)]
      have hx_in : ⟪x, L y⟫_ℝ = ‖L y‖ := by
        dsimp [x]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLy), one_mul]
      obtain ⟨x', hx'S, hxx'⟩ := hS₁_cov x hx_norm.le
      obtain ⟨y', hy'S, hyy'⟩ := hS₂_cov y hy
      have hdecomp : ⟪x, L y⟫_ℝ = ⟪x - x', L y⟫_ℝ + ⟪x', L (y - y')⟫_ℝ + ⟪x', L y'⟫_ℝ := by
        rw [inner_sub_left, map_sub, inner_sub_right]; ring
      have ht1 : ⟪x - x', L y⟫_ℝ ≤ (1 / 4) * ‖L‖ :=
        (real_inner_le_norm _ _).trans ((mul_le_mul hxx'
          ((L.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg L) hy))
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have ht2 : ⟪x', L (y - y')⟫_ℝ ≤ (1 / 4) * ‖L‖ :=
        (real_inner_le_norm _ _).trans ((mul_le_mul (hS₁_le x' hx'S)
          ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hyy' (norm_nonneg L)))
          (norm_nonneg _) zero_le_one).trans_eq (by ring))
      have hnet' : ⟪x', L y'⟫_ℝ ≤ B := (le_abs_self _).trans (hnet x' hx'S y' hy'S)
      linarith [hdecomp, hx_in, ht1, ht2, hnet']
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun z ↦ ?_
  by_cases hz : z = 0
  · simp [hz]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hy1 : ‖(‖z‖)⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
    rw [show ‖L z‖ = ‖z‖ * ‖L ((‖z‖)⁻¹ • z)‖ by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), ← mul_assoc,
        mul_inv_cancel₀ hzn.ne', one_mul]]
    exact (mul_le_mul_of_nonneg_left (hunit _ hy1) hzn.le).trans_eq (mul_comm _ _)

private lemma exists_two_point_rounding_measure {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    ∃ (μ : Measure ℝ) (a b_pt : ℝ),
      IsProbabilityMeasure μ ∧ a ≤ b_pt ∧ b_pt - a = ε ∧ |a| ≤ ε ∧ |b_pt| ≤ ε ∧
      (∃ z : ℤ, u + a = ε * (z : ℝ)) ∧ (∃ z : ℤ, u + b_pt = ε * (z : ℝ)) ∧
      (∀ᵐ t ∂μ, t = a ∨ t = b_pt) ∧ ∫ t, t ∂μ = 0 ∧ ∫ t, t ^ 2 ∂μ ≤ ε ^ 2 / 4 := by
  let q : ℤ := ⌊u / ε⌋; let a : ℝ := ε * (q : ℝ) - u; let b_pt : ℝ := ε * ((q + 1 : ℤ) : ℝ) - u
  have ha_nonpos : a ≤ 0 := by
    have hle := (mul_le_mul_of_nonneg_left (Int.floor_le (u / ε)) hε.le).trans_eq
      (mul_div_cancel₀ u hε.ne')
    dsimp [a]; linarith
  have hb_pos : 0 < b_pt := by
    have hlt := (mul_div_cancel₀ u hε.ne').symm.trans_lt
      (mul_lt_mul_of_pos_left (Int.lt_floor_add_one (u / ε)) hε)
    dsimp [b_pt]; push_cast; linarith
  have hba : b_pt - a = ε := by dsimp [a, b_pt]; push_cast; ring
  let w : ℝ := b_pt / ε
  have hw0 : 0 ≤ w := div_nonneg hb_pos.le hε.le
  have hw1 : w ≤ 1 := (div_le_one hε).mpr (by linarith)
  let μ : Measure ℝ := ENNReal.ofReal w • Measure.dirac a +
    ENNReal.ofReal (1 - w) • Measure.dirac b_pt
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add hw0 (sub_nonneg.mpr hw1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hint_eq (f : ℝ → ℝ) : ∫ t, f t ∂μ = w * f a + (1 - w) * f b_pt := by
    have hi_a : Integrable f (ENNReal.ofReal w • Measure.dirac a) :=
      (integrable_dirac (a := a) (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi_b : Integrable f (ENNReal.ofReal (1 - w) • Measure.dirac b_pt) :=
      (integrable_dirac (a := b_pt) (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi_a hi_b, integral_smul_measure, integral_smul_measure,
      integral_dirac f a, integral_dirac f b_pt, ENNReal.toReal_ofReal hw0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hw1)]; simp [smul_eq_mul]
  refine ⟨μ, a, b_pt, hprob, by linarith, hba,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    ⟨q, by dsimp [a]; ring⟩, ⟨q + 1, by dsimp [b_pt]; ring⟩, by rw [ae_iff]; simp [μ], ?_, ?_⟩
  · rw [hint_eq (fun t ↦ t)]; dsimp [w]; field_simp [hε.ne']; nlinarith [hba]
  · rw [hint_eq (fun t ↦ t ^ 2)]
    have h1mw : 1 - w = (-a) / ε := by dsimp [w]; field_simp [hε.ne']; linarith [hba]
    have hquad : w * a ^ 2 + (1 - w) * b_pt ^ 2 = (-a) * b_pt := by
      rw [h1mw]; dsimp [w]; field_simp [hε.ne']; nlinarith [hba]
    rw [hquad]; nlinarith [sq_nonneg ((-a) - b_pt), hba]

/-- **Livshyts's random-rounding orthonormal frame net** (
 (b)): for `k ≤ d` and `δ ∈ (0, 1 / 2)`, there exists a finite set
`W_net ⊆ Matrix (Fin (2 * d)) (Fin k) ℝ` of size `|W_net| ≤ (64 / δ) ^ (2 * d * k)` approximating
every orthonormal frame `U` simultaneously in left-multiplied Frobenius norm, Frobenius norm, and
Euclidean `ℓ²` operator norm. -/
theorem exists_random_rounding_orthonormalFrame_net
    {d k : ℕ} (hkd : k ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ W_net : Finset (Matrix (Fin (2 * d)) (Fin k) ℝ),
      (W_net.card : ℝ) ≤ (64 / δ) ^ (2 * d * k) ∧
      ∀ U : Matrix (Fin (2 * d)) (Fin k) ℝ, U.IsOrthonormalFrame →
        ∀ (r : ℕ) (A : Matrix (Fin r) (Fin (2 * d)) ℝ),
          ∃ W ∈ W_net,
            matrixFrobNorm (A * (W - U)) ≤
              δ * Real.sqrt ((k : ℝ) / (2 * d)) * matrixFrobNorm A ∧
            matrixFrobNorm (W - U) ≤ δ * Real.sqrt k ∧ ‖W - U‖ ≤ 8 * δ := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨{0}, by simp, fun U _ _ _ ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    have hU0 : U = 0 := Matrix.ext fun _ j ↦ j.elim0; subst hU0; simp [le_of_lt hδ0]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hd_pos : 0 < d := hk_pos.trans_le hkd
  set m : ℕ := 2 * d; have hm_pos : 0 < m := by omega
  let ι := Fin m × Fin k; set ε : ℝ := δ / (4 * Real.sqrt m)
  have hε_pos : 0 < ε := div_pos hδ0 (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
  let M_int : ℕ := ⌈2 * Real.sqrt k / ε⌉₊
  let Z_ball : Finset (ι → ℤ) :=
    (Fintype.piFinset fun _ ↦ Finset.Icc (-(M_int : ℤ)) (M_int : ℤ)).filter
      fun z ↦ ∑ p : ι, (z p : ℝ) ^ 2 ≤ (2 * Real.sqrt k / ε) ^ 2
  let W_net : Finset (Matrix (Fin m) (Fin k) ℝ) :=
    Z_ball.image fun z ↦ Matrix.of fun i j ↦ ε * (z (i, j) : ℝ)
  have hrad_sq : (2 * Real.sqrt k / ε) ^ 2 = (64 / δ ^ 2) * (Fintype.card ι : ℝ) := by
    rw [show (Fintype.card ι : ℝ) = (m : ℝ) * (k : ℝ) by simp [ι, Fintype.card_prod]]; dsimp [ε]
    rw [div_div_eq_mul_div, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
      Real.sq_sqrt (Nat.cast_nonneg m)]; field_simp [hδ0.ne']; ring
  have hcard_net : (W_net.card : ℝ) ≤ (64 / δ) ^ (2 * d * k) := by
    have h2 := ProbabilityTheory.card_int_sq_sum_le (A := 64 / δ ^ 2) (by positivity) Z_ball
      fun z hz ↦ (Finset.mem_filter.mp hz).2.trans_eq hrad_sq
    rw [show Fintype.card ι = 2 * d * k by simp [ι, m, Nat.mul_assoc]] at h2
    refine (Nat.cast_le.mpr Finset.card_image_le).trans
      (h2.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _))
    have h12 : (12 : ℝ) ≤ 3 / δ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith
    have hsq_le : 48 * (64 / δ ^ 2) + 12 ≤ (64 / δ) ^ 2 := by
      have hd_inv : 0 ≤ 1 / δ ^ 2 := by positivity
      rw [div_pow]; ring_nf at h12 ⊢; linarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨W_net, hcard_net, fun U hU r A ↦ ?_⟩
  have hround := fun p : ι ↦ exists_two_point_rounding_measure hε_pos (U p.1 p.2)
  let μ : ι → Measure ℝ := fun p ↦ (hround p).choose
  let a : ι → ℝ := fun p ↦ (hround p).choose_spec.choose
  let b_pt : ι → ℝ := fun p ↦ (hround p).choose_spec.choose_spec.choose
  have hspec := fun p : ι ↦ (hround p).choose_spec.choose_spec.choose_spec
  have hμ_prob : ∀ p : ι, IsProbabilityMeasure (μ p) := fun p ↦ (hspec p).1
  let P : Measure (ι → ℝ) := Measure.pi μ
  have hproj_meas (p : ι) : Measurable (fun ω : ι → ℝ ↦ ω p) := measurable_pi_apply p
  have hmap_eval (p : ι) : P.map (fun ω : ι → ℝ ↦ ω p) = μ p := by
    simpa [Function.eval] using Measure.pi_map_eval (μ := μ) p
  have hindep : iIndepFun (fun (p : ι) (ω : ι → ℝ) ↦ ω p) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hae_coord (p : ι) : ∀ᵐ ω ∂P,
      ω p ∈ Set.Icc (a p) (b_pt p) ∧ |ω p| ≤ ε ∧ ∃ z : ℤ, U p.1 p.2 + ω p = ε * (z : ℝ) := by
    obtain ⟨_, hab, _, ha_abs, hb_abs, hza, hzb, hae_p, _, _⟩ := hspec p
    have hmeas_ab : MeasurableSet {t : ℝ | t = a p ∨ t = b_pt p} :=
      (measurableSet_singleton (a p)).union (measurableSet_singleton (b_pt p))
    filter_upwards [(ae_map_iff (hproj_meas p).aemeasurable hmeas_ab).mp (by rwa [hmap_eval p])]
      with ω hω
    rcases hω with h_eq | h_eq <;> rw [h_eq]
    · exact ⟨⟨le_rfl, hab⟩, ha_abs, hza⟩
    · exact ⟨⟨hab, le_rfl⟩, hb_abs, hzb⟩
  have hmean0 (p : ι) : ∫ ω, ω p ∂P = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, hmean_p, _⟩ := hspec p
    have hm := integral_map (μ := P) (hproj_meas p).aemeasurable aestronglyMeasurable_id
    rw [hmap_eval p] at hm; exact hm.symm.trans hmean_p
  have hsq_le_eps (p : ι) : ∫ ω, (ω p) ^ 2 ∂P ≤ ε ^ 2 / 4 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hsq_p⟩ := hspec p
    have hm := integral_map (μ := P) (hproj_meas p).aemeasurable
      (continuous_pow 2).aestronglyMeasurable
    rw [hmap_eval p] at hm; exact hm.symm.le.trans hsq_p
  let c_sub : ℝ≥0 := ⟨ε ^ 2 / 4, by positivity⟩
  have hsubG (p : ι) : HasSubgaussianMGF (fun ω : ι → ℝ ↦ ω p) c_sub P := by
    obtain ⟨_, _, hba_p, _, _, _, _, _, _, _⟩ := hspec p
    have hIcc : ∀ᵐ ω ∂P, ω p ∈ Set.Icc (a p) (b_pt p) := by
      filter_upwards [hae_coord p] with ω hω using hω.1
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hproj_meas p).aemeasurable hIcc (hmean0 p)
    have hc_eq : ((‖b_pt p - a p‖₊ / 2) ^ 2 : ℝ≥0) = c_sub := by
      ext; change (((‖b_pt p - a p‖₊ : ℝ) / 2) ^ 2) = ε ^ 2 / 4
      rw [coe_nnNorm, hba_p, Real.norm_of_nonneg hε_pos.le]; ring
    rwa [hc_eq] at h
  let R : (ι → ℝ) → Matrix (Fin m) (Fin k) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  let E₀ : Set (ι → ℝ) := {ω | ∀ p : ι, |ω p| ≤ ε ∧ ∃ z : ℤ, U p.1 p.2 + ω p = ε * (z : ℝ)}
  have hE₀c : P.real E₀ᶜ = 0 := by
    have hE₀_ae : ∀ᵐ ω ∂P, ω ∈ E₀ := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω p using ⟨(hω p).2.1, (hω p).2.2⟩
    have hnull : P E₀ᶜ = 0 := ae_iff.mp hE₀_ae
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  let E₁ : Set (ι → ℝ) :=
    {ω | matrixFrobNorm (A * R ω) ≤ δ * Real.sqrt ((k : ℝ) / m) * matrixFrobNorm A}
  have hE₁c : P.real E₁ᶜ ≤ 1 / 64 := by
    by_cases hA0 : matrixFrobNorm A = 0
    · simp [E₁, matrixFrobNorm_eq_zero_iff.mp hA0]
    · have hA_pos : 0 < matrixFrobNorm A := lt_of_le_of_ne (matrixFrobNorm_nonneg A) (Ne.symm hA0)
      have hint_mul (p q : ι) : Integrable (fun ω : ι → ℝ ↦ ω p * ω q) P := by
        have hIcc : ∀ᵐ ω ∂P, ω p * ω q ∈ Set.Icc (-(ε ^ 2)) (ε ^ 2) := by
          filter_upwards [hae_coord p, hae_coord q] with ω hp hq
          exact abs_le.mp (by
            rw [abs_mul, sq]; exact mul_le_mul hp.2.1 hq.2.1 (abs_nonneg _) hε_pos.le)
        exact Integrable.of_mem_Icc (-(ε ^ 2)) (ε ^ 2)
          ((hproj_meas p).mul (hproj_meas q)).aemeasurable hIcc
      have hcross (p q : ι) (hpq : p ≠ q) : ∫ ω, ω p * ω q ∂P = 0 := by
        rw [(hindep.indepFun hpq).integral_fun_mul_eq_mul_integral
          (hproj_meas p).aestronglyMeasurable (hproj_meas q).aestronglyMeasurable,
          hmean0 p, zero_mul]
      have hexpand (a_idx : Fin r) (j : Fin k) :
          (fun ω : ι → ℝ ↦ ((A * R ω) a_idx j) ^ 2) = fun ω ↦ ∑ i₁ : Fin m, ∑ i₂ : Fin m,
            (A a_idx i₁ * A a_idx i₂) * (ω (i₁, j) * ω (i₂, j)) := by
        ext ω; simp only [R, Matrix.mul_apply, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint_entry (a_idx : Fin r) (j : Fin k) :
          Integrable (fun ω : ι → ℝ ↦ ((A * R ω) a_idx j) ^ 2) P := by
        rw [hexpand a_idx j]
        exact integrable_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
          (hint_mul (i₁, j) (i₂, j)).const_mul _
      have hcol_exp (a_idx : Fin r) (j : Fin k) :
          ∫ ω, ((A * R ω) a_idx j) ^ 2 ∂P ≤ (ε ^ 2 / 4) * ∑ i : Fin m, A a_idx i ^ 2 := by
        simp_rw [congrFun (hexpand a_idx j)]
        rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
          (hint_mul (i₁, j) (i₂, j)).const_mul _]
        have hdiag : ∑ i₁ : Fin m, ∫ ω, ∑ i₂ : Fin m,
              (A a_idx i₁ * A a_idx i₂) * (ω (i₁, j) * ω (i₂, j)) ∂P =
            ∑ i₁ : Fin m, (A a_idx i₁) ^ 2 * ∫ ω, (ω (i₁, j)) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [integral_finsetSum _ fun i₂ _ ↦ (hint_mul (i₁, j) (i₂, j)).const_mul _]
          simp_rw [integral_const_mul]; rw [Finset.sum_eq_single i₁]
          · simp [sq]
          · intro i₂ _ hi₂
            rw [hcross (i₁, j) (i₂, j) (fun h ↦ hi₂ (Prod.mk.inj h).1.symm), mul_zero]
          · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁
        rw [hdiag, Finset.mul_sum]
        exact Finset.sum_le_sum fun i₁ _ ↦ by
          have := mul_le_mul_of_nonneg_left (hsq_le_eps (i₁, j)) (sq_nonneg (A a_idx i₁)); linarith
      set th : ℝ := (δ * Real.sqrt ((k : ℝ) / m) * matrixFrobNorm A) ^ 2
      have hth_pos : 0 < th := sq_pos_of_pos
        (mul_pos (mul_pos hδ0 (Real.sqrt_pos.mpr (by positivity))) hA_pos)
      have hfrob_int : Integrable (fun ω ↦ matrixFrobNorm (A * R ω) ^ 2) P := by
        simp_rw [matrixFrobNorm_sq_real]
        exact integrable_finsetSum _ fun a_idx _ ↦ integrable_finsetSum _ fun j _ ↦
          hint_entry a_idx j
      have hexp_total : ∫ ω, matrixFrobNorm (A * R ω) ^ 2 ∂P ≤ th / 64 := by
        simp_rw [matrixFrobNorm_sq_real]
        rw [integral_finsetSum _ fun a_idx _ ↦ integrable_finsetSum _ fun j _ ↦ hint_entry a_idx j]
        refine (Finset.sum_le_sum (g := fun a_idx ↦
          ∑ _j : Fin k, (ε ^ 2 / 4) * ∑ i : Fin m, A a_idx i ^ 2) fun a_idx _ ↦ ?_).trans_eq ?_
        · rw [integral_finsetSum _ fun j _ ↦ hint_entry a_idx j]
          exact Finset.sum_le_sum fun j _ ↦ hcol_exp a_idx j
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          rw [← matrixFrobNorm_sq_real A]; dsimp [th, ε]
          rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne]; ring
      have hsub_th : E₁ᶜ ⊆ {ω | th ≤ matrixFrobNorm (A * R ω) ^ 2} := fun ω hω ↦ by
        simp only [E₁, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        exact (pow_lt_pow_left₀ hω (by positivity) two_ne_zero).le
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ sq_nonneg (matrixFrobNorm (A * R ω))) hfrob_int th
      exact (measureReal_mono hsub_th).trans <|
        ((le_div_iff₀ hth_pos).mpr (by simpa [mul_comm] using hmark)).trans <|
          (div_le_div_of_nonneg_right hexp_total hth_pos.le).trans_eq (by field_simp [hth_pos.ne'])
  let E₂ : Set (ι → ℝ) := {ω | ‖R ω‖ ≤ 8 * δ}
  have hE₂c : P.real E₂ᶜ ≤ 1 / 2 := by
    have hq_pos : (0 : ℝ) < 1 / 4 := by norm_num
    obtain ⟨S₁, hS₁_le, hS₁_cov, hS₁_card⟩ :=
      ProbabilityTheory.exists_net_closedBall_euclidean m zero_lt_one hq_pos
    obtain ⟨S₂, hS₂_le, hS₂_cov, hS₂_card⟩ :=
      ProbabilityTheory.exists_net_closedBall_euclidean k zero_lt_one hq_pos
    have hsub_net : E₂ᶜ ⊆
        ⋃ z ∈ S₁ ×ˢ S₂, {ω | 4 * δ ≤ |⟪z.1, (R ω).toEuclideanLin z.2⟫_ℝ|} := fun ω hω ↦ by
      simp only [E₂, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; by_contra hnot
      simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      linarith [l2_opNorm_le_of_quarter_nets (R ω) (by positivity : 0 ≤ 4 * δ)
        hS₁_le hS₁_cov hS₂_cov fun x' hx' y' hy' ↦
          (hnot (x', y') (Finset.mem_product.mpr ⟨hx', hy'⟩)).le]
    have htail_pair : ∀ z ∈ S₁ ×ˢ S₂,
        P.real {ω | 4 * δ ≤ |⟪z.1, (R ω).toEuclideanLin z.2⟫_ℝ|} ≤
          2 * Real.exp (-1024 * (d : ℝ)) := fun z hz ↦ by
      rcases Finset.mem_product.mp hz with ⟨hz₁, hz₂⟩
      let coeff : ι → ℝ := fun p ↦ z.1.ofLp p.1 * z.2.ofLp p.2
      let Z : (ι → ℝ) → ℝ := fun ω ↦ ∑ p : ι, coeff p * ω p
      have hZ_eq (ω : ι → ℝ) : ⟪z.1, (R ω).toEuclideanLin z.2⟫_ℝ = Z ω := by
        dsimp only [Z]; rw [PiLp.inner_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [R, coeff, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.of_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hZ_eq]
      let S_c : ℝ≥0 := ∑ p : ι, NNReal.mk (coeff p ^ 2) (sq_nonneg _) * c_sub
      have hZ_subG : HasSubgaussianMGF Z S_c P := HasSubgaussianMGF.sum_of_iIndepFun
        (hindep.comp (fun p t ↦ coeff p * t) fun _ ↦ by fun_prop)
        fun p _ ↦ (hsubG p).const_mul (coeff p)
      have hSc_le : (S_c : ℝ) ≤ δ ^ 2 / (128 * (d : ℝ)) := by
        have hsum_coeff : ∑ p : ι, coeff p ^ 2 ≤ 1 := by
          have hprod_eq : ∑ p : ι, coeff p ^ 2 = ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 := by
            rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [coeff, Real.norm_eq_abs, mul_pow]
          have h1 : ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [hS₁_le z.1 hz₁, norm_nonneg z.1]
          have h2 : ‖z.2‖ ^ 2 ≤ 1 := by nlinarith [hS₂_le z.2 hz₂, norm_nonneg z.2]
          rw [hprod_eq]; exact (mul_le_of_le_one_right (sq_nonneg _) h2).trans h1
        have hc_val : (c_sub : ℝ) = δ ^ 2 / (128 * (d : ℝ)) := by
          change ε ^ 2 / 4 = δ ^ 2 / (128 * (d : ℝ))
          dsimp [ε, m]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          push_cast; field_simp; ring
        simp only [S_c, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul, hc_val]
        exact mul_le_of_le_one_left (by positivity) hsum_coeff
      set t_ch : ℝ := 512 * (d : ℝ) / δ; have ht_ch_nn : 0 ≤ t_ch := by positivity
      have hexp_bound : -t_ch * (4 * δ) + (S_c : ℝ) * t_ch ^ 2 / 2 ≤ -1024 * (d : ℝ) := by
        have h1 : -t_ch * (4 * δ) = -2048 * (d : ℝ) := by dsimp [t_ch]; field_simp [hδ0.ne']; ring
        have h2 : (S_c : ℝ) * t_ch ^ 2 / 2 ≤ 1024 * (d : ℝ) := by
          refine (?_ : (S_c : ℝ) * t_ch ^ 2 / 2 ≤
            (δ ^ 2 / (128 * (d : ℝ))) * t_ch ^ 2 / 2).trans_eq ?_
          · gcongr
          · dsimp [t_ch]; have hd_ne : (d : ℝ) ≠ 0 := by positivity
            field_simp [hδ0.ne', hd_ne]; ring
        linarith
      have hch (Y : (ι → ℝ) → ℝ) (hY : HasSubgaussianMGF Y S_c P) :
          P.real {ω | 4 * δ ≤ Y ω} ≤ Real.exp (-1024 * (d : ℝ)) :=
        (measure_ge_le_exp_mul_mgf (4 * δ) ht_ch_nn (hY.integrable_exp_mul t_ch)).trans <|
          (mul_le_mul_of_nonneg_left (hY.mgf_le t_ch) (Real.exp_pos _).le).trans <|
            (Real.exp_add _ _).symm.le.trans (Real.exp_le_exp.mpr hexp_bound)
      have hsub_pm : {ω | 4 * δ ≤ |Z ω|} ⊆ {ω | 4 * δ ≤ Z ω} ∪ {ω | 4 * δ ≤ (-Z) ω} :=
        fun ω hω ↦ by simpa only [Set.mem_ofPred_eq, mem_union, Pi.neg_apply, le_abs] using hω
      exact ((measureReal_mono hsub_pm).trans (measureReal_union_le _ _)).trans
        (by linarith [hch Z hZ_subG, hch (-Z) hZ_subG.neg])
    have hP_union : P E₂ᶜ ≤
        ENNReal.ofReal (((S₁ ×ˢ S₂).card : ℝ) * (2 * Real.exp (-1024 * (d : ℝ)))) :=
      ((measure_mono hsub_net).trans (measure_biUnion_finset_le _ _)).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (2 * Real.exp (-1024 * (d : ℝ))))
          fun z hz ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal (htail_pair z hz)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast])
    have hreal_u := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_union).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    rw [← measureReal_def] at hreal_u
    have hcard_prod : ((S₁ ×ˢ S₂).card : ℝ) ≤ (729 : ℝ) ^ d := by
      rw [Finset.card_product, Nat.cast_mul]
      have h9m : (1 + 2 * 1 / (1 / 4 : ℝ)) ^ m = (81 : ℝ) ^ d := by
        rw [show (1 + 2 * 1 / (1 / 4 : ℝ)) = 9 by norm_num, show m = 2 * d from rfl, pow_mul]
        norm_num
      have h9k : (1 + 2 * 1 / (1 / 4 : ℝ)) ^ k ≤ (9 : ℝ) ^ d := by
        rw [show (1 + 2 * 1 / (1 / 4 : ℝ)) = 9 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) hkd
      exact (mul_le_mul (hS₁_card.trans_eq h9m) (hS₂_card.trans h9k)
        (Nat.cast_nonneg _) (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    have h729_exp : (729 : ℝ) ^ d * Real.exp (-1024 * (d : ℝ)) ≤ 1 / 4 := by
      have h729 : (729 : ℝ) ≤ Real.exp 8 := by
        have h52 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
          ProbabilityTheory.five_halves_le_exp_one 8
        rw [← exp_natCast_mul] at h52; norm_num at h52; linarith
      have hprod_d : (729 : ℝ) ^ d * Real.exp (-1024 * (d : ℝ)) ≤ Real.exp (-1016 * (d : ℝ)) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h729 d)
          (Real.exp_pos _).le).trans_eq
          (by rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; ring)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
      have hexp_neg2 : Real.exp (-1016 * (d : ℝ)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp (-2) ≤ 4 / 25 := by
        rw [show (-2 : ℝ) = (2 : ℕ) * (-1) by norm_num, exp_natCast_mul]
        exact (pow_le_pow_left₀ (by positivity) ProbabilityTheory.exp_neg_one_le_two_fifths'
          2).trans_eq (by norm_num)
      linarith
    nlinarith [Real.exp_pos (-1024 * (d : ℝ))]
  have hbad_lt : P.real (E₀ᶜ ∪ E₁ᶜ ∪ E₂ᶜ) < 1 :=
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)).trans_lt
      (by linarith)
  have hgood_ne : (E₀ ∩ E₁ ∩ E₂).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcomp_univ : E₀ᶜ ∪ E₁ᶜ ∪ E₂ᶜ = Set.univ := by
      rw [← compl_inter, ← compl_inter, hemp, compl_empty]
    rw [hcomp_univ, probReal_univ] at hbad_lt; exact lt_irrefl 1 hbad_lt
  obtain ⟨ω, ⟨⟨hω₀, hω₁⟩, hω₂⟩⟩ := hgood_ne
  let z_fn : ι → ℤ := fun p ↦ (hω₀ p).2.choose
  have hz_eq (p : ι) : U p.1 p.2 + ω p = ε * (z_fn p : ℝ) := (hω₀ p).2.choose_spec
  let W : Matrix (Fin m) (Fin k) ℝ := U + R ω
  have hW_sub : W - U = R ω := add_sub_cancel_left U (R ω)
  have hR_frob : matrixFrobNorm (R ω) ≤ (δ / 4) * Real.sqrt k := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [matrixFrobNorm_sq_real]
    refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _j : Fin k, ε ^ 2) fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω₀ (i, j)).1 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
      Real.sq_sqrt (Nat.cast_nonneg k)]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  have hW_frob : matrixFrobNorm W ≤ 2 * Real.sqrt k := by
    have hU_frob : matrixFrobNorm U = Real.sqrt k := by simpa using hU.frobeniusNorm_eq
    exact (matrixFrobNorm_add_le U (R ω)).trans (by nlinarith [Real.sqrt_nonneg k])
  have hW_mem : W ∈ W_net := by
    have hW_of : W = Matrix.of fun i j ↦ ε * (z_fn (i, j) : ℝ) := Matrix.ext fun i j ↦ hz_eq (i, j)
    refine Finset.mem_image.mpr ⟨z_fn, Finset.mem_filter.mpr ⟨?_, ?_⟩, hW_of.symm⟩
    · refine Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_Icc.mpr ?_
      have hWp : W p.1 p.2 = ε * (z_fn p : ℝ) := hz_eq p
      have hentry_sq : (ε * (z_fn p : ℝ)) ^ 2 ≤ (2 * Real.sqrt k) ^ 2 := by
        rw [← hWp]
        exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (W p.1 j)) (Finset.mem_univ p.2)).trans <|
          (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (W i j))
            (Finset.mem_univ p.1)).trans <| (matrixFrobNorm_sq_real W).symm.le.trans
              (pow_le_pow_left₀ (matrixFrobNorm_nonneg W) hW_frob 2)
      have habs_z : |(z_fn p : ℝ)| ≤ 2 * Real.sqrt k / ε := by
        rw [le_div_iff₀ hε_pos, mul_comm, ← abs_of_pos hε_pos, ← abs_mul]
        exact abs_le_of_sq_le_sq hentry_sq (by positivity)
      obtain ⟨h1, h2⟩ := abs_le.mp (habs_z.trans (Nat.le_ceil _))
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · have hsum_W : ∑ p : ι, (ε * (z_fn p : ℝ)) ^ 2 = matrixFrobNorm W ^ 2 := by
        rw [matrixFrobNorm_sq_real, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [← hz_eq (i, j)]; rfl
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hε_pos), Finset.sum_mul]
      exact (Finset.sum_le_sum fun p _ ↦ by linarith :
        ∑ p : ι, (z_fn p : ℝ) ^ 2 * ε ^ 2 ≤ ∑ p : ι, (ε * (z_fn p : ℝ)) ^ 2).trans
        (hsum_W.le.trans (pow_le_pow_left₀ (matrixFrobNorm_nonneg W) hW_frob 2))
  refine ⟨W, hW_mem, ?_, ?_, ?_⟩
  · rw [hW_sub]; exact hω₁.trans_eq (by push_cast [m]; rfl)
  · rw [hW_sub]; exact hR_frob.trans (by nlinarith [Real.sqrt_nonneg k])
  · rw [hW_sub]; exact hω₂

end RandomRoundingNet

end Matrix
