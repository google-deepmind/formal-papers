module

public import Mathlib.Data.Matrix.Block
public import PaperLib.Probability.RandomMatrix.GaussianSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Rectangular Schur Bounds and Second-Order Bilinear Gaussian Random Tensors

Deterministic rectangular incidence-degree operator-norm bounds, even operator-norm moment bounds
for rectangular real Gaussian matrix series, and the Deng–Nahmod–Yue second-order bilinear Gaussian
random tensor $L^p$ operator-norm inequality in terms of the four-flattening norm, proved entirely
under standard Lean axioms.

## Main declarations

* `Matrix.opNorm_toEuclideanLin_fromBlocks_zero`: Euclidean operator-norm identity for
  block-diagonal matrices.
* `Matrix.opNorm_toEuclideanLin_le_of_support_deg`: rectangular support-degree sparsity corollary
  of Schur's test over `RCLike` scalars.
* `ProbabilityTheory.integral_opNorm_pow_two_mul_gaussianMatrixSeries_le`: even operator-norm
  moment bound for rectangular real Gaussian matrix series via Girko hermitization.
* `ProbabilityTheory.flatteningABCtoE`, `ProbabilityTheory.flatteningABEtoC`,
  `ProbabilityTheory.flatteningACtoBE`, `ProbabilityTheory.flatteningBCtoAE`,
  `ProbabilityTheory.fourFlatteningNorm`, `ProbabilityTheory.tensorDimSum`,
  `ProbabilityTheory.bilinearGaussianMatrix`, `ProbabilityTheory.bilinearGaussianMatrixComplex`:
  canonical four-way tensor flattenings, four-flattening norm, dimension sum, and bilinear
  Gaussian random matrices.
* `ProbabilityTheory.eLpNorm_opNorm_bilinearGaussianMatrix_le`,
  `ProbabilityTheory.integral_opNorm_bilinearGaussianMatrix_rpow_le`,
  `ProbabilityTheory.eLpNorm_opNorm_bilinearGaussianMatrixComplex_le`,
  `ProbabilityTheory.integral_opNorm_bilinearGaussianMatrixComplex_rpow_le`: explicit $L^p$
  operator-norm bounds (`2 ≤ p`) controlled by `(p + log L) * fourFlatteningNorm H`.
* `ProbabilityTheory.exists_bilinearGaussianMatrix_fin_two_witness`,
  `ProbabilityTheory.diagonalBilinearTensor`,
  `ProbabilityTheory.sharpness_bilinearGaussianMatrix_mixed_flattenings`,
  `ProbabilityTheory.exists_gt_mul_mixed_flattening_opNorm`: `Fin 2` non-vacuity witness and
  sharpness counterexample showing mixed flattenings alone cannot control the $L^2$ norm.

## References

* Guangqian Zhao, *Random Tensor Estimates and Deterministic Diagonal Resolutions for Mixed
  Paracontrolled Operators*, arXiv:2606.16662 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real WithLp
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Block-diagonal and incidence-degree Euclidean operator-norm bounds -/

namespace Matrix

/-- The Euclidean operator norm of a block-diagonal matrix `fromBlocks B₁ 0 0 B₂` equals the
maximum of the Euclidean operator norms of `B₁` and `B₂`. -/
theorem opNorm_toEuclideanLin_fromBlocks_zero {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B₁ : Matrix m m 𝕜) (B₂ : Matrix n n 𝕜) :
    ‖(fromBlocks B₁ 0 0 B₂).toEuclideanLin.toContinuousLinearMap‖ =
      max ‖B₁.toEuclideanLin.toContinuousLinearMap‖
        ‖B₂.toEuclideanLin.toContinuousLinearMap‖ := by
  let TF := (fromBlocks B₁ 0 0 B₂).toEuclideanLin.toContinuousLinearMap
  let T₁ := B₁.toEuclideanLin.toContinuousLinearMap
  let T₂ := B₂.toEuclideanLin.toContinuousLinearMap
  have hns (w : EuclideanSpace 𝕜 (m ⊕ n)) :
      ‖w‖ ^ 2 = ‖toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (w.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound TF (by positivity) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    let u : EuclideanSpace 𝕜 m := toLp 2 (w.ofLp ∘ Sum.inl)
    let v : EuclideanSpace 𝕜 n := toLp 2 (w.ofLp ∘ Sum.inr)
    have hTFw : ‖TF w‖ ^ 2 = ‖T₁ u‖ ^ 2 + ‖T₂ v‖ ^ 2 := by
      have ha : (TF w).ofLp = Sum.elim (B₁ *ᵥ u.ofLp) (B₂ *ᵥ v.ofLp) := by
        simp [TF, u, v, toLpLin_apply, fromBlocks_mulVec]
      rw [hns (TF w), ha]; simp [T₁, T₂, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    set M := max ‖T₁‖ ‖T₂‖
    have hu : ‖T₁ u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((T₁.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))) 2
    have hv : ‖T₂ v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((T₂.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))) 2
    calc ‖TF w‖ ^ 2 = ‖T₁ u‖ ^ 2 + ‖T₂ v‖ ^ 2 := hTFw
      _ ≤ M ^ 2 * ‖u‖ ^ 2 + M ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
      _ = (M * ‖w‖) ^ 2 := by rw [← mul_add, ← hns w, mul_pow]
  · refine max_le
      (ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg TF) fun u ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg TF) fun v ↦ ?_)
    · let w : EuclideanSpace 𝕜 (m ⊕ n) := toLp 2 (Sum.elim u.ofLp (0 : n → 𝕜))
      have hw : ‖w‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [hns w]; simp [w, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      have hTFw : ‖T₁ u‖ = ‖TF w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have ha : (TF w).ofLp = Sum.elim (B₁ *ᵥ u.ofLp) (0 : n → 𝕜) := by
          simp [TF, w, toLpLin_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hns (TF w), ha]
        simp [T₁, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      rw [hTFw, ← hw]; exact TF.le_opNorm w
    · let w : EuclideanSpace 𝕜 (m ⊕ n) := toLp 2 (Sum.elim (0 : m → 𝕜) v.ofLp)
      have hw : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [hns w]; simp [w, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      have hTFw : ‖T₂ v‖ = ‖TF w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have ha : (TF w).ofLp = Sum.elim (0 : m → 𝕜) (B₂ *ᵥ v.ofLp) := by
          simp [TF, w, toLpLin_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hns (TF w), ha]
        simp [T₂, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      rw [hTFw, ← hw]; exact TF.le_opNorm w

private lemma sum_norm_le_mul_of_card_filter_le {α 𝕜 : Type*} [RCLike 𝕜] [Fintype α]
    (v : α → 𝕜) {B d : ℝ} (hB : 0 ≤ B) (hv : ∀ a, ‖v a‖ ≤ B)
    (hd : ((Finset.univ.filter fun a : α ↦ v a ≠ 0).card : ℝ) ≤ d) :
    ∑ a : α, ‖v a‖ ≤ B * d := by
  have heq : ∑ a : α, ‖v a‖ = ∑ a ∈ Finset.univ.filter (fun a : α ↦ v a ≠ 0), ‖v a‖ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_).symm
    rw [Finset.mem_filter, not_and, Classical.not_not] at ha; simp [ha (Finset.mem_univ a)]
  rw [heq]
  calc ∑ a ∈ Finset.univ.filter (fun a : α ↦ v a ≠ 0), ‖v a‖
      ≤ ∑ _ ∈ Finset.univ.filter (fun a : α ↦ v a ≠ 0), B := Finset.sum_le_sum fun a _ ↦ hv a
    _ = ((Finset.univ.filter (fun a : α ↦ v a ≠ 0)).card : ℝ) * B := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B * d := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd hB

/-- **Incidence-degree operator-norm bound.** If every entry of `M : Matrix m n 𝕜` has norm at
most `B ≥ 0`, every row has at most `dRow` nonzero entries, and every column has at most `dCol`
nonzero entries, then `‖M‖ ≤ B * √(dRow * dCol)`. -/
theorem opNorm_toEuclideanLin_le_of_support_deg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) {B dRow dCol : ℝ} (hB : 0 ≤ B)
    (hEntry : ∀ i : m, ∀ j : n, ‖M i j‖ ≤ B)
    (hRow : ∀ i : m, ((Finset.univ.filter fun j : n ↦ M i j ≠ 0).card : ℝ) ≤ dRow)
    (hCol : ∀ j : n, ((Finset.univ.filter fun i : m ↦ M i j ≠ 0).card : ℝ) ≤ dCol) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ B * Real.sqrt (dRow * dCol) := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖M.toEuclideanLin.toContinuousLinearMap‖
      = ‖M‖ := by simpa only [LinearEquiv.trans_apply] using (l2_opNorm_def M).symm
    _ ≤ Real.sqrt ((B * dRow) * (B * dCol)) :=
        l2_opNorm_le_sqrt_mul_of_row_col_sum_le M
          (fun i ↦ sum_norm_le_mul_of_card_filter_le (M i) hB (hEntry i) (hRow i))
          (fun j ↦ sum_norm_le_mul_of_card_filter_le (M · j) hB (hEntry · j) (hCol j))
    _ = B * Real.sqrt (dRow * dCol) := by
        rw [show (B * dRow) * (B * dCol) = B ^ 2 * (dRow * dCol) by ring,
          Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]

end Matrix

/-! ### 2. Even operator-norm moments of rectangular Gaussian matrix series -/

namespace ProbabilityTheory

private lemma memLp_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (f a + fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ insert a s, f i x := by
      ext x; simp [Finset.sum_insert has]
    rwa [heq] at hadd

private lemma memLp_pi_norm_gaussianReal {ι : Type*} [Fintype ι] (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (fun g : ι → ℝ ↦ ‖g‖) q (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hsum := memLp_finset_sum_real Finset.univ fun (i : ι) _ ↦
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)).norm
  refine hsum.mono' continuous_norm.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
    fun i ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

private lemma integrable_norm_pow_pi_gaussianReal' {ι : Type*} [Fintype ι] (r : ℕ) :
    Integrable (fun g : ι → ℝ ↦ ‖g‖ ^ r) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hmem := memLp_pi_norm_gaussianReal (ι := ι) (r : ℝ≥0∞) (ENNReal.natCast_ne_top r)
    refine (hmem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hr)
      (ENNReal.natCast_ne_top r)).congr (ae_of_all _ fun g ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g)]

private lemma continuous_opNorm_toEuclideanLin {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] :
    Continuous (fun M : Matrix m n 𝕜 ↦ ‖M.toEuclideanLin.toContinuousLinearMap‖) :=
  (((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap).toLinearMap.continuous_of_finiteDimensional).norm

private lemma opNorm_rectSeries_le {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (S : ι → Matrix m n ℝ) (g : ι → ℝ) :
    ‖(∑ i : ι, g i • S i).toEuclideanLin.toContinuousLinearMap‖ ≤
      (∑ i : ι, ‖(S i).toEuclideanLin.toContinuousLinearMap‖) * ‖g‖ := by
  open scoped Matrix.Norms.L2Operator in
  let _ := Matrix.instL2OpNormedSpace (m := m) (n := n) (𝕜 := ℝ)
  calc ‖∑ i : ι, g i • S i‖ ≤ ∑ i : ι, ‖g i • S i‖ := norm_sum_le _ _
    _ = ∑ i : ι, |g i| * ‖S i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, ‖g‖ * ‖S i‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm g i) (norm_nonneg _)
    _ = (∑ i : ι, ‖S i‖) * ‖g‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma integrable_opNorm_pow_rectSeries {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (S : ι → Matrix m n ℝ) (r : ℕ) :
    Integrable
      (fun g : ι → ℝ ↦ ‖(∑ i : ι, g i • S i).toEuclideanLin.toContinuousLinearMap‖ ^ r)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont_S : Continuous (fun g : ι → ℝ ↦ ∑ i : ι, g i • S i) := by fun_prop
  refine ((integrable_norm_pow_pi_gaussianReal' (ι := ι) r).const_mul
    ((∑ i : ι, ‖(S i).toEuclideanLin.toContinuousLinearMap‖) ^ r)).mono'
    ((continuous_opNorm_toEuclideanLin.comp hcont_S).pow r).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) r), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_rectSeries_le S g) r

private lemma integrable_trace_pow_squareSeries {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : ι → Matrix κ κ ℝ) (r : ℕ) :
    Integrable (fun g : ι → ℝ ↦ ((∑ i : ι, g i • A i) ^ r).trace)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous (fun g : ι → ℝ ↦ ((∑ i : ι, g i • A i) ^ r).trace) := by
    have : Continuous (fun g : ι → ℝ ↦ (∑ i : ι, g i • A i) ^ r) := by fun_prop
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  set L := ∑ i : ι, ‖A i‖
  refine ((integrable_norm_pow_pi_gaussianReal' (ι := ι) r).const_mul
    ((Fintype.card κ : ℝ) * L ^ r)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  have hS : ‖(∑ i : ι, g i • A i) ^ r‖ ≤ L ^ r * ‖g‖ ^ r :=
    (Matrix.l2_opNorm_pow_le _ r).trans (by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_rectSeries_le A g) r)
  calc ‖((∑ i : ι, g i • A i) ^ r).trace‖
      ≤ (Fintype.card κ : ℝ) * ‖(∑ i : ι, g i • A i) ^ r‖ :=
        Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card κ : ℝ) * L ^ r * ‖g‖ ^ r := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)

/-- **Even operator-norm moment bound for rectangular real Gaussian matrix series.**
For any finite family `S : ι → Matrix m n ℝ` and `1 ≤ k`, the `(2 * k)`-th Gaussian moment of the
Euclidean operator norm of `∑ i, g i • S i` is bounded by `(2k)^k (|m| + |n|) σ²^k`, where `σ²`
is the maximum of the row and column matrix variance norms. -/
theorem integral_opNorm_pow_two_mul_gaussianMatrixSeries_le
    {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : ι → Matrix m n ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ g : ι → ℝ, ‖(∑ i : ι, g i • S i).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (2 * k : ℝ) ^ k * ((Fintype.card m + Fintype.card n : ℕ) : ℝ) *
        (max ‖(∑ i : ι, S i * (S i)ᵀ).toEuclideanLin.toContinuousLinearMap‖
          ‖(∑ i : ι, (S i)ᵀ * S i).toEuclideanLin.toContinuousLinearMap‖) ^ k := by
  let A : ι → Matrix (n ⊕ m) (n ⊕ m) ℝ := fun i ↦ Matrix.fromBlocks 0 (S i)ᵀ (S i) 0
  have hA_symm (i : ι) : (A i).IsSymm := by
    ext (x | x) (y | y) <;> simp [A]
  have hsum_herm (g : ι → ℝ) :
      Matrix.fromBlocks 0 (∑ i : ι, g i • S i)ᵀ (∑ i : ι, g i • S i) 0 =
        ∑ i : ι, g i • A i := by
    ext (x | x) (y | y) <;> simp [A, Matrix.sum_apply]
  have hmono :
      ∫ g, ‖(∑ i : ι, g i • S i).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
        ∫ g, ((∑ i : ι, g i • A i) ^ (2 * k)).trace
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    integral_mono (integrable_opNorm_pow_rectSeries S (2 * k))
      (integrable_trace_pow_squareSeries A (2 * k)) fun g ↦ by
        set M : Matrix m n ℝ := ∑ i : ι, g i • S i
        have hS_symm : (∑ i : ι, g i • A i).IsSymm := by
          rw [← hsum_herm g]; ext (x | x) (y | y) <;> simp
        have hnorm_eq : ‖M.toEuclideanLin.toContinuousLinearMap‖ =
            ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖ := by
          open scoped Matrix.Norms.L2Operator in
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [sq, sq]
          have hsqM : (Matrix.fromBlocks 0 Mᵀ M 0)ᴴ * Matrix.fromBlocks 0 Mᵀ M 0 =
              Matrix.fromBlocks (Mᵀ * M) 0 0 (M * Mᵀ) := by
            have hH : (Matrix.fromBlocks 0 Mᵀ M 0)ᴴ = Matrix.fromBlocks 0 Mᵀ M 0 := by
              ext (x | x) (y | y) <;> simp
            rw [hH, Matrix.fromBlocks_multiply]; simp
          have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.fromBlocks 0 Mᵀ M 0)
          have h2 := Matrix.l2_opNorm_conjTranspose_mul_self M
          have h3 := Matrix.l2_opNorm_mul_conjTranspose_self M
          rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h2 h3
          rw [hsum_herm g] at hsqM h1
          rw [hsqM] at h1
          have hmax := Matrix.opNorm_toEuclideanLin_fromBlocks_zero (Mᵀ * M) (M * Mᵀ)
          simp only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] at h1 h2 h3
          rw [hmax, h2, h3, max_self] at h1
          exact h1
        rw [hnorm_eq]; exact opNorm_toEuclideanLin_pow_two_mul_le_trace_pow hS_symm hk
  have hOT := integral_trace_pow_two_mul_gaussianMatrixSeries_le hA_symm k
  have hgram : ∑ i : ι, A i * A i =
      Matrix.fromBlocks (∑ i : ι, (S i)ᵀ * S i) 0 0 (∑ i : ι, S i * (S i)ᵀ) := by
    have hsq (i : ι) : A i * A i = Matrix.fromBlocks ((S i)ᵀ * S i) 0 0 (S i * (S i)ᵀ) := by
      simp [A, Matrix.fromBlocks_multiply]
    ext (x | x) (y | y) <;> simp [hsq, Matrix.sum_apply]
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card n), hgram,
    Matrix.opNorm_toEuclideanLin_fromBlocks_zero, max_comm] at hOT
  exact hmono.trans hOT

/-! ### 3. Four-flattening norm and bilinear Gaussian random tensor bounds -/

section FlatteningsAndDefs

/-- First canonical matrix flattening `(a, b, c) ↦ e` of a four-way tensor `H`. -/
def flatteningABCtoE {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) : Matrix E (A × B × C) 𝕜 :=
  fun e ⟨a, b, c⟩ ↦ H a b c e

/-- Explicit formula for `flatteningABCtoE`. -/
theorem flatteningABCtoE_def {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) :
    flatteningABCtoE H = fun e ⟨a, b, c⟩ ↦ H a b c e := (rfl)

@[simp, grind =]
theorem flatteningABCtoE_apply {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) (e : E)
    (p : A × B × C) : flatteningABCtoE H e p = H p.1 p.2.1 p.2.2 e := (rfl)

/-- Second canonical matrix flattening `(a, b, e) ↦ c` of a four-way tensor `H`. -/
def flatteningABEtoC {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) : Matrix C (A × B × E) 𝕜 :=
  fun c ⟨a, b, e⟩ ↦ H a b c e

/-- Explicit formula for `flatteningABEtoC`. -/
theorem flatteningABEtoC_def {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) :
    flatteningABEtoC H = fun c ⟨a, b, e⟩ ↦ H a b c e := (rfl)

@[simp, grind =]
theorem flatteningABEtoC_apply {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) (c : C)
    (p : A × B × E) : flatteningABEtoC H c p = H p.1 p.2.1 c p.2.2 := (rfl)

/-- Third canonical matrix flattening `(a, c) ↦ (b, e)` of a four-way tensor `H`. -/
def flatteningACtoBE {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) : Matrix (B × E) (A × C) 𝕜 :=
  fun ⟨b, e⟩ ⟨a, c⟩ ↦ H a b c e

/-- Explicit formula for `flatteningACtoBE`. -/
theorem flatteningACtoBE_def {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) :
    flatteningACtoBE H = fun ⟨b, e⟩ ⟨a, c⟩ ↦ H a b c e := (rfl)

@[simp, grind =]
theorem flatteningACtoBE_apply {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) (p : B × E)
    (q : A × C) : flatteningACtoBE H p q = H q.1 p.1 q.2 p.2 := (rfl)

/-- Fourth canonical matrix flattening `(b, c) ↦ (a, e)` of a four-way tensor `H`. -/
def flatteningBCtoAE {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) : Matrix (A × E) (B × C) 𝕜 :=
  fun ⟨a, e⟩ ⟨b, c⟩ ↦ H a b c e

/-- Explicit formula for `flatteningBCtoAE`. -/
theorem flatteningBCtoAE_def {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) :
    flatteningBCtoAE H = fun ⟨a, e⟩ ⟨b, c⟩ ↦ H a b c e := (rfl)

@[simp, grind =]
theorem flatteningBCtoAE_apply {A B C E 𝕜 : Type*} (H : A → B → C → E → 𝕜) (p : A × E)
    (q : B × C) : flatteningBCtoAE H p q = H p.1 q.1 q.2 p.2 := (rfl)

section FourFlatteningNorm

variable {A B C E 𝕜 : Type*} [RCLike 𝕜] [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]

/-- The four-flattening norm of `H : A → B → C → E → 𝕜`, defined as the maximum Euclidean operator
norm across `flatteningABCtoE`, `flatteningABEtoC`, `flatteningACtoBE`, and `flatteningBCtoAE`. -/
def fourFlatteningNorm (H : A → B → C → E → 𝕜) : ℝ :=
  max
    (max ‖(flatteningABCtoE H).toEuclideanLin.toContinuousLinearMap‖
      ‖(flatteningABEtoC H).toEuclideanLin.toContinuousLinearMap‖)
    (max ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖
      ‖(flatteningBCtoAE H).toEuclideanLin.toContinuousLinearMap‖)

/-- Explicit maximum formula for `fourFlatteningNorm`. -/
theorem fourFlatteningNorm_def (H : A → B → C → E → 𝕜) :
    fourFlatteningNorm H =
      max
        (max ‖(flatteningABCtoE H).toEuclideanLin.toContinuousLinearMap‖
          ‖(flatteningABEtoC H).toEuclideanLin.toContinuousLinearMap‖)
        (max ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖
          ‖(flatteningBCtoAE H).toEuclideanLin.toContinuousLinearMap‖) := (rfl)

/-- `fourFlatteningNorm H` is always nonnegative. -/
theorem fourFlatteningNorm_nonneg (H : A → B → C → E → 𝕜) : 0 ≤ fourFlatteningNorm H :=
  (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- The four-flattening norm of the zero tensor vanishes. -/
@[simp]
theorem fourFlatteningNorm_zero : fourFlatteningNorm (0 : A → B → C → E → 𝕜) = 0 := by
  simp [fourFlatteningNorm_def, show flatteningABCtoE (0 : A → B → C → E → 𝕜) = 0 from rfl,
    show flatteningABEtoC (0 : A → B → C → E → 𝕜) = 0 from rfl,
    show flatteningACtoBE (0 : A → B → C → E → 𝕜) = 0 from rfl,
    show flatteningBCtoAE (0 : A → B → C → E → 𝕜) = 0 from rfl]

/-- `flatteningABCtoE H` has Euclidean operator norm at most `fourFlatteningNorm H`. -/
theorem opNorm_flatteningABCtoE_le_fourFlatteningNorm (H : A → B → C → E → 𝕜) :
    ‖(flatteningABCtoE H).toEuclideanLin.toContinuousLinearMap‖ ≤ fourFlatteningNorm H :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- `flatteningABEtoC H` has Euclidean operator norm at most `fourFlatteningNorm H`. -/
theorem opNorm_flatteningABEtoC_le_fourFlatteningNorm (H : A → B → C → E → 𝕜) :
    ‖(flatteningABEtoC H).toEuclideanLin.toContinuousLinearMap‖ ≤ fourFlatteningNorm H :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- `flatteningACtoBE H` has Euclidean operator norm at most `fourFlatteningNorm H`. -/
theorem opNorm_flatteningACtoBE_le_fourFlatteningNorm (H : A → B → C → E → 𝕜) :
    ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖ ≤ fourFlatteningNorm H :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `flatteningBCtoAE H` has Euclidean operator norm at most `fourFlatteningNorm H`. -/
theorem opNorm_flatteningBCtoAE_le_fourFlatteningNorm (H : A → B → C → E → 𝕜) :
    ‖(flatteningBCtoAE H).toEuclideanLin.toContinuousLinearMap‖ ≤ fourFlatteningNorm H :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Universal upper-bound characterization of `fourFlatteningNorm`. -/
theorem fourFlatteningNorm_le_iff (H : A → B → C → E → 𝕜) (M : ℝ) :
    fourFlatteningNorm H ≤ M ↔
      ‖(flatteningABCtoE H).toEuclideanLin.toContinuousLinearMap‖ ≤ M ∧
      ‖(flatteningABEtoC H).toEuclideanLin.toContinuousLinearMap‖ ≤ M ∧
      ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖ ≤ M ∧
      ‖(flatteningBCtoAE H).toEuclideanLin.toContinuousLinearMap‖ ≤ M := by
  simp only [fourFlatteningNorm_def, max_le_iff, and_assoc]

/-- Homogeneity of `fourFlatteningNorm` under scalar multiplication. -/
theorem fourFlatteningNorm_smul (c : 𝕜) (H : A → B → C → E → 𝕜) :
    fourFlatteningNorm (c • H) = ‖c‖ * fourFlatteningNorm H := by
  simp only [fourFlatteningNorm_def,
    show flatteningABCtoE (c • H) = c • flatteningABCtoE H from rfl,
    show flatteningABEtoC (c • H) = c • flatteningABEtoC H from rfl,
    show flatteningACtoBE (c • H) = c • flatteningACtoBE H from rfl,
    show flatteningBCtoAE (c • H) = c • flatteningBCtoAE H from rfl,
    map_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]

/-- Subadditivity of `fourFlatteningNorm`. -/
theorem fourFlatteningNorm_add_le (H₁ H₂ : A → B → C → E → 𝕜) :
    fourFlatteningNorm (H₁ + H₂) ≤ fourFlatteningNorm H₁ + fourFlatteningNorm H₂ := by
  rw [fourFlatteningNorm_le_iff,
    show flatteningABCtoE (H₁ + H₂) = flatteningABCtoE H₁ + flatteningABCtoE H₂ from rfl,
    show flatteningABEtoC (H₁ + H₂) = flatteningABEtoC H₁ + flatteningABEtoC H₂ from rfl,
    show flatteningACtoBE (H₁ + H₂) = flatteningACtoBE H₁ + flatteningACtoBE H₂ from rfl,
    show flatteningBCtoAE (H₁ + H₂) = flatteningBCtoAE H₁ + flatteningBCtoAE H₂ from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [map_add, map_add]
  · exact (norm_add_le _ _).trans (add_le_add (opNorm_flatteningABCtoE_le_fourFlatteningNorm H₁)
      (opNorm_flatteningABCtoE_le_fourFlatteningNorm H₂))
  · exact (norm_add_le _ _).trans (add_le_add (opNorm_flatteningABEtoC_le_fourFlatteningNorm H₁)
      (opNorm_flatteningABEtoC_le_fourFlatteningNorm H₂))
  · exact (norm_add_le _ _).trans (add_le_add (opNorm_flatteningACtoBE_le_fourFlatteningNorm H₁)
      (opNorm_flatteningACtoBE_le_fourFlatteningNorm H₂))
  · exact (norm_add_le _ _).trans (add_le_add (opNorm_flatteningBCtoAE_le_fourFlatteningNorm H₁)
      (opNorm_flatteningBCtoAE_le_fourFlatteningNorm H₂))

end FourFlatteningNorm

/-- Total dimension parameter `2 + |A| + |B| + |C| + |E| ≥ 2` of a finite four-way tensor. -/
def tensorDimSum (A B C E : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype E] : ℕ :=
  2 + Fintype.card A + Fintype.card B + Fintype.card C + Fintype.card E

/-- Explicit formula for `tensorDimSum`. -/
theorem tensorDimSum_def (A B C E : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype E] :
    tensorDimSum A B C E =
      2 + Fintype.card A + Fintype.card B + Fintype.card C + Fintype.card E := (rfl)

/-- `tensorDimSum A B C E` is always at least `2`. -/
theorem two_le_tensorDimSum (A B C E : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype E] :
    2 ≤ tensorDimSum A B C E := by rw [tensorDimSum_def]; omega

/-- `tensorDimSum A B C E` is strictly positive. -/
theorem tensorDimSum_pos (A B C E : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype E] :
    0 < tensorDimSum A B C E :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2) (two_le_tensorDimSum A B C E)

/-- Bilinear Gaussian random matrix `Z(g, h)_{e, c} = ∑_{a, b} H(a, b, c, e) g(a) h(b)` associated
to a real four-way tensor `H : A → B → C → E → ℝ`. -/
def bilinearGaussianMatrix {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℝ) (g : A → ℝ) (h : B → ℝ) : Matrix E C ℝ :=
  fun e c ↦ ∑ a : A, ∑ b : B, H a b c e * g a * h b

/-- Explicit formula for `bilinearGaussianMatrix`. -/
theorem bilinearGaussianMatrix_def {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℝ) (g : A → ℝ) (h : B → ℝ) :
    bilinearGaussianMatrix H g h = fun e c ↦ ∑ a : A, ∑ b : B, H a b c e * g a * h b := (rfl)

@[simp, grind =]
theorem bilinearGaussianMatrix_apply {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℝ) (g : A → ℝ) (h : B → ℝ) (e : E) (c : C) :
    bilinearGaussianMatrix H g h e c = ∑ a : A, ∑ b : B, H a b c e * g a * h b := (rfl)

@[simp]
theorem bilinearGaussianMatrix_zero_left {A B C E : Type*} [Fintype A] [Fintype B]
    (g : A → ℝ) (h : B → ℝ) : bilinearGaussianMatrix (0 : A → B → C → E → ℝ) g h = 0 := by
  ext; simp

@[simp]
theorem bilinearGaussianMatrix_zero_g {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℝ) (h : B → ℝ) : bilinearGaussianMatrix H 0 h = 0 := by ext; simp

@[simp]
theorem bilinearGaussianMatrix_zero_h {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℝ) (g : A → ℝ) : bilinearGaussianMatrix H g 0 = 0 := by ext; simp

/-- Complex bilinear random matrix `Z(g, h)_{e, c} = ∑_{a, b} H(a, b, c, e) g(a) h(b)` associated
to a complex four-way tensor `H : A → B → C → E → ℂ` contracted against real vectors `g, h`. -/
def bilinearGaussianMatrixComplex {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℂ) (g : A → ℝ) (h : B → ℝ) : Matrix E C ℂ :=
  fun e c ↦ ∑ a : A, ∑ b : B, H a b c e * (g a : ℂ) * (h b : ℂ)

/-- Explicit formula for `bilinearGaussianMatrixComplex`. -/
theorem bilinearGaussianMatrixComplex_def {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℂ) (g : A → ℝ) (h : B → ℝ) :
    bilinearGaussianMatrixComplex H g h =
      fun e c ↦ ∑ a : A, ∑ b : B, H a b c e * (g a : ℂ) * (h b : ℂ) := (rfl)

@[simp, grind =]
theorem bilinearGaussianMatrixComplex_apply {A B C E : Type*} [Fintype A] [Fintype B]
    (H : A → B → C → E → ℂ) (g : A → ℝ) (h : B → ℝ) (e : E) (c : C) :
    bilinearGaussianMatrixComplex H g h e c =
      ∑ a : A, ∑ b : B, H a b c e * (g a : ℂ) * (h b : ℂ) := (rfl)

@[simp]
theorem bilinearGaussianMatrixComplex_zero_left {A B C E : Type*} [Fintype A] [Fintype B]
    (g : A → ℝ) (h : B → ℝ) : bilinearGaussianMatrixComplex (0 : A → B → C → E → ℂ) g h = 0 := by
  ext; simp

end FlatteningsAndDefs

section SecondOrderBound

private lemma memLp_norm_sq_comp_mp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {ν : Measure Ω}
    {proj : Ω → ι → ℝ} (hmp : MeasurePreserving proj ν (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp (fun ω ↦ ‖proj ω‖ ^ 2) q ν := by
  have h1 := (memLp_pi_norm_gaussianReal (q * 2)
    (ENNReal.mul_ne_top hq ENNReal.ofNat_ne_top)).comp_measurePreserving hmp
  have hsq := h1.norm_rpow_div (q := 2) (Or.inr (by norm_num)) ENNReal.ofNat_ne_top
  rw [ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top] at hsq
  refine hsq.congr_norm
    (((continuous_norm.pow 2).measurable.comp hmp.measurable).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply]; simp

private lemma opNorm_bilinearGaussianMatrix_crude_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq C]
    (H : A → B → C → E → ℝ) (g : A → ℝ) (h : B → ℝ) :
    ‖(bilinearGaussianMatrix H g h).toEuclideanLin.toContinuousLinearMap‖ ≤
      (∑ a : A, ∑ b : B,
        ‖(Matrix.of fun e c ↦ H a b c e).toEuclideanLin.toContinuousLinearMap‖) *
        ‖g‖ * ‖h‖ := by
  open scoped Matrix.Norms.L2Operator in
  let _ := Matrix.instL2OpNormedSpace (m := E) (n := C) (𝕜 := ℝ)
  have hdecomp : bilinearGaussianMatrix H g h =
      ∑ a : A, ∑ b : B, (g a * h b) • Matrix.of (fun e c ↦ H a b c e) := by
    ext e c; simp only [bilinearGaussianMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change ‖bilinearGaussianMatrix H g h‖ ≤
    (∑ a : A, ∑ b : B, ‖Matrix.of fun e c ↦ H a b c e‖) * ‖g‖ * ‖h‖
  rw [hdecomp]
  calc ‖∑ a : A, ∑ b : B, (g a * h b) • Matrix.of (fun e c ↦ H a b c e)‖
      ≤ ∑ a : A, ∑ b : B, ‖(g a * h b) • Matrix.of (fun e c ↦ H a b c e)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ a : A, ∑ b : B, |g a| * |h b| * ‖Matrix.of (fun e c ↦ H a b c e)‖ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ a : A, ∑ b : B, ‖g‖ * ‖h‖ * ‖Matrix.of (fun e c ↦ H a b c e)‖ :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul (norm_le_pi_norm g a) (norm_le_pi_norm h b)
            (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = (∑ a : A, ∑ b : B, ‖Matrix.of (fun e c ↦ H a b c e)‖) * ‖g‖ * ‖h‖ := by
        simp only [mul_comm (‖g‖ * ‖h‖), ← Finset.sum_mul, mul_assoc]

/-- The Euclidean operator norm of `bilinearGaussianMatrix H` belongs to `L^q` for all finite `q`
under the product standard Gaussian measure. -/
theorem memLp_opNorm_bilinearGaussianMatrix {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq C]
    (H : A → B → C → E → ℝ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp
      (fun gh : (A → ℝ) × (B → ℝ) ↦
        ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖)
      q ((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : B ↦ gaussianReal 0 1)) := by
  set μA : Measure (A → ℝ) := Measure.pi fun _ : A ↦ gaussianReal 0 1
  set μB : Measure (B → ℝ) := Measure.pi fun _ : B ↦ gaussianReal 0 1
  have hcont : Continuous (fun gh : (A → ℝ) × (B → ℝ) ↦ bilinearGaussianMatrix H gh.1 gh.2) :=
    continuous_matrix fun e c ↦ by simp only [bilinearGaussianMatrix_apply]; fun_prop
  set C₀ := ∑ a : A, ∑ b : B,
    ‖(Matrix.of fun e c ↦ H a b c e).toEuclideanLin.toContinuousLinearMap‖
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg2 := memLp_norm_sq_comp_mp (MeasureTheory.measurePreserving_fst (μ := μA) (ν := μB)) hq
  have hh2 := memLp_norm_sq_comp_mp (MeasureTheory.measurePreserving_snd (μ := μA) (ν := μB)) hq
  refine ((hg2.add hh2).const_mul C₀).mono'
    (continuous_opNorm_toEuclideanLin.comp hcont).aestronglyMeasurable (ae_of_all _ fun gh ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hamgm : ‖gh.1‖ * ‖gh.2‖ ≤ ‖gh.1‖ ^ 2 + ‖gh.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖gh.1‖ - ‖gh.2‖), norm_nonneg gh.1, norm_nonneg gh.2]
  have hcrude : ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ≤
      C₀ * (‖gh.1‖ * ‖gh.2‖) := by
    rw [← mul_assoc]; exact opNorm_bilinearGaussianMatrix_crude_le H gh.1 gh.2
  exact hcrude.trans (mul_le_mul_of_nonneg_left hamgm hC₀)

/-- The `p`-th power (`0 ≤ p`) of `‖bilinearGaussianMatrix H gh.1 gh.2‖` is integrable under the
product standard Gaussian measure. -/
theorem integrable_opNorm_bilinearGaussianMatrix_rpow {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq C]
    (H : A → B → C → E → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable
      (fun gh : (A → ℝ) × (B → ℝ) ↦
        ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ p)
      ((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : B ↦ gaussianReal 0 1)) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  · refine ((memLp_opNorm_bilinearGaussianMatrix H (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top).congr (ae_of_all _ fun gh ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

private lemma two_mul_dim_cube_le_five_pow {N k : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 2 ≤ p)
    (hk : p + Real.log (N : ℝ) ≤ (k : ℝ)) : 2 * (N : ℝ) ^ 3 ≤ (5 : ℝ) ^ (2 * k) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le_exp6 : (2 : ℝ) ≤ Real.exp 6 := by
    linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 6)]
  have hlog : (N : ℝ) ^ 3 = Real.exp (3 * Real.log (N : ℝ)) := by
    rw [← Real.exp_log hN_pos, ← exp_natCast_mul]; norm_num
  have hexp3_le : Real.exp 3 ≤ (5 : ℝ) ^ 2 := by
    have he1 : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
    rw [he3]; exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he1 3).trans (by norm_num)
  calc 2 * (N : ℝ) ^ 3 = 2 * Real.exp (3 * Real.log (N : ℝ)) := by rw [hlog]
    _ ≤ Real.exp 6 * Real.exp (3 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h2_le_exp6 (Real.exp_nonneg _)
    _ = Real.exp (6 + 3 * Real.log (N : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (3 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 3 ^ k := by rw [mul_comm, exp_natCast_mul]
    _ ≤ ((5 : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (Real.exp_nonneg 3) hexp3_le k
    _ = (5 : ℝ) ^ (2 * k) := (pow_mul (5 : ℝ) 2 k).symm

private lemma outer_series_moment_le {A m n : Type*} [Fintype A] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : A → Matrix m n ℝ) {k N : ℕ} (hk : 1 ≤ k)
    (hdim : Fintype.card m + Fintype.card n ≤ N ^ 2) {R : ℝ}
    (hv1 : ‖(∑ a : A, T a * (T a)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ R ^ 2)
    (hv2 : ‖(∑ a : A, (T a)ᵀ * T a).toEuclideanLin.toContinuousLinearMap‖ ≤ R ^ 2) :
    ∫ g : A → ℝ, ‖(∑ a : A, g a • T a).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k)
        ∂(Measure.pi fun _ : A ↦ gaussianReal 0 1) ≤
      (2 * (k : ℝ)) ^ k * (N : ℝ) ^ 2 * R ^ (2 * k) := by
  have hb := integral_opNorm_pow_two_mul_gaussianMatrixSeries_le T hk
  have hdim_r : ((Fintype.card m + Fintype.card n : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hdim
  exact (hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdim_r (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le hv1 hv2) k) (by positivity)
    (by positivity))).trans_eq (by rw [← pow_mul])

/-- **Second-order bilinear Gaussian random tensor bound (`eLpNorm` form).**
For any finite four-way real tensor `H : A → B → C → E → ℝ` and `2 ≤ p`, the `L^p` Euclidean
operator norm of `bilinearGaussianMatrix H` under the product standard Gaussian law is at most
`20 * (p + log (tensorDimSum A B C E)) * fourFlatteningNorm H`. -/
theorem eLpNorm_opNorm_bilinearGaussianMatrix_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (H : A → B → C → E → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm
      (fun gh : (A → ℝ) × (B → ℝ) ↦
        ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖)
      (ENNReal.ofReal p)
      ((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : B ↦ gaussianReal 0 1)) ≤
      ENNReal.ofReal
        (20 * (p + Real.log (tensorDimSum A B C E : ℝ)) * fourFlatteningNorm H) := by
  set μA : Measure (A → ℝ) := Measure.pi fun _ : A ↦ gaussianReal 0 1
  set μB : Measure (B → ℝ) := Measure.pi fun _ : B ↦ gaussianReal 0 1
  set N : ℕ := tensorDimSum A B C E
  have hN2 : 2 ≤ N := two_le_tensorDimSum A B C E
  have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  set t : ℝ := p + Real.log (N : ℝ)
  set k : ℕ := Nat.ceil t
  have htk : t ≤ (k : ℝ) := Nat.le_ceil t
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ t by linarith).trans htk
  have hk1 : 1 ≤ k := by omega
  have h2k_le : 2 * (k : ℝ) ≤ 4 * t := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)]
  let S : (A → ℝ) → B → Matrix E C ℝ := fun g b e c ↦ ∑ a : A, H a b c e * g a
  let M₁ : (A → ℝ) → Matrix E (B × C) ℝ := fun g e p ↦ S g p.1 e p.2
  let M₂ : (A → ℝ) → Matrix (B × E) C ℝ := fun g p c ↦ S g p.1 p.2 c
  have hZ_eq (g : A → ℝ) (h : B → ℝ) : bilinearGaussianMatrix H g h = ∑ b : B, h b • S g b := by
    ext e c; simp only [bilinearGaussianMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]; dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_gram1 (g : A → ℝ) : ∑ b : B, S g b * (S g b)ᵀ = M₁ g * (M₁ g)ᵀ := by
    ext; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    dsimp only [M₁]; rw [Fintype.sum_prod_type]
  have hS_gram2 (g : A → ℝ) : ∑ b : B, (S g b)ᵀ * S g b = (M₂ g)ᵀ * M₂ g := by
    ext; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    dsimp only [M₂]; rw [Fintype.sum_prod_type]
  have hinner (g : A → ℝ) :
      ∫ h : B → ℝ,
          ‖(bilinearGaussianMatrix H g h).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k) ∂μB ≤
        (2 * (k : ℝ)) ^ k * (N : ℝ) *
          (‖(M₁ g).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k) +
            ‖(M₂ g).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k)) := by
    simp_rw [hZ_eq g]
    have hb := integral_opNorm_pow_two_mul_gaussianMatrixSeries_le (S g) hk1
    rw [hS_gram1 g, hS_gram2 g] at hb
    have hM₁_sq : ‖(M₁ g * (M₁ g)ᵀ).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(M₁ g).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      open scoped Matrix.Norms.L2Operator in
      simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
        Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
        Matrix.l2_opNorm_mul_conjTranspose_self (M₁ g)
    have hM₂_sq : ‖((M₂ g)ᵀ * M₂ g).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(M₂ g).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      open scoped Matrix.Norms.L2Operator in
      simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
        Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
        Matrix.l2_opNorm_conjTranspose_mul_self (M₂ g)
    rw [hM₁_sq, hM₂_sq] at hb
    set u := ‖(M₁ g).toEuclideanLin.toContinuousLinearMap‖
    set v := ‖(M₂ g).toEuclideanLin.toContinuousLinearMap‖
    have hmax : (max (u ^ 2) (v ^ 2)) ^ k ≤ u ^ (2 * k) + v ^ (2 * k) := by
      rcases max_choice (u ^ 2) (v ^ 2) with h | h <;> rw [h, ← pow_mul]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    have hdim : ((Fintype.card E + Fintype.card C : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (by dsimp [N, tensorDimSum]; omega)
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdim (by positivity)) hmax
      (by positivity) (by positivity))
  let T₁ : A → Matrix E (B × C) ℝ := fun a e p ↦ H a p.1 p.2 e
  let T₂ : A → Matrix (B × E) C ℝ := fun a p c ↦ H a p.1 c p.2
  have hM₁_eq (g : A → ℝ) : M₁ g = ∑ a : A, g a • T₁ a := by
    ext; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; dsimp only [M₁, S, T₁]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hM₂_eq (g : A → ℝ) : M₂ g = ∑ a : A, g a • T₂ a := by
    ext; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; dsimp only [M₂, S, T₂]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hT₁_g1 : ∑ a : A, T₁ a * (T₁ a)ᵀ = flatteningABCtoE H * (flatteningABCtoE H)ᵀ := by
    ext; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      flatteningABCtoE_apply]; dsimp only [T₁]; rw [Fintype.sum_prod_type]
  have hT₁_g2 : ∑ a : A, (T₁ a)ᵀ * T₁ a = (flatteningBCtoAE H)ᵀ * flatteningBCtoAE H := by
    ext; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      flatteningBCtoAE_apply]; dsimp only [T₁]; rw [Fintype.sum_prod_type]
  have hT₂_g1 : ∑ a : A, T₂ a * (T₂ a)ᵀ = flatteningACtoBE H * (flatteningACtoBE H)ᵀ := by
    ext; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      flatteningACtoBE_apply]; dsimp only [T₂]; rw [Fintype.sum_prod_type]
  have hT₂_g2 : ∑ a : A, (T₂ a)ᵀ * T₂ a = flatteningABEtoC H * (flatteningABEtoC H)ᵀ := by
    ext; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      flatteningABEtoC_apply]; dsimp only [T₂]; rw [Fintype.sum_prod_type]
  set R₄ := fourFlatteningNorm H
  have hR₄_nn : 0 ≤ R₄ := fourFlatteningNorm_nonneg H
  have hM₁_int_le :
      ∫ g : A → ℝ, ‖(M₁ g).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k) ∂μA ≤
        (2 * (k : ℝ)) ^ k * (N : ℝ) ^ 2 * R₄ ^ (2 * k) := by
    simp_rw [hM₁_eq]; refine outer_series_moment_le T₁ hk1 ?_ ?_ ?_
    · rw [Fintype.card_prod, sq]
      exact (show Fintype.card E + Fintype.card B * Fintype.card C ≤
          (Fintype.card B + Fintype.card E + 1) * (Fintype.card C + 1) by nlinarith).trans
        (Nat.mul_le_mul (by dsimp [N, tensorDimSum]; omega) (by dsimp [N, tensorDimSum]; omega))
    · rw [hT₁_g1]
      have hsq : ‖(flatteningABCtoE H * (flatteningABCtoE H)ᵀ
            ).toEuclideanLin.toContinuousLinearMap‖ =
          ‖(flatteningABCtoE H).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
          Matrix.l2_opNorm_mul_conjTranspose_self (flatteningABCtoE H)
      rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_flatteningABCtoE_le_fourFlatteningNorm H) 2
    · rw [hT₁_g2]
      have hsq : ‖((flatteningBCtoAE H)ᵀ * flatteningBCtoAE H
            ).toEuclideanLin.toContinuousLinearMap‖ =
          ‖(flatteningBCtoAE H).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
          Matrix.l2_opNorm_conjTranspose_mul_self (flatteningBCtoAE H)
      rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_flatteningBCtoAE_le_fourFlatteningNorm H) 2
  have hM₂_int_le :
      ∫ g : A → ℝ, ‖(M₂ g).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k) ∂μA ≤
        (2 * (k : ℝ)) ^ k * (N : ℝ) ^ 2 * R₄ ^ (2 * k) := by
    simp_rw [hM₂_eq]; refine outer_series_moment_le T₂ hk1 ?_ ?_ ?_
    · rw [Fintype.card_prod, sq]
      exact (show Fintype.card B * Fintype.card E + Fintype.card C ≤
          (Fintype.card B + Fintype.card C + 1) * (Fintype.card E + 1) by nlinarith).trans
        (Nat.mul_le_mul (by dsimp [N, tensorDimSum]; omega) (by dsimp [N, tensorDimSum]; omega))
    · rw [hT₂_g1]
      have hsq : ‖(flatteningACtoBE H * (flatteningACtoBE H)ᵀ
            ).toEuclideanLin.toContinuousLinearMap‖ =
          ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
          Matrix.l2_opNorm_mul_conjTranspose_self (flatteningACtoBE H)
      rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_flatteningACtoBE_le_fourFlatteningNorm H) 2
    · rw [hT₂_g2]
      have hsq : ‖(flatteningABEtoC H * (flatteningABEtoC H)ᵀ
            ).toEuclideanLin.toContinuousLinearMap‖ =
          ‖(flatteningABEtoC H).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
          Matrix.l2_opNorm_mul_conjTranspose_self (flatteningABEtoC H)
      rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_flatteningABEtoC_le_fourFlatteningNorm H) 2
  set f : (A → ℝ) × (B → ℝ) → ℝ := fun gh ↦
    ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖
  have hf_int_2k : Integrable (fun gh ↦ f gh ^ (2 * k)) (μA.prod μB) := by
    simpa only [Real.rpow_natCast] using
      integrable_opNorm_bilinearGaussianMatrix_rpow H (p := (2 * k : ℕ)) (by positivity)
  have hM₁_int : Integrable
      (fun g : A → ℝ ↦ ‖(M₁ g).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k)) μA := by
    simp_rw [hM₁_eq]; exact integrable_opNorm_pow_rectSeries T₁ (2 * k)
  have hM₂_int : Integrable
      (fun g : A → ℝ ↦ ‖(M₂ g).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * k)) μA := by
    simp_rw [hM₂_eq]; exact integrable_opNorm_pow_rectSeries T₂ (2 * k)
  set B_val : ℝ := 20 * t * R₄
  have hB_nn : 0 ≤ B_val := by positivity
  have hmoment_2k : ∫ gh, f gh ^ (2 * k) ∂(μA.prod μB) ≤ B_val ^ (2 * k) := by
    rw [MeasureTheory.integral_prod _ hf_int_2k]
    have hstep1 := integral_mono hf_int_2k.integral_prod_left
      ((hM₁_int.fun_add hM₂_int).const_mul ((2 * (k : ℝ)) ^ k * (N : ℝ))) hinner
    rw [integral_const_mul, integral_add hM₁_int hM₂_int] at hstep1
    have hpow_merge : (2 * (k : ℝ)) ^ k * (2 * (k : ℝ)) ^ k = (2 * (k : ℝ)) ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have h5_2k : 5 * (2 * (k : ℝ)) * R₄ ≤ B_val :=
      mul_le_mul_of_nonneg_right (by linarith) hR₄_nn
    calc ∫ g : A → ℝ, (∫ h : B → ℝ, f (g, h) ^ (2 * k) ∂μB) ∂μA
        ≤ (2 * (k : ℝ)) ^ k * (N : ℝ) *
            (2 * ((2 * (k : ℝ)) ^ k * (N : ℝ) ^ 2 * R₄ ^ (2 * k))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = (2 * (N : ℝ) ^ 3) * (((2 * (k : ℝ)) ^ k * (2 * (k : ℝ)) ^ k) * R₄ ^ (2 * k)) := by ring
      _ = (2 * (N : ℝ) ^ 3) * ((2 * (k : ℝ)) * R₄) ^ (2 * k) := by rw [hpow_merge, ← mul_pow]
      _ ≤ (5 : ℝ) ^ (2 * k) * ((2 * (k : ℝ)) * R₄) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (two_mul_dim_cube_le_five_pow hN2 hp htk) (by positivity)
      _ = (5 * (2 * (k : ℝ)) * R₄) ^ (2 * k) := by rw [← mul_pow, ← mul_assoc]
      _ ≤ B_val ^ (2 * k) := pow_le_pow_left₀ (by positivity) h5_2k (2 * k)
  have hq2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (2 * k)
  have hmem_2k := memLp_opNorm_bilinearGaussianMatrix H ((2 * k : ℕ) : ℝ≥0∞) hq2k_top
  have heLp_2k : eLpNorm f ((2 * k : ℕ) : ℝ≥0∞) (μA.prod μB) ≤ ENNReal.ofReal B_val := by
    rw [hmem_2k.eLpNorm_eq_integral_rpow_norm hq2k_ne0 hq2k_top, ENNReal.toReal_natCast]
    have hcongr : ∫ gh, ‖f gh‖ ^ ((2 * k : ℕ) : ℝ) ∂(μA.prod μB) =
        ∫ gh, f gh ^ (2 * k) ∂(μA.prod μB) :=
      integral_congr_ae (ae_of_all _ fun gh ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.rpow_natCast])
    rw [hcongr]; refine ENNReal.ofReal_le_ofReal ?_
    have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (∫ gh, f gh ^ (2 * k) ∂(μA.prod μB)) ^ (((2 * k : ℕ) : ℝ))⁻¹
        ≤ (B_val ^ (2 * k)) ^ (((2 * k : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) hmoment_2k
            (inv_nonneg.mpr h2k_pos.le)
      _ = B_val := by
          rw [← Real.rpow_natCast B_val, ← Real.rpow_mul hB_nn, mul_inv_cancel₀ h2k_pos.ne',
            Real.rpow_one]
  have hp_le_q2k : ENNReal.ofReal p ≤ ((2 * k : ℕ) : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal (by push_cast; linarith)).trans_eq (ENNReal.ofReal_natCast (2 * k))
  exact (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hp_le_q2k).trans heLp_2k

private lemma integral_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (hmem : MemLp f (ENNReal.ofReal p) μ)
    (heLp : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤ B := by
  rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le] at heLp
  have hcongr : ∫ x, ‖f x‖ ^ p ∂μ = ∫ x, f x ^ p ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)])
  rw [hcongr, ← one_div] at heLp
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp heLp

/-- **Second-order bilinear Gaussian random tensor bound (Bochner $L^p$ moment form).**
For every finite four-way real tensor `H : A → B → C → E → ℝ` and `2 ≤ p`,
`(𝔼[‖bilinearGaussianMatrix H g h‖ ^ p]) ^ (1 / p) ≤ 20 * (p + log L) * fourFlatteningNorm H`. -/
theorem integral_opNorm_bilinearGaussianMatrix_rpow_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (H : A → B → C → E → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (∫ gh : (A → ℝ) × (B → ℝ),
        ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : B ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      20 * (p + Real.log (tensorDimSum A B C E : ℝ)) * fourFlatteningNorm H := by
  have h2le : (2 : ℝ) ≤ (tensorDimSum A B C E : ℝ) := by exact_mod_cast two_le_tensorDimSum A B C E
  have hlog : 0 ≤ Real.log (tensorDimSum A B C E : ℝ) := Real.log_nonneg (by linarith)
  exact integral_rpow_le_of_eLpNorm_le (fun _ ↦ norm_nonneg _) (by linarith)
    (mul_nonneg (by linarith) (fourFlatteningNorm_nonneg H))
    (memLp_opNorm_bilinearGaussianMatrix H (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (eLpNorm_opNorm_bilinearGaussianMatrix_le H hp)

end SecondOrderBound

/-! ### 4. Complex tensor extension -/

section ComplexBound

private lemma opNorm_map_re_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ‖(M.map Complex.re).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  let TR := (M.map Complex.re).toEuclideanLin.toContinuousLinearMap
  let TC := M.toEuclideanLin.toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound TR (norm_nonneg TC) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let xC : EuclideanSpace ℂ n := toLp 2 (fun j : n ↦ (x j : ℂ))
  have hxC : ‖xC‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq xC, EuclideanSpace.norm_sq_eq x]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [xC]
  have hle_sq : ‖TR x‖ ^ 2 ≤ ‖TC xC‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (TR x), EuclideanSpace.norm_sq_eq (TC xC)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc : (TR x) i = ((TC xC) i).re := by
      simp [TR, TC, xC, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hc, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  calc ‖TR x‖ ^ 2 ≤ ‖TC xC‖ ^ 2 := hle_sq
    _ ≤ (‖TC‖ * ‖xC‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (TC.le_opNorm xC) 2
    _ = (‖TC‖ * ‖x‖) ^ 2 := by rw [mul_pow, hxC, ← mul_pow]

private lemma opNorm_map_im_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ‖(M.map Complex.im).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have him_eq : M.map Complex.im = ((-Complex.I) • M).map Complex.re := by ext; simp
  rw [him_eq]; refine (opNorm_map_re_le ((-Complex.I) • M)).trans ?_
  rw [map_smul, map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- Taking the entrywise real part does not increase `fourFlatteningNorm`. -/
theorem fourFlatteningNorm_re_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (H : A → B → C → E → ℂ) :
    fourFlatteningNorm (fun a b c e ↦ (H a b c e).re) ≤ fourFlatteningNorm H :=
  (fourFlatteningNorm_le_iff _ _).mpr
    ⟨(opNorm_map_re_le (flatteningABCtoE H)).trans
        (opNorm_flatteningABCtoE_le_fourFlatteningNorm H),
      (opNorm_map_re_le (flatteningABEtoC H)).trans
        (opNorm_flatteningABEtoC_le_fourFlatteningNorm H),
      (opNorm_map_re_le (flatteningACtoBE H)).trans
        (opNorm_flatteningACtoBE_le_fourFlatteningNorm H),
      (opNorm_map_re_le (flatteningBCtoAE H)).trans
        (opNorm_flatteningBCtoAE_le_fourFlatteningNorm H)⟩

/-- Taking the entrywise imaginary part does not increase `fourFlatteningNorm`. -/
theorem fourFlatteningNorm_im_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (H : A → B → C → E → ℂ) :
    fourFlatteningNorm (fun a b c e ↦ (H a b c e).im) ≤ fourFlatteningNorm H :=
  (fourFlatteningNorm_le_iff _ _).mpr
    ⟨(opNorm_map_im_le (flatteningABCtoE H)).trans
        (opNorm_flatteningABCtoE_le_fourFlatteningNorm H),
      (opNorm_map_im_le (flatteningABEtoC H)).trans
        (opNorm_flatteningABEtoC_le_fourFlatteningNorm H),
      (opNorm_map_im_le (flatteningACtoBE H)).trans
        (opNorm_flatteningACtoBE_le_fourFlatteningNorm H),
      (opNorm_map_im_le (flatteningBCtoAE H)).trans
        (opNorm_flatteningBCtoAE_le_fourFlatteningNorm H)⟩

private lemma opNorm_bilinearGaussianMatrixComplex_le_add_re_im {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq C]
    (H : A → B → C → E → ℂ) (g : A → ℝ) (h : B → ℝ) :
    ‖(bilinearGaussianMatrixComplex H g h).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(bilinearGaussianMatrix (fun a b c e ↦ (H a b c e).re) g h
          ).toEuclideanLin.toContinuousLinearMap‖ +
        ‖(bilinearGaussianMatrix (fun a b c e ↦ (H a b c e).im) g h
            ).toEuclideanLin.toContinuousLinearMap‖ := by
  let Hre : A → B → C → E → ℝ := fun a b c e ↦ (H a b c e).re
  let Him : A → B → C → E → ℝ := fun a b c e ↦ (H a b c e).im
  have hdecomp : bilinearGaussianMatrixComplex H g h =
      (bilinearGaussianMatrix Hre g h).map Complex.ofReal +
        Complex.I • (bilinearGaussianMatrix Him g h).map Complex.ofReal := by
    ext e c; simp only [bilinearGaussianMatrixComplex_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, bilinearGaussianMatrix_apply, Hre, Him, smul_eq_mul]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (H a b c e)]
    ring
  rw [hdecomp, map_add, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  open scoped Matrix.Norms.L2Operator in
  have hre : ‖((bilinearGaussianMatrix Hre g h).map Complex.ofReal
      ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖(bilinearGaussianMatrix Hre g h).toEuclideanLin.toContinuousLinearMap‖ := by
    simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using
      Matrix.l2_opNorm_map_ofReal (bilinearGaussianMatrix Hre g h)
  have him : ‖((bilinearGaussianMatrix Him g h).map Complex.ofReal
      ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖(bilinearGaussianMatrix Him g h).toEuclideanLin.toContinuousLinearMap‖ := by
    simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using
      Matrix.l2_opNorm_map_ofReal (bilinearGaussianMatrix Him g h)
  exact le_of_eq (by rw [hre, him])

/-- The Euclidean operator norm of `bilinearGaussianMatrixComplex H` belongs to `L^q` for all
finite `q` under the product standard Gaussian measure. -/
theorem memLp_opNorm_bilinearGaussianMatrixComplex {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq C]
    (H : A → B → C → E → ℂ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp
      (fun gh : (A → ℝ) × (B → ℝ) ↦
        ‖(bilinearGaussianMatrixComplex H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖)
      q ((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : B ↦ gaussianReal 0 1)) := by
  have hcont : Continuous
      (fun gh : (A → ℝ) × (B → ℝ) ↦ bilinearGaussianMatrixComplex H gh.1 gh.2) :=
    continuous_matrix fun e c ↦ by simp only [bilinearGaussianMatrixComplex_apply]; fun_prop
  refine ((memLp_opNorm_bilinearGaussianMatrix (fun a b c e ↦ (H a b c e).re) q hq).add
    (memLp_opNorm_bilinearGaussianMatrix (fun a b c e ↦ (H a b c e).im) q hq)).mono'
    (continuous_opNorm_toEuclideanLin.comp hcont).aestronglyMeasurable (ae_of_all _ fun gh ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact opNorm_bilinearGaussianMatrixComplex_le_add_re_im H gh.1 gh.2

/-- The `p`-th power (`0 ≤ p`) of `‖bilinearGaussianMatrixComplex H gh.1 gh.2‖` is integrable
under the product standard Gaussian measure. -/
theorem integrable_opNorm_bilinearGaussianMatrixComplex_rpow {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq C]
    (H : A → B → C → E → ℂ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable
      (fun gh : (A → ℝ) × (B → ℝ) ↦
        ‖(bilinearGaussianMatrixComplex H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ p)
      ((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : B ↦ gaussianReal 0 1)) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  · refine ((memLp_opNorm_bilinearGaussianMatrixComplex H (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top).congr (ae_of_all _ fun gh ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- **Second-order complex bilinear Gaussian random tensor bound (`eLpNorm` form).**
For any finite four-way complex tensor `H : A → B → C → E → ℂ` and `2 ≤ p`, the `L^p` Euclidean
operator norm of `bilinearGaussianMatrixComplex H` is at most
`40 * (p + log (tensorDimSum A B C E)) * fourFlatteningNorm H`. -/
theorem eLpNorm_opNorm_bilinearGaussianMatrixComplex_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (H : A → B → C → E → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm
      (fun gh : (A → ℝ) × (B → ℝ) ↦
        ‖(bilinearGaussianMatrixComplex H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖)
      (ENNReal.ofReal p)
      ((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : B ↦ gaussianReal 0 1)) ≤
      ENNReal.ofReal
        (40 * (p + Real.log (tensorDimSum A B C E : ℝ)) * fourFlatteningNorm H) := by
  set μAB := (Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : B ↦ gaussianReal 0 1)
  let Hre : A → B → C → E → ℝ := fun a b c e ↦ (H a b c e).re
  let Him : A → B → C → E → ℝ := fun a b c e ↦ (H a b c e).im
  set fC : (A → ℝ) × (B → ℝ) → ℝ := fun gh ↦
    ‖(bilinearGaussianMatrixComplex H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖
  set fre : (A → ℝ) × (B → ℝ) → ℝ := fun gh ↦
    ‖(bilinearGaussianMatrix Hre gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖
  set fim : (A → ℝ) × (B → ℝ) → ℝ := fun gh ↦
    ‖(bilinearGaussianMatrix Him gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmono : eLpNorm fC (ENNReal.ofReal p) μAB ≤ eLpNorm (fre + fim) (ENNReal.ofReal p) μAB :=
    eLpNorm_mono_real
      (memLp_opNorm_bilinearGaussianMatrixComplex H (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).aestronglyMeasurable fun gh ↦ by
      dsimp only [fC, Pi.add_apply, fre, fim]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact opNorm_bilinearGaussianMatrixComplex_le_add_re_im H gh.1 gh.2
  set t := p + Real.log (tensorDimSum A B C E : ℝ)
  have ht_nn : 0 ≤ t := by
    have h2le : (2 : ℝ) ≤ (tensorDimSum A B C E : ℝ) := by
      exact_mod_cast two_le_tensorDimSum A B C E
    have hlog : 0 ≤ Real.log (tensorDimSum A B C E : ℝ) := Real.log_nonneg (by linarith)
    linarith
  calc eLpNorm fC (ENNReal.ofReal p) μAB
      ≤ eLpNorm fre (ENNReal.ofReal p) μAB + eLpNorm fim (ENNReal.ofReal p) μAB :=
        hmono.trans (eLpNorm_add_le hp1)
    _ ≤ ENNReal.ofReal (20 * t * fourFlatteningNorm Hre) +
          ENNReal.ofReal (20 * t * fourFlatteningNorm Him) :=
        add_le_add (eLpNorm_opNorm_bilinearGaussianMatrix_le Hre hp)
          (eLpNorm_opNorm_bilinearGaussianMatrix_le Him hp)
    _ ≤ ENNReal.ofReal (20 * t * fourFlatteningNorm H) +
          ENNReal.ofReal (20 * t * fourFlatteningNorm H) :=
        add_le_add
          (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (fourFlatteningNorm_re_le H) (by positivity)))
          (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (fourFlatteningNorm_im_le H) (by positivity)))
    _ = ENNReal.ofReal (40 * t * fourFlatteningNorm H) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (fourFlatteningNorm_nonneg H))
          (mul_nonneg (by positivity) (fourFlatteningNorm_nonneg H))]
        ring_nf

/-- **Second-order complex bilinear Gaussian random tensor bound (Bochner $L^p$ moment form).**
For every finite four-way complex tensor `H : A → B → C → E → ℂ` and `2 ≤ p`,
`(𝔼[‖bilinearGaussianMatrixComplex H g h‖ ^ p]) ^ (1 / p)` is at most
`40 * (p + log L) * fourFlatteningNorm H`. -/
theorem integral_opNorm_bilinearGaussianMatrixComplex_rpow_le {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (H : A → B → C → E → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    (∫ gh : (A → ℝ) × (B → ℝ),
        ‖(bilinearGaussianMatrixComplex H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂((Measure.pi fun _ : A ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : B ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      40 * (p + Real.log (tensorDimSum A B C E : ℝ)) * fourFlatteningNorm H := by
  have h2le : (2 : ℝ) ≤ (tensorDimSum A B C E : ℝ) := by exact_mod_cast two_le_tensorDimSum A B C E
  have hlog : 0 ≤ Real.log (tensorDimSum A B C E : ℝ) := Real.log_nonneg (by linarith)
  exact integral_rpow_le_of_eLpNorm_le (fun _ ↦ norm_nonneg _) (by linarith)
    (mul_nonneg (by linarith) (fourFlatteningNorm_nonneg H))
    (memLp_opNorm_bilinearGaussianMatrixComplex H (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (eLpNorm_opNorm_bilinearGaussianMatrixComplex_le H hp)

end ComplexBound

/-! ### 5. Non-vacuity witness and sharpness of the four-flattening norm -/

section SharpnessAndWitness

private lemma integral_sq_gaussianReal_std : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simpa [Pi.pow_apply, integral_id_gaussianReal] using hvar

private lemma integrable_eval_mul_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a b : ι) :
    Integrable (fun g : ι → ℝ ↦ g a * g b) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun g : ι → ℝ ↦ g a * g b) := by fun_prop
  refine (integrable_norm_pow_pi_gaussianReal' (ι := ι) 2).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (norm_le_pi_norm g a) (norm_le_pi_norm g b) (abs_nonneg _) (norm_nonneg _)

private lemma integral_eval_mul_eval_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) :
    ∫ g : ι → ℝ, g a * g b ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      if a = b then 1 else 0 := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a
    have hmap : ∫ x : ℝ, x * x ∂Measure.map (Function.eval a) μ = ∫ g : ι → ℝ, g a * g a ∂μ :=
      integral_map hmp.measurable.aemeasurable (by fun_prop)
    rw [hmp.map_eq] at hmap
    exact hmap.symm.trans (by simpa only [sq] using integral_sq_gaussianReal_std)
  · simp only [hab, ↓reduceIte]
    have hpair := TauCeti.measurePreserving_eval_pair (fun _ : ι ↦ gaussianReal 0 1) hab
    have hmap : ∫ p : ℝ × ℝ, p.1 * p.2 ∂Measure.map (fun g : ι → ℝ ↦ (g a, g b)) μ =
        ∫ g : ι → ℝ, g a * g b ∂μ :=
      integral_map hpair.measurable.aemeasurable (by fun_prop)
    rw [hpair.map_eq] at hmap
    have hprod := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
    simpa [integral_id_gaussianReal] using hmap.symm.trans hprod

/-- **Non-vacuity witness on `Fin 2`.** There exists a nonzero real four-way tensor on `Fin 2`
whose `fourFlatteningNorm` and expected squared Gaussian operator norm are both strictly positive
and satisfy `integral_opNorm_bilinearGaussianMatrix_rpow_le` at `p = 2`. -/
theorem exists_bilinearGaussianMatrix_fin_two_witness :
    ∃ H : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      0 < fourFlatteningNorm H ∧
      1 ≤ (∫ gh : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
          ∂((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))) ^ (1 / (2 : ℝ)) ∧
      (∫ gh : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
          ∂((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))) ^ (1 / (2 : ℝ)) ≤
        20 * (2 + Real.log (tensorDimSum (Fin 2) (Fin 2) (Fin 2) (Fin 2) : ℝ)) *
          fourFlatteningNorm H := by
  let H : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun a b c e ↦ if a = c ∧ b = e then 1 else 0
  set μ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  refine ⟨H, ?_, ?_, integral_opNorm_bilinearGaussianMatrix_rpow_le H le_rfl⟩
  · have h1 : (1 : ℝ) ≤ ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖ := by
      open scoped Matrix.Norms.L2Operator in
      simpa [H, flatteningACtoBE_apply, Matrix.l2_opNorm_def] using
        Matrix.norm_apply_le_l2_opNorm (flatteningACtoBE H) (0, 0) (0, 0)
    exact lt_of_lt_of_le zero_lt_one (h1.trans (opNorm_flatteningACtoBE_le_fourFlatteningNorm H))
  · have hentry (g h : Fin 2 → ℝ) :
        g 0 ^ 2 * h 0 ^ 2 ≤
          ‖(bilinearGaussianMatrix H g h).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ) := by
      open scoped Matrix.Norms.L2Operator in
      have he := Matrix.norm_apply_le_l2_opNorm (bilinearGaussianMatrix H g h) 0 0
      have hv : bilinearGaussianMatrix H g h 0 0 = g 0 * h 0 := by
        simp [H, bilinearGaussianMatrix_apply, Fin.sum_univ_two]
      rw [hv, Real.norm_eq_abs, Matrix.l2_opNorm_def, LinearEquiv.trans_apply] at he
      simpa [Real.rpow_two, mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    have h0 : Integrable (fun g : Fin 2 → ℝ ↦ g 0 ^ 2) μ2 := by
      simpa only [sq] using integrable_eval_mul_eval_pi_gaussianReal (0 : Fin 2) 0
    have heval : ∫ gh : (Fin 2 → ℝ) × (Fin 2 → ℝ), gh.1 0 ^ 2 * gh.2 0 ^ 2 ∂(μ2.prod μ2) = 1 := by
      rw [MeasureTheory.integral_prod_mul (fun g : Fin 2 → ℝ ↦ g 0 ^ 2)
        (fun h : Fin 2 → ℝ ↦ h 0 ^ 2)]
      have hg0 : ∫ g : Fin 2 → ℝ, g 0 ^ 2 ∂μ2 = 1 := by
        simpa [sq] using integral_eval_mul_eval_pi_gaussianReal (0 : Fin 2) 0
      rw [hg0, mul_one]
    have h1le : (1 : ℝ) ≤ ∫ gh : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
        ∂(μ2.prod μ2) := by
      rw [← heval]; exact integral_mono (h0.mul_prod h0)
        (integrable_opNorm_bilinearGaussianMatrix_rpow H (by norm_num)) (fun gh ↦ hentry gh.1 gh.2)
    simpa using Real.rpow_le_rpow zero_le_one h1le (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Diagonal bilinear tensor `H(a, b, c, e) = δ_{a, b}` on `Fin n × Fin n × Fin 1 × Fin 1`,
representing the scalar Gaussian inner product `∑_{a < n} g_a h_a`. -/
def diagonalBilinearTensor (n : ℕ) : Fin n → Fin n → Fin 1 → Fin 1 → ℝ :=
  fun a b _ _ ↦ if a = b then 1 else 0

/-- **Exact evaluation of mixed vs. full flattenings on `diagonalBilinearTensor`.**
For every `1 ≤ n`, the two mixed flattenings `(a, c) ↦ (b, e)` and `(b, c) ↦ (a, e)` of
`diagonalBilinearTensor n` have Euclidean operator norm `1`, whereas `fourFlatteningNorm` and the
`L^2` Gaussian operator norm both equal `√n`. -/
theorem sharpness_bilinearGaussianMatrix_mixed_flattenings {n : ℕ} (hn : 1 ≤ n) :
    ‖(flatteningACtoBE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
    ‖(flatteningBCtoAE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
    fourFlatteningNorm (diagonalBilinearTensor n) = Real.sqrt n ∧
    (∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
        ‖(bilinearGaussianMatrix (diagonalBilinearTensor n) gh.1 gh.2
            ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
        ∂((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) ^ (1 / (2 : ℝ)) = Real.sqrt n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hnorm_ite {P : Prop} [Decidable P] : ‖(if P then (1 : ℝ) else 0)‖ = if P then 1 else 0 := by
    split_ifs <;> simp
  have hAC_le :
      ‖(flatteningACtoBE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    have h := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le
      (flatteningACtoBE (diagonalBilinearTensor n)) (r := 1) (c := 1)
      (fun ⟨b, _⟩ ↦ by
        rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_one]
        simp [flatteningACtoBE_apply, diagonalBilinearTensor, hnorm_ite])
      (fun ⟨a, _⟩ ↦ by
        rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_one]
        simp [flatteningACtoBE_apply, diagonalBilinearTensor, hnorm_ite])
    simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, mul_one, Real.sqrt_one] using h
  have hAC :
      ‖(flatteningACtoBE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    refine le_antisymm hAC_le ?_
    open scoped Matrix.Norms.L2Operator in
    simpa [diagonalBilinearTensor, flatteningACtoBE_apply, Matrix.l2_opNorm_def] using
      Matrix.norm_apply_le_l2_opNorm (flatteningACtoBE (diagonalBilinearTensor n)) (i₀, 0) (i₀, 0)
  have hBC_eq : flatteningBCtoAE (diagonalBilinearTensor n) =
      flatteningACtoBE (diagonalBilinearTensor n) := by
    ext ⟨a, _⟩ ⟨b, _⟩; simp [diagonalBilinearTensor, eq_comm]
  have hBC :
      ‖(flatteningBCtoAE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [hBC_eq, hAC]
  have hABC_le :
      ‖(flatteningABCtoE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ ≤
        Real.sqrt n := by
    open scoped Matrix.Norms.L2Operator in
    have h := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le
      (flatteningABCtoE (diagonalBilinearTensor n)) (r := n) (c := 1)
      (fun _ ↦ by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
        simp [flatteningABCtoE_apply, diagonalBilinearTensor, hnorm_ite])
      (fun ⟨a, b, _⟩ ↦ by
        rw [Fin.sum_univ_one]
        simp only [flatteningABCtoE_apply, diagonalBilinearTensor, hnorm_ite]
        split_ifs <;> norm_num)
    simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, mul_one] using h
  have hABE_eq : flatteningABEtoC (diagonalBilinearTensor n) =
      flatteningABCtoE (diagonalBilinearTensor n) := rfl
  have hABC_ge :
      Real.sqrt n ≤
        ‖(flatteningABCtoE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap‖ := by
    let T := (flatteningABCtoE (diagonalBilinearTensor n)).toEuclideanLin.toContinuousLinearMap
    let x : EuclideanSpace ℝ (Fin n × Fin n × Fin 1) :=
      toLp 2 (fun p ↦ if p.1 = p.2.1 then 1 else 0)
    have hx_sq : ‖x‖ ^ 2 = (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]; simp [x]
    have hx_norm : ‖x‖ = Real.sqrt n := by rw [← hx_sq, Real.sqrt_sq (norm_nonneg x)]
    have hTx : ‖T x‖ = (n : ℝ) := (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg n)).mp <| by
      rw [EuclideanSpace.norm_sq_eq (T x), Fin.sum_univ_one]
      have hval : (T x) 0 = (n : ℝ) := by
        have ha : (T x) 0 =
            ∑ p : Fin n × Fin n × Fin 1, flatteningABCtoE (diagonalBilinearTensor n) 0 p * x p := by
          simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [ha, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
        simp [x, flatteningABCtoE_apply, diagonalBilinearTensor]
      rw [hval, Real.norm_eq_abs, sq_abs]
    have hop := T.le_opNorm x
    rw [hTx, hx_norm] at hop
    have hmul : Real.sqrt n * Real.sqrt n ≤ ‖T‖ * Real.sqrt n := by
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hR4 : fourFlatteningNorm (diagonalBilinearTensor n) = Real.sqrt n := by
    refine le_antisymm ?_
      (hABC_ge.trans (opNorm_flatteningABCtoE_le_fourFlatteningNorm (diagonalBilinearTensor n)))
    have h1s : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    rw [fourFlatteningNorm_le_iff, hABE_eq, hBC, hAC]
    exact ⟨hABC_le, hABC_le, h1s, h1s⟩
  have hL2 :
      (∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
          ‖(bilinearGaussianMatrix (diagonalBilinearTensor n) gh.1 gh.2
              ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
          ∂((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) ^ (1 / (2 : ℝ)) = Real.sqrt n := by
    set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    have hop_eq (g h : Fin n → ℝ) :
        ‖(bilinearGaussianMatrix (diagonalBilinearTensor n) g h
            ).toEuclideanLin.toContinuousLinearMap‖ = |∑ a : Fin n, g a * h a| := by
      set Z := bilinearGaussianMatrix (diagonalBilinearTensor n) g h
      have hZ00 : Z 0 0 = ∑ a : Fin n, g a * h a := by
        simp [Z, bilinearGaussianMatrix_apply, diagonalBilinearTensor]
      apply le_antisymm
      · open scoped Matrix.Norms.L2Operator in
        have h := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le Z
          (r := |Z 0 0|) (c := |Z 0 0|)
          (fun i ↦ by rw [Subsingleton.elim i 0, Fin.sum_univ_one, Real.norm_eq_abs])
          (fun j ↦ by rw [Subsingleton.elim j 0, Fin.sum_univ_one, Real.norm_eq_abs])
        rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] at h
        rwa [← sq, Real.sqrt_sq (abs_nonneg _), hZ00] at h
      · open scoped Matrix.Norms.L2Operator in
        have he := Matrix.norm_apply_le_l2_opNorm Z 0 0
        rwa [hZ00, Real.norm_eq_abs, Matrix.l2_opNorm_def, LinearEquiv.trans_apply] at he
    have hint_sq :
        ∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
            ‖(bilinearGaussianMatrix (diagonalBilinearTensor n) gh.1 gh.2
                ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ) ∂(μn.prod μn) = (n : ℝ) := by
      have hcongr : (fun gh : (Fin n → ℝ) × (Fin n → ℝ) ↦
          ‖(bilinearGaussianMatrix (diagonalBilinearTensor n) gh.1 gh.2
              ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)) =
          fun gh ↦ (∑ a : Fin n, gh.1 a * gh.2 a) ^ 2 := by
        ext gh; rw [hop_eq gh.1 gh.2, Real.rpow_two, sq_abs]
      have hf_int : Integrable
          (fun gh : (Fin n → ℝ) × (Fin n → ℝ) ↦ (∑ a : Fin n, gh.1 a * gh.2 a) ^ 2)
          (μn.prod μn) := by
        rw [← hcongr]
        exact integrable_opNorm_bilinearGaussianMatrix_rpow (diagonalBilinearTensor n)
          (by norm_num)
      rw [hcongr, MeasureTheory.integral_prod _ hf_int]
      have hinner_g (g : Fin n → ℝ) :
          ∫ h : Fin n → ℝ, (∑ a : Fin n, g a * h a) ^ 2 ∂μn = ∑ a : Fin n, g a ^ 2 := by
        have hexp (h : Fin n → ℝ) :
            (∑ a : Fin n, g a * h a) ^ 2 =
              ∑ a : Fin n, ∑ b : Fin n, (g a * g b) * (h a * h b) := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hexp]
        rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
          (integrable_eval_mul_eval_pi_gaussianReal a b).const_mul _]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun b _ ↦
          (integrable_eval_mul_eval_pi_gaussianReal a b).const_mul _]
        simp_rw [integral_const_mul, integral_eval_mul_eval_pi_gaussianReal]; simp [sq]
      simp_rw [hinner_g]
      rw [integral_finsetSum Finset.univ fun a _ ↦ by
        simpa only [sq] using integrable_eval_mul_eval_pi_gaussianReal a a]
      have hg2 (a : Fin n) : ∫ g : Fin n → ℝ, g a ^ 2 ∂μn = 1 := by
        simpa [sq] using integral_eval_mul_eval_pi_gaussianReal a a
      simp [hg2]
    rw [hint_sq, ← Real.sqrt_eq_rpow]
  exact ⟨hAC, hBC, hR4, hL2⟩

/-- **Sharpness against omitting the unmixed flattenings.** For every constant `K > 0`, there
exists `n ≥ 1` such that on `diagonalBilinearTensor n` at `p = 2`, the `L^2` Gaussian operator
norm strictly exceeds `K * (2 + log L)` times the maximum of the two mixed flattening norms
`flatteningACtoBE` and `flatteningBCtoAE`. -/
theorem exists_gt_mul_mixed_flattening_opNorm (K : ℝ) (hK : 0 < K) :
    ∃ n : ℕ, 1 ≤ n ∧
      let H := diagonalBilinearTensor n
      K * (2 + Real.log (tensorDimSum (Fin n) (Fin n) (Fin 1) (Fin 1) : ℝ)) *
          max ‖(flatteningACtoBE H).toEuclideanLin.toContinuousLinearMap‖
            ‖(flatteningBCtoAE H).toEuclideanLin.toContinuousLinearMap‖ <
        (∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
            ‖(bilinearGaussianMatrix H gh.1 gh.2).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
            ∂((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) ^ (1 / (2 : ℝ)) := by
  let m : ℕ := max 3 (Nat.ceil (6 * K) + 1)
  have hm3 : 3 ≤ m := le_max_left _ _
  have hmK : 6 * K < (m : ℝ) := by
    have h1 : (Nat.ceil (6 * K) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 3 _
    linarith [Nat.le_ceil (6 * K)]
  let n : ℕ := m ^ 4
  have hn1 : 1 ≤ n := one_le_pow₀ (by omega : 1 ≤ m)
  refine ⟨n, hn1, ?_⟩
  obtain ⟨hAC, hBC, -, hL2⟩ := sharpness_bilinearGaussianMatrix_mixed_flattenings hn1
  dsimp only; rw [hAC, hBC, max_self, mul_one, hL2]
  have hsqrt_n : Real.sqrt (n : ℝ) = (m : ℝ) ^ 2 := by
    rw [show (n : ℝ) = ((m : ℝ) ^ 2) ^ 2 by dsimp [n]; push_cast; ring,
      Real.sqrt_sq (by positivity)]
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hdim_le : (tensorDimSum (Fin n) (Fin n) (Fin 1) (Fin 1) : ℝ) ≤ (m : ℝ) ^ 5 := by
    have hd : (tensorDimSum (Fin n) (Fin n) (Fin 1) (Fin 1) : ℝ) = 2 * (m : ℝ) ^ 4 + 4 := by
      simp only [tensorDimSum_def, Fintype.card_fin, n]; push_cast; ring
    rw [hd]; nlinarith [pow_nonneg hm_pos.le 3]
  have hdim_pos : (0 : ℝ) < (tensorDimSum (Fin n) (Fin n) (Fin 1) (Fin 1) : ℝ) :=
    Nat.cast_pos.mpr (tensorDimSum_pos (Fin n) (Fin n) (Fin 1) (Fin 1))
  have hlog_le : Real.log (tensorDimSum (Fin n) (Fin n) (Fin 1) (Fin 1) : ℝ) ≤ 5 * (m : ℝ) :=
    (Real.log_le_log hdim_pos hdim_le).trans <| by
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hm_pos]
  rw [hsqrt_n]
  calc K * (2 + Real.log (tensorDimSum (Fin n) (Fin n) (Fin 1) (Fin 1) : ℝ))
      ≤ 6 * K * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left (show 2 + Real.log _ ≤ 6 * (m : ℝ) by linarith) hK.le
        linarith
    _ < (m : ℝ) ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right hmK hm_pos

end SharpnessAndWitness

end ProbabilityTheory
