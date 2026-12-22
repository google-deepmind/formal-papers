module

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Normed.BlockLp.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Block $q$-Ratio Sparsity, $q$-Ratio BCMSV, and Best Block Sparse Approximation

Building on `PaperLib.Analysis.Normed.BlockLp.Basic`, this module develops the entropy-based
block sparsity measure and matrix conditioning quantities used in block sparse recovery:

- **Conjugate-ratio exponent**: `Real.qRatioExponent q` (`q / (q - 1)` for `q ≠ ∞` and `1` for
  `q = ∞`), satisfying `(1 - 1 / q.toReal) * Real.qRatioExponent q = 1` for all `1 < q ≤ ∞`.
- **Block $q$-ratio sparsity**: `EuclideanSpace.blockQRatioSparsity z q` for all `q : ℝ≥0∞`
  (`q = 0`, `q = 1` Shannon-entropy exponential, `q = ∞`, and `q ∉ {0, 1, ∞}`), together with
  scale invariance, unified `q > 1` power-ratio equivalence
  (`EuclideanSpace.blockQRatioSparsity_le_iff`), limit laws as `q → 0⁺`, `q → 1`, and `q → ∞`,
  exponent antitonicity (`EuclideanSpace.blockQRatioSparsity_anti`), and range bounds
  `1 ≤ k_q(z) ≤ ‖z‖_{2,0} ≤ |α|`.
- **$q$-Ratio Block Constrained Minimal Singular Value (BCMSV)**: `Matrix.bcmsv A q s` and uniform
  product wrapper `Matrix.prodBcmsv`, together with nonnegativity, cone lower bound
  (`Matrix.bcmsv_mul_blockLpNorm_le`), attainment on compact normalized cones
  (`Matrix.exists_isMin_bcmsv`), operator-norm upper bound (`Matrix.bcmsv_le_opNorm`), and an
  explicit underdetermined compressed-sensing matrix witness (`Matrix.underdeterminedBlockMatrix`)
  with strictly positive BCMSV (`Matrix.bcmsv_underdeterminedBlockMatrix_pos`).
- **Best block $k$-sparse approximation**: `EuclideanSpace.IsBestBlockSparseApprox`,
  `EuclideanSpace.bestBlockSparseApprox`, and exact complement support-restriction identity
  (`EuclideanSpace.exists_finset_card_le_blockRestrict_compl_eq`).

## Main declarations

- `Real.qRatioExponent`, `Real.qRatioExponent_pos`, `Real.one_sub_inv_mul_qRatioExponent`
- `EuclideanSpace.blockQRatioSparsity`, `EuclideanSpace.blockQRatioSparsity_le_iff`,
  `EuclideanSpace.blockQRatioSparsity_smul`, `EuclideanSpace.tendsto_blockQRatioSparsity_zero`,
  `EuclideanSpace.tendsto_blockQRatioSparsity_one`,
  `EuclideanSpace.tendsto_blockQRatioSparsity_top`, `EuclideanSpace.blockQRatioSparsity_anti`,
  `EuclideanSpace.one_le_blockQRatioSparsity`, `EuclideanSpace.blockQRatioSparsity_le_blockL0Norm`
- `Matrix.bcmsv`, `Matrix.bcmsv_nonneg`, `Matrix.bcmsv_mul_blockLpNorm_le`,
  `Matrix.exists_isMin_bcmsv`, `Matrix.bcmsv_le_opNorm`, `Matrix.prodBcmsv`,
  `Matrix.underdeterminedBlockMatrix`, `Matrix.bcmsv_underdeterminedBlockMatrix_pos`
- `EuclideanSpace.IsBestBlockSparseApprox`, `EuclideanSpace.bestBlockSparseApprox`,
  `EuclideanSpace.exists_finset_card_le_blockRestrict_compl_eq`

## References

* Zhiyong Zhou, *Block sparse signal recovery via minimizing the block $q$-ratio sparsity*,
  arXiv:2103.07145 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Real
open scoped ENNReal Matrix.Norms.L2Operator Topology

/-! ### Conjugate-Ratio Exponent -/

namespace Real

/-- Conjugate-ratio exponent `q / (q - 1)` for `q : ℝ≥0∞`, taking its limit value `1` at
`q = ∞`. -/
noncomputable def qRatioExponent (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 1 else q.toReal / (q.toReal - 1)

/-- Definitional equation for `Real.qRatioExponent`. -/
theorem qRatioExponent_def (q : ℝ≥0∞) :
    qRatioExponent q = if q = ⊤ then 1 else q.toReal / (q.toReal - 1) := rfl

@[simp, grind =]
theorem qRatioExponent_top : qRatioExponent ⊤ = 1 := rfl

/-- Evaluation of `Real.qRatioExponent q` for finite `q ≠ ⊤`. -/
theorem qRatioExponent_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    qRatioExponent q = q.toReal / (q.toReal - 1) :=
  ite_eq_right_iff.mpr fun h ↦ (hq h).elim

/-- For `1 < q`, `0 < 1 - 1 / q.toReal` (including `q = ∞`, where `1 - 1 / 0 = 1`). -/
theorem one_sub_inv_pos {q : ℝ≥0∞} (hq : 1 < q) : 0 < 1 - 1 / q.toReal := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · simp
  · have hqr : 1 < q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono htop hq
    have hdiv : 1 / q.toReal < 1 := (div_lt_one (zero_lt_one.trans hqr)).mpr hqr
    linarith

/-- For `1 < q`, `0 < qRatioExponent q`. -/
theorem qRatioExponent_pos {q : ℝ≥0∞} (hq : 1 < q) : 0 < qRatioExponent q := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · simp
  · rw [qRatioExponent_of_ne_top htop]
    have hqr : 1 < q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono htop hq
    exact div_pos (zero_lt_one.trans hqr) (sub_pos.mpr hqr)

/-- Product identity `(1 - 1 / q.toReal) * qRatioExponent q = 1` for all `1 < q ≤ ∞`. -/
theorem one_sub_inv_mul_qRatioExponent {q : ℝ≥0∞} (hq : 1 < q) :
    (1 - 1 / q.toReal) * qRatioExponent q = 1 := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · simp
  · rw [qRatioExponent_of_ne_top htop]
    have hqr : 1 < q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono htop hq
    have h0 : q.toReal ≠ 0 := (zero_lt_one.trans hqr).ne'
    have h1 : q.toReal - 1 ≠ 0 := (sub_pos.mpr hqr).ne'
    field_simp [h0, h1]

/-- Product identity `qRatioExponent q * (1 - 1 / q.toReal) = 1` for all `1 < q ≤ ∞`. -/
theorem qRatioExponent_mul_one_sub_inv {q : ℝ≥0∞} (hq : 1 < q) :
    qRatioExponent q * (1 - 1 / q.toReal) = 1 :=
  (mul_comm _ _).trans (one_sub_inv_mul_qRatioExponent hq)

end Real

/-! ### Block $q$-Ratio Sparsity -/

namespace EuclideanSpace

section QRatioSparsity

variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]

/-- Block $q$-ratio sparsity `k_q(z)` of `z : EuclideanSpace ℝ (Σ j : α, ι j)` for `q : ℝ≥0∞`:
- for `q = 0`, `k_0(z) = (blockL0Norm z : ℝ)`,
- for `q = 1`, `k_1(z) = exp (-∑ j, (‖z[j]‖₂ / ‖z‖_{2,1}) * log (‖z[j]‖₂ / ‖z‖_{2,1}))`,
- for `q = ∞`, `k_∞(z) = ‖z‖_{2,1} / ‖z‖_{2,∞}`,
- otherwise, `k_q(z) = (‖z‖_{2,1} / ‖z‖_{2,q}) ^ (q / (q - 1))`. -/
noncomputable def blockQRatioSparsity (z : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ≥0∞) : ℝ :=
  if q = 0 then (blockL0Norm z : ℝ)
  else if q = 1 then
    Real.exp (-∑ j : α,
      (‖blockSlice z j‖ / blockLpNorm z 1) * Real.log (‖blockSlice z j‖ / blockLpNorm z 1))
  else
    (blockLpNorm z 1 / blockLpNorm z q) ^ Real.qRatioExponent q

/-- Definitional equation for `EuclideanSpace.blockQRatioSparsity`. -/
theorem blockQRatioSparsity_def (z : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ≥0∞) :
    blockQRatioSparsity z q =
      if q = 0 then (blockL0Norm z : ℝ)
      else if q = 1 then
        Real.exp (-∑ j : α,
          (‖blockSlice z j‖ / blockLpNorm z 1) * Real.log (‖blockSlice z j‖ / blockLpNorm z 1))
      else
        (blockLpNorm z 1 / blockLpNorm z q) ^ Real.qRatioExponent q :=
  rfl

@[simp, grind =]
theorem blockQRatioSparsity_zero_exp (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockQRatioSparsity z 0 = (blockL0Norm z : ℝ) := by
  rw [blockQRatioSparsity_def, ite_eq_left rfl]

/-- Evaluation of `blockQRatioSparsity z 1` via Shannon entropy of normalized block norms. -/
theorem blockQRatioSparsity_one (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockQRatioSparsity z 1 =
      Real.exp (-∑ j : α,
        (‖blockSlice z j‖ / blockLpNorm z 1) * Real.log (‖blockSlice z j‖ / blockLpNorm z 1)) := by
  rw [blockQRatioSparsity_def, ite_eq_right one_ne_zero, ite_eq_left rfl]

@[simp, grind =]
theorem blockQRatioSparsity_top (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockQRatioSparsity z ⊤ = blockLpNorm z 1 / blockLpNorm z ⊤ := by
  rw [blockQRatioSparsity_def,
    ite_eq_right ENNReal.top_ne_zero,
    ite_eq_right ENNReal.top_ne_one,
    Real.qRatioExponent_top, Real.rpow_one]

/-- Evaluation of `blockQRatioSparsity z q` for `0 < q` and `q ≠ 1`. -/
theorem blockQRatioSparsity_of_pos_of_ne_one {q : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockQRatioSparsity z q = (blockLpNorm z 1 / blockLpNorm z q) ^ Real.qRatioExponent q := by
  rw [blockQRatioSparsity_def, ite_eq_right hq0.ne', ite_eq_right hq1]

/-- Evaluation of `blockQRatioSparsity z q` for all `1 < q ≤ ∞`. -/
theorem blockQRatioSparsity_of_one_lt {q : ℝ≥0∞} (hq : 1 < q)
    (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockQRatioSparsity z q = (blockLpNorm z 1 / blockLpNorm z q) ^ Real.qRatioExponent q :=
  blockQRatioSparsity_of_pos_of_ne_one (zero_lt_one.trans hq) hq.ne' z

/-- Nonnegativity of `blockQRatioSparsity z q` for all `z` and `q : ℝ≥0∞`. -/
theorem blockQRatioSparsity_nonneg (z : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ≥0∞) :
    0 ≤ blockQRatioSparsity z q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rcases eq_or_ne q 1 with rfl | hq1
    · rw [blockQRatioSparsity_one]
      exact (Real.exp_pos _).le
    · rw [blockQRatioSparsity_of_pos_of_ne_one (pos_iff_ne_zero.mpr hq0) hq1]
      exact Real.rpow_nonneg
        (div_nonneg (blockLpNorm_nonneg z 1) (blockLpNorm_nonneg z q)) _

/-- Unified ratio identity for `1 < q ≤ ∞`:
`‖z‖_{2,1} / ‖z‖_{2,q} = k_q(z) ^ (1 - 1 / q.toReal)`. -/
theorem blockLpNorm_one_div_eq_blockQRatioSparsity_rpow {q : ℝ≥0∞} (hq : 1 < q)
    (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockLpNorm z 1 / blockLpNorm z q = blockQRatioSparsity z q ^ (1 - 1 / q.toReal) := by
  rw [blockQRatioSparsity_of_one_lt hq]
  have hnonneg : 0 ≤ blockLpNorm z 1 / blockLpNorm z q :=
    div_nonneg (blockLpNorm_nonneg z 1) (blockLpNorm_nonneg z q)
  rw [← Real.rpow_mul hnonneg, Real.qRatioExponent_mul_one_sub_inv hq, Real.rpow_one]

/-- Unified norm-product identity for `1 < q ≤ ∞`:
`‖z‖_{2,1} = k_q(z) ^ (1 - 1 / q.toReal) * ‖z‖_{2,q}`. -/
theorem blockLpNorm_one_eq_blockQRatioSparsity_rpow_mul {q : ℝ≥0∞} (hq : 1 < q)
    (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockLpNorm z 1 = blockQRatioSparsity z q ^ (1 - 1 / q.toReal) * blockLpNorm z q := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hpos : 0 < blockLpNorm z q := (blockLpNorm_pos_iff (zero_lt_one.trans hq) z).mpr hz
    rw [← blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq, div_mul_cancel₀ _ hpos.ne']

/-- Equivalence between `k_q(z) ≤ s` and `‖z‖_{2,1} ≤ s ^ (1 - 1 / q.toReal) * ‖z‖_{2,q}` for
`1 < q ≤ ∞`, `z ≠ 0`, and `0 ≤ s`. -/
theorem blockQRatioSparsity_le_iff {q : ℝ≥0∞} (hq : 1 < q)
    {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    blockQRatioSparsity z q ≤ s ↔
      blockLpNorm z 1 ≤ s ^ (1 - 1 / q.toReal) * blockLpNorm z q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnorm_pos : 0 < blockLpNorm z q := (blockLpNorm_pos_iff hq0 z).mpr hz
  have hexp_pos : 0 < 1 - 1 / q.toReal := Real.one_sub_inv_pos hq
  rw [blockLpNorm_one_eq_blockQRatioSparsity_rpow_mul hq z,
    mul_le_mul_iff_left₀ hnorm_pos]
  exact (Real.rpow_le_rpow_iff (blockQRatioSparsity_nonneg z q) hs hexp_pos).symm

/-- Strict equivalence between `s < k_q(z)` and `s ^ (1 - 1 / q.toReal) * ‖z‖_{2,q} < ‖z‖_{2,1}`
for `1 < q ≤ ∞`, `z ≠ 0`, and `0 ≤ s`. -/
theorem lt_blockQRatioSparsity_iff {q : ℝ≥0∞} (hq : 1 < q)
    {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    s < blockQRatioSparsity z q ↔
      s ^ (1 - 1 / q.toReal) * blockLpNorm z q < blockLpNorm z 1 := by
  simpa only [not_le] using (blockQRatioSparsity_le_iff hq hz hs).not

/-- Scale invariance of `blockQRatioSparsity`: for any `c ≠ 0` and any `q : ℝ≥0∞`,
`k_q(c • z) = k_q(z)`. -/
theorem blockQRatioSparsity_smul {c : ℝ} (hc : c ≠ 0)
    (z : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ≥0∞) :
    blockQRatioSparsity (c • z) q = blockQRatioSparsity z q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [blockL0Norm_smul_of_ne_zero hc]
  · have hpos : 0 < q := pos_iff_ne_zero.mpr hq0
    rcases eq_or_ne q 1 with rfl | hq1
    · rw [blockQRatioSparsity_one, blockQRatioSparsity_one]
      have hcpos : 0 < |c| := abs_pos.mpr hc
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [blockSlice_smul, norm_smul, blockLpNorm_smul zero_lt_one, Real.norm_eq_abs,
        mul_div_mul_left _ _ hcpos.ne']
    · rw [blockQRatioSparsity_of_pos_of_ne_one hpos hq1,
        blockQRatioSparsity_of_pos_of_ne_one hpos hq1,
        blockLpNorm_smul zero_lt_one, blockLpNorm_smul hpos, Real.norm_eq_abs,
        mul_div_mul_left _ _ (abs_pos.mpr hc).ne']

@[simp, grind =]
theorem blockQRatioSparsity_neg (z : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ≥0∞) :
    blockQRatioSparsity (-z) q = blockQRatioSparsity z q := by
  simpa using blockQRatioSparsity_smul (c := -1) (by norm_num) z q

omit [∀ j, Fintype (ι j)] in
private lemma blockSupport_nonempty_of_ne_zero {z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hz : z ≠ 0) : (blockSupport z).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
  exact hz (blockSlice_ext_iff.mpr fun j ↦ by simpa using hemp j)

private lemma sum_blockSupport_norm_eq_blockLpNorm_one
    (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    (∑ j ∈ blockSupport z, ‖blockSlice z j‖) = blockLpNorm z 1 := by
  rw [blockLpNorm_one_eq_sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [mem_blockSupport_iff, not_not] at hj
    simp [hj]

private lemma sum_blockSupport_norm_div_one (z : EuclideanSpace ℝ (Σ j : α, ι j))
    (hL1 : 0 < blockLpNorm z 1) :
    (∑ j ∈ blockSupport z, ‖blockSlice z j‖ / blockLpNorm z 1) = 1 := by
  rw [← Finset.sum_div, sum_blockSupport_norm_eq_blockLpNorm_one, div_self hL1.ne']

private lemma blockQRatioSparsity_ofReal_eq_rpow_sum {z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hz : z ≠ 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    blockQRatioSparsity z (ENNReal.ofReal q) =
      (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q) ^ (1 / (1 - q)) := by
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
  have hne1 : ENNReal.ofReal q ≠ 1 := fun h ↦
    hq1 (by simpa [hqr] using congrArg ENNReal.toReal h)
  rw [blockQRatioSparsity_of_pos_of_ne_one hpos hne1,
    Real.qRatioExponent_of_ne_top ENNReal.ofReal_ne_top, hqr]
  have hL1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz
  have hsum_supp :
      (∑ j : α, ‖blockSlice z j‖ ^ q) = ∑ j ∈ blockSupport z, ‖blockSlice z j‖ ^ q := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_blockSupport_iff, not_not] at hj
    simp [hj, hq0.ne']
  have hLq : blockLpNorm z (ENNReal.ofReal q) =
      (∑ j ∈ blockSupport z, ‖blockSlice z j‖ ^ q) ^ (1 / q) := by
    rw [blockLpNorm_eq_sum (by simpa [hqr] using hq0), hqr, hsum_supp]
  have hp_sum :
      (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q) =
        (∑ j ∈ blockSupport z, ‖blockSlice z j‖ ^ q) / blockLpNorm z 1 ^ q := by
    simp_rw [Real.div_rpow (norm_nonneg _) hL1.le, ← Finset.sum_div]
  obtain ⟨j₀, hj₀⟩ := blockSupport_nonempty_of_ne_zero hz
  have hsum_pos : 0 < ∑ j ∈ blockSupport z, ‖blockSlice z j‖ ^ q :=
    Finset.sum_pos' (fun _ _ ↦ by positivity)
      ⟨j₀, hj₀, Real.rpow_pos_of_pos (norm_pos_iff.mpr ((mem_blockSupport_iff z j₀).mp hj₀)) q⟩
  have hbase :
      blockLpNorm z 1 / blockLpNorm z (ENNReal.ofReal q) =
        (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q) ^ (-(1 / q)) := by
    rw [hLq, hp_sum, Real.rpow_neg (div_nonneg hsum_pos.le (Real.rpow_nonneg hL1.le q)),
      Real.div_rpow hsum_pos.le (Real.rpow_nonneg hL1.le q),
      ← Real.rpow_mul hL1.le, mul_one_div_cancel hq0.ne', Real.rpow_one, inv_div]
  rw [hbase, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  congr 1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [hq0.ne', h1q]
  ring

private lemma blockQRatioSparsity_ofReal_eq_exp_log {z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hz : z ≠ 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    blockQRatioSparsity z (ENNReal.ofReal q) =
      Real.exp (-slope (fun t : ℝ ↦ Real.log (∑ j ∈ blockSupport z,
        (‖blockSlice z j‖ / blockLpNorm z 1) ^ t)) 1 q) := by
  rw [blockQRatioSparsity_ofReal_eq_rpow_sum hz hq0 hq1]
  have hL1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz
  obtain ⟨j₀, hj₀⟩ := blockSupport_nonempty_of_ne_zero hz
  have hsum_pos :
      0 < ∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨j₀, hj₀, Real.rpow_pos_of_pos
      (div_pos (norm_pos_iff.mpr ((mem_blockSupport_iff z j₀).mp hj₀)) hL1) q⟩
  have hsum_one :
      (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ (1 : ℝ)) = 1 := by
    simp only [Real.rpow_one]
    exact sum_blockSupport_norm_div_one z hL1
  rw [Real.rpow_def_of_pos hsum_pos]
  congr 1
  rw [slope_def_field, hsum_one, Real.log_one, sub_zero]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [h1q]
  ring

/-- Limit as `q → 0⁺`: `k_q(z) → k_0(z) = ‖z‖_{2,0}` for every `z ≠ 0`. -/
theorem tendsto_blockQRatioSparsity_zero {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0) :
    Tendsto (fun q : ℝ ↦ blockQRatioSparsity z (ENNReal.ofReal q))
      (𝓝[>] 0) (𝓝 (blockQRatioSparsity z 0)) := by
  have hL1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz
  have hcard_pos : (0 : ℝ) < (blockSupport z).card := by
    rw [← blockL0Norm_def, Nat.cast_pos, blockL0Norm_pos_iff]
    exact hz
  have hev : ∀ᶠ q : ℝ in 𝓝[>] 0,
      blockQRatioSparsity z (ENNReal.ofReal q) =
        (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q) ^ (1 / (1 - q)) := by
    have hlt1 : ∀ᶠ q : ℝ in 𝓝[>] 0, q < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact (eventually_mem_nhdsWithin.and hlt1).mono fun q ⟨hq0, hq1⟩ ↦
      blockQRatioSparsity_ofReal_eq_rpow_sum hz hq0 hq1.ne
  rw [tendsto_congr' hev, blockQRatioSparsity_zero_exp, blockL0Norm_def]
  have hsum_tend :
      Tendsto (fun q : ℝ ↦ ∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q)
        (𝓝[>] 0) (𝓝 ((blockSupport z).card : ℝ)) := by
    have hgen : ∀ S : Finset α,
        (∀ j ∈ S, Tendsto (fun q : ℝ ↦ (‖blockSlice z j‖ / blockLpNorm z 1) ^ q)
          (𝓝[>] 0) (𝓝 (1 : ℝ))) →
        Tendsto (fun q : ℝ ↦ ∑ j ∈ S, (‖blockSlice z j‖ / blockLpNorm z 1) ^ q)
          (𝓝[>] 0) (𝓝 (S.card : ℝ)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one]
        rw [add_comm (s.card : ℝ) 1]
        exact (hS a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    refine hgen (blockSupport z) fun j hj ↦ ?_
    have hpos : ‖blockSlice z j‖ / blockLpNorm z 1 ≠ 0 :=
      (div_pos (norm_pos_iff.mpr ((mem_blockSupport_iff z j).mp hj)) hL1).ne'
    simpa using (Real.continuousAt_const_rpow (b := (0 : ℝ)) hpos).tendsto.mono_left
      nhdsWithin_le_nhds
  have hexp_tend : Tendsto (fun q : ℝ ↦ (1 : ℝ) / (1 - q)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun q : ℝ ↦ (1 : ℝ) / (1 - q)) 0 := by fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hsum_tend.rpow hexp_tend (Or.inl hcard_pos.ne')

/-- Limit as `q → 1`: `k_q(z) → k_1(z)` for every `z ≠ 0`. -/
theorem tendsto_blockQRatioSparsity_one {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0) :
    Tendsto (fun q : ℝ ↦ blockQRatioSparsity z (ENNReal.ofReal q))
      (𝓝[≠] 1) (𝓝 (blockQRatioSparsity z 1)) := by
  have hL1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz
  let g : ℝ → ℝ := fun t ↦ ∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ t
  let f : ℝ → ℝ := fun t ↦ Real.log (g t)
  have hev : ∀ᶠ q : ℝ in 𝓝[≠] 1,
      blockQRatioSparsity z (ENNReal.ofReal q) = Real.exp (-slope f 1 q) := by
    have hpos : ∀ᶠ q : ℝ in 𝓝[≠] 1, 0 < q := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    exact (eventually_mem_nhdsWithin.and hpos).mono fun q ⟨hq1, hq0⟩ ↦
      blockQRatioSparsity_ofReal_eq_exp_log hz hq0 hq1
  rw [tendsto_congr' hev]
  have hderiv_sum :
      HasDerivAt g
        (∑ j ∈ blockSupport z,
          (‖blockSlice z j‖ / blockLpNorm z 1) *
            Real.log (‖blockSlice z j‖ / blockLpNorm z 1)) 1 := by
    have h1 : ∀ j ∈ blockSupport z,
        HasDerivAt (fun t : ℝ ↦ (‖blockSlice z j‖ / blockLpNorm z 1) ^ t)
          ((‖blockSlice z j‖ / blockLpNorm z 1) *
            Real.log (‖blockSlice z j‖ / blockLpNorm z 1)) 1 := fun j hj ↦ by
      rw [mem_blockSupport_iff] at hj
      have hpos : 0 < ‖blockSlice z j‖ / blockLpNorm z 1 := div_pos (norm_pos_iff.mpr hj) hL1
      simpa using (Real.hasStrictDerivAt_const_rpow hpos 1).hasDerivAt
    have hsum_fn : g = ∑ j ∈ blockSupport z,
        fun t : ℝ ↦ (‖blockSlice z j‖ / blockLpNorm z 1) ^ t := by
      ext t; simp [g]
    rw [hsum_fn]
    exact HasDerivAt.sum h1
  have hg1 : g 1 = 1 := by
    simp only [g, Real.rpow_one]
    exact sum_blockSupport_norm_div_one z hL1
  have hderiv_f :
      HasDerivAt f
        (∑ j ∈ blockSupport z,
          (‖blockSlice z j‖ / blockLpNorm z 1) *
            Real.log (‖blockSlice z j‖ / blockLpNorm z 1)) 1 := by
    have hlog := hderiv_sum.log (by rw [hg1]; exact one_ne_zero)
    rwa [hg1, div_one] at hlog
  have hexp_tend :
      Tendsto (fun q : ℝ ↦ Real.exp (-slope f 1 q)) (𝓝[≠] 1)
        (𝓝 (Real.exp (-∑ j ∈ blockSupport z,
          (‖blockSlice z j‖ / blockLpNorm z 1) *
            Real.log (‖blockSlice z j‖ / blockLpNorm z 1)))) :=
    (Real.continuous_exp.tendsto _).comp hderiv_f.tendsto_slope.neg
  refine hexp_tend.trans_eq (congrArg 𝓝 ?_)
  rw [blockQRatioSparsity_one]
  refine congrArg (fun x : ℝ ↦ Real.exp (-x)) ?_
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [mem_blockSupport_iff, not_not] at hj
    simp [hj]

/-- Limit as `q → ∞`: `k_q(z) → k_∞(z)` for every `z ≠ 0`. -/
theorem tendsto_blockQRatioSparsity_top {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0) :
    Tendsto (fun q : ℝ ↦ blockQRatioSparsity z (ENNReal.ofReal q))
      atTop (𝓝 (blockQRatioSparsity z ⊤)) := by
  have htop_pos : 0 < blockLpNorm z ⊤ := (blockLpNorm_pos_iff (by simp) z).mpr hz
  have hcard_pos : 0 < Fintype.card α := by
    obtain ⟨j₀, _⟩ := blockSupport_nonempty_of_ne_zero hz
    exact Fintype.card_pos_iff.mpr ⟨j₀⟩
  have hev : ∀ᶠ q : ℝ in atTop,
      blockQRatioSparsity z (ENNReal.ofReal q) =
        (blockLpNorm z 1 / blockLpNorm z (ENNReal.ofReal q)) ^ (q / (q - 1)) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono fun q hq ↦ ?_
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hne1 : ENNReal.ofReal q ≠ 1 := fun h ↦
      hq.ne' (by simpa [ENNReal.toReal_ofReal hq0.le] using congrArg ENNReal.toReal h)
    rw [blockQRatioSparsity_of_pos_of_ne_one (ENNReal.ofReal_pos.mpr hq0) hne1,
      Real.qRatioExponent_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
  rw [tendsto_congr' hev, blockQRatioSparsity_top]
  have hnorm_tend :
      Tendsto (fun q : ℝ ↦ blockLpNorm z (ENNReal.ofReal q)) atTop (𝓝 (blockLpNorm z ⊤)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun q : ℝ ↦ blockLpNorm z (ENNReal.ofReal q))
      (h := fun q : ℝ ↦ (Fintype.card α : ℝ) ^ (1 / q) * blockLpNorm z ⊤)
      tendsto_const_nhds ?_ ?_ ?_
    · have hpow : Tendsto (fun q : ℝ ↦ (Fintype.card α : ℝ) ^ (1 / q)) atTop (𝓝 1) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ (Fintype.card α : ℝ) ^ t) 0 :=
          Real.continuousAt_const_rpow (Nat.cast_ne_zero.mpr hcard_pos.ne')
        have h0 : Tendsto (fun q : ℝ ↦ (Fintype.card α : ℝ) ^ q⁻¹) atTop
            (𝓝 ((Fintype.card α : ℝ) ^ (0 : ℝ))) :=
          hcont.tendsto.comp tendsto_inv_atTop_zero
        simpa using h0
      simpa using hpow.mul_const (blockLpNorm z ⊤)
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun q hq ↦
        blockLpNorm_le_of_exponent_le (ENNReal.ofReal_pos.mpr hq) le_top z
    · refine (eventually_gt_atTop (0 : ℝ)).mono fun q hq ↦ ?_
      rw [blockLpNorm_eq_sum (by simpa [ENNReal.toReal_ofReal hq.le] using hq),
        ENNReal.toReal_ofReal hq.le]
      have hsum_le :
          ∑ j : α, ‖blockSlice z j‖ ^ q ≤ (Fintype.card α : ℝ) * blockLpNorm z ⊤ ^ q := by
        calc ∑ j : α, ‖blockSlice z j‖ ^ q
            ≤ ∑ _ : α, blockLpNorm z ⊤ ^ q := Finset.sum_le_sum fun j _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (norm_blockSlice_le_blockLpNorm (by simp) z j) hq.le
          _ = (Fintype.card α : ℝ) * blockLpNorm z ⊤ ^ q := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc (∑ j : α, ‖blockSlice z j‖ ^ q) ^ (1 / q)
          ≤ ((Fintype.card α : ℝ) * blockLpNorm z ⊤ ^ q) ^ (1 / q) := by gcongr
        _ = (Fintype.card α : ℝ) ^ (1 / q) * blockLpNorm z ⊤ := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg htop_pos.le _),
              ← Real.rpow_mul htop_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
  have hbase_tend :
      Tendsto (fun q : ℝ ↦ blockLpNorm z 1 / blockLpNorm z (ENNReal.ofReal q))
        atTop (𝓝 (blockLpNorm z 1 / blockLpNorm z ⊤)) :=
    tendsto_const_nhds.div hnorm_tend htop_pos.ne'
  have hexp_tend : Tendsto (fun q : ℝ ↦ q / (q - 1)) atTop (𝓝 1) := by
    have heq : ∀ᶠ q : ℝ in atTop, q / (q - 1) = (1 - q⁻¹)⁻¹ := by
      refine (eventually_gt_atTop (1 : ℝ)).mono fun q hq ↦ ?_
      field_simp [hq.ne', (sub_pos.mpr hq).ne']
    rw [tendsto_congr' heq]
    have hsub : Tendsto (fun q : ℝ ↦ (1 : ℝ) - q⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    simpa using hsub.inv₀ (by norm_num)
  have hbase_pos : 0 < blockLpNorm z 1 / blockLpNorm z ⊤ :=
    div_pos ((blockLpNorm_pos_iff zero_lt_one z).mpr hz) htop_pos
  simpa using hbase_tend.rpow hexp_tend (Or.inl hbase_pos.ne')

private lemma sum_blockNorm_ratio_rpow_le {z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hz : z ≠ 0) {u v : ℝ} (huv : 1 ≤ (v - 1) / (u - 1)) :
    (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ u) ^ ((v - 1) / (u - 1)) ≤
      ∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ v := by
  have hL1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz
  have hu1 : u - 1 ≠ 0 := by
    intro h
    rw [h, div_zero] at huv
    linarith
  let S := blockSupport z
  let p : α → ℝ := fun j ↦ ‖blockSlice z j‖ / blockLpNorm z 1
  have hp_nonneg : ∀ j ∈ S, 0 ≤ p j := fun j _ ↦ div_nonneg (norm_nonneg _) hL1.le
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow S p (fun j ↦ p j ^ (u - 1))
    hp_nonneg (sum_blockSupport_norm_div_one z hL1)
    (fun j hj ↦ Real.rpow_nonneg (hp_nonneg j hj) _) huv
  have hpow_eq : ∀ j ∈ S, ∀ t : ℝ, p j * p j ^ (t - 1) = p j ^ t := fun j hj t ↦ by
    have hppos : 0 < p j :=
      div_pos (norm_pos_iff.mpr ((mem_blockSupport_iff z j).mp hj)) hL1
    calc p j * p j ^ (t - 1)
        = p j ^ (1 : ℝ) * p j ^ (t - 1) := by rw [Real.rpow_one]
      _ = p j ^ (1 + (t - 1)) := (Real.rpow_add hppos _ _).symm
      _ = p j ^ t := by ring_nf
  have hLHS : (∑ j ∈ S, p j * p j ^ (u - 1)) = ∑ j ∈ S, p j ^ u :=
    Finset.sum_congr rfl fun j hj ↦ hpow_eq j hj u
  have hRHS : (∑ j ∈ S, p j * (p j ^ (u - 1)) ^ ((v - 1) / (u - 1))) = ∑ j ∈ S, p j ^ v := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Real.rpow_mul (hp_nonneg j hj)]
    have hexp : (u - 1) * ((v - 1) / (u - 1)) = v - 1 := mul_div_cancel₀ _ hu1
    rw [hexp, hpow_eq j hj v]
  rwa [hLHS, hRHS] at hjensen

private lemma blockQRatioSparsity_ofReal_le_of_lt_one {z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hz : z ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    blockQRatioSparsity z (ENNReal.ofReal b) ≤ blockQRatioSparsity z (ENNReal.ofReal a) := by
  have ha_lt1 : a < 1 := hab.trans_lt hb
  rw [blockQRatioSparsity_ofReal_eq_rpow_sum hz (ha.trans_le hab) hb.ne,
    blockQRatioSparsity_ofReal_eq_rpow_sum hz ha ha_lt1.ne]
  have hr : 1 ≤ (a - 1) / (b - 1) := by
    have heq : (a - 1) / (b - 1) = (1 - a) / (1 - b) := by
      field_simp [(sub_pos.mpr hb).ne', (sub_neg.mpr hb).ne]
      ring
    rw [heq, le_div_iff₀ (sub_pos.mpr hb)]
    linarith
  have hjensen := sum_blockNorm_ratio_rpow_le hz hr
  have hsum_nonneg :
      0 ≤ ∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ b :=
    Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (div_nonneg (norm_nonneg _) (blockLpNorm_nonneg z 1)) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg _)
    hjensen (one_div_pos.mpr (sub_pos.mpr ha_lt1)).le
  rw [← Real.rpow_mul hsum_nonneg] at hpow
  have hexp : (a - 1) / (b - 1) * (1 / (1 - a)) = 1 / (1 - b) := by
    field_simp [(sub_pos.mpr ha_lt1).ne', (sub_neg.mpr hb).ne, (sub_pos.mpr hb).ne']
    ring
  rwa [hexp] at hpow

private lemma blockQRatioSparsity_ofReal_le_of_one_lt {z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hz : z ≠ 0) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    blockQRatioSparsity z (ENNReal.ofReal b) ≤ blockQRatioSparsity z (ENNReal.ofReal a) := by
  have hb1 : 1 < b := ha.trans_le hab
  rw [blockQRatioSparsity_ofReal_eq_rpow_sum hz (zero_lt_one.trans hb1) hb1.ne',
    blockQRatioSparsity_ofReal_eq_rpow_sum hz (zero_lt_one.trans ha) ha.ne']
  have hr : 1 ≤ (b - 1) / (a - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr ha)]
    linarith
  have hjensen := sum_blockNorm_ratio_rpow_le hz hr
  obtain ⟨j₀, hj₀⟩ := blockSupport_nonempty_of_ne_zero hz
  have hL1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz
  have hsum_a_pos : 0 < ∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ a :=
    Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) hL1.le) _)
      ⟨j₀, hj₀, Real.rpow_pos_of_pos
        (div_pos (norm_pos_iff.mpr ((mem_blockSupport_iff z j₀).mp hj₀)) hL1) a⟩
  have hbase_pos :
      0 < (∑ j ∈ blockSupport z, (‖blockSlice z j‖ / blockLpNorm z 1) ^ a) ^ ((b - 1) / (a - 1)) :=
    Real.rpow_pos_of_pos hsum_a_pos _
  have hneg_nonpos : (-(1 / (b - 1)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr (one_div_pos.mpr (sub_pos.mpr hb1)).le
  have hpow := Real.rpow_le_rpow_of_nonpos hbase_pos hjensen hneg_nonpos
  rw [← Real.rpow_mul hsum_a_pos.le] at hpow
  have hexp1 : (b - 1) / (a - 1) * (-(1 / (b - 1))) = 1 / (1 - a) := by
    field_simp [(sub_pos.mpr hb1).ne', (sub_pos.mpr ha).ne', (sub_neg.mpr ha).ne]
    ring
  have hexp2 : -(1 / (b - 1)) = 1 / (1 - b) := by
    field_simp [(sub_pos.mpr hb1).ne', (sub_neg.mpr hb1).ne]
    ring
  rwa [hexp1, hexp2] at hpow

/-- Monotonicity of `blockQRatioSparsity z q` in the exponent: if `q₁ ≤ q₂` in `ℝ≥0∞`, then
`k_{q₂}(z) ≤ k_{q₁}(z)`. -/
theorem blockQRatioSparsity_anti {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0)
    {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂) :
    blockQRatioSparsity z q₂ ≤ blockQRatioSparsity z q₁ := by
  have h_lt_one_le_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
      blockQRatioSparsity z (ENNReal.ofReal a) ≤ blockQRatioSparsity z 0 :=
    ge_of_tendsto (tendsto_blockQRatioSparsity_zero hz)
      ((Filter.Eventually.and eventually_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ha0))).mono
        fun r ⟨hr0, hra⟩ ↦ blockQRatioSparsity_ofReal_le_of_lt_one hz hr0 hra.le ha1)
  have h_one_le_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
      blockQRatioSparsity z 1 ≤ blockQRatioSparsity z (ENNReal.ofReal a) :=
    le_of_tendsto ((tendsto_blockQRatioSparsity_one hz).mono_left (nhdsLT_le_nhdsNE 1))
      ((Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds ha1))
        eventually_mem_nhdsWithin).mono
        fun r ⟨har, hr1⟩ ↦ blockQRatioSparsity_ofReal_le_of_lt_one hz ha0 har.le hr1)
  have h_one_lt_le_one {a : ℝ} (ha1 : 1 < a) :
      blockQRatioSparsity z (ENNReal.ofReal a) ≤ blockQRatioSparsity z 1 :=
    ge_of_tendsto ((tendsto_blockQRatioSparsity_one hz).mono_left (nhdsGT_le_nhdsNE 1))
      ((Filter.Eventually.and eventually_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ha1))).mono
        fun r ⟨hr1, hra⟩ ↦ blockQRatioSparsity_ofReal_le_of_one_lt hz hr1 hra.le)
  have h_top_le_one_lt {a : ℝ} (ha1 : 1 < a) :
      blockQRatioSparsity z ⊤ ≤ blockQRatioSparsity z (ENNReal.ofReal a) :=
    le_of_tendsto (tendsto_blockQRatioSparsity_top hz)
      ((eventually_ge_atTop a).mono fun r har ↦ blockQRatioSparsity_ofReal_le_of_one_lt hz ha1 har)
  have h_le_one {q : ℝ≥0∞} (hq1 : q ≤ 1) :
      blockQRatioSparsity z 1 ≤ blockQRatioSparsity z q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact (h_one_le_lt_one (a := 1 / 2) (by norm_num) (by norm_num)).trans
        (h_lt_one_le_zero (a := 1 / 2) (by norm_num) (by norm_num))
    · rcases eq_or_lt_of_le hq1 with rfl | hlt1
      · exact le_rfl
      · have hqr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_top_of_lt hlt1)
        have hqr1 : q.toReal < 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1
        simpa [ENNReal.ofReal_toReal (ne_top_of_lt hlt1)] using h_one_le_lt_one hqr0 hqr1
  have h_one_le {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
      blockQRatioSparsity z q ≤ blockQRatioSparsity z 1 := by
    rcases eq_or_ne q ⊤ with rfl | htop
    · exact (h_top_le_one_lt (a := 2) (by norm_num)).trans
        (h_one_lt_le_one (a := 2) (by norm_num))
    · rcases eq_or_lt_of_le hq1 with rfl | hlt1
      · exact le_rfl
      · have hqr1 : 1 < q.toReal := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_strict_mono htop hlt1
        simpa [ENNReal.ofReal_toReal htop] using h_one_lt_le_one hqr1
  rcases le_total q₂ 1 with h21 | h12
  · rcases eq_or_ne q₁ 0 with rfl | hq₁0
    · rcases eq_or_ne q₂ 1 with rfl | hq₂1
      · exact h_le_one hq
      · have hq₂_lt1 : q₂ < 1 := lt_of_le_of_ne h21 hq₂1
        rcases eq_or_ne q₂ 0 with rfl | hq₂0
        · exact le_rfl
        · have hqr0 : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 (ne_top_of_lt hq₂_lt1)
          have hqr1 : q₂.toReal < 1 := by
            rw [← ENNReal.toReal_one]
            exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hq₂_lt1
          simpa [ENNReal.ofReal_toReal (ne_top_of_lt hq₂_lt1)] using h_lt_one_le_zero hqr0 hqr1
    · rcases eq_or_ne q₂ 1 with rfl | hq₂1
      · exact h_le_one hq
      · have hq₂_lt1 : q₂ < 1 := lt_of_le_of_ne h21 hq₂1
        have hq₁_lt1 : q₁ < 1 := lt_of_le_of_lt hq hq₂_lt1
        have hqr₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 (ne_top_of_lt hq₁_lt1)
        have hqr₂ : q₂.toReal < 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hq₂_lt1
        simpa [ENNReal.ofReal_toReal (ne_top_of_lt hq₁_lt1),
          ENNReal.ofReal_toReal (ne_top_of_lt hq₂_lt1)] using
          blockQRatioSparsity_ofReal_le_of_lt_one hz hqr₁
            (ENNReal.toReal_mono (ne_top_of_lt hq₂_lt1) hq) hqr₂
  · rcases le_total q₁ 1 with h11 | h11
    · exact (h_one_le h12).trans (h_le_one h11)
    · rcases eq_or_ne q₁ 1 with rfl | hq₁1
      · exact h_one_le hq
      · have h1_lt_q₁ : 1 < q₁ := lt_of_le_of_ne h11 hq₁1.symm
        rcases eq_or_ne q₂ ⊤ with rfl | hq₂top
        · rcases eq_or_ne q₁ ⊤ with rfl | hq₁top
          · exact le_rfl
          · have hqr₁ : 1 < q₁.toReal := by
              rw [← ENNReal.toReal_one]
              exact ENNReal.toReal_strict_mono hq₁top h1_lt_q₁
            simpa [ENNReal.ofReal_toReal hq₁top] using h_top_le_one_lt hqr₁
        · have hq₁top : q₁ ≠ ⊤ := ne_top_of_le_ne_top hq₂top hq
          have hqr₁ : 1 < q₁.toReal := by
            rw [← ENNReal.toReal_one]
            exact ENNReal.toReal_strict_mono hq₁top h1_lt_q₁
          simpa [ENNReal.ofReal_toReal hq₁top, ENNReal.ofReal_toReal hq₂top] using
            blockQRatioSparsity_ofReal_le_of_one_lt hz hqr₁ (ENNReal.toReal_mono hq₂top hq)

/-- Lower range bound: `1 ≤ k_q(z)` for every `z ≠ 0` and `q : ℝ≥0∞`. -/
theorem one_le_blockQRatioSparsity {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0)
    (q : ℝ≥0∞) :
    1 ≤ blockQRatioSparsity z q := by
  have htop_pos : 0 < blockLpNorm z ⊤ := (blockLpNorm_pos_iff (by simp) z).mpr hz
  have h1_le_top : 1 ≤ blockQRatioSparsity z ⊤ := by
    rw [blockQRatioSparsity_top, le_div_iff₀ htop_pos, one_mul]
    exact blockLpNorm_le_of_exponent_le zero_lt_one le_top z
  exact h1_le_top.trans (blockQRatioSparsity_anti hz le_top)

/-- Upper range bound: `k_q(z) ≤ ‖z‖_{2,0}` for every `z ≠ 0` and `q : ℝ≥0∞`. -/
theorem blockQRatioSparsity_le_blockL0Norm {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0)
    (q : ℝ≥0∞) :
    blockQRatioSparsity z q ≤ blockL0Norm z := by
  simpa using blockQRatioSparsity_anti hz bot_le

/-- Ambient block-count bound: `k_q(z) ≤ Fintype.card α` for every `z ≠ 0` and `q : ℝ≥0∞`. -/
theorem blockQRatioSparsity_le_card {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0)
    (q : ℝ≥0∞) :
    blockQRatioSparsity z q ≤ Fintype.card α :=
  (blockQRatioSparsity_le_blockL0Norm hz q).trans (Nat.cast_le.mpr (blockL0Norm_le_card z))

end QRatioSparsity

end EuclideanSpace

/-! ### $q$-Ratio Block Constrained Minimal Singular Value (BCMSV) -/

section BCMSV

open EuclideanSpace

/-- The $q$-ratio block constrained minimal singular value (BCMSV) `β_{q,s}(A)` of a real matrix
`A : Matrix m (Σ j : α, ι j) ℝ`:
`inf { ‖A z‖₂ / ‖z‖_{2,q} | z ≠ 0 ∧ k_q(z) ≤ s }`. -/
noncomputable def Matrix.bcmsv {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞) (s : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Σ j : α, ι j),
    z ≠ 0 ∧ blockQRatioSparsity z q ≤ s ∧
      r = ‖(WithLp.toLp 2 (Matrix.mulVec A z.ofLp) : EuclideanSpace ℝ m)‖ / blockLpNorm z q}

/-- Definitional equation for `Matrix.bcmsv`. -/
theorem Matrix.bcmsv_def {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞) (s : ℝ) :
    Matrix.bcmsv A q s =
      sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Σ j : α, ι j),
        z ≠ 0 ∧ blockQRatioSparsity z q ≤ s ∧
          r = ‖(WithLp.toLp 2 (Matrix.mulVec A z.ofLp) : EuclideanSpace ℝ m)‖ / blockLpNorm z q} :=
  rfl

/-- Nonnegativity of `Matrix.bcmsv A q s`. -/
theorem Matrix.bcmsv_nonneg {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞) (s : ℝ) :
    0 ≤ Matrix.bcmsv A q s :=
  Real.sInf_nonneg fun _ ⟨z, _, _, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) (blockLpNorm_nonneg z q)

/-- Cone lower bound for `Matrix.bcmsv`: for every `1 < q` and every `z ≠ 0` with
`k_q(z) ≤ s`, `β_{q,s}(A) * ‖z‖_{2,q} ≤ ‖A z‖₂`. -/
theorem Matrix.bcmsv_mul_blockLpNorm_le {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    {q : ℝ≥0∞} (hq : 1 < q) (A : Matrix m (Σ j : α, ι j) ℝ) {s : ℝ}
    {z : EuclideanSpace ℝ (Σ j : α, ι j)} (hz : z ≠ 0)
    (hsupp : blockQRatioSparsity z q ≤ s) :
    Matrix.bcmsv A q s * blockLpNorm z q ≤ ‖Matrix.toEuclideanLin A z‖ := by
  have hnorm_pos : 0 < blockLpNorm z q := (blockLpNorm_pos_iff (zero_lt_one.trans hq) z).mpr hz
  have hbdd : BddBelow {r : ℝ | ∃ w : EuclideanSpace ℝ (Σ j : α, ι j),
      w ≠ 0 ∧ blockQRatioSparsity w q ≤ s ∧
        r = ‖(WithLp.toLp 2 (Matrix.mulVec A w.ofLp) : EuclideanSpace ℝ m)‖ / blockLpNorm w q} :=
    ⟨0, fun _ ⟨w, _, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (blockLpNorm_nonneg w q)⟩
  have hle : Matrix.bcmsv A q s ≤ ‖Matrix.toEuclideanLin A z‖ / blockLpNorm z q :=
    csInf_le hbdd ⟨z, hz, hsupp, rfl⟩
  exact (le_div_iff₀ hnorm_pos).mp hle

private lemma unitBasis_blockNorms {α : Type*} {ι : α → Type*}
    [DecidableEq α] [∀ j, DecidableEq (ι j)] [Fintype α] [∀ j, Fintype (ι j)]
    (p₀ : Σ j : α, ι j) {q : ℝ≥0∞} (hq : 0 < q) :
    let e : EuclideanSpace ℝ (Σ j : α, ι j) := WithLp.toLp 2 (Pi.single p₀ 1)
    e ≠ 0 ∧ ‖e‖ = 1 ∧ blockLpNorm e q = 1 := by
  intro e
  have he_ne : e ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Σ j : α, ι j) ↦ x.ofLp p₀) h
    simp [e] at this
  have he_norm : ‖e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp [e, Pi.single_apply]
  have hslice_eq : blockSlice e p₀.1 = WithLp.toLp 2 (Pi.single p₀.2 (1 : ℝ)) := by
    ext i
    by_cases hi : i = p₀.2
    · subst hi; simp [e]
    · have hne : (⟨p₀.1, i⟩ : Σ k : α, ι k) ≠ p₀ :=
        fun h ↦ hi (eq_of_heq (Sigma.ext_iff.mp h).2)
      simp [e, hi, hne]
  have hslice_ne : ∀ j ≠ p₀.1, blockSlice e j = 0 := fun j hj ↦ by
    ext i
    have hne : (⟨j, i⟩ : Σ k : α, ι k) ≠ p₀ := fun h ↦ hj (congrArg Sigma.fst h)
    simp [e, hne]
  have hnorm_same : ‖blockSlice e p₀.1‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hslice_eq, EuclideanSpace.norm_sq_eq, one_pow]
    simp [Pi.single_apply]
  have he_q : blockLpNorm e q = 1 := by
    rcases eq_or_ne q ⊤ with rfl | htop
    · have : Nonempty α := ⟨p₀.1⟩
      rw [blockLpNorm_top_eq_sup']
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
        (hnorm_same.ge.trans (Finset.le_sup' (fun j : α ↦ ‖blockSlice e j‖) (Finset.mem_univ p₀.1)))
      by_cases hj : j = p₀.1
      · subst hj; exact hnorm_same.le
      · rw [hslice_ne j hj, norm_zero]; exact zero_le_one
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      rw [blockLpNorm_eq_sum hqr, Finset.sum_eq_single p₀.1]
      · simp [hnorm_same]
      · intro j _ hj; rw [hslice_ne j hj, norm_zero, Real.zero_rpow hqr.ne']
      · intro hnot; exact (hnot (Finset.mem_univ p₀.1)).elim
  exact ⟨he_ne, he_norm, he_q⟩

/-- Attainment of `Matrix.bcmsv`: whenever `1 < q`, `1 ≤ s`, and the column space is nontrivial
(`Nonempty (Σ j : α, ι j)`), the infimum defining `Matrix.bcmsv A q s` is attained at some `z ≠ 0`
with `k_q(z) ≤ s`. -/
theorem Matrix.exists_isMin_bcmsv {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    [Nonempty (Σ j : α, ι j)]
    {q : ℝ≥0∞} (hq : 1 < q) (A : Matrix m (Σ j : α, ι j) ℝ) {s : ℝ} (hs : 1 ≤ s) :
    ∃ z : EuclideanSpace ℝ (Σ j : α, ι j),
      z ≠ 0 ∧ blockQRatioSparsity z q ≤ s ∧
        Matrix.bcmsv A q s = ‖Matrix.toEuclideanLin A z‖ / blockLpNorm z q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hexp_nonneg : 0 ≤ 1 - 1 / q.toReal := (Real.one_sub_inv_pos hq).le
  let K : Set (EuclideanSpace ℝ (Σ j : α, ι j)) :=
    {z | blockLpNorm z q = 1 ∧ blockLpNorm z 1 ≤ s ^ (1 - 1 / q.toReal)}
  have hK_closed : IsClosed K :=
    (isClosed_eq (continuous_blockLpNorm hq.le) continuous_const).inter
      (isClosed_le (continuous_blockLpNorm le_rfl) continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 1 (s ^ (1 - 1 / q.toReal)), fun z ⟨hzq, hz1⟩ ↦ ?_⟩
    rw [← blockLpNorm_two_eq_norm z]
    rcases le_total q 2 with hq2 | _
    · exact (blockLpNorm_le_of_exponent_le hq0 hq2 z).trans (hzq.le.trans (le_max_left _ _))
    · exact (blockLpNorm_le_of_exponent_le zero_lt_one one_le_two z).trans
        (hz1.trans (le_max_right _ _))
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨p₀⟩ := ‹Nonempty (Σ j : α, ι j)›
  obtain ⟨_, _, he_q⟩ := unitBasis_blockNorms p₀ hq0
  obtain ⟨_, _, he_1⟩ := unitBasis_blockNorms p₀ zero_lt_one
  let e : EuclideanSpace ℝ (Σ j : α, ι j) := WithLp.toLp 2 (Pi.single p₀ 1)
  have he_mem : e ∈ K := ⟨he_q, by rw [he_1]; exact Real.one_le_rpow hs hexp_nonneg⟩
  have hf_cont : Continuous (fun z : EuclideanSpace ℝ (Σ j : α, ι j) ↦
      ‖Matrix.toEuclideanLin A z‖) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A)).norm
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_compact.exists_isMinOn ⟨e, he_mem⟩ hf_cont.continuousOn
  have hz₀_ne : z₀ ≠ 0 := by rintro rfl; have := hz₀_mem.1; simp at this
  have hz₀_supp : blockQRatioSparsity z₀ q ≤ s := by
    rw [blockQRatioSparsity_le_iff hq hz₀_ne (zero_le_one.trans hs), hz₀_mem.1, mul_one]
    exact hz₀_mem.2
  have hS_ne : {r : ℝ | ∃ w : EuclideanSpace ℝ (Σ j : α, ι j),
      w ≠ 0 ∧ blockQRatioSparsity w q ≤ s ∧
        r = ‖(WithLp.toLp 2 (Matrix.mulVec A w.ofLp) : EuclideanSpace ℝ m)‖ /
          blockLpNorm w q}.Nonempty :=
    ⟨‖Matrix.toEuclideanLin A z₀‖ / blockLpNorm z₀ q, z₀, hz₀_ne, hz₀_supp, rfl⟩
  refine ⟨z₀, hz₀_ne, hz₀_supp, le_antisymm ?_ (le_csInf hS_ne ?_)⟩
  · have hbdd : BddBelow {r : ℝ | ∃ w : EuclideanSpace ℝ (Σ j : α, ι j),
        w ≠ 0 ∧ blockQRatioSparsity w q ≤ s ∧
          r = ‖(WithLp.toLp 2 (Matrix.mulVec A w.ofLp) : EuclideanSpace ℝ m)‖ /
            blockLpNorm w q} :=
      ⟨0, fun _ ⟨w, _, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (blockLpNorm_nonneg w q)⟩
    exact csInf_le hbdd ⟨z₀, hz₀_ne, hz₀_supp, rfl⟩
  · rintro r ⟨w, hw_ne, hw_supp, rfl⟩
    rw [hz₀_mem.1, div_one]
    have hw_pos : 0 < blockLpNorm w q := (blockLpNorm_pos_iff hq0 w).mpr hw_ne
    let c : ℝ := (blockLpNorm w q)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hw_pos
    have hu_q : blockLpNorm (c • w) q = 1 := by
      rw [blockLpNorm_smul hq0, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hu_1 : blockLpNorm (c • w) 1 ≤ s ^ (1 - 1 / q.toReal) := by
      rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg hc_pos.le,
        blockLpNorm_one_eq_blockQRatioSparsity_rpow_mul hq w,
        mul_comm (blockQRatioSparsity w q ^ _), ← mul_assoc]
      simp only [c, inv_mul_cancel₀ hw_pos.ne', one_mul]
      exact Real.rpow_le_rpow (blockQRatioSparsity_nonneg w q) hw_supp hexp_nonneg
    have hu_min : ‖Matrix.toEuclideanLin A z₀‖ ≤ ‖Matrix.toEuclideanLin A (c • w)‖ :=
      hz₀_min ⟨hu_q, hu_1⟩
    rwa [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_eq_div] at hu_min

/-- Operator-norm upper bound: whenever `1 < q`, `1 ≤ s`, and `Nonempty (Σ j : α, ι j)`,
`β_{q,s}(A) ≤ ‖A‖`. -/
theorem Matrix.bcmsv_le_opNorm {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    [Nonempty (Σ j : α, ι j)]
    {q : ℝ≥0∞} (hq : 1 < q) (A : Matrix m (Σ j : α, ι j) ℝ) {s : ℝ} (hs : 1 ≤ s) :
    Matrix.bcmsv A q s ≤ ‖A‖ := by
  obtain ⟨p₀⟩ := ‹Nonempty (Σ j : α, ι j)›
  obtain ⟨he_ne, he_norm, he_q⟩ := unitBasis_blockNorms p₀ (zero_lt_one.trans hq)
  obtain ⟨_, _, he_1⟩ := unitBasis_blockNorms p₀ zero_lt_one
  let e : EuclideanSpace ℝ (Σ j : α, ι j) := WithLp.toLp 2 (Pi.single p₀ 1)
  have he_supp : blockQRatioSparsity e q ≤ s := by
    rw [blockQRatioSparsity_le_iff hq he_ne (zero_le_one.trans hs), he_q, he_1, mul_one]
    exact Real.one_le_rpow hs (Real.one_sub_inv_pos hq).le
  have hcone := Matrix.bcmsv_mul_blockLpNorm_le hq A he_ne he_supp
  rw [he_q, mul_one] at hcone
  have hop : ‖Matrix.toEuclideanLin A e‖ ≤ ‖A‖ * ‖e‖ := by
    simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec A e
  rw [he_norm, mul_one] at hop
  exact hcone.trans hop

/-- Uniform product-block $q$-ratio BCMSV for `A : Matrix m (α × d) ℝ`. -/
noncomputable def Matrix.prodBcmsv {m α d : Type*}
    [Fintype m] [Fintype α] [Fintype d]
    (A : Matrix m (α × d) ℝ) (q : ℝ≥0∞) (s : ℝ) : ℝ :=
  Matrix.bcmsv (A.reindex (Equiv.refl m) (Equiv.sigmaEquivProd α d).symm) q s

/-- Definitional equation for `Matrix.prodBcmsv`. -/
theorem Matrix.prodBcmsv_def {m α d : Type*}
    [Fintype m] [Fintype α] [Fintype d]
    (A : Matrix m (α × d) ℝ) (q : ℝ≥0∞) (s : ℝ) :
    Matrix.prodBcmsv A q s =
      Matrix.bcmsv (A.reindex (Equiv.refl m) (Equiv.sigmaEquivProd α d).symm) q s :=
  rfl

/-- Nonnegativity of `Matrix.prodBcmsv A q s`. -/
theorem Matrix.prodBcmsv_nonneg {m α d : Type*}
    [Fintype m] [Fintype α] [Fintype d]
    (A : Matrix m (α × d) ℝ) (q : ℝ≥0∞) (s : ℝ) :
    0 ≤ Matrix.prodBcmsv A q s :=
  Matrix.bcmsv_nonneg _ q s

end BCMSV

/-! ### Best Block $k$-Sparse Approximation -/

namespace EuclideanSpace

section BestApprox

variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]

/-- Predicate characterizing a best block `k`-sparse approximation `u` of `x` in `‖·‖_{2,1}`:
`‖u‖_{2,0} ≤ k` and `‖x - u‖_{2,1} ≤ ‖x - v‖_{2,1}` for every `v` with `‖v‖_{2,0} ≤ k`. -/
def IsBestBlockSparseApprox (x u : EuclideanSpace ℝ (Σ j : α, ι j)) (k : ℕ) : Prop :=
  blockL0Norm u ≤ k ∧
    ∀ v : EuclideanSpace ℝ (Σ j : α, ι j),
      blockL0Norm v ≤ k → blockLpNorm (x - u) 1 ≤ blockLpNorm (x - v) 1

/-- Equivalence unfolding `EuclideanSpace.IsBestBlockSparseApprox`. -/
theorem isBestBlockSparseApprox_iff (x u : EuclideanSpace ℝ (Σ j : α, ι j)) (k : ℕ) :
    IsBestBlockSparseApprox x u k ↔
      blockL0Norm u ≤ k ∧
        ∀ v : EuclideanSpace ℝ (Σ j : α, ι j),
          blockL0Norm v ≤ k → blockLpNorm (x - u) 1 ≤ blockLpNorm (x - v) 1 :=
  Iff.rfl

private lemma blockLpNorm_restrict_compl_le_sub [DecidableEq α]
    (x v : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockLpNorm (blockRestrict (blockSupport v)ᶜ x) 1 ≤ blockLpNorm (x - v) 1 := by
  rw [blockLpNorm_one_eq_sum, blockLpNorm_one_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [blockSlice_blockRestrict, blockSlice_sub]
  split_ifs with hj
  · rw [Finset.mem_compl, mem_blockSupport_iff, not_not] at hj
    rw [hj, sub_zero]
  · simp

/-- Existence of a best block `k`-sparse approximation for every `x` and `k : ℕ`. -/
theorem exists_isBestBlockSparseApprox (x : EuclideanSpace ℝ (Σ j : α, ι j)) (k : ℕ) :
    ∃ u : EuclideanSpace ℝ (Σ j : α, ι j), IsBestBlockSparseApprox x u k := by
  classical
  let ℱ : Finset (Finset α) := (Finset.univ : Finset α).powerset.filter (·.card ≤ k)
  have hℱ_ne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), Nat.zero_le k⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ :=
    Finset.exists_min_image ℱ (fun S ↦ blockLpNorm (blockRestrict Sᶜ x) 1) hℱ_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hS₀_mem
  refine ⟨blockRestrict S₀ x, (blockL0Norm_blockRestrict_le S₀ x).trans hS₀_mem.2, fun v hv ↦ ?_⟩
  have hv_mem : blockSupport v ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hv⟩
  rw [sub_eq_of_eq_add' (blockRestrict_add_compl S₀ x).symm]
  exact (hS₀_min (blockSupport v) hv_mem).trans (blockLpNorm_restrict_compl_le_sub x v)

/-- Choice of a best block `k`-sparse approximation of `x` in `‖·‖_{2,1}`. -/
noncomputable def bestBlockSparseApprox (x : EuclideanSpace ℝ (Σ j : α, ι j)) (k : ℕ) :
    EuclideanSpace ℝ (Σ j : α, ι j) :=
  Classical.choose (exists_isBestBlockSparseApprox x k)

/-- Definitional equation for `EuclideanSpace.bestBlockSparseApprox`. -/
theorem bestBlockSparseApprox_def (x : EuclideanSpace ℝ (Σ j : α, ι j)) (k : ℕ) :
    bestBlockSparseApprox x k = Classical.choose (exists_isBestBlockSparseApprox x k) := rfl

/-- Specification of `EuclideanSpace.bestBlockSparseApprox`. -/
theorem isBestBlockSparseApprox_bestBlockSparseApprox
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) (k : ℕ) :
    IsBestBlockSparseApprox x (bestBlockSparseApprox x k) k :=
  Classical.choose_spec (exists_isBestBlockSparseApprox x k)

/-- For any best block `k`-sparse approximation `u` of `x`, there exists `S : Finset α` with
`S.card ≤ k` such that `‖x_{Sᶜ}‖_{2,1} = ‖x - u‖_{2,1}`. -/
theorem exists_finset_card_le_blockRestrict_compl_eq [DecidableEq α]
    {x u : EuclideanSpace ℝ (Σ j : α, ι j)} {k : ℕ}
    (hu : IsBestBlockSparseApprox x u k) :
    ∃ S : Finset α, S.card ≤ k ∧
      blockLpNorm (blockRestrict Sᶜ x) 1 = blockLpNorm (x - u) 1 := by
  refine ⟨blockSupport u, hu.1, le_antisymm (blockLpNorm_restrict_compl_le_sub x u) ?_⟩
  rw [← sub_eq_of_eq_add' (blockRestrict_add_compl (blockSupport u) x).symm]
  exact hu.2 (blockRestrict (blockSupport u) x)
    ((blockL0Norm_blockRestrict_le (blockSupport u) x).trans hu.1)

/-- If `x` is already block `k`-sparse (`‖x‖_{2,0} ≤ k`), then any best block `k`-sparse
approximation `u` satisfies `‖x - u‖_{2,1} = 0`. -/
theorem blockLpNorm_sub_eq_zero_of_isBestBlockSparseApprox
    {x u : EuclideanSpace ℝ (Σ j : α, ι j)} {k : ℕ}
    (hx : blockL0Norm x ≤ k) (hu : IsBestBlockSparseApprox x u k) :
    blockLpNorm (x - u) 1 = 0 := by
  have hle : blockLpNorm (x - u) 1 ≤ blockLpNorm (x - x) 1 := hu.2 x hx
  rw [sub_self, blockLpNorm_zero] at hle
  exact le_antisymm hle (blockLpNorm_nonneg _ 1)

end BestApprox

end EuclideanSpace

/-! ### Underdetermined Compressed-Sensing BCMSV Witness -/

section Witness

open EuclideanSpace

/-- Explicit underdetermined compressed-sensing matrix
`A : Matrix (Fin K) (Σ _ : Fin (K + 1), Fin 1) ℝ` with `K` measurements and `K + 1` scalar blocks
(`A = [I_K | c · 1_K]`). -/
def Matrix.underdeterminedBlockMatrix (K : ℕ) (c : ℝ) :
    Matrix (Fin K) (Σ _ : Fin (K + 1), Fin 1) ℝ :=
  Matrix.of fun i p ↦
    if h : p.1.val < K then
      if (⟨p.1.val, h⟩ : Fin K) = i then 1 else 0
    else c

/-- Definitional equation for `Matrix.underdeterminedBlockMatrix`. -/
theorem Matrix.underdeterminedBlockMatrix_def (K : ℕ) (c : ℝ) :
    Matrix.underdeterminedBlockMatrix K c =
      Matrix.of fun i p ↦
        if h : p.1.val < K then
          if (⟨p.1.val, h⟩ : Fin K) = i then 1 else 0
        else c :=
  rfl

@[simp, grind =]
theorem Matrix.underdeterminedBlockMatrix_apply (K : ℕ) (c : ℝ)
    (i : Fin K) (p : Σ _ : Fin (K + 1), Fin 1) :
    Matrix.underdeterminedBlockMatrix K c i p =
      if h : p.1.val < K then
        if (⟨p.1.val, h⟩ : Fin K) = i then 1 else 0
      else c :=
  rfl

/-- Action of `Matrix.underdeterminedBlockMatrix K c` on a vector `z` at row `i : Fin K`:
`(A z)_i = z_{i,0} + c * z_{K,0}`. -/
theorem Matrix.underdeterminedBlockMatrix_mulVec_apply (K : ℕ) (c : ℝ)
    (z : EuclideanSpace ℝ (Σ _ : Fin (K + 1), Fin 1)) (i : Fin K) :
    (Matrix.toEuclideanLin (Matrix.underdeterminedBlockMatrix K c) z).ofLp i =
      z.ofLp ⟨Fin.castSucc i, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩ := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [Fin.sum_univ_castSucc]
  have hsum : (∑ x : Fin K, Matrix.underdeterminedBlockMatrix K c i ⟨x.castSucc, 0⟩ *
      z.ofLp ⟨x.castSucc, 0⟩) = z.ofLp ⟨i.castSucc, 0⟩ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      have hne : (⟨x.val, x.isLt⟩ : Fin K) ≠ i := fun h ↦ hx (Fin.ext (congrArg Fin.val h))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hsum]
  simp

/-- Lower bound `1 / 6 ≤ Matrix.bcmsv A 2 s` for the underdetermined `K × (K + 1)` matrix
`A = [I_K | c · 1_K]` when `K * c ^ 2 = 1` and `1 ≤ s ≤ K / 9`. -/
theorem Matrix.one_sixth_le_bcmsv_underdeterminedBlockMatrix {K : ℕ} {c : ℝ}
    (hK : 0 < K) (hc : 0 ≤ c) (hKc : (K : ℝ) * c ^ 2 = 1)
    {s : ℝ} (hs1 : 1 ≤ s) (hs : s ≤ (K : ℝ) / 9) :
    (1 / 6 : ℝ) ≤ Matrix.bcmsv (Matrix.underdeterminedBlockMatrix K c) 2 s := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  let A := Matrix.underdeterminedBlockMatrix K c
  have h_lower : ∀ z : EuclideanSpace ℝ (Σ _ : Fin (K + 1), Fin 1),
      z ≠ 0 → blockQRatioSparsity z 2 ≤ s →
        (1 / 6 : ℝ) ≤ ‖Matrix.toEuclideanLin A z‖ / blockLpNorm z 2 := by
    intro z hz hsupp
    have hz2_pos : 0 < blockLpNorm z 2 := (blockLpNorm_pos_iff (by simp) z).mpr hz
    rw [le_div_iff₀ hz2_pos, blockLpNorm_two_eq_norm]
    have hKc_val : (K : ℝ) * c = Real.sqrt K := by
      rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg K) hc)]
      congr 1
      calc ((K : ℝ) * c) ^ 2 = (K : ℝ) * ((K : ℝ) * c ^ 2) := by ring
        _ = (K : ℝ) * 1 := by rw [hKc]
        _ = (K : ℝ) := mul_one _
    have hnorm_split : ‖z‖ ^ 2 =
        (∑ i : Fin K, z.ofLp ⟨i.castSucc, 0⟩ ^ 2) + z.ofLp ⟨Fin.last K, 0⟩ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, Fin.sum_univ_castSucc]
    have hAz_sq : ‖Matrix.toEuclideanLin A z‖ ^ 2 =
        ∑ i : Fin K, (z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.underdeterminedBlockMatrix_mulVec_apply, Real.norm_eq_abs, sq_abs]
    have h_quad : ‖z‖ ^ 2 ≤
        2 * ‖Matrix.toEuclideanLin A z‖ ^ 2 + 3 * z.ofLp ⟨Fin.last K, 0⟩ ^ 2 := by
      rw [hnorm_split, hAz_sq]
      have hpt : ∀ i : Fin K, z.ofLp ⟨i.castSucc, 0⟩ ^ 2 ≤
          2 * (z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2 +
            2 * (c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2 := fun i ↦ by
        nlinarith [sq_nonneg (z.ofLp ⟨i.castSucc, 0⟩ + 2 * c * z.ofLp ⟨Fin.last K, 0⟩)]
      calc (∑ i : Fin K, z.ofLp ⟨i.castSucc, 0⟩ ^ 2) + z.ofLp ⟨Fin.last K, 0⟩ ^ 2
          ≤ (∑ i : Fin K, (2 * (z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2 +
              2 * (c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2)) + z.ofLp ⟨Fin.last K, 0⟩ ^ 2 := by
            gcongr with i; exact hpt i
        _ = 2 * (∑ i : Fin K, (z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2) +
              (2 * ((K : ℝ) * c ^ 2) + 1) * z.ofLp ⟨Fin.last K, 0⟩ ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ = 2 * (∑ i : Fin K, (z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩) ^ 2) +
              3 * z.ofLp ⟨Fin.last K, 0⟩ ^ 2 := by rw [hKc]; ring
    by_cases hlast : |z.ofLp ⟨Fin.last K, 0⟩| ≤ (1 / 2 : ℝ) * ‖z‖
    · have hlast_sq : z.ofLp ⟨Fin.last K, 0⟩ ^ 2 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
        rw [← sq_abs (z.ofLp ⟨Fin.last K, 0⟩)]
        nlinarith [abs_nonneg (z.ofLp ⟨Fin.last K, 0⟩), norm_nonneg z]
      have hsq_le : (1 / 8 : ℝ) * ‖z‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A z‖ ^ 2 := by linarith
      have hroot := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg _)] at hroot
      have hconst : (1 / 6 : ℝ) ≤ Real.sqrt (1 / 8) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact (mul_le_mul_of_nonneg_right hconst (norm_nonneg z)).trans hroot
    · push Not at hlast
      have hz1_le : blockLpNorm z 1 ≤ Real.sqrt s * ‖z‖ := by
        have hiff := (blockQRatioSparsity_le_iff (q := 2) (by norm_num) hz hs0).mp hsupp
        rw [ENNReal.toReal_ofNat, blockLpNorm_two_eq_norm] at hiff
        have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rwa [hexp, ← Real.sqrt_eq_rpow] at hiff
      have hsum_Az :
          (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩|) ≤
            Real.sqrt K * ‖Matrix.toEuclideanLin A z‖ := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ |z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩|)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs, ← hAz_sq, Real.sqrt_sq (norm_nonneg _)] using hcs
      have hsum_z1 : (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩|) ≤ blockLpNorm z 1 := by
        have hslice_norm : ∀ j : Fin (K + 1), ‖blockSlice z j‖ = |z.ofLp ⟨j, 0⟩| := fun j ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, sq_abs]; simp
        calc (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩|)
            ≤ (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩|) + |z.ofLp ⟨Fin.last K, 0⟩| :=
              le_add_of_nonneg_right (abs_nonneg _)
          _ = ∑ j : Fin (K + 1), ‖blockSlice z j‖ := by
              simp_rw [hslice_norm, Fin.sum_univ_castSucc]
          _ = blockLpNorm z 1 := (blockLpNorm_one_eq_sum z).symm
      have htri : (K : ℝ) * (c * |z.ofLp ⟨Fin.last K, 0⟩|) ≤
          (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩|) +
            (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩|) := by
        calc (K : ℝ) * (c * |z.ofLp ⟨Fin.last K, 0⟩|)
            = ∑ _ : Fin K, |c * z.ofLp ⟨Fin.last K, 0⟩| := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                abs_mul, abs_of_nonneg hc]
          _ ≤ ∑ i : Fin K, (|z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩| +
                |z.ofLp ⟨i.castSucc, 0⟩|) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h := abs_sub (z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩)
                (z.ofLp ⟨i.castSucc, 0⟩)
              simpa only [add_sub_cancel_left] using h
          _ = (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩|) +
                (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩|) := Finset.sum_add_distrib
      have hK_pos : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
      have hs_le_K : Real.sqrt s ≤ (1 / 3 : ℝ) * Real.sqrt K := by
        have hsqrt9 : Real.sqrt 9 = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc Real.sqrt s ≤ Real.sqrt ((1 / 9 : ℝ) * K) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt (1 / 9) * Real.sqrt K := Real.sqrt_mul (by norm_num) _
          _ = (1 / 3 : ℝ) * Real.sqrt K := by rw [one_div, Real.sqrt_inv, hsqrt9, one_div]
      have h_lin : (1 / 6 : ℝ) * Real.sqrt K * ‖z‖ ≤
          Real.sqrt K * ‖Matrix.toEuclideanLin A z‖ := by
        calc (1 / 6 : ℝ) * Real.sqrt K * ‖z‖
            = Real.sqrt K * ((1 / 2 : ℝ) * ‖z‖) - (1 / 3 : ℝ) * Real.sqrt K * ‖z‖ := by ring
          _ ≤ Real.sqrt K * |z.ofLp ⟨Fin.last K, 0⟩| - Real.sqrt s * ‖z‖ :=
              sub_le_sub (mul_le_mul_of_nonneg_left hlast.le hK_pos.le)
                (mul_le_mul_of_nonneg_right hs_le_K (norm_nonneg z))
          _ = (K : ℝ) * (c * |z.ofLp ⟨Fin.last K, 0⟩|) - Real.sqrt s * ‖z‖ := by
              rw [← mul_assoc, hKc_val]
          _ ≤ ((∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩ + c * z.ofLp ⟨Fin.last K, 0⟩|) +
                (∑ i : Fin K, |z.ofLp ⟨i.castSucc, 0⟩|)) - blockLpNorm z 1 :=
              sub_le_sub htri hz1_le
          _ ≤ (Real.sqrt K * ‖Matrix.toEuclideanLin A z‖ + blockLpNorm z 1) -
                blockLpNorm z 1 :=
              sub_le_sub_right (add_le_add hsum_Az hsum_z1) _
          _ = Real.sqrt K * ‖Matrix.toEuclideanLin A z‖ := add_sub_cancel_right _ _
      exact le_of_mul_le_mul_left (by linarith) hK_pos
  let p₀ : Σ _ : Fin (K + 1), Fin 1 := ⟨0, 0⟩
  obtain ⟨he_ne, _, he_2⟩ := unitBasis_blockNorms p₀ (q := 2) (by norm_num)
  obtain ⟨_, _, he_1⟩ := unitBasis_blockNorms p₀ (q := 1) zero_lt_one
  let e : EuclideanSpace ℝ (Σ _ : Fin (K + 1), Fin 1) := WithLp.toLp 2 (Pi.single p₀ 1)
  have he_supp : blockQRatioSparsity e 2 ≤ s := by
    rw [blockQRatioSparsity_le_iff (q := 2) (by norm_num) he_ne hs0, he_2, he_1, mul_one]
    exact Real.one_le_rpow hs1 (by norm_num)
  have hS_ne : {r : ℝ | ∃ z : EuclideanSpace ℝ (Σ _ : Fin (K + 1), Fin 1),
      z ≠ 0 ∧ blockQRatioSparsity z 2 ≤ s ∧
        r = ‖(WithLp.toLp 2 (Matrix.mulVec A z.ofLp) : EuclideanSpace ℝ (Fin K))‖ /
          blockLpNorm z 2}.Nonempty :=
    ⟨‖Matrix.toEuclideanLin A e‖ / blockLpNorm e 2, e, he_ne, he_supp, rfl⟩
  exact le_csInf hS_ne fun _ ⟨z, hz, hsupp, hr⟩ ↦ hr ▸ h_lower z hz hsupp

/-- Positivity of `Matrix.bcmsv` for the underdetermined `K × (K + 1)` matrix
`A = [I_K | c · 1_K]` when `K * c ^ 2 = 1` and `1 ≤ s ≤ K / 9`. -/
theorem Matrix.bcmsv_underdeterminedBlockMatrix_pos {K : ℕ} {c : ℝ}
    (hK : 0 < K) (hc : 0 ≤ c) (hKc : (K : ℝ) * c ^ 2 = 1)
    {s : ℝ} (hs1 : 1 ≤ s) (hs : s ≤ (K : ℝ) / 9) :
    0 < Matrix.bcmsv (Matrix.underdeterminedBlockMatrix K c) 2 s :=
  lt_of_lt_of_le (by norm_num)
    (Matrix.one_sixth_le_bcmsv_underdeterminedBlockMatrix hK hc hKc hs1 hs)

end Witness
