/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.GammaSpace

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# $\beta$-Duality and Absolute-Type Characterization of `GammaSpace` ($\Gamma_p$)

This module establishes the $\beta$-dual (associate space) and the exact characterization of when
`GammaSpace 𝕜 p γ q hγ hq` is of absolute type (`1 ≤ p < ∞`) over `[RCLike 𝕜]`:

* **$\beta$-dual characterization (`1 < p < ∞`)**: Abel-summation matrix `gammaBetaMatrix`,
  matrix-class equivalence `b ∈ Γ_p^β ↔ gammaBetaMatrix 𝕜 p.toReal γ q b ∈ (ℓ^p, c)`, and the
  exact row $\ell^r$-norm boundedness criterion (`1 / p + 1 / r = 1`) preserving the `1 / q_k`
  weights.
* **Absolute vs. non-absolute type (`1 ≤ p < ∞`)**: `∀ a ∈ Γ_p, |a| ∈ Γ_p` holds iff the ratio
  convolution matrix `gammaRatioMatrix 𝕜 p.toReal γ` maps `ℓ^p` into `ℓ^p`. This yields
  non-absolute type whenever `¬ Summable γ` or `Summable γ` with `γ_n ≥ c / (n + 1)^p` (`c > 0`,
  covering `CesaroSpace` $X_p$ and `FKPSpace` $W_p$), alongside absolute type for the positive
  geometric weight `γ_n = 2^{-(n+1)}` (`twoPowGamma`) and arbitrary positive `q`.

## Main declarations

* `SequenceSpace.gammaBetaMatrix`, `SequenceSpace.sum_gammaBetaMatrix_abel`,
  `SequenceSpace.mem_betaDual_gammaSpace_iff_matrix`, `SequenceSpace.mem_betaDual_gammaSpace_iff`.
* `SequenceSpace.gammaRatioMatrix`, `SequenceSpace.isAbsolute_gammaSpace_iff`,
  `SequenceSpace.exists_not_abs_memGammaSeq_of_not_summable`,
  `SequenceSpace.not_isAbsolute_of_summable_of_rpow_inv_le`,
  `SequenceSpace.not_abs_cesaroSpace`, `SequenceSpace.not_abs_fkpSpace`,
  `SequenceSpace.twoPowGamma`, `SequenceSpace.memMatrixClass_gammaRatioMatrix_twoPow`,
  `SequenceSpace.isAbsolute_gammaSpace_twoPow`.

## References

* Bikram Das, Atanu Manna, *On the improvements of Hardy and Copson inequalities*,
  arXiv:2209.02612 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace SequenceSpace

/-! ### Section 1: Exact $\beta$-dual of `GammaSpace` (`1 < p < ∞`) -/

section BetaDualGamma

/-- Abel-summation matrix `H` converting `∑ k ≤ n, b k * a k` to `(H (G a))_n`:
`H_{nk} = γ_k^{-1/p} (b_k / q_k - b_{k+1} / q_{k+1})` (`k < n`),
`H_{nn} = γ_n^{-1/p} (b_n / q_n)` (`k = n`), and `0` (`k > n`). -/
noncomputable def gammaBetaMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (b : ℕ → 𝕜)
    (n k : ℕ) : 𝕜 :=
  if k < n then
    (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜))
  else if k = n then
    (((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * (b n / (q n : 𝕜))
  else 0

theorem gammaBetaMatrix_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (b : ℕ → 𝕜)
    (n k : ℕ) :
    gammaBetaMatrix 𝕜 p γ q b n k =
      if k < n then
        (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜))
      else if k = n then
        (((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * (b n / (q n : 𝕜))
      else 0 :=
  (rfl)

@[simp]
theorem gammaBetaMatrix_apply_of_lt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (b : ℕ → 𝕜)
    {n k : ℕ} (hk : k < n) :
    gammaBetaMatrix 𝕜 p γ q b n k =
      (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜)) := by
  simp [gammaBetaMatrix, hk]

@[simp]
theorem gammaBetaMatrix_diag (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (b : ℕ → 𝕜) (n : ℕ) :
    gammaBetaMatrix 𝕜 p γ q b n n = (((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * (b n / (q n : 𝕜)) := by
  simp [gammaBetaMatrix]

@[simp]
theorem gammaBetaMatrix_apply_of_gt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (b : ℕ → 𝕜)
    {n k : ℕ} (hk : n < k) : gammaBetaMatrix 𝕜 p γ q b n k = 0 := by
  simp [gammaBetaMatrix, not_lt.2 hk.le, hk.ne']

private lemma isLowerTriangularMatrix_gammaBetaMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ)
    (γ q : ℕ → ℝ) (b : ℕ → 𝕜) : IsLowerTriangularMatrix (gammaBetaMatrix 𝕜 p γ q b) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ hk ↦ gammaBetaMatrix_apply_of_gt 𝕜 p γ q b hk

/-- Exact Abel-summation partial-sum identity:
`∑ k ∈ range (n + 1), b k * a k = ∑ k ∈ range (n + 1), H_{n,k} * (G a)_k`. -/
theorem sum_gammaBetaMatrix_abel {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (b a : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), b k * a k =
      ∑ k ∈ Finset.range (n + 1),
        gammaBetaMatrix 𝕜 p γ q b n k * matrixTransform (gammaMatrix 𝕜 p γ q) a k := by
  let S : ℕ → 𝕜 := fun k ↦ ∑ i ∈ Finset.range (k + 1), (q i : 𝕜) * a i
  have hq_ne : ∀ k : ℕ, (q k : 𝕜) ≠ 0 := fun k ↦ RCLike.ofReal_ne_zero.2 (hq k).ne'
  have hgp : ∀ k : ℕ,
      (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (((γ k) ^ (1 / p) : ℝ) : 𝕜) = 1 := fun k ↦ by
    rw [← RCLike.ofReal_mul, ← Real.rpow_add (hγ k), neg_add_cancel, Real.rpow_zero,
      RCLike.ofReal_one]
  have hσ_mul : ∀ k : ℕ,
      (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * matrixTransform (gammaMatrix 𝕜 p γ q) a k = S k :=
    fun k ↦ by
      rw [matrixTransform_gammaMatrix_apply, ← mul_assoc, hgp k, one_mul]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, gammaBetaMatrix_diag]
    calc b 0 * a 0 = (b 0 / (q 0 : 𝕜)) * S 0 := by
          have hS0 : S 0 = (q 0 : 𝕜) * a 0 := Finset.sum_range_one _
          rw [hS0]; field_simp [hq_ne 0]
      _ = (((γ 0) ^ (-(1 / p)) : ℝ) : 𝕜) * (b 0 / (q 0 : 𝕜)) *
            matrixTransform (gammaMatrix 𝕜 p γ q) a 0 := by
          rw [mul_comm ((((γ 0) ^ (-(1 / p)) : ℝ) : 𝕜)), mul_assoc, hσ_mul 0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hcongr : ∑ k ∈ Finset.range m,
        gammaBetaMatrix 𝕜 p γ q b (m + 1) k * matrixTransform (gammaMatrix 𝕜 p γ q) a k =
        ∑ k ∈ Finset.range m,
          gammaBetaMatrix 𝕜 p γ q b m k * matrixTransform (gammaMatrix 𝕜 p γ q) a k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      rw [gammaBetaMatrix_apply_of_lt 𝕜 p γ q b (by omega),
        gammaBetaMatrix_apply_of_lt 𝕜 p γ q b hkm]
    rw [hcongr, gammaBetaMatrix_diag 𝕜 p γ q b m,
      gammaBetaMatrix_apply_of_lt 𝕜 p γ q b (Nat.lt_succ_self m),
      gammaBetaMatrix_diag 𝕜 p γ q b (m + 1)]
    have hm1 : (((γ m) ^ (-(1 / p)) : ℝ) : 𝕜) *
        (b m / (q m : 𝕜) - b (m + 1) / (q (m + 1) : 𝕜)) *
        matrixTransform (gammaMatrix 𝕜 p γ q) a m =
        (b m / (q m : 𝕜) - b (m + 1) / (q (m + 1) : 𝕜)) * S m := by
      rw [mul_comm ((((γ m) ^ (-(1 / p)) : ℝ) : 𝕜)), mul_assoc, hσ_mul m]
    have hm2 : (((γ m) ^ (-(1 / p)) : ℝ) : 𝕜) * (b m / (q m : 𝕜)) *
        matrixTransform (gammaMatrix 𝕜 p γ q) a m = (b m / (q m : 𝕜)) * S m := by
      rw [mul_comm ((((γ m) ^ (-(1 / p)) : ℝ) : 𝕜)), mul_assoc, hσ_mul m]
    have hm3 : (((γ (m + 1)) ^ (-(1 / p)) : ℝ) : 𝕜) * (b (m + 1) / (q (m + 1) : 𝕜)) *
        matrixTransform (gammaMatrix 𝕜 p γ q) a (m + 1) =
        (b (m + 1) / (q (m + 1) : 𝕜)) * S (m + 1) := by
      rw [mul_comm ((((γ (m + 1)) ^ (-(1 / p)) : ℝ) : 𝕜)), mul_assoc, hσ_mul (m + 1)]
    have hS : S (m + 1) = S m + (q (m + 1) : 𝕜) * a (m + 1) := by
      dsimp [S]; rw [Finset.sum_range_succ]
    rw [hm1, hm2, hm3, hS]
    calc (∑ x ∈ Finset.range m,
              gammaBetaMatrix 𝕜 p γ q b m x * matrixTransform (gammaMatrix 𝕜 p γ q) a x +
            b m / (q m : 𝕜) * S m) + b (m + 1) * a (m + 1)
        = (∑ x ∈ Finset.range m,
              gammaBetaMatrix 𝕜 p γ q b m x * matrixTransform (gammaMatrix 𝕜 p γ q) a x +
            (b m / (q m : 𝕜) - b (m + 1) / (q (m + 1) : 𝕜)) * S m) +
          b (m + 1) / (q (m + 1) : 𝕜) * (S m + (q (m + 1) : 𝕜) * a (m + 1)) := by
            rw [mul_add, ← mul_assoc (b (m + 1) / (q (m + 1) : 𝕜)),
              div_mul_cancel₀ _ (hq_ne (m + 1))]
            ring

private lemma memCSSeq_mul_iff_matrixTransform_gammaBetaMatrix {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ) {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (b a : ℕ → 𝕜) :
    MemCSSeq (fun k ↦ b k * a k) ↔
      MemConvergentSeq (matrixTransform (gammaBetaMatrix 𝕜 p γ q b)
        (matrixTransform (gammaMatrix 𝕜 p γ q) a)) := by
  have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), b k * a k) =
      matrixTransform (gammaBetaMatrix 𝕜 p γ q b) (matrixTransform (gammaMatrix 𝕜 p γ q) a) := by
    ext n
    rw [(isLowerTriangularMatrix_gammaBetaMatrix 𝕜 p γ q b).matrixTransform_apply]
    exact sum_gammaBetaMatrix_abel p hγ hq b a n
  rw [memCSSeq_def, memConvergentSeq_def, heq]

/-- **Matrix-class characterization of the $\beta$-dual of `GammaSpace` (`1 ≤ p < ∞`)**:
`b ∈ Γ_p^β ↔ gammaBetaMatrix 𝕜 p.toReal γ q b ∈ (ℓ_p, c)`. -/
theorem mem_betaDual_gammaSpace_iff_matrix {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (b : ℕ → 𝕜) :
    b ∈ betaDual (Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq)) ↔
      MemMatrixClass (gammaBetaMatrix 𝕜 p.toReal γ q b)
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)))
        {y | MemConvergentSeq y} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [range_gammaSpaceToSeqLM hp0 hp γ q hγ hq, range_coeLinearMap_lp_eq_memLpSeq 𝕜 p hp,
    mem_betaDual_iff, memMatrixClass_iff]
  simp only [Set.mem_ofPred_eq, memLpSeq_def]
  constructor
  · intro hb
    refine ⟨fun n ↦ ?_, fun σ hσ ↦ ?_⟩
    · refine mem_betaDual_iff.2 fun _ _ ↦ ?_
      exact memCSSeq_of_eventually_zero (N := n) fun k hk ↦ by
        rw [gammaBetaMatrix_apply_of_gt 𝕜 p.toReal γ q b hk, zero_mul]
    · let a : ℕ → 𝕜 := matrixTransform (gammaInvMatrix 𝕜 p.toReal γ q) σ
      have ha_trans : matrixTransform (gammaMatrix 𝕜 p.toReal γ q) a = σ :=
        matrixTransform_gammaMatrix_gammaInvMatrix 𝕜 p.toReal hγ hq σ
      have ha_mem : MemGammaSeq 𝕜 p.toReal γ q a := by
        rw [memGammaSeq_def]
        refine hσ.congr fun n ↦ ?_
        have h1 := congrFun ha_trans n
        rw [← h1, norm_gammaMatrix_transform_rpow hp_pos.ne' hγ a n]
      have hcs := hb a ha_mem
      rw [memCSSeq_mul_iff_matrixTransform_gammaBetaMatrix p.toReal hγ hq b a, ha_trans] at hcs
      exact hcs
  · rintro ⟨_, hmap⟩ a ha
    let σ : ℕ → 𝕜 := matrixTransform (gammaMatrix 𝕜 p.toReal γ q) a
    have hσ : σ ∈ {y : ℕ → 𝕜 | Summable fun k ↦ ‖y k‖ ^ p.toReal} := by
      have ha' : Summable fun n : ℕ ↦
          γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p.toReal :=
        (memGammaSeq_def 𝕜 p.toReal γ q a).1 ha
      refine ha'.congr fun n ↦ ?_
      exact (norm_gammaMatrix_transform_rpow hp_pos.ne' hγ a n).symm
    exact (memCSSeq_mul_iff_matrixTransform_gammaBetaMatrix p.toReal hγ hq b a).2 (hmap σ hσ)

/-- **Exact $\beta$-dual of `GammaSpace` (`1 < p < ∞`)**: for Hölder conjugate `p, r` (`1 < p < ∞`),
`b ∈ Γ_p^β` iff `sup_n (∑_{k < n} (γ_k^{-1/p} ‖b_k/q_k - b_{k+1}/q_{k+1}‖)^r +
(γ_n^{-1/p} ‖b_n/q_n‖)^r) < ∞`. -/
theorem mem_betaDual_gammaSpace_iff {𝕜 : Type*} [RCLike 𝕜] {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate r] (hp : p ≠ ∞) (hr : r ≠ ∞)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (b : ℕ → 𝕜) :
    b ∈ betaDual (Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq)) ↔
      BddAbove (Set.range fun n : ℕ ↦
        (∑ k ∈ Finset.range n,
            ((γ k) ^ (-(1 / p.toReal)) *
              ‖b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜)‖) ^ r.toReal) +
          ((γ n) ^ (-(1 / p.toReal)) * ‖b n / (q n : 𝕜)‖) ^ r.toReal) := by
  have hr0 : r ≠ 0 := ENNReal.HolderConjugate.ne_zero r p
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hrp : r.HolderConjugate p := (inferInstance : p.HolderConjugate r).symm
  let A : ℕ → ℕ → 𝕜 := gammaBetaMatrix 𝕜 p.toReal γ q b
  rw [mem_betaDual_gammaSpace_iff_matrix hp hγ hq b,
    memMatrixClass_convergentSeq_iff_of_schauderBasis (isBKSpace_lp 𝕜 p)
      ((lp.unconditionalBasis hp).toSchauderBasis),
    ← range_coeLinearMap_lp_infty 𝕜, memMatrixClass_lp_infty_iff (isBKSpace_lp 𝕜 p)]
  have hrow_mem :
      ∀ n : ℕ, A n ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))) :=
    fun n ↦ mem_betaDual_iff.2 fun _ _ ↦ memCSSeq_of_eventually_zero (N := n) fun k hk ↦ by
      simp [A, gammaBetaMatrix_apply_of_gt 𝕜 p.toReal γ q b hk]
  have htsum_eq : ∀ n : ℕ,
      ∑' k : ℕ, ‖A n k‖ ^ r.toReal =
        (∑ k ∈ Finset.range n,
            ((γ k) ^ (-(1 / p.toReal)) *
              ‖b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜)‖) ^ r.toReal) +
          ((γ n) ^ (-(1 / p.toReal)) * ‖b n / (q n : 𝕜)‖) ^ r.toReal := fun n ↦ by
    have hzero : ∀ k ∉ Finset.range (n + 1), ‖A n k‖ ^ r.toReal = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [show A n k = 0 from gammaBetaMatrix_apply_of_gt 𝕜 p.toReal γ q b (by omega), norm_zero,
        Real.zero_rpow hr_pos.ne']
    rw [tsum_eq_sum hzero, Finset.sum_range_succ]
    simp only [A, gammaBetaMatrix_diag, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (Real.rpow_pos_of_pos (hγ n) _)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gammaBetaMatrix_apply_of_lt 𝕜 p.toReal γ q b (Finset.mem_range.1 hk), norm_mul,
      RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos (hγ k) _)]
  have hbnorm_rpow :
      ∀ n : ℕ, betaDualNorm (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (A n) ^ r.toReal =
        ∑' k : ℕ, ‖A n k‖ ^ r.toReal := fun n ↦ by
    let f := betaDualCLM (isBKSpace_lp 𝕜 p) (hrow_mem n)
    have hfn : betaDualNorm (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (A n) = ‖f‖ :=
      betaDualNorm_eq_norm_betaDualCLM (isBKSpace_lp 𝕜 p) (hrow_mem n)
    rw [hfn, f.norm_rpow_eq_tsum_norm_lp_single_rpow hr hp]
    refine tsum_congr fun k ↦ ?_
    have hsingle : FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)
        (lp.single (E := fun _ : ℕ ↦ 𝕜) p k 1) = unitSeq k := by
      ext j; simp [FunLike.coeLinearMap_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]
    have hfval : f (lp.single p k 1) = A n k := by
      rw [betaDualCLM_apply, hsingle]
      exact seriesLim_eq_of_tendsto <| tendsto_atTop_of_eventually_const (i₀ := k) fun N hN ↦ by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact False.elim (hk (Finset.mem_range.2 (Nat.lt_succ_of_le hN)))
    rw [hfval]
  have hcol_conv : ∀ k : ℕ,
      MemConvergentSeq (matrixTransform A
        (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)
          ((lp.unconditionalBasis hp).toSchauderBasis k))) := fun k ↦ by
    have hsingle : FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)
        ((lp.unconditionalBasis hp).toSchauderBasis k) = unitSeq k := by
      ext j; simp [FunLike.coeLinearMap_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]
    have hcol : matrixTransform A (unitSeq k) = fun n ↦ A n k := matrixTransform_unitSeq A k
    rw [hsingle, hcol]
    exact (memConvergentSeq_def _).2
      ⟨(((γ k) ^ (-(1 / p.toReal)) : ℝ) : 𝕜) *
          (b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜)), tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        exact (gammaBetaMatrix_apply_of_lt 𝕜 p.toReal γ q b (by omega)).symm⟩
  constructor
  · rintro ⟨⟨_, M, hM⟩, _⟩
    refine ⟨max M 0 ^ r.toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← htsum_eq n, ← hbnorm_rpow n]
    exact Real.rpow_le_rpow (betaDualNorm_nonneg _ _) ((hM ⟨n, rfl⟩).trans (le_max_left _ _))
      hr_pos.le
  · rintro ⟨M, hM⟩
    refine ⟨⟨hrow_mem, max M 0 ^ (1 / r.toReal), ?_⟩, hcol_conv⟩
    rintro _ ⟨n, rfl⟩
    have h1 : betaDualNorm (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (A n) ^ r.toReal ≤
        max M 0 := by
      rw [hbnorm_rpow n, htsum_eq n]
      exact (hM ⟨n, rfl⟩).trans (le_max_left _ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (betaDualNorm_nonneg _ _) _) h1
      (one_div_nonneg.2 hr_pos.le)
    rwa [← Real.rpow_mul (betaDualNorm_nonneg _ _), mul_one_div_cancel hr_pos.ne',
      Real.rpow_one] at h2

end BetaDualGamma

/-! ### Section 2: Absolute vs. non-absolute type characterization -/

section AbsoluteType

/-- Ratio convolution matrix `R_{nk} = (γ_n / γ_k)^{1/p}` (`k ≤ n`) and `0` (`k > n`),
controlling whether `GammaSpace 𝕜 p γ q hγ hq` is of absolute type. -/
noncomputable def gammaRatioMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) (n k : ℕ) : 𝕜 :=
  if k ≤ n then (((γ n / γ k) ^ (1 / p) : ℝ) : 𝕜) else 0

theorem gammaRatioMatrix_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) (n k : ℕ) :
    gammaRatioMatrix 𝕜 p γ n k =
      if k ≤ n then (((γ n / γ k) ^ (1 / p) : ℝ) : 𝕜) else 0 :=
  (rfl)

@[simp]
theorem gammaRatioMatrix_apply_of_le (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    gammaRatioMatrix 𝕜 p γ n k = (((γ n / γ k) ^ (1 / p) : ℝ) : 𝕜) := by
  simp [gammaRatioMatrix, hk]

@[simp]
theorem gammaRatioMatrix_apply_of_gt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) {n k : ℕ}
    (hk : n < k) : gammaRatioMatrix 𝕜 p γ n k = 0 := by
  simp [gammaRatioMatrix, not_le.2 hk]

private lemma isLowerTriangularMatrix_gammaRatioMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ)
    (γ : ℕ → ℝ) : IsLowerTriangularMatrix (gammaRatioMatrix 𝕜 p γ) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ hk ↦ gammaRatioMatrix_apply_of_gt 𝕜 p γ hk

private lemma norm_gammaRatioMatrix_transform_abs_rpow {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (hp0 : p ≠ 0)
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (u : ℕ → 𝕜) (n : ℕ) :
    ‖matrixTransform (gammaRatioMatrix 𝕜 p γ) (fun k ↦ (‖u k‖ : 𝕜)) n‖ ^ p =
      γ n * (∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p)) * ‖u k‖) ^ p := by
  rw [(isLowerTriangularMatrix_gammaRatioMatrix 𝕜 p γ).matrixTransform_apply]
  have heq : ∑ k ∈ Finset.range (n + 1), gammaRatioMatrix 𝕜 p γ n k * (‖u k‖ : 𝕜) =
      (((γ n) ^ (1 / p) * ∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p)) * ‖u k‖ : ℝ) : 𝕜) := by
    rw [Finset.mul_sum, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    rw [gammaRatioMatrix_apply_of_le 𝕜 p γ hkn, ← RCLike.ofReal_mul]
    congr 1
    rw [Real.div_rpow (hγ n).le (hγ k).le, div_eq_mul_inv, Real.rpow_neg (hγ k).le, mul_assoc]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p)) * ‖u k‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _)
  rw [heq, RCLike.norm_ofReal,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hγ n).le _) hsum_nn),
    Real.mul_rpow (Real.rpow_nonneg (hγ n).le _) hsum_nn,
    ← Real.rpow_mul (hγ n).le, one_div_mul_cancel hp0, Real.rpow_one]

private lemma norm_gammaRatioMatrix_transform_rpow_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (u : ℕ → 𝕜) (n : ℕ) :
    ‖matrixTransform (gammaRatioMatrix 𝕜 p γ) u n‖ ^ p ≤
      γ n * (∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p)) * ‖u k‖) ^ p := by
  rw [← norm_gammaRatioMatrix_transform_abs_rpow p hp.ne' hγ u n]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
  rw [(isLowerTriangularMatrix_gammaRatioMatrix 𝕜 p γ).matrixTransform_apply,
    (isLowerTriangularMatrix_gammaRatioMatrix 𝕜 p γ).matrixTransform_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ k ∈ Finset.range (n + 1),
      gammaRatioMatrix 𝕜 p γ n k * (‖u k‖ : 𝕜) =
      ((∑ k ∈ Finset.range (n + 1), (γ n / γ k) ^ (1 / p) * ‖u k‖ : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gammaRatioMatrix_apply_of_le 𝕜 p γ (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
      ← RCLike.ofReal_mul]
  rw [hterm, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (div_pos (hγ n) (hγ k)).le _) (norm_nonneg _))]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [gammaRatioMatrix_apply_of_le 𝕜 p γ (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
    norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos (div_pos (hγ n) (hγ k)) _)]

private lemma memMatrixClass_gammaRatioMatrix_iff_pos {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) :
    MemMatrixClass (gammaRatioMatrix 𝕜 p.toReal γ)
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)))
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))) ↔
      ∀ u : ℕ → 𝕜, (Summable fun k : ℕ ↦ ‖u k‖ ^ p.toReal) →
        Summable fun n : ℕ ↦ γ n * (∑ k ∈ Finset.range (n + 1),
          (γ k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [range_coeLinearMap_lp_eq_memLpSeq 𝕜 p hp, memMatrixClass_iff]
  simp only [Set.mem_ofPred_eq, memLpSeq_def]
  constructor
  · rintro ⟨_, hmap⟩ u hu
    let v : ℕ → 𝕜 := fun k ↦ (‖u k‖ : 𝕜)
    have hv : v ∈ {x : ℕ → 𝕜 | Summable fun k ↦ ‖x k‖ ^ p.toReal} := by
      refine hu.congr fun k ↦ ?_
      simp [v]
    have hRv := hmap v hv
    exact hRv.congr fun n ↦ norm_gammaRatioMatrix_transform_abs_rpow p.toReal hp_pos.ne' hγ u n
  · intro hall
    refine ⟨fun n ↦ mem_betaDual_iff.2 fun _ _ ↦ ?_, fun u hu ↦ ?_⟩
    · exact memCSSeq_of_eventually_zero (N := n) fun k hk ↦ by
        rw [gammaRatioMatrix_apply_of_gt 𝕜 p.toReal γ hk, zero_mul]
    · exact (hall u hu).of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (norm_gammaRatioMatrix_transform_rpow_le hp_pos hγ u)

/-- Exact matrix-class characterization of when `GammaSpace 𝕜 p γ q hγ hq` is of absolute type
(`1 ≤ p < ∞`): `∀ a ∈ Γ_p, |a| ∈ Γ_p` holds iff `gammaRatioMatrix 𝕜 p.toReal γ ∈ (ℓ^p, ℓ^p)`. -/
theorem isAbsolute_gammaSpace_iff (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    (∀ a : ℕ → 𝕜, MemGammaSeq 𝕜 p.toReal γ q a →
        MemGammaSeq 𝕜 p.toReal γ q (fun k ↦ (‖a k‖ : 𝕜))) ↔
      MemMatrixClass (gammaRatioMatrix 𝕜 p.toReal γ)
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)))
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [memMatrixClass_gammaRatioMatrix_iff_pos hp hγ]
  have habs_norm : ∀ a : ℕ → 𝕜, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)‖ =
        ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ := fun a n ↦ by
    have heq : ∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜) =
        ((∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (RCLike.ofReal_mul _ _).symm
    rw [heq, RCLike.norm_ofReal, abs_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq k).le (norm_nonneg _))]
  constructor
  · intro h_abs u hu
    let v : ℕ → 𝕜 := fun k ↦ ((((-1 : ℝ) ^ k * ‖u k‖ : ℝ) : 𝕜))
    let a : ℕ → 𝕜 := matrixTransform (gammaInvMatrix 𝕜 p.toReal γ q) v
    have ha_trans : matrixTransform (gammaMatrix 𝕜 p.toReal γ q) a = v :=
      matrixTransform_gammaMatrix_gammaInvMatrix 𝕜 p.toReal hγ hq v
    have ha_mem : MemGammaSeq 𝕜 p.toReal γ q a := by
      rw [memGammaSeq_def]
      refine hu.congr fun n ↦ ?_
      have hv_norm : ‖v n‖ = ‖u n‖ := by
        dsimp [v]; rw [RCLike.norm_ofReal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (norm_nonneg _)]
      have hv_rpow : ‖v n‖ ^ p.toReal = ‖u n‖ ^ p.toReal := by rw [hv_norm]
      have h1 := congrFun ha_trans n
      rw [← h1, norm_gammaMatrix_transform_rpow hp_pos.ne' hγ a n] at hv_rpow
      exact hv_rpow.symm
    have ha_abs := h_abs a ha_mem
    have hq_norm_ge : ∀ k : ℕ, (γ k) ^ (-(1 / p.toReal)) * ‖u k‖ ≤ q k * ‖a k‖ := fun k ↦ by
      cases k with
      | zero =>
        have ha0 : a 0 = (((γ 0) ^ (-(1 / p.toReal)) / q 0 * ‖u 0‖ : ℝ) : 𝕜) := by
          dsimp [a, v]
          rw [matrixTransform_gammaInvMatrix_zero, ← RCLike.ofReal_mul]
          congr 1; simp
        rw [ha0, RCLike.norm_ofReal,
          abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (hγ 0).le _) (hq 0).le)
            (norm_nonneg _))]
        exact le_of_eq (by field_simp [(hq 0).ne'])
      | succ m =>
        let r := (γ (m + 1)) ^ (-(1 / p.toReal)) * ‖u (m + 1)‖ +
          (γ m) ^ (-(1 / p.toReal)) * ‖u m‖
        have hr0 : 0 ≤ r := add_nonneg
          (mul_nonneg (Real.rpow_nonneg (hγ (m + 1)).le _) (norm_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (hγ m).le _) (norm_nonneg _))
        have ham : a (m + 1) = ((((-1 : ℝ) ^ (m + 1) / q (m + 1)) * r : ℝ) : 𝕜) := by
          dsimp [a, v]
          rw [matrixTransform_gammaInvMatrix_succ, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
            ← RCLike.ofReal_sub]
          congr 1
          dsimp [r]
          rw [pow_succ]
          ring
        rw [ham, RCLike.norm_ofReal, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (hq (m + 1)), abs_of_nonneg hr0, ← mul_assoc,
          mul_one_div_cancel (hq (m + 1)).ne', one_mul]
        dsimp [r]
        linarith [mul_nonneg (Real.rpow_nonneg (hγ m).le (-(1 / p.toReal))) (norm_nonneg (u m))]
    rw [memGammaSeq_def] at ha_abs
    refine ha_abs.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hγ n).le (Real.rpow_nonneg
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _)) _))
      fun n ↦ ?_
    rw [habs_norm a n]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _))
      (Finset.sum_le_sum fun k _ ↦ hq_norm_ge k) hp_pos.le) (hγ n).le
  · intro hratio a ha
    let u : ℕ → 𝕜 := matrixTransform (gammaMatrix 𝕜 p.toReal γ q) a
    have hu : Summable fun k : ℕ ↦ ‖u k‖ ^ p.toReal := by
      rw [memGammaSeq_def] at ha
      refine ha.congr fun n ↦ ?_
      exact (norm_gammaMatrix_transform_rpow hp_pos.ne' hγ a n).symm
    have hRu := hratio u hu
    have ha_inv : a = matrixTransform (gammaInvMatrix 𝕜 p.toReal γ q) u := by
      rw [← triMatrixInv_gammaMatrix 𝕜 p.toReal hγ hq]
      exact
        ((isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq).matrixTransform_triMatrixInv_left a).symm
    have hq_norm_le : ∀ k : ℕ, q k * ‖a k‖ ≤
        if k = 0 then (γ 0) ^ (-(1 / p.toReal)) * ‖u 0‖
        else (γ k) ^ (-(1 / p.toReal)) * ‖u k‖ +
          (γ (k - 1)) ^ (-(1 / p.toReal)) * ‖u (k - 1)‖ := fun k ↦ by
      cases k with
      | zero =>
        have h0 : a 0 = (((γ 0) ^ (-(1 / p.toReal)) / q 0 : ℝ) : 𝕜) * u 0 := by
          rw [ha_inv]; exact matrixTransform_gammaInvMatrix_zero 𝕜 p.toReal γ q u
        rw [ite_eq_left rfl, h0, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos (hγ 0) _) (hq 0))]
        exact le_of_eq (by field_simp [(hq 0).ne'])
      | succ m =>
        have hm : a (m + 1) =
            (((γ (m + 1)) ^ (-(1 / p.toReal)) / q (m + 1) : ℝ) : 𝕜) * u (m + 1) -
              (((γ m) ^ (-(1 / p.toReal)) / q (m + 1) : ℝ) : 𝕜) * u m := by
          rw [ha_inv]; exact matrixTransform_gammaInvMatrix_succ 𝕜 p.toReal γ q u m
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, hm]
        have htri := norm_sub_le
          ((((γ (m + 1)) ^ (-(1 / p.toReal)) / q (m + 1) : ℝ) : 𝕜) * u (m + 1))
          ((((γ m) ^ (-(1 / p.toReal)) / q (m + 1) : ℝ) : 𝕜) * u m)
        rw [norm_mul, RCLike.norm_ofReal,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos (hγ (m + 1)) _) (hq (m + 1))),
          norm_mul, RCLike.norm_ofReal,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos (hγ m) _) (hq (m + 1)))] at htri
        have hmul := mul_le_mul_of_nonneg_left htri (hq (m + 1)).le
        calc q (m + 1) * ‖((((γ (m + 1)) ^ (-(1 / p.toReal)) / q (m + 1) : ℝ) : 𝕜) * u (m + 1) -
              (((γ m) ^ (-(1 / p.toReal)) / q (m + 1) : ℝ) : 𝕜) * u m)‖
            ≤ q (m + 1) * (((γ (m + 1)) ^ (-(1 / p.toReal)) / q (m + 1)) * ‖u (m + 1)‖ +
                ((γ m) ^ (-(1 / p.toReal)) / q (m + 1)) * ‖u m‖) := hmul
          _ = (γ (m + 1)) ^ (-(1 / p.toReal)) * ‖u (m + 1)‖ +
                (γ m) ^ (-(1 / p.toReal)) * ‖u m‖ := by
                field_simp [(hq (m + 1)).ne']
    have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ ≤
        2 * ∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p.toReal)) * ‖u k‖ := fun n ↦ by
      let f : ℕ → ℝ := fun k ↦ (γ k) ^ (-(1 / p.toReal)) * ‖u k‖
      have hf_nn : ∀ k, 0 ≤ f k := fun k ↦
        mul_nonneg (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _)
      calc ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖
          ≤ ∑ k ∈ Finset.range (n + 1),
              (if k = 0 then f 0 else f k + f (k - 1)) := Finset.sum_le_sum fun k _ ↦ hq_norm_le k
        _ = f 0 + ∑ m ∈ Finset.range n, (f (m + 1) + f m) := by
              rw [Finset.sum_range_succ']
              simp [add_comm]
        _ = (f 0 + ∑ m ∈ Finset.range n, f (m + 1)) + ∑ m ∈ Finset.range n, f m := by
              rw [Finset.sum_add_distrib]; ring
        _ = ∑ k ∈ Finset.range (n + 1), f k + ∑ m ∈ Finset.range n, f m := by
              rw [Finset.sum_range_succ' f n]; ring
        _ ≤ ∑ k ∈ Finset.range (n + 1), f k + ∑ k ∈ Finset.range (n + 1), f k :=
              add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n.le_succ)
                fun _ _ _ ↦ hf_nn _)
        _ = 2 * ∑ k ∈ Finset.range (n + 1), f k := by rw [two_mul]
    rw [memGammaSeq_def]
    refine (hRu.mul_left ((2 : ℝ) ^ p.toReal)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hγ n).le (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
    rw [habs_norm a n]
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq k).le (norm_nonneg _)) (hsum_le n) hp_pos.le
    rw [Real.mul_rpow zero_le_two
      (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _))] at hpow
    calc γ n * (∑ k ∈ Finset.range (n + 1), q k * ‖a k‖) ^ p.toReal
        ≤ γ n * ((2 : ℝ) ^ p.toReal *
            (∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal) :=
          mul_le_mul_of_nonneg_left hpow (hγ n).le
      _ = (2 : ℝ) ^ p.toReal *
            (γ n * (∑ k ∈ Finset.range (n + 1), (γ k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal) := by
          ring

/-- Whenever `γ` is not summable (`¬ Summable γ`), `GammaSpace` is of non-absolute type (`u₀ ∈ Γ_p`
yet `|u₀| ∉ Γ_p`). -/
theorem exists_not_abs_memGammaSeq_of_not_summable (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (hnsum : ¬ Summable γ) :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 p γ q a ∧ ¬ MemGammaSeq 𝕜 p γ q (fun k ↦ (‖a k‖ : 𝕜)) := by
  let a : ℕ → 𝕜 := fun n ↦
    if n = 0 then (((γ 0) ^ (-(1 / p)) / q 0 : ℝ) : 𝕜)
    else if n = 1 then (-(((γ 0) ^ (-(1 / p)) / q 1 : ℝ) : 𝕜))
    else 0
  refine ⟨a, ?_, ?_⟩
  · rw [memGammaSeq_def]
    refine summable_of_ne_finset_zero (s := Finset.range 1) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsum0 : ∑ k ∈ Finset.range (m + 2), (q k : 𝕜) * a k = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m, (q (k + 1 + 1) : 𝕜) * a (k + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [a]
      rw [htail]
      simp only [a, ↓reduceIte, one_ne_zero, zero_add]
      rw [← RCLike.ofReal_mul, mul_div_cancel₀ _ (hq 0).ne',
        mul_neg, ← RCLike.ofReal_mul, mul_div_cancel₀ _ (hq 1).ne', neg_add_cancel]
    simp [hsum0, hp.ne']
  · intro h_abs
    rw [memGammaSeq_def] at h_abs
    have hlow : ∀ n : ℕ, (γ 0)⁻¹ * γ n ≤
        γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)‖ ^ p := fun n ↦ by
      have hnorm : ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)‖ =
          ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ := by
        rw [show (∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)) =
            ((∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ : ℝ) : 𝕜) by
              rw [RCLike.ofReal_sum]
              exact Finset.sum_congr rfl fun k _ ↦ (RCLike.ofReal_mul _ _).symm,
          RCLike.norm_ofReal, abs_of_nonneg
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq k).le (norm_nonneg _))]
      have h0_le : (γ 0) ^ (-(1 / p)) ≤ ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ := by
        have h0_eq : q 0 * ‖a 0‖ = (γ 0) ^ (-(1 / p)) := by
          simp only [a, ↓reduceIte, RCLike.norm_ofReal,
            abs_of_pos (div_pos (Real.rpow_pos_of_pos (hγ 0) _) (hq 0))]
          field_simp [(hq 0).ne']
        rw [← h0_eq]
        exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (hq k).le (norm_nonneg _))
          (Finset.mem_range.2 (Nat.zero_lt_succ n))
      have hpow0 : (γ 0)⁻¹ ≤ (∑ k ∈ Finset.range (n + 1), q k * ‖a k‖) ^ p := by
        have heq : ((γ 0) ^ (-(1 / p))) ^ p = (γ 0)⁻¹ := by
          rw [← Real.rpow_mul (hγ 0).le, neg_mul, one_div_mul_cancel hp.ne',
            Real.rpow_neg_one]
        rw [← heq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (hγ 0).le _) h0_le hp.le
      rw [hnorm]
      calc (γ 0)⁻¹ * γ n = γ n * (γ 0)⁻¹ := by ring
        _ ≤ γ n * (∑ k ∈ Finset.range (n + 1), q k * ‖a k‖) ^ p :=
            mul_le_mul_of_nonneg_left hpow0 (hγ n).le
    have hsum_inv : Summable fun n : ℕ ↦ (γ 0)⁻¹ * γ n :=
      h_abs.of_nonneg_of_le (fun n ↦ mul_nonneg (inv_nonneg.2 (hγ 0).le) (hγ n).le) hlow
    have hsum_γ : Summable γ := by
      simpa only [mul_inv_cancel_left₀ (hγ 0).ne'] using hsum_inv.mul_left (γ 0)
    exact hnsum hsum_γ

/-- Whenever `Summable γ` and `γ n ≥ c / (n + 1)^p` (`c > 0`, `p > 0`), `GammaSpace` is still of
non-absolute type (`∃ a ∈ Γ_p, |a| ∉ Γ_p`). -/
theorem not_isAbsolute_of_summable_of_rpow_inv_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (hsum : Summable γ) {c : ℝ}
    (hc : 0 < c) (hlow : ∀ n : ℕ, c / ((n + 1 : ℕ) : ℝ) ^ p ≤ γ n) :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 p γ q a ∧ ¬ MemGammaSeq 𝕜 p γ q (fun k ↦ (‖a k‖ : 𝕜)) := by
  let v : ℕ → 𝕜 := fun k ↦ ((((-1 : ℝ) ^ k * (γ k) ^ (1 / p) : ℝ) : 𝕜))
  let a : ℕ → 𝕜 := matrixTransform (gammaInvMatrix 𝕜 p γ q) v
  refine ⟨a, ?_, ?_⟩
  · rw [memGammaSeq_def]
    have ha_trans : matrixTransform (gammaMatrix 𝕜 p γ q) a = v :=
      matrixTransform_gammaMatrix_gammaInvMatrix 𝕜 p hγ hq v
    refine hsum.congr fun n ↦ ?_
    have hv_norm : ‖v n‖ ^ p = γ n := by
      dsimp [v]
      rw [RCLike.norm_ofReal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos (hγ n) _), ← Real.rpow_mul (hγ n).le,
        one_div_mul_cancel hp.ne', Real.rpow_one]
    have h1 := congrFun ha_trans n
    rw [← h1, norm_gammaMatrix_transform_rpow hp.ne' hγ a n] at hv_norm
    exact hv_norm.symm
  · intro h_abs
    rw [memGammaSeq_def] at h_abs
    have hq_ge : ∀ k : ℕ, 1 ≤ q k * ‖a k‖ := fun k ↦ by
      cases k with
      | zero =>
        have ha0 : a 0 = (((1 / q 0 : ℝ) : 𝕜)) := by
          dsimp [a, v]
          rw [matrixTransform_gammaInvMatrix_zero, ← RCLike.ofReal_mul]
          congr 1
          rw [pow_zero, one_mul, div_mul_eq_mul_div, ← Real.rpow_add (hγ 0), neg_add_cancel,
            Real.rpow_zero]
        rw [ha0, RCLike.norm_ofReal, abs_of_pos (one_div_pos.2 (hq 0)),
          mul_one_div_cancel (hq 0).ne']
      | succ m =>
        have ham : a (m + 1) = ((((-1 : ℝ) ^ (m + 1) * (2 / q (m + 1)) : ℝ) : 𝕜)) := by
          dsimp [a, v]
          rw [matrixTransform_gammaInvMatrix_succ, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
            ← RCLike.ofReal_sub]
          congr 1
          have hgp1 : (γ (m + 1)) ^ (-(1 / p)) * (γ (m + 1)) ^ (1 / p) = 1 := by
            rw [← Real.rpow_add (hγ (m + 1)), neg_add_cancel, Real.rpow_zero]
          have hgp2 : (γ m) ^ (-(1 / p)) * (γ m) ^ (1 / p) = 1 := by
            rw [← Real.rpow_add (hγ m), neg_add_cancel, Real.rpow_zero]
          have hmul1 : (γ (m + 1)) ^ (-(1 / p)) / q (m + 1) *
              ((-1 : ℝ) ^ (m + 1) * (γ (m + 1)) ^ (1 / p)) =
              (-1 : ℝ) ^ (m + 1) / q (m + 1) := by
            calc (γ (m + 1)) ^ (-(1 / p)) / q (m + 1) *
                  ((-1 : ℝ) ^ (m + 1) * (γ (m + 1)) ^ (1 / p))
                = (-1 : ℝ) ^ (m + 1) *
                    ((γ (m + 1)) ^ (-(1 / p)) * (γ (m + 1)) ^ (1 / p)) / q (m + 1) := by ring
              _ = (-1 : ℝ) ^ (m + 1) / q (m + 1) := by rw [hgp1, mul_one]
          have hmul2 : (γ m) ^ (-(1 / p)) / q (m + 1) * ((-1 : ℝ) ^ m * (γ m) ^ (1 / p)) =
              (-1 : ℝ) ^ m / q (m + 1) := by
            calc (γ m) ^ (-(1 / p)) / q (m + 1) * ((-1 : ℝ) ^ m * (γ m) ^ (1 / p))
                = (-1 : ℝ) ^ m * ((γ m) ^ (-(1 / p)) * (γ m) ^ (1 / p)) / q (m + 1) := by ring
              _ = (-1 : ℝ) ^ m / q (m + 1) := by rw [hgp2, mul_one]
          rw [hmul1, hmul2, pow_succ]
          ring
        rw [ham, RCLike.norm_ofReal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (div_pos zero_lt_two (hq (m + 1))), mul_div_cancel₀ _ (hq (m + 1)).ne']
        exact one_le_two
    have hc_le : ∀ n : ℕ, c ≤ γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)‖ ^ p :=
      fun n ↦ by
        have hnorm : ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)‖ =
            ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ := by
          rw [show (∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * (‖a k‖ : 𝕜)) =
              ((∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ : ℝ) : 𝕜) by
                rw [RCLike.ofReal_sum]
                exact Finset.sum_congr rfl fun k _ ↦ (RCLike.ofReal_mul _ _).symm,
            RCLike.norm_ofReal, abs_of_nonneg
              (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq k).le (norm_nonneg _))]
        have hsum_ge : ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ := by
          calc ((n + 1 : ℕ) : ℝ) = ∑ _ ∈ Finset.range (n + 1), (1 : ℝ) := by simp
            _ ≤ ∑ k ∈ Finset.range (n + 1), q k * ‖a k‖ :=
                Finset.sum_le_sum fun k _ ↦ hq_ge k
        have hpow_ge : ((n + 1 : ℕ) : ℝ) ^ p ≤ (∑ k ∈ Finset.range (n + 1), q k * ‖a k‖) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_ge hp.le
        rw [hnorm]
        calc c = (c / ((n + 1 : ℕ) : ℝ) ^ p) * ((n + 1 : ℕ) : ℝ) ^ p := by
              have hden : ((n + 1 : ℕ) : ℝ) ^ p ≠ 0 :=
                (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.succ_pos n)) p).ne'
              field_simp [hden]
          _ ≤ γ n * ((n + 1 : ℕ) : ℝ) ^ p :=
              mul_le_mul_of_nonneg_right (hlow n) (Real.rpow_nonneg (Nat.cast_nonneg _) p)
          _ ≤ γ n * (∑ k ∈ Finset.range (n + 1), q k * ‖a k‖) ^ p :=
              mul_le_mul_of_nonneg_left hpow_ge (hγ n).le
    have hlim0 := h_abs.tendsto_atTop_zero
    have hc_le_zero : c ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall hc_le)
    linarith

/-- The Cesàro sequence space `X_p` (`p > 1`) is of non-absolute type. -/
theorem not_abs_cesaroSpace (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 p (cesaroGamma p) (fun _ ↦ 1) a ∧
      ¬ MemGammaSeq 𝕜 p (cesaroGamma p) (fun _ ↦ 1) (fun k ↦ (‖a k‖ : 𝕜)) := by
  have hsum : Summable (cesaroGamma p) := by
    have h := (Real.summable_nat_rpow_inv.2 hp).comp_injective Nat.succ_injective
    refine h.congr fun n ↦ ?_
    rw [cesaroGamma_def]
    norm_cast
  exact not_isAbsolute_of_summable_of_rpow_inv_le 𝕜 (zero_lt_one.trans hp) (cesaroGamma_pos p)
    (fun _ ↦ zero_lt_one) hsum zero_lt_one fun n ↦ by
      rw [cesaroGamma_def, one_div]; push_cast; exact le_rfl

/-- The FKP improved Hardy space `W_p` (`p > 1`) is of non-absolute type. -/
theorem not_abs_fkpSpace (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 p (fkpGamma p) (fun _ ↦ 1) a ∧
      ¬ MemGammaSeq 𝕜 p (fkpGamma p) (fun _ ↦ 1) (fun k ↦ (‖a k‖ : 𝕜)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 < ((p - 1) / p) ^ p := Real.rpow_pos_of_pos (div_pos (by linarith) hp0) p
  refine not_isAbsolute_of_summable_of_rpow_inv_le 𝕜 hp0 (fkpGamma_pos hp) (fun _ ↦ zero_lt_one)
    ((summable_fkpHardyWeight hp).congr fun n ↦ (fkpGamma_def p n).symm) hc fun n ↦ ?_
  rw [fkpGamma_def]
  exact (fkpHardyWeight_gt hp (n := n + 1) (by omega)).le

/-- Geometric weight `γ_n = (1 / 2) ^ (n + 1)` yielding an absolute-type `GammaSpace`. -/
noncomputable def twoPowGamma (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

/-- Positivity of `twoPowGamma`. -/
theorem twoPowGamma_pos (n : ℕ) : 0 < twoPowGamma n := by
  rw [twoPowGamma]; positivity

/-- For `γ_n = 2^{-(n+1)}` and any `1 ≤ p < ∞`, `gammaRatioMatrix 𝕜 p.toReal twoPowGamma` maps
`ℓ^p` into `ℓ^p`. -/
theorem memMatrixClass_gammaRatioMatrix_twoPow (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    MemMatrixClass (gammaRatioMatrix 𝕜 p.toReal twoPowGamma)
      (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)))
      (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).2 Fact.out
  rw [memMatrixClass_gammaRatioMatrix_iff_pos hp twoPowGamma_pos]
  intro u hu
  let r : ℝ := (1 / 2 : ℝ) ^ (1 / p.toReal)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hp_pos)
  have hr_sub0 : 0 < 1 - r := sub_pos.2 hr1
  have hterm_rew : ∀ n : ℕ,
      twoPowGamma n * (∑ k ∈ Finset.range (n + 1),
          (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal =
        (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖) ^ p.toReal := fun n ↦ by
    have hmul : (twoPowGamma n) ^ (1 / p.toReal) *
        ∑ k ∈ Finset.range (n + 1), (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖ =
        ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      rw [← mul_assoc]
      congr 1
      have hpow_ratio : (twoPowGamma n) ^ (1 / p.toReal) * (twoPowGamma k) ^ (-(1 / p.toReal)) =
          (twoPowGamma n / twoPowGamma k) ^ (1 / p.toReal) := by
        rw [Real.div_rpow (twoPowGamma_pos n).le (twoPowGamma_pos k).le,
          Real.rpow_neg (twoPowGamma_pos k).le, ← div_eq_mul_inv]
      have hdiv_pow : twoPowGamma n / twoPowGamma k = (1 / 2 : ℝ) ^ (n - k) := by
        dsimp [twoPowGamma]
        refine (div_eq_iff (pow_ne_zero (k + 1) (by norm_num))).2 ?_
        rw [← pow_add, show (n - k) + (k + 1) = n + 1 by omega]
      rw [hpow_ratio, hdiv_pow]
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((n - k : ℕ) : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖ :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (twoPowGamma_pos k).le _) (norm_nonneg _)
    calc twoPowGamma n * (∑ k ∈ Finset.range (n + 1),
            (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal
        = ((twoPowGamma n) ^ (1 / p.toReal)) ^ p.toReal *
            (∑ k ∈ Finset.range (n + 1),
              (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal := by
            rw [← Real.rpow_mul (twoPowGamma_pos n).le, one_div_mul_cancel hp_pos.ne',
              Real.rpow_one]
      _ = ((twoPowGamma n) ^ (1 / p.toReal) *
            ∑ k ∈ Finset.range (n + 1),
              (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal :=
            (Real.mul_rpow (Real.rpow_nonneg (twoPowGamma_pos n).le _) hnn).symm
      _ = (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖) ^ p.toReal := by rw [hmul]
  have hjensen : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖) ^ p.toReal ≤
        (1 - r) ^ (1 - p.toReal) * ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ ^ p.toReal :=
    fun n ↦ by
      let w : Fin (n + 2) → ℝ := fun j ↦
        if (j : ℕ) < n + 1 then (1 - r) * r ^ (n - (j : ℕ)) else r ^ (n + 1)
      let x : Fin (n + 2) → ℝ := fun j ↦ if (j : ℕ) < n + 1 then ‖u j‖ else 0
      have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 2))), 0 ≤ w j := fun j _ ↦ by
        dsimp [w]; split_ifs <;> positivity
      have hw1 : ∑ j : Fin (n + 2), w j = 1 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : w (Fin.last (n + 1)) = r ^ (n + 1) := by simp [w]
        have hpref : ∑ j : Fin (n + 1), w j.castSucc =
            (1 - r) * ∑ k ∈ Finset.range (n + 1), r ^ (n - k) := by
          rw [Finset.mul_sum, Finset.sum_range (fun k ↦ (1 - r) * r ^ (n - k))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [w, Fin.val_castSucc, Fin.is_lt, ↓reduceIte]
        have hrefl : ∑ k ∈ Finset.range (n + 1), r ^ (n - k) =
            ∑ m ∈ Finset.range (n + 1), r ^ m := by
          simpa using Finset.sum_range_reflect (fun m ↦ r ^ m) (n + 1)
        have hgeom : (1 - r) * ∑ m ∈ Finset.range (n + 1), r ^ m = 1 - r ^ (n + 1) := by
          rw [← neg_sub r 1, neg_mul, mul_comm (r - 1), geom_sum_mul]; ring
        rw [hpref, hrefl, hgeom, hlast]
        ring
      have hx_mem : ∀ j ∈ (Finset.univ : Finset (Fin (n + 2))), x j ∈ Set.Ici (0 : ℝ) :=
        fun j _ ↦ by
          rw [Set.mem_Ici]
          dsimp [x]
          split_ifs <;> positivity
      have hconv := (convexOn_rpow hp1).map_sum_le hw0 hw1 hx_mem
      have hlhs : ∑ j : Fin (n + 2), w j • x j =
          (1 - r) * ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ := by
        rw [Fin.sum_univ_castSucc]
        simp only [smul_eq_mul, Fin.val_last, lt_self_iff_false, ↓reduceIte, w, x, mul_zero,
          add_zero, Fin.val_castSucc, Fin.is_lt, Finset.mul_sum]
        rw [Finset.sum_range (fun k ↦ (1 - r) * (r ^ (n - k) * ‖u k‖))]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hrhs : ∑ j : Fin (n + 2), w j • (x j) ^ p.toReal =
          (1 - r) * ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ ^ p.toReal := by
        rw [Fin.sum_univ_castSucc]
        simp only [smul_eq_mul, Fin.val_last, lt_self_iff_false, ↓reduceIte, w, x,
          Real.zero_rpow hp_pos.ne', mul_zero, add_zero, Fin.val_castSucc, Fin.is_lt,
          Finset.mul_sum]
        rw [Finset.sum_range (fun k ↦ (1 - r) * (r ^ (n - k) * ‖u k‖ ^ p.toReal))]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlhs, hrhs] at hconv
      have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hr0.le _) (norm_nonneg _)
      rw [Real.mul_rpow hr_sub0.le hnn] at hconv
      have hdiv := div_le_div_of_nonneg_right hconv (Real.rpow_pos_of_pos hr_sub0 p.toReal).le
      rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr_sub0 p.toReal).ne'] at hdiv
      refine hdiv.trans_eq ?_
      have hcoeff : (1 - r) / (1 - r) ^ p.toReal = (1 - r) ^ (1 - p.toReal) := by
        rw [div_eq_mul_inv, Real.rpow_sub hr_sub0, Real.rpow_one, div_eq_mul_inv]
      rw [mul_div_right_comm, hcoeff]
  refine summable_of_sum_range_le (c := (1 - r) ^ (-p.toReal) * ∑' k : ℕ, ‖u k‖ ^ p.toReal)
    (fun n ↦ mul_nonneg (twoPowGamma_pos n).le (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (twoPowGamma_pos k).le _) (norm_nonneg _)) _)) fun N ↦ ?_
  have hrew : ∑ n ∈ Finset.range N, twoPowGamma n * (∑ k ∈ Finset.range (n + 1),
        (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal =
      ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖) ^ p.toReal :=
    Finset.sum_congr rfl fun n _ ↦ hterm_rew n
  have hstep1 : ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1),
        r ^ (n - k) * ‖u k‖) ^ p.toReal ≤
      (1 - r) ^ (1 - p.toReal) *
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ ^ p.toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ hjensen n
  have h1 : ∀ n ∈ Finset.range N,
      ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ ^ p.toReal =
        ∑ k ∈ Finset.range N, if k ≤ n then r ^ (n - k) * ‖u k‖ ^ p.toReal else 0 := by
    intro n hn
    have hnN : n + 1 ≤ N := Finset.mem_range.1 hn
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k)
      (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        have := Finset.mem_range.1 hk; omega), Nat.le_of_lt_succ (Finset.mem_range.1 hk)⟩)
      (fun _ _ _ _ h ↦ h)
      (fun k hk ↦ ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2), rfl⟩)
      fun _ _ ↦ rfl
  have hswap : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        r ^ (n - k) * ‖u k‖ ^ p.toReal ≤
      (∑ m ∈ Finset.range N, r ^ m) * ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal := by
    calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ ^ p.toReal
        = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
            if k ≤ n then r ^ (n - k) * ‖u k‖ ^ p.toReal else 0 :=
          Finset.sum_congr rfl h1
      _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if k ≤ n then r ^ (n - k) else 0) * ‖u k‖ ^ p.toReal := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
      _ ≤ ∑ k ∈ Finset.range N, (∑ m ∈ Finset.range N, r ^ m) * ‖u k‖ ^ p.toReal := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          rw [← Finset.sum_filter]
          calc ∑ n ∈ (Finset.range N).filter (fun n ↦ k ≤ n), r ^ (n - k)
              = ∑ m ∈ Finset.range (N - k), r ^ m := by
                  refine Finset.sum_bij (fun n _ ↦ n - k)
                    (fun n hn ↦ Finset.mem_range.2 (by
                      have h1 := (Finset.mem_filter.1 hn).1
                      have h2 := (Finset.mem_filter.1 hn).2
                      rw [Finset.mem_range] at h1; omega))
                    (fun n₁ hn₁ n₂ hn₂ h ↦ by
                      have h1 := (Finset.mem_filter.1 hn₁).2
                      have h2 := (Finset.mem_filter.1 hn₂).2
                      omega)
                    (fun m hm ↦ ⟨m + k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
                      rw [Finset.mem_range] at hm; omega), by omega⟩, by omega⟩)
                    fun _ _ ↦ rfl
            _ ≤ ∑ m ∈ Finset.range N, r ^ m :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N k))
                    fun _ _ _ ↦ pow_nonneg hr0.le _
      _ = (∑ m ∈ Finset.range N, r ^ m) * ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal := by
          rw [← Finset.mul_sum]
  have hgeom_mul : (1 - r) * ∑ m ∈ Finset.range N, r ^ m = 1 - r ^ N := by
    rw [← neg_sub r 1, neg_mul, mul_comm (r - 1), geom_sum_mul]; ring
  have hgeom : ∑ m ∈ Finset.range N, r ^ m ≤ (1 - r)⁻¹ := by
    calc ∑ m ∈ Finset.range N, r ^ m
        = (1 - r)⁻¹ * ((1 - r) * ∑ m ∈ Finset.range N, r ^ m) := by
            rw [inv_mul_cancel_left₀ hr_sub0.ne']
      _ = (1 - r)⁻¹ * (1 - r ^ N) := by rw [hgeom_mul]
      _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (sub_le_self 1 (pow_nonneg hr0.le N)) (inv_nonneg.2 hr_sub0.le)
      _ = (1 - r)⁻¹ := mul_one _
  have hu_le : ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal ≤ ∑' k : ℕ, ‖u k‖ ^ p.toReal :=
    hu.sum_le_tsum (Finset.range N) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hprod_le : (∑ m ∈ Finset.range N, r ^ m) * ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal ≤
      (1 - r)⁻¹ * ∑' k : ℕ, ‖u k‖ ^ p.toReal :=
    mul_le_mul hgeom hu_le (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (inv_nonneg.2 hr_sub0.le)
  have hpow_simp : (1 - r) ^ (1 - p.toReal) * (1 - r)⁻¹ = (1 - r) ^ (-p.toReal) := by
    rw [← Real.rpow_neg_one (1 - r), ← Real.rpow_add hr_sub0,
      show (1 - p.toReal) + (-1) = -p.toReal by ring]
  calc ∑ n ∈ Finset.range N, twoPowGamma n * (∑ k ∈ Finset.range (n + 1),
          (twoPowGamma k) ^ (-(1 / p.toReal)) * ‖u k‖) ^ p.toReal
      = ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖) ^ p.toReal := hrew
    _ ≤ (1 - r) ^ (1 - p.toReal) *
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * ‖u k‖ ^ p.toReal := hstep1
    _ ≤ (1 - r) ^ (1 - p.toReal) *
          ((∑ m ∈ Finset.range N, r ^ m) * ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left hswap (Real.rpow_nonneg hr_sub0.le _)
    _ ≤ (1 - r) ^ (1 - p.toReal) * ((1 - r)⁻¹ * ∑' k : ℕ, ‖u k‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hr_sub0.le _)
    _ = (1 - r) ^ (-p.toReal) * ∑' k : ℕ, ‖u k‖ ^ p.toReal := by rw [← mul_assoc, hpow_simp]

/-- For `γ_n = 2^{-(n+1)}` and any positive weight sequence `q`, `GammaSpace 𝕜 p γ q hγ hq`
(`1 ≤ p < ∞`) is of absolute type (`∀ a ∈ Γ_p, |a| ∈ Γ_p`). -/
theorem isAbsolute_gammaSpace_twoPow (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (a : ℕ → 𝕜)
    (ha : MemGammaSeq 𝕜 p.toReal twoPowGamma q a) :
    MemGammaSeq 𝕜 p.toReal twoPowGamma q (fun k ↦ (‖a k‖ : 𝕜)) :=
  (isAbsolute_gammaSpace_iff 𝕜 hp twoPowGamma_pos hq).2
    (memMatrixClass_gammaRatioMatrix_twoPow 𝕜 hp) a ha

end AbsoluteType

end SequenceSpace
