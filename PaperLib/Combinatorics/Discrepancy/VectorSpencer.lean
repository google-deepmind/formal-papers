module

public import PaperLib.Combinatorics.Discrepancy.PartialColoring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import PaperLib.Combinatorics.Discrepancy.MartonTransport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Spencer's Six Standard Deviations Theorem and Vector Balancing via Marton Transport

This module proves **Spencer's Six Standard Deviations Theorem** for real matrices
(`Discrepancy.spencer_six_standard_deviations`) and derives its rectangular, `[Fintype]`,
set-system, real Hadamard lower-bound, and complex-sign Hajela corollaries cleanly via Marton's
transportation-entropy inequality (`Discrepancy.exists_mem_hammingDist_ge_of_exp_le_card`) and
sub-Gaussian bucket entropy bounds.

1. **Real vector discrepancy buckets and sub-Gaussian Rademacher tails**:
   - `Discrepancy.vecBucket`: integer discrepancy quantization
     $\lfloor (\sum_k v_k \sigma(b)_k + \Delta) / (2\Delta) \rfloor$.
   - `Discrepancy.abs_half_sub_le_of_vecBucket_eq`: same-bucket half-difference bound $|\sum_k v_k
     (\sigma(b_1)_k - \sigma(b_0)_k)/2| \le \Delta$.
   - `Discrepancy.sum_exp_mul_sum_mul_signVecOfBool`,
     `Discrepancy.sum_exp_mul_sum_mul_signVecOfBool_le`,
     `Discrepancy.card_filter_sum_mul_signVecOfBool_ge_le`: exact $\cosh$ MGF identity and
     sub-Gaussian Chernoff tail bounds for weighted Rademacher sums.
2. **Sub-Gaussian bucket entropy bound**:
   - `Discrepancy.uniformEntropy_vecBucket_le`: for $\Delta = \lambda \sqrt{|\iota|}$ with
     $\lambda^2 \ge 22$ and $\sum_k v_k^2 \le |\iota|$,
     $H(\mathrm{vecBucket}\,\Delta\,v) \le (\lambda^2 + 2001/1000) e^{-\lambda^2/2}$.
   - `Discrepancy.uniformEntropy_vecBucket_le_add_cent`: convenient $(\lambda^2 + 2 + 1/100)
     e^{-\lambda^2/2}$ form.
   - `Discrepancy.spencer_entropy_coeff_le`: for $\lambda = \sqrt{22 + \frac{23}{10}\log(n/m)}$
     ($1 \le m \le n$), $(\lambda^2 + 2001/1000) e^{-\lambda^2/2} \le \frac{9}{20000}\frac{m}{n}$.
3. **Marton partial-coloring step on active subsets**:
   - `Discrepancy.spencerLam`, `Discrepancy.spencerDelta`: stage-adaptive Spencer deviation
     scale $\lambda_{n, m} \sqrt{m}$.
   - `Discrepancy.exists_partial_coloring_spencer`: for $r \le n$ vectors in $[-1, 1]^n$ and
     nonempty $Y \subseteq [n]$, Marton's inequality produces a partial sign vector coloring at
     least $\frac{97}{100}|Y|$ coordinates with discrepancy at most `spencerDelta n Y.card`.
   - `Discrepancy.spencer_small_card_step`: small-subset ($|Y| \le 20$) full sign choice bound.
4. **Iterated full coloring and Spencer's Six Standard Deviations Theorem**:
   - `Discrepancy.spencer_six_standard_deviations`: for $1 \le n$ and $a : \mathrm{Fin}\,n \to
     \mathrm{Fin}\,n \to \mathbb{R}$ with $|a_{i, j}| \le 1$, there exists $x \in \{-1, 1\}^n$ with
     $|\sum_j x_j a_{i, j}| \le 6 \sqrt{n}$ for all $i$.
   - `Discrepancy.spencer_six_standard_deviations_of_le`,
     `Discrepancy.spencer_six_standard_deviations_fintype`,
     `Discrepancy.spencer_six_standard_deviations_finset`,
     `Discrepancy.setDiscrepancy_le_six_sqrt`: rectangular, `[Fintype]`, and set-system forms.
5. **Real Hadamard lower bound and Hajela complex sign discrepancy**:
   - `Discrepancy.hadamard_discrepancy_ge_sqrt`, `Discrepancy.hadamard_discrepancy_ge_sqrt_fintype`:
     Parseval $\sqrt{n}$ lower bound for real Hadamard matrices (`Matrix.IsHadamard`).
   - `Discrepancy.hajela_complex_sign_discrepancy_le`: for $a : \mathrm{Fin}\,n \to \mathrm{Fin}\,n
     \to \mathbb{C}$ with $\|a_{i, j}\| \le 1$, there exists a real sign vector $x \in \{-1, 1\}^n$
     with $\bigl\|\sum_j x_j \overline{a_{i, j}}\bigr\| \le 12 \sqrt{n}$ for all $i$.

## Main declarations

- `Discrepancy.vecBucket`, `Discrepancy.abs_half_sub_le_of_vecBucket_eq`,
  `Discrepancy.card_filter_sum_mul_signVecOfBool_ge_le`: real vector discrepancy bucket and
  sub-Gaussian Rademacher tail bound.
- `Discrepancy.uniformEntropy_vecBucket_le`, `Discrepancy.spencer_entropy_coeff_le`: sub-Gaussian
  bucket entropy bound.
- `Discrepancy.spencerLam`, `Discrepancy.spencerDelta`,
  `Discrepancy.exists_partial_coloring_spencer`: Marton partial-coloring step on active subsets.
- `Discrepancy.spencer_six_standard_deviations`,
  `Discrepancy.spencer_six_standard_deviations_finset`,
  `Discrepancy.setDiscrepancy_le_six_sqrt`: Spencer's Six Standard Deviations Theorem and
  set-system consequences.
- `Discrepancy.hadamard_discrepancy_ge_sqrt`, `Discrepancy.hajela_complex_sign_discrepancy_le`:
  real Hadamard Parseval lower bound and Hajela's $12\sqrt{n}$ complex-matrix real-sign theorem.

## References

* Tomasz Kobos, Marin Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem
  and the Complex Banach-Mazur Distance*, arXiv:2602.12868 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Real Vector Discrepancy Buckets and Sub-Gaussian Rademacher Tails -/

section VectorBucketAndMGF

variable {ι : Type*} [Fintype ι]

/-- Integer discrepancy bucket
$\lfloor (\sum_{k \in \iota} v_k \sigma(b)_k + \Delta) / (2\Delta) \rfloor$ of a real vector
$v : \iota \to \mathbb{R}$ evaluated on binary sign tuple $b : \iota \to \mathrm{Bool}$. -/
noncomputable def vecBucket (Δ : ℝ) (v : ι → ℝ) (b : ι → Bool) : ℤ :=
  ⌊(∑ k : ι, v k * signVecOfBool b k + Δ) / (2 * Δ)⌋

/-- Explicit function-level formula for `Discrepancy.vecBucket`. -/
lemma vecBucket_def (Δ : ℝ) (v : ι → ℝ) :
    vecBucket Δ v = fun b ↦ ⌊(∑ k : ι, v k * signVecOfBool b k + Δ) / (2 * Δ)⌋ := rfl

/-- Pointwise evaluation of `Discrepancy.vecBucket`. -/
@[simp, grind =] lemma vecBucket_apply (Δ : ℝ) (v : ι → ℝ) (b : ι → Bool) :
    vecBucket Δ v b = ⌊(∑ k : ι, v k * signVecOfBool b k + Δ) / (2 * Δ)⌋ := rfl

/-- If $0 < \Delta$ and two sign tuples $b_1, b_0$ lie in the same `vecBucket Δ v`, then their
half-difference satisfies $|\sum_k v_k (\sigma(b_1)_k - \sigma(b_0)_k) / 2| \le \Delta$. -/
lemma abs_half_sub_le_of_vecBucket_eq {Δ : ℝ} (hΔ : 0 < Δ) (v : ι → ℝ) {b₁ b₀ : ι → Bool}
    (heq : vecBucket Δ v b₁ = vecBucket Δ v b₀) :
    |∑ k : ι, v k * ((signVecOfBool b₁ k - signVecOfBool b₀ k) / 2)| ≤ Δ := by
  have h2Δ : 0 < 2 * Δ := by positivity
  have h1_lo := (le_div_iff₀ h2Δ).mp (Int.floor_le ((∑ k, v k * signVecOfBool b₁ k + Δ) / (2 * Δ)))
  have h1_hi := (div_lt_iff₀ h2Δ).mp
    (Int.lt_floor_add_one ((∑ k, v k * signVecOfBool b₁ k + Δ) / (2 * Δ)))
  have h0_lo := (le_div_iff₀ h2Δ).mp (Int.floor_le ((∑ k, v k * signVecOfBool b₀ k + Δ) / (2 * Δ)))
  have h0_hi := (div_lt_iff₀ h2Δ).mp
    (Int.lt_floor_add_one ((∑ k, v k * signVecOfBool b₀ k + Δ) / (2 * Δ)))
  have heq_r : (⌊(∑ k, v k * signVecOfBool b₁ k + Δ) / (2 * Δ)⌋ : ℝ) =
      (⌊(∑ k, v k * signVecOfBool b₀ k + Δ) / (2 * Δ)⌋ : ℝ) := congrArg Int.cast heq
  have hsum_eq : ∑ k : ι, v k * ((signVecOfBool b₁ k - signVecOfBool b₀ k) / 2) =
      ((∑ k : ι, v k * signVecOfBool b₁ k) - ∑ k : ι, v k * signVecOfBool b₀ k) / 2 := by
    simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hsum_eq, abs_le]
  constructor <;> nlinarith

/-- Lower tail bound for positive bucket indices: if $0 < \Delta$, $1 \le k$, and
`vecBucket Δ v b = k`, then $(2k - 1)\Delta \le \sum_j v_j \sigma(b)_j$. -/
lemma mul_le_sum_of_vecBucket_pos {Δ : ℝ} (hΔ : 0 < Δ) (v : ι → ℝ) {b : ι → Bool} {k : ℤ}
    (hk : 1 ≤ k) (hfb : vecBucket Δ v b = k) :
    (2 * (k : ℝ) - 1) * Δ ≤ ∑ j : ι, v j * signVecOfBool b j := by
  have h2Δ : 0 < 2 * Δ := by positivity
  have hlo : (k : ℝ) * (2 * Δ) ≤ ∑ j, v j * signVecOfBool b j + Δ := by
    have hf := (le_div_iff₀ h2Δ).mp (Int.floor_le ((∑ j, v j * signVecOfBool b j + Δ) / (2 * Δ)))
    rwa [← vecBucket_apply, hfb] at hf
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Lower tail bound for negative bucket indices: if $0 < \Delta$, $k \le -1$, and
`vecBucket Δ v b = k`, then $(2(-k) - 1)\Delta \le -\sum_j v_j \sigma(b)_j$. -/
lemma mul_le_neg_sum_of_vecBucket_neg {Δ : ℝ} (hΔ : 0 < Δ) (v : ι → ℝ) {b : ι → Bool} {k : ℤ}
    (hk : k ≤ -1) (hfb : vecBucket Δ v b = k) :
    (2 * ((-k : ℤ) : ℝ) - 1) * Δ ≤ -(∑ j : ι, v j * signVecOfBool b j) := by
  have h2Δ : 0 < 2 * Δ := by positivity
  have hhi : ∑ j, v j * signVecOfBool b j + Δ < ((k : ℝ) + 1) * (2 * Δ) := by
    have hf := (div_lt_iff₀ h2Δ).mp
      (Int.lt_floor_add_one ((∑ j, v j * signVecOfBool b j + Δ) / (2 * Δ)))
    rwa [← vecBucket_apply, hfb] at hf
  have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk
  push_cast
  nlinarith

/-- Unconditional bucket magnitude bound: for $0 < \Delta$,
`((vecBucket Δ v b).natAbs : ℝ) ≤ |∑ j, v j * signVecOfBool b j| / Δ`. -/
lemma natAbs_vecBucket_le_abs_div {Δ : ℝ} (hΔ : 0 < Δ) (v : ι → ℝ) (b : ι → Bool) :
    ((vecBucket Δ v b).natAbs : ℝ) ≤ |∑ j : ι, v j * signVecOfBool b j| / Δ := by
  set k : ℤ := vecBucket Δ v b
  rcases lt_trichotomy k 0 with hkneg | hk0 | hkpos
  · have hk1 : k ≤ -1 := by omega
    have hlo := mul_le_neg_sum_of_vecBucket_neg hΔ v hk1 rfl
    have hnat : (k.natAbs : ℝ) = ((-k : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega)]
    have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hkneg.ne
    rw [le_div_iff₀ hΔ, hnat]
    have hneg_le : -(∑ j, v j * signVecOfBool b j) ≤ |∑ j, v j * signVecOfBool b j| :=
      neg_le_abs _
    nlinarith
  · rw [hk0]; simp only [Int.natAbs_zero, Nat.cast_zero]; exact div_nonneg (abs_nonneg _) hΔ.le
  · have hk1 : 1 ≤ k := by omega
    have hlo := mul_le_sum_of_vecBucket_pos hΔ v hk1 rfl
    have hnat : (k.natAbs : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hkpos.ne'
    rw [le_div_iff₀ hΔ, hnat]
    have hle_abs : ∑ j, v j * signVecOfBool b j ≤ |∑ j, v j * signVecOfBool b j| := le_abs_self _
    nlinarith

/-- Hyperbolic-cosine MGF identity for weighted Rademacher sums:
$\sum_{b \in \{0, 1\}^\iota} \exp\bigl(t \sum_k v_k \sigma(b)_k\bigr) =
2^{|\iota|} \prod_k \cosh(t v_k)$. -/
lemma sum_exp_mul_sum_mul_signVecOfBool [DecidableEq ι] (v : ι → ℝ) (t : ℝ) :
    (∑ b : ι → Bool, Real.exp (t * ∑ k : ι, v k * signVecOfBool b k)) =
      (2 : ℝ) ^ Fintype.card ι * ∏ k : ι, Real.cosh (t * v k) := by
  have hprod : ∀ b : ι → Bool,
      Real.exp (t * ∑ k : ι, v k * signVecOfBool b k) =
        ∏ k : ι, Real.exp (t * v k * (if b k then (1 : ℝ) else -1)) := fun b ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [signVecOfBool_apply, mul_assoc]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (k : ι) (bit : Bool) ↦
    Real.exp (t * v k * (if bit then (1 : ℝ) else -1))]
  have hfac : ∀ k : ι,
      (∑ bit : Bool, Real.exp (t * v k * (if bit then (1 : ℝ) else -1))) =
        2 * Real.cosh (t * v k) := fun k ↦ by
    rw [Fintype.sum_bool]
    simp [Real.cosh_eq]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Product $\cosh$ bound: $\prod_k \cosh(t v_k) \le \exp\bigl(t^2 \sum_k v_k^2 / 2\bigr)$. -/
lemma prod_cosh_mul_le_exp_sum_sq (v : ι → ℝ) (t : ℝ) :
    (∏ k : ι, Real.cosh (t * v k)) ≤ Real.exp (t ^ 2 * (∑ k : ι, (v k) ^ 2) / 2) := by
  calc
    (∏ k : ι, Real.cosh (t * v k))
      ≤ ∏ k : ι, Real.exp ((t * v k) ^ 2 / 2) := by
          gcongr with k _
          exact Real.cosh_le_exp_half_sq (t * v k)
    _ = Real.exp (∑ k : ι, (t * v k) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ k : ι, (v k) ^ 2) / 2) := by
        congr 1
        rw [← Finset.sum_div, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Sub-Gaussian MGF bound for weighted Rademacher sums:
$\sum_{b \in \{0, 1\}^\iota} \exp\bigl(t \sum_k v_k \sigma(b)_k\bigr) \le
2^{|\iota|} \exp\bigl(t^2 \sum_k v_k^2 / 2\bigr)$. -/
lemma sum_exp_mul_sum_mul_signVecOfBool_le [DecidableEq ι] (v : ι → ℝ) (t : ℝ) :
    (∑ b : ι → Bool, Real.exp (t * ∑ k : ι, v k * signVecOfBool b k)) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (t ^ 2 * (∑ k : ι, (v k) ^ 2) / 2) := by
  rw [sum_exp_mul_sum_mul_signVecOfBool]
  exact mul_le_mul_of_nonneg_left (prod_cosh_mul_le_exp_sum_sq v t) (by positivity)

/-- Sub-Gaussian Chernoff upper-tail cardinality bound for weighted Rademacher sums: if
$0 < M$, $\sum_k v_k^2 \le M$, and $0 \le u$, then
$|\{b \mid u \le \sum_k v_k \sigma(b)_k\}| \le 2^{|\iota|} \exp(-u^2 / (2 M))$. -/
lemma card_filter_sum_mul_signVecOfBool_ge_le [DecidableEq ι] {v : ι → ℝ} {M u : ℝ}
    (hM : 0 < M) (hv : ∑ k : ι, (v k) ^ 2 ≤ M) (hu : 0 ≤ u) :
    ((Finset.univ.filter fun b : ι → Bool ↦ u ≤ ∑ k : ι, v k * signVecOfBool b k).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (-u ^ 2 / (2 * M)) := by
  let t : ℝ := u / M
  have ht : 0 ≤ t := div_nonneg hu hM.le
  let A : Finset (ι → Bool) :=
    Finset.univ.filter fun b : ι → Bool ↦ u ≤ ∑ k : ι, v k * signVecOfBool b k
  have hA_le : (A.card : ℝ) * Real.exp (t * u) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (t ^ 2 * M / 2) := by
    calc
      (A.card : ℝ) * Real.exp (t * u)
        = ∑ _b ∈ A, Real.exp (t * u) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ A, Real.exp (t * ∑ k : ι, v k * signVecOfBool b k) := by
          refine Finset.sum_le_sum fun b hb ↦ Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hb).2 ht
      _ ≤ ∑ b : ι → Bool, Real.exp (t * ∑ k : ι, v k * signVecOfBool b k) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (t ^ 2 * (∑ k : ι, (v k) ^ 2) / 2) :=
          sum_exp_mul_sum_mul_signVecOfBool_le v t
      _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (t ^ 2 * M / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg t)) zero_le_two
  have hdiv := div_le_div_of_nonneg_right hA_le (Real.exp_pos (t * u)).le
  rw [mul_div_cancel_right₀ _ (Real.exp_pos (t * u)).ne', mul_div_assoc, ← Real.exp_sub] at hdiv
  refine hdiv.trans_eq ?_
  congr 2
  dsimp only [t]
  field_simp [hM.ne']
  ring

/-- Symmetric lower-tail cardinality bound for weighted Rademacher sums: if $0 < M$,
$\sum_k v_k^2 \le M$, and $0 \le u$, then
$|\{b \mid u \le -\sum_k v_k \sigma(b)_k\}| \le 2^{|\iota|} \exp(-u^2 / (2 M))$. -/
lemma card_filter_sum_mul_signVecOfBool_le_neg_le [DecidableEq ι] {v : ι → ℝ} {M u : ℝ}
    (hM : 0 < M) (hv : ∑ k : ι, (v k) ^ 2 ≤ M) (hu : 0 ≤ u) :
    ((Finset.univ.filter fun b : ι → Bool ↦ u ≤ -(∑ k : ι, v k * signVecOfBool b k)).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (-u ^ 2 / (2 * M)) := by
  have hv_neg : ∑ k : ι, ((-v) k) ^ 2 ≤ M := by simpa [Pi.neg_apply, neg_sq] using hv
  have h := card_filter_sum_mul_signVecOfBool_ge_le hM hv_neg hu
  have hsum : ∀ b : ι → Bool,
      ∑ k : ι, (-v) k * signVecOfBool b k = -(∑ k : ι, v k * signVecOfBool b k) := fun b ↦ by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hfilt : (Finset.univ.filter fun b : ι → Bool ↦ u ≤ ∑ k : ι, (-v) k * signVecOfBool b k) =
      Finset.univ.filter fun b : ι → Bool ↦ u ≤ -(∑ k : ι, v k * signVecOfBool b k) :=
    Finset.filter_congr fun b _ ↦ by rw [hsum b]
  rwa [hfilt] at h

end VectorBucketAndMGF

/-! ### Section 2: Sub-Gaussian Bucket Entropy Bound -/

section BucketEntropyBound

variable {ι : Type*}

private lemma monotoneOn_negMulLog_Icc_exp_neg_one :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x : ℝ ↦ -Real.log x - 1)
    (convex_Icc _ _) Real.continuous_negMulLog.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    exact (Real.hasDerivAt_negMulLog hx.1.ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hlog : Real.log x < -1 := by
      simpa [Real.log_exp] using Real.log_lt_log hx.1 hx.2
    linarith

private lemma uniformEntropy_eq_sum_negMulLog_of_subset {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (f : Ω → β) {T : Finset β} (hfT : ∀ ω : Ω, f ω ∈ T) :
    uniformEntropy f =
      ∑ y ∈ T, Real.negMulLog
        (((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) / (Fintype.card Ω : ℝ)) := by
  classical
  have hne : ¬ IsEmpty Ω := not_isEmpty_of_nonempty Ω
  have hN_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniformEntropy_def]
  simp only [hne, ↓reduceIte]
  have himg_sub : Finset.univ.image f ⊆ T := by
    intro y hy
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hy
    exact hfT ω
  rw [← Finset.sum_subset himg_sub]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hy
    have hc_pos : (0 : ℝ) < ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ) :=
      Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩⟩)
    rw [Real.negMulLog_def]
    dsimp only
    rw [Real.log_div hN_pos.ne' hc_pos.ne', Real.log_div hc_pos.ne' hN_pos.ne']
    ring
  · intro y _ hy_not
    have hfilt : (Finset.univ.filter fun ω ↦ f ω = y) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      exact hy_not (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, heq⟩)
    simp [hfilt]

private lemma sum_Icc_neg_int (M : ℕ) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-M : ℤ) M, g k = g 0 + ∑ j ∈ Finset.Icc 1 M, (g j + g (-j)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ) =
        insert (-(m + 1 : ℕ) : ℤ) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-m : ℤ) m)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 :
        (-(m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-m : ℤ) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-m : ℤ) m := by
      simp only [Finset.mem_Icc]; omega
    have hIcc_nat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hIcc_nat,
      Finset.sum_insert (by simp)]
    push_cast
    ring

private lemma exp_eleven_gt : (55000 : ℝ) < Real.exp 11 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11 : ((27 / 10 : ℝ) ^ 11) < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ he (by positivity) (by decide)
  have hexp : (Real.exp 1) ^ 11 = Real.exp 11 := by rw [← Real.exp_natCast_mul]; norm_num
  have hnum : (55000 : ℝ) < (27 / 10 : ℝ) ^ 11 := by norm_num
  linarith

private lemma geometric_Icc_two_le (M : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ j ∈ Finset.Icc 2 M, r ^ (j + 1) ≤ r ^ 3 / (1 - r) := by
  by_cases hM : M < 2
  · have hemp : Finset.Icc 2 M = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0.le 3) (sub_nonneg.mpr hr1.le)
  · have hM2 : 2 ≤ M := Nat.le_of_not_lt hM
    have hmap : Finset.Icc 2 M = (Finset.range (M - 1)).map ⟨(· + 2), add_left_injective 2⟩ := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨j - 2, by omega, by omega⟩, fun ⟨i, _, _⟩ ↦ by omega⟩
    rw [hmap, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hfac : ∑ i ∈ Finset.range (M - 1), r ^ (i + 2 + 1) =
        r ^ 3 * ∑ i ∈ Finset.range (M - 1), r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show i + 2 + 1 = 3 + i by omega, pow_add]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hgeom : ∑ i ∈ Finset.range (M - 1), r ^ i = (1 - r ^ (M - 1)) / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      field_simp [hrm1, h1mr.ne']; ring
    rw [hfac, hgeom]
    have hpow : 0 ≤ r ^ (M - 1) := pow_nonneg hr0.le _
    have hdiv : (1 - r ^ (M - 1)) / (1 - r) ≤ 1 / (1 - r) :=
      (div_le_div_iff_of_pos_right h1mr).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hdiv (pow_nonneg hr0.le 3)).trans_eq (by ring)

private lemma spencer_bucket_tail_sum (M : ℕ) {lam r : ℝ} (hlam22 : 22 ≤ lam ^ 2)
    (hr_eq : r = Real.exp (-lam ^ 2 / 2)) :
    ∑ j ∈ Finset.Icc 2 M,
        2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2 ≤
      (1 / 1000 : ℝ) * r := by
  have hr_pos : 0 < r := hr_eq ▸ Real.exp_pos _
  have hr_lt_bound : r < 1 / 55000 := by
    have hle : r ≤ Real.exp (-11) := hr_eq ▸ Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-11) < 1 / 55000 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) exp_eleven_gt
    exact hle.trans_lt hinv
  have hr_lt_one : r < 1 := hr_lt_bound.trans (by norm_num)
  have htail_j_le : ∀ j ∈ Finset.Icc 2 M,
      2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2 ≤
        2 * r ^ (j + 1) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    set c : ℕ := (2 * j - 1) ^ 2
    have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    have hc_real : (c : ℝ) = (2 * (j : ℝ) - 1) ^ 2 := by
      have hj1 : 1 ≤ 2 * j := by omega
      have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj1]; push_cast; ring
      dsimp only [c]; rw [Nat.cast_pow, hcast]
    have hc_ge9 : (9 : ℝ) ≤ (c : ℝ) := by rw [hc_real]; nlinarith
    have hdiff_ge : (2 / 3 : ℝ) * (c : ℝ) ≤ (c : ℝ) - ((j : ℝ) + 1) := by
      rw [hc_real]; nlinarith
    let x : ℝ := lam ^ 2 / 2
    have hx11 : (11 : ℝ) ≤ x := by dsimp only [x]; linarith
    let y : ℝ := ((c : ℝ) - ((j : ℝ) + 1)) * x
    have hy_ge1 : 1 ≤ y := by
      have hy_ge66 : (66 : ℝ) ≤ y := by nlinarith
      linarith
    have hcx_le : 1 + (c : ℝ) * x ≤ 1 + (3 / 2 : ℝ) * y := by
      dsimp only [y]; nlinarith
    have hquad : 1 + (3 / 2 : ℝ) * y ≤ 1 + y + y ^ 2 / 2 := by nlinarith
    have hexp_poly : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hexp_mul : Real.exp y * r ^ c = r ^ (j + 1) := by
      have hrc : r ^ c = Real.exp (-(c : ℝ) * x) := by
        rw [hr_eq, ← Real.exp_natCast_mul]
        congr 1; dsimp only [x]; ring
      have hrj : r ^ (j + 1) = Real.exp (-((j : ℝ) + 1) * x) := by
        rw [hr_eq, ← Real.exp_natCast_mul]
        congr 1; dsimp only [x]; push_cast; ring
      rw [hrc, hrj, ← Real.exp_add]
      congr 1; dsimp only [y]; ring
    have h1 : (1 + (c : ℝ) * x) * r ^ c ≤ r ^ (j + 1) :=
      (mul_le_mul_of_nonneg_right (hcx_le.trans (hquad.trans hexp_poly))
        (pow_nonneg hr_pos.le _)).trans_eq hexp_mul
    change 2 * (1 + (c : ℝ) * x) * r ^ c ≤ 2 * r ^ (j + 1)
    linarith
  have hgeom_mul : 2 * (r ^ 3 / (1 - r)) ≤ (1 / 1000 : ℝ) * r := by
    have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hr2 : r ^ 2 ≤ (1 / 55000 : ℝ) ^ 2 := sq_le_sq' (by linarith) hr_lt_bound.le
    have hfrac : 2 * r ^ 2 / (1 - r) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac hr_pos.le
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (mul_comm _ _))
  calc ∑ j ∈ Finset.Icc 2 M,
        2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2
      ≤ ∑ j ∈ Finset.Icc 2 M, 2 * r ^ (j + 1) := Finset.sum_le_sum htail_j_le
    _ = 2 * ∑ j ∈ Finset.Icc 2 M, r ^ (j + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (r ^ 3 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geometric_Icc_two_le M hr_pos hr_lt_one) zero_le_two
    _ ≤ (1 / 1000 : ℝ) * r := hgeom_mul

/-- **Sub-Gaussian bucket entropy bound**: for nonempty finite $\iota$, $v : \iota \to \mathbb{R}$
with $\sum_k v_k^2 \le |\iota|$, $\lambda > 0$ with $\lambda^2 \ge 22$, and
$\Delta = \lambda \sqrt{|\iota|}$, the empirical Shannon entropy of `vecBucket Δ v` satisfies
$H(\mathrm{vecBucket}\,\Delta\,v) \le (\lambda^2 + 2001/1000)\,e^{-\lambda^2 / 2}$. -/
theorem uniformEntropy_vecBucket_le [Fintype ι] [DecidableEq ι] [Nonempty ι] {v : ι → ℝ}
    (hv : ∑ k : ι, (v k) ^ 2 ≤ (Fintype.card ι : ℝ)) {lam Δ : ℝ} (hlam_pos : 0 < lam)
    (hlam22 : 22 ≤ lam ^ 2) (hΔ : Δ = lam * √(Fintype.card ι : ℝ)) :
    uniformEntropy (vecBucket Δ v) ≤ (lam ^ 2 + 2001 / 1000) * Real.exp (-lam ^ 2 / 2) := by
  set m : ℕ := Fintype.card ι
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hΔ_pos : 0 < Δ := hΔ ▸ mul_pos hlam_pos hsqrt_pos
  let f : (ι → Bool) → ℤ := vecBucket Δ v
  let B : ℝ := ∑ k : ι, |v k|
  let M : ℕ := ⌈B / Δ⌉₊ + 1
  have hf_mem : ∀ b : ι → Bool, f b ∈ Finset.Icc (-M : ℤ) M := by
    intro b
    have habs : |∑ k : ι, v k * signVecOfBool b k| ≤ B := by
      calc |∑ k : ι, v k * signVecOfBool b k|
          ≤ ∑ k : ι, |v k * signVecOfBool b k| := Finset.abs_sum_le_sum_abs _ _
        _ = B := Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, (isSignVector_signVecOfBool b).abs_eq_one k, mul_one]
    have hnat : ((f b).natAbs : ℝ) ≤ (M : ℝ) :=
      (natAbs_vecBucket_le_abs_div hΔ_pos v b).trans
        ((div_le_div_of_nonneg_right habs hΔ_pos.le).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right ⌈B / Δ⌉₊ 1)))
    have hnat_nat : (f b).natAbs ≤ M := Nat.cast_le.mp hnat
    rw [Finset.mem_Icc]; omega
  set N : ℝ := (2 : ℝ) ^ m
  have hN_card : (Fintype.card (ι → Bool) : ℝ) = N := by simp [N, m]
  have hN_pos : 0 < N := by positivity
  let p : ℤ → ℝ := fun k ↦ ((Finset.univ.filter fun b : ι → Bool ↦ f b = k).card : ℝ) / N
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ by positivity
  have hp_sum : ∑ k ∈ Finset.Icc (-M : ℤ) M, p k = 1 := by
    simp only [p, ← Finset.sum_div]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.Icc (-M : ℤ) M) fun b _ ↦ hf_mem b
    have hnat : (Finset.univ : Finset (ι → Bool)).card = 2 ^ m := by simp [m]
    have hcard_eq : (∑ k ∈ Finset.Icc (-M : ℤ) M,
        ((Finset.univ.filter fun b : ι → Bool ↦ f b = k).card : ℝ)) = N := by
      rw [← Nat.cast_sum, ← hpart, hnat]
      push_cast; rfl
    rw [hcard_eq, div_self hN_pos.ne']
  have hent_eq : uniformEntropy f = ∑ k ∈ Finset.Icc (-M : ℤ) M, Real.negMulLog (p k) := by
    simpa only [hN_card, p] using uniformEntropy_eq_sum_negMulLog_of_subset f hf_mem
  rw [hent_eq, sum_Icc_neg_int M (fun k ↦ Real.negMulLog (p k))]
  rw [sum_Icc_neg_int M p] at hp_sum
  have h0_le : Real.negMulLog (p 0) ≤ ∑ j ∈ Finset.Icc 1 M, (p j + p (-j)) :=
    (Real.negMulLog_le_one_sub_self (hp_nn 0)).trans (by linarith)
  set r : ℝ := Real.exp (-lam ^ 2 / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_exp1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hr_lt_one : r < 1 := by
    rw [Real.exp_neg] at hr_lt_exp1
    exact hr_lt_exp1.trans_lt (inv_lt_one_of_one_lt₀ (by linarith [Real.exp_one_gt_two]))
  have htail_le : ∀ j : ℕ, 1 ≤ j →
      p j ≤ r ^ (2 * j - 1) ^ 2 ∧ p (-j) ≤ r ^ (2 * j - 1) ^ 2 := by
    intro j hj
    set c : ℕ := (2 * j - 1) ^ 2
    let u : ℝ := (2 * (j : ℝ) - 1) * Δ
    have hu_nn : 0 ≤ u := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      exact mul_nonneg (by linarith) hΔ_pos.le
    have hu_sq : -u ^ 2 / (2 * (m : ℝ)) = -(c : ℝ) * (lam ^ 2 / 2) := by
      dsimp only [u, c]
      have hj_nat : 1 ≤ 2 * j := by omega
      have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj_nat]; push_cast; ring
      rw [hΔ, Nat.cast_pow, hcast]
      have hmsq : (√(m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      calc -(((2 * (j : ℝ) - 1) * (lam * √(m : ℝ))) ^ 2) / (2 * (m : ℝ))
          = -((2 * (j : ℝ) - 1) ^ 2 * lam ^ 2 * (√(m : ℝ)) ^ 2) / (2 * (m : ℝ)) := by ring
        _ = -((2 * (j : ℝ) - 1) ^ 2 * lam ^ 2 * (m : ℝ)) / (2 * (m : ℝ)) := by rw [hmsq]
        _ = -((2 * (j : ℝ) - 1) ^ 2 : ℝ) * (lam ^ 2 / 2) := by field_simp [hm_pos.ne']
    have hr_pow : Real.exp (-u ^ 2 / (2 * (m : ℝ))) = r ^ c := by
      rw [hu_sq, show r ^ c = Real.exp ((c : ℝ) * (-lam ^ 2 / 2)) from
        (Real.exp_natCast_mul c (-lam ^ 2 / 2)).symm]
      congr 1; ring
    constructor
    · have hsub : (Finset.univ.filter fun b : ι → Bool ↦ f b = (j : ℤ)) ⊆
          Finset.univ.filter fun b : ι → Bool ↦ u ≤ ∑ k : ι, v k * signVecOfBool b k := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ b, mul_le_sum_of_vecBucket_pos hΔ_pos v (by omega) hb.2⟩
      have hcard := card_filter_sum_mul_signVecOfBool_ge_le hm_pos hv hu_nn
      have hle_filt : ((Finset.univ.filter fun b : ι → Bool ↦ f b = (j : ℤ)).card : ℝ) ≤
          N * r ^ c :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (hcard.trans_eq (by rw [hr_pow]))
      exact (div_le_iff₀ hN_pos).mpr (by simpa [mul_comm] using hle_filt)
    · have hsub : (Finset.univ.filter fun b : ι → Bool ↦ f b = -(j : ℤ)) ⊆
          Finset.univ.filter fun b : ι → Bool ↦ u ≤ -(∑ k : ι, v k * signVecOfBool b k) := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        have hneg := mul_le_neg_sum_of_vecBucket_neg hΔ_pos v (k := -(j : ℤ)) (by omega) hb.2
        simpa [u] using hneg
      have hcard := card_filter_sum_mul_signVecOfBool_le_neg_le hm_pos hv hu_nn
      have hle_filt : ((Finset.univ.filter fun b : ι → Bool ↦ f b = -(j : ℤ)).card : ℝ) ≤
          N * r ^ c :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (hcard.trans_eq (by rw [hr_pow]))
      exact (div_le_iff₀ hN_pos).mpr (by simpa [mul_comm] using hle_filt)
  have hterm_le : ∀ j : ℕ, 1 ≤ j →
      (p j + Real.negMulLog (p j)) + (p (-j) + Real.negMulLog (p (-j))) ≤
        2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2 := by
    intro j hj
    set c : ℕ := (2 * j - 1) ^ 2
    have hc1 : 1 ≤ c := Nat.one_le_pow 2 (2 * j - 1) (by omega)
    have hrc_le : r ^ c ≤ r := pow_le_of_le_one hr_pos.le hr_lt_one.le (by omega)
    have hrc_mem : r ^ c ∈ Set.Icc 0 (Real.exp (-1)) :=
      ⟨pow_nonneg hr_pos.le _, hrc_le.trans hr_lt_exp1⟩
    obtain ⟨hp1, hp2⟩ := htail_le j hj
    have hn1 : Real.negMulLog (p j) ≤ Real.negMulLog (r ^ c) :=
      monotoneOn_negMulLog_Icc_exp_neg_one ⟨hp_nn j, hp1.trans hrc_mem.2⟩ hrc_mem hp1
    have hn2 : Real.negMulLog (p (-j)) ≤ Real.negMulLog (r ^ c) :=
      monotoneOn_negMulLog_Icc_exp_neg_one ⟨hp_nn (-j), hp2.trans hrc_mem.2⟩ hrc_mem hp2
    have hneg_val : Real.negMulLog (r ^ c) = ((c : ℝ) * (lam ^ 2 / 2)) * r ^ c := by
      rw [Real.negMulLog_def]
      dsimp only
      rw [Real.log_pow, Real.log_exp]
      ring
    linarith [hp1, hp2, hn1, hn2, hneg_val]
  have hIcc_split : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_notMem : 1 ∉ Finset.Icc 2 M := by simp
  have hsum_step : ∑ j ∈ Finset.Icc 1 M,
        ((p j + Real.negMulLog (p j)) + (p (-j) + Real.negMulLog (p (-j)))) ≤
      (lam ^ 2 + 2) * r +
        ∑ j ∈ Finset.Icc 2 M,
          2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2 := by
    calc ∑ j ∈ Finset.Icc 1 M,
          ((p j + Real.negMulLog (p j)) + (p (-j) + Real.negMulLog (p (-j))))
        ≤ ∑ j ∈ Finset.Icc 1 M,
            2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_Icc.mp hj).1
      _ = (lam ^ 2 + 2) * r +
            ∑ j ∈ Finset.Icc 2 M,
              2 * (1 + (((2 * j - 1) ^ 2 : ℕ) : ℝ) * (lam ^ 2 / 2)) * r ^ (2 * j - 1) ^ 2 := by
            rw [hIcc_split, Finset.sum_insert h1_notMem]
            congr 1
            have hnat1 : (2 * 1 - 1) ^ 2 = 1 := by decide
            rw [hnat1, Nat.cast_one, pow_one]
            ring
  have htail_sum := spencer_bucket_tail_sum M hlam22 (rfl : r = Real.exp (-lam ^ 2 / 2))
  have hsum_add : (∑ j ∈ Finset.Icc 1 M, (Real.negMulLog (p j) + Real.negMulLog (p (-j)))) +
      ∑ j ∈ Finset.Icc 1 M, (p j + p (-j)) =
      ∑ j ∈ Finset.Icc 1 M,
        ((p j + Real.negMulLog (p j)) + (p (-j) + Real.negMulLog (p (-j)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Corollary of `Discrepancy.uniformEntropy_vecBucket_le` with slack constant $2 + 1/100$. -/
theorem uniformEntropy_vecBucket_le_add_cent [Fintype ι] [DecidableEq ι] [Nonempty ι] {v : ι → ℝ}
    (hv : ∑ k : ι, (v k) ^ 2 ≤ (Fintype.card ι : ℝ)) {lam Δ : ℝ} (hlam_pos : 0 < lam)
    (hlam22 : 22 ≤ lam ^ 2) (hΔ : Δ = lam * √(Fintype.card ι : ℝ)) :
    uniformEntropy (vecBucket Δ v) ≤ (lam ^ 2 + 2 + 1 / 100) * Real.exp (-lam ^ 2 / 2) := by
  have h := uniformEntropy_vecBucket_le hv hlam_pos hlam22 hΔ
  have hexp : 0 ≤ Real.exp (-lam ^ 2 / 2) := (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right (by norm_num : (2001 / 1000 : ℝ) ≤ 2 + 1 / 100) hexp]

/-- Key numerical entropy-budget inequality for Spencer's parameters: for $1 \le m \le n$ and
$\lambda = \sqrt{22 + \frac{23}{10} \log(n / m)}$,
$(\lambda^2 + 2001/1000) e^{-\lambda^2/2} \le \frac{9}{20000} \frac{m}{n}$. -/
lemma spencer_entropy_coeff_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let lam := √(22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / (m : ℝ)))
    (lam ^ 2 + 2001 / 1000) * Real.exp (-lam ^ 2 / 2) ≤ (9 / 20000 : ℝ) * ((m : ℝ) / (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm.trans hmn)
  let t : ℝ := Real.log ((n : ℝ) / (m : ℝ))
  have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmn))
  have hlam2 : (√(22 + (23 / 10 : ℝ) * t)) ^ 2 = 22 + (23 / 10 : ℝ) * t :=
    Real.sq_sqrt (by linarith)
  have hexp_mn : (m : ℝ) / (n : ℝ) = Real.exp (-t) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hm_pos), inv_div]
  have hexp11 : Real.exp (-11) ≤ 1 / 55000 := by
    rw [Real.exp_neg, one_div]
    exact (inv_strictAnti₀ (by norm_num) exp_eleven_gt).le
  have hbase : (24001 / 1000 + (23 / 10 : ℝ) * t) * Real.exp (-11) ≤
      (9 / 20000 : ℝ) * Real.exp ((3 / 20 : ℝ) * t) := by
    have hadd := Real.add_one_le_exp ((3 / 20 : ℝ) * t)
    have hmul1 : (24001 / 1000 + (23 / 10 : ℝ) * t) * Real.exp (-11) ≤
        (24001 / 1000 + (23 / 10 : ℝ) * t) * (1 / 55000) :=
      mul_le_mul_of_nonneg_left hexp11 (by linarith)
    have hmul2 : (24001 / 1000 + (23 / 10 : ℝ) * t) * (1 / 55000) ≤
        (9 / 20000 : ℝ) * (1 + (3 / 20 : ℝ) * t) := by linarith
    have hmul3 : (9 / 20000 : ℝ) * (1 + (3 / 20 : ℝ) * t) ≤
        (9 / 20000 : ℝ) * Real.exp ((3 / 20 : ℝ) * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    exact hmul1.trans (hmul2.trans hmul3)
  have hmul_exp := mul_le_mul_of_nonneg_right hbase (Real.exp_pos (-(23 / 20 : ℝ) * t)).le
  have hlhs_eq : (24001 / 1000 + (23 / 10 : ℝ) * t) * Real.exp (-11) *
      Real.exp (-(23 / 20 : ℝ) * t) =
      (22 + (23 / 10 : ℝ) * t + 2001 / 1000) * Real.exp (-(22 + (23 / 10 : ℝ) * t) / 2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    · ring
    · congr 1; ring
  have hrhs_eq : (9 / 20000 : ℝ) * Real.exp ((3 / 20 : ℝ) * t) *
      Real.exp (-(23 / 20 : ℝ) * t) = (9 / 20000 : ℝ) * ((m : ℝ) / (n : ℝ)) := by
    rw [mul_assoc, ← Real.exp_add, hexp_mn]
    congr 2; ring
  dsimp only
  rw [hlam2, ← hlhs_eq, ← hrhs_eq]
  exact hmul_exp

end BucketEntropyBound

/-! ### Section 3: Marton Partial-Coloring Step on Active Coordinate Subsets -/

section PartialColoringStep

/-- Stage-adaptive Spencer deviation multiplier
$\lambda_{n, m} = \sqrt{22 + \frac{23}{10} \log(n / m)}$. -/
noncomputable def spencerLam (n m : ℕ) : ℝ :=
  √(22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / (m : ℝ)))

/-- Explicit definitional formula for `Discrepancy.spencerLam`. -/
lemma spencerLam_def (n m : ℕ) :
    spencerLam n m = √(22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / (m : ℝ))) := rfl

/-- Nonnegativity of `Discrepancy.spencerLam`. -/
lemma spencerLam_nonneg (n m : ℕ) : 0 ≤ spencerLam n m := Real.sqrt_nonneg _

/-- For $1 \le m \le n$, `22 ≤ (spencerLam n m) ^ 2`. -/
lemma twentytwo_le_sq_spencerLam {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    22 ≤ (spencerLam n m) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
    Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmn))
  rw [spencerLam_def, Real.sq_sqrt (by linarith)]
  linarith

/-- Stage-adaptive Spencer discrepancy threshold
$\Delta_{n, m} = \lambda_{n, m} \sqrt{m}$. -/
noncomputable def spencerDelta (n m : ℕ) : ℝ :=
  spencerLam n m * √(m : ℝ)

/-- Explicit definitional formula for `Discrepancy.spencerDelta`. -/
lemma spencerDelta_def (n m : ℕ) :
    spencerDelta n m = spencerLam n m * √(m : ℝ) := rfl

/-- Nonnegativity of `Discrepancy.spencerDelta`. -/
lemma spencerDelta_nonneg (n m : ℕ) : 0 ≤ spencerDelta n m :=
  mul_nonneg (spencerLam_nonneg n m) (Real.sqrt_nonneg _)

/-- Combined square-root form of `Discrepancy.spencerDelta` when $1 \le m \le n$. -/
lemma spencerDelta_eq_sqrt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    spencerDelta n m = √((m : ℝ) * (22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
    Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmn))
  rw [spencerDelta_def, spencerLam_def, ← Real.sqrt_mul (by linarith), mul_comm]

/-- **Marton partial-coloring step for real vectors**: given $r \le n$ vectors in $[-1, 1]^n$
($1 \le n$) and a nonempty active subset $Y \subseteq \mathrm{Fin}\,n$, there exists a partial sign
vector $\chi$ supported on $Y$ coloring at least $\frac{97}{100}|Y|$ coordinates with discrepancy
at most `spencerDelta n Y.card` on every row. -/
theorem exists_partial_coloring_spencer {r n : ℕ} (hrn : r ≤ n) (hn : 1 ≤ n)
    (a : Fin r → Fin n → ℝ) (ha : ∀ i j, |a i j| ≤ 1) {Y : Finset (Fin n)} (hY : Y.Nonempty) :
    ∃ χ : Fin n → ℝ, IsPartialSignVector χ ∧ (∀ j ∉ Y, χ j = 0) ∧
      (97 / 100 : ℝ) * (Y.card : ℝ) ≤ ∑ j ∈ Y, |χ j| ∧
      ∀ i : Fin r, |∑ j ∈ Y, χ j * a i j| ≤ spencerDelta n Y.card := by
  classical
  set m : ℕ := Y.card
  have hm_pos : 1 ≤ m := hY.card_pos
  have hmn : m ≤ n := by
    calc m = Y.card := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Y
      _ = n := Fintype.card_fin n
  let e : Y ≃ Fin m := (Fintype.equivFin Y).trans (finCongr (Fintype.card_coe Y))
  let Δ : ℝ := spencerDelta n m
  let lam : ℝ := spencerLam n m
  have hlam22 : 22 ≤ lam ^ 2 := twentytwo_le_sq_spencerLam hm_pos hmn
  have hlam_pos : 0 < lam := by
    by_contra! hle
    have hnonneg : 0 ≤ lam := spencerLam_nonneg n m
    have h0 : lam = 0 := le_antisymm hle hnonneg
    rw [h0] at hlam22
    norm_num at hlam22
  have hΔ_eq : Δ = lam * √(Fintype.card (Fin m) : ℝ) := by
    simp [Δ, spencerDelta_def, lam]
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq]
    exact mul_pos hlam_pos (Real.sqrt_pos.mpr (by simpa using hm_real_pos))
  let v : Fin r → Fin m → ℝ := fun i t ↦ a i (e.symm t).val
  have hv_sq : ∀ i : Fin r, ∑ t : Fin m, (v i t) ^ 2 ≤ (Fintype.card (Fin m) : ℝ) := by
    intro i
    calc ∑ t : Fin m, (v i t) ^ 2
        ≤ ∑ _t : Fin m, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have habs : |v i t| ≤ 1 := ha i (e.symm t).val
            nlinarith [abs_le.mp habs]
      _ = (Fintype.card (Fin m) : ℝ) := by simp
  let jointMap : (Fin m → Bool) → (Fin r → ℤ) := fun b i ↦ vecBucket Δ (v i) b
  have hH_le : uniformEntropy jointMap ≤ (9 / 20000 : ℝ) * (m : ℝ) := by
    have h_each : ∀ i : Fin r,
        uniformEntropy (fun b : Fin m → Bool ↦ vecBucket Δ (v i) b) ≤
          (9 / 20000 : ℝ) * ((m : ℝ) / (n : ℝ)) := fun i ↦ by
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
      have h1 := uniformEntropy_vecBucket_le (hv_sq i) hlam_pos hlam22 hΔ_eq
      have h2 := spencer_entropy_coeff_le hm_pos hmn
      exact h1.trans h2
    calc uniformEntropy jointMap
        ≤ ∑ i : Fin r, uniformEntropy (fun b : Fin m → Bool ↦ vecBucket Δ (v i) b) :=
            uniformEntropy_pi_le _
      _ ≤ ∑ _i : Fin r, (9 / 20000 : ℝ) * ((m : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ h_each i
      _ = (r : ℝ) * ((9 / 20000 : ℝ) * ((m : ℝ) / (n : ℝ))) := by simp
      _ ≤ (n : ℝ) * ((9 / 20000 : ℝ) * ((m : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hrn) (by positivity)
      _ = (9 / 20000 : ℝ) * (m : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
            field_simp [hn_ne]
  obtain ⟨y, hy⟩ := exists_card_fiber_ge_mul_exp_neg_uniformEntropy jointMap
  let Fib : Finset (Fin m → Bool) := Finset.univ.filter fun b ↦ jointMap b = y
  have hFib_ge : (2 : ℝ) ^ m * Real.exp (-(9 / 20000 : ℝ) * (m : ℝ)) ≤ (Fib.card : ℝ) := by
    have hcard_dom : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
    calc (2 : ℝ) ^ m * Real.exp (-(9 / 20000 : ℝ) * (m : ℝ))
        ≤ (Fintype.card (Fin m → Bool) : ℝ) * Real.exp (-uniformEntropy jointMap) := by
            rw [hcard_dom]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ (Fib.card : ℝ) := hy
  have hFib_ne : Fib.Nonempty := by
    have hpos : 0 < (Fib.card : ℝ) := (mul_pos (by positivity) (Real.exp_pos _)).trans_le hFib_ge
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨b₁, hb₁, b₀, hb₀, hdist⟩ :=
    exists_mem_hammingDist_ge_of_exp_le_card hFib_ne (by norm_num) hFib_ge
  have hcoeff : 1 - √(2 * (9 / 20000 : ℝ)) = (97 / 100 : ℝ) := by
    have hsq : √(2 * (9 / 20000 : ℝ)) = 3 / 100 := by
      rw [show (2 * (9 / 20000 : ℝ)) = (3 / 100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  rw [hcoeff] at hdist
  let χ₀ : Y → ℝ := fun k ↦ (signVecOfBool b₁ (e k) - signVecOfBool b₀ (e k)) / 2
  have hχ₀ : IsPartialSignVector χ₀ :=
    ((isSignVector_signVecOfBool b₁).comp e).isPartialSignVector_half_sub
      ((isSignVector_signVecOfBool b₀).comp e)
  let χ : Fin n → ℝ := extendFromSet (Y : Set (Fin n)) χ₀ 0
  refine ⟨χ, isPartialSignVector_extendFromSet_zero hχ₀,
    fun j hj ↦ extendFromSet_of_notMem χ₀ 0 (by simpa using hj), ?_, ?_⟩
  · have hmass : ∑ j ∈ Y, |χ j| = (hammingDist b₁ b₀ : ℝ) := by
      calc ∑ j ∈ Y, |χ j|
          = ∑ k : Y, |χ k.val| := (Finset.sum_coe_sort Y fun j ↦ |χ j|).symm
        _ = ∑ k : Y, |χ₀ k| := Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [χ]
            rw [extendFromSet_of_mem χ₀ 0 (Finset.mem_coe.mpr k.property)]
            rfl
        _ = ∑ t : Fin m, |(signVecOfBool b₁ t - signVecOfBool b₀ t) / 2| :=
            Fintype.sum_equiv e (fun k ↦ |χ₀ k|)
              (fun t ↦ |(signVecOfBool b₁ t - signVecOfBool b₀ t) / 2|)
              fun k ↦ by simp [χ₀]
        _ = (hammingDist b₁ b₀ : ℝ) := by
            have hhalf := (isSignVector_signVecOfBool b₁).isPartialSignVector_half_sub
              (isSignVector_signVecOfBool b₀)
            rw [hhalf.sum_abs_eq_card_filter Finset.univ, hammingDist]
            congr 2
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [IsSignVector.half_sub_ne_zero_iff_ne]
            cases hb1 : b₁ t <;> cases hb0 : b₀ t <;> simp [hb1, hb0] <;> norm_num
    exact hmass ▸ hdist
  · intro i
    have hsum_eq : ∑ j ∈ Y, χ j * a i j =
        ∑ t : Fin m, v i t * ((signVecOfBool b₁ t - signVecOfBool b₀ t) / 2) := by
      calc ∑ j ∈ Y, χ j * a i j
          = ∑ k : Y, χ k.val * a i k.val := (Finset.sum_coe_sort Y fun j ↦ χ j * a i j).symm
        _ = ∑ k : Y, χ₀ k * a i k.val := Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [χ]
            rw [extendFromSet_of_mem χ₀ 0 (Finset.mem_coe.mpr k.property)]
            rfl
        _ = ∑ t : Fin m, v i t * ((signVecOfBool b₁ t - signVecOfBool b₀ t) / 2) :=
            Fintype.sum_equiv e (fun k ↦ χ₀ k * a i k.val)
              (fun t ↦ v i t * ((signVecOfBool b₁ t - signVecOfBool b₀ t) / 2))
              fun k ↦ by simp [χ₀, v, mul_comm]
    rw [hsum_eq]
    have hbucket₁ : vecBucket Δ (v i) b₁ = y i :=
      congr_fun (Finset.mem_filter.mp hb₁).2 i
    have hbucket₀ : vecBucket Δ (v i) b₀ = y i :=
      congr_fun (Finset.mem_filter.mp hb₀).2 i
    exact abs_half_sub_le_of_vecBucket_eq hΔ_pos (v i) (hbucket₁.trans hbucket₀.symm)

/-- Small-subset full-sign coloring step: when $1 \le |Y| \le 20$ and $|Y| \le n$, assigning sign
$+1$ to every $j \in Y$ achieves discrepancy at most $|Y| \le \sqrt{20}\sqrt{|Y|} \le
\mathrm{spencerDelta}\,n\,|Y|$. -/
lemma spencer_small_card_step {r n : ℕ} (a : Fin r → Fin n → ℝ) (ha : ∀ i j, |a i j| ≤ 1)
    {Y : Finset (Fin n)} (hY : Y.Nonempty) (hY20 : Y.card ≤ 20) (hYn : Y.card ≤ n) :
    let χ : Fin n → ℝ := fun j ↦ if j ∈ Y then 1 else 0
    IsSignVectorOn (Y : Set (Fin n)) χ ∧
      ∀ i : Fin r, |∑ j ∈ Y, χ j * a i j| ≤ spencerDelta n Y.card := by
  intro χ
  refine ⟨⟨fun j hj ↦ Or.inl (by simp [χ, Finset.mem_coe.mp hj]),
    fun j hj ↦ by simp [χ, show j ∉ Y from fun h ↦ hj (Finset.mem_coe.mpr h)]⟩, fun i ↦ ?_⟩
  have hle_card : |∑ j ∈ Y, χ j * a i j| ≤ (Y.card : ℝ) := by
    calc |∑ j ∈ Y, χ j * a i j|
        ≤ ∑ j ∈ Y, |χ j * a i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Y, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
          simp only [χ, hj, ↓reduceIte, one_mul]; exact ha i j
      _ = (Y.card : ℝ) := by simp
  have hm_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hsqrt_le : √(Y.card : ℝ) ≤ √(20 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hY20)
  have h20_le : √(20 : ℝ) ≤ spencerLam n Y.card := by
    rw [spencerLam_def]
    have hlog : 0 ≤ Real.log ((n : ℝ) / (Y.card : ℝ)) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hYn))
    exact Real.sqrt_le_sqrt (by linarith)
  calc |∑ j ∈ Y, χ j * a i j|
      ≤ (Y.card : ℝ) := hle_card
    _ = √(Y.card : ℝ) * √(Y.card : ℝ) := (Real.mul_self_sqrt hm_pos.le).symm
    _ ≤ spencerLam n Y.card * √(Y.card : ℝ) :=
        mul_le_mul_of_nonneg_right (hsqrt_le.trans h20_le) (Real.sqrt_nonneg _)
    _ = spencerDelta n Y.card := rfl

end PartialColoringStep

/-! ### Section 4: Stage Decay, Geometric Sum Bound, and Spencer's Theorem -/

section SpencerTheorem

private lemma monotoneOn_spencerDelta_real {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (fun x : ℝ ↦ √(x * (22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / x))))
      (Set.Ioc 0 (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun x ↦ x * (22 + (23 / 10 : ℝ) * Real.log (n : ℝ)) -
    (23 / 10 : ℝ) * (x * Real.log x)
  have hg_cont : ContinuousOn g (Set.Ioc 0 (n : ℝ)) :=
    ((continuous_id'.mul continuous_const).sub
      (continuous_const.mul Real.continuous_mul_log)).continuousOn
  have hg_deriv : ∀ x ∈ interior (Set.Ioc 0 (n : ℝ)),
      HasDerivWithinAt g ((22 + (23 / 10 : ℝ) * Real.log (n : ℝ)) -
        (23 / 10 : ℝ) * (Real.log x + 1)) (interior (Set.Ioc 0 (n : ℝ))) x := by
    intro x hx
    rw [interior_Ioc, Set.mem_Ioo] at hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (22 + (23 / 10 : ℝ) * Real.log (n : ℝ)))
        (22 + (23 / 10 : ℝ) * Real.log (n : ℝ)) x := by
      simpa using (hasDerivAt_id' x).mul_const (22 + (23 / 10 : ℝ) * Real.log (n : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ (23 / 10 : ℝ) * (t * Real.log t))
        ((23 / 10 : ℝ) * (Real.log x + 1)) x :=
      (Real.hasDerivAt_mul_log hx.1.ne').const_mul (23 / 10 : ℝ)
    exact (h1.fun_sub h2).hasDerivWithinAt
  have hg_mono : MonotoneOn g (Set.Ioc 0 (n : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (n : ℝ)) hg_cont hg_deriv ?_
    intro x hx
    rw [interior_Ioc, Set.mem_Ioo] at hx
    have hlog : Real.log x ≤ Real.log (n : ℝ) := Real.log_le_log hx.1 hx.2.le
    linarith
  have heq : ∀ x ∈ Set.Ioc (0 : ℝ) (n : ℝ),
      x * (22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / x)) = g x := by
    intro x hx
    rw [Real.log_div hn_pos.ne' hx.1.ne']
    dsimp only [g]; ring
  intro x hx y hy hxy
  refine Real.sqrt_le_sqrt ?_
  rw [heq x hx, heq y hy]
  exact hg_mono hx hy hxy

private lemma log_hundred_div_three_bound :
    (23 / 10 : ℝ) * Real.log (100 / 3) ≤ 81 / 10 := by
  have h100 : Real.log (100 / 3 : ℝ) = 2 * Real.log 10 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h10 : Real.log 10 < 23026 / 10000 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h3 : 10986 / 10000 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  rw [h100]
  linarith

private lemma four_mul_two_pow_ge (t : ℕ) (ht : 4 ≤ t) :
    22 + (81 / 10 : ℝ) * (t : ℝ) ≤ 4 * (2 : ℝ) ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
      have hpow : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith

private lemma spencer_geometric_sum_le_six (k : ℕ) :
    ∑ t ∈ Finset.range k, (√(3 / 100 : ℝ)) ^ t * √(22 + (81 / 10 : ℝ) * (t : ℝ)) ≤ 6 := by
  let a : ℕ → ℝ := fun t ↦ (√(3 / 100 : ℝ)) ^ t * √(22 + (81 / 10 : ℝ) * (t : ℝ))
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by positivity
  have h0 : a 0 ≤ 47 / 10 := by
    dsimp only [a]; simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have h1 : a 1 ≤ 96 / 100 := by
    dsimp only [a]; simp only [pow_one, Nat.cast_one, mul_one]
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : a 2 ≤ 186 / 1000 := by
    dsimp only [a]
    rw [Nat.cast_ofNat, Real.sq_sqrt (by norm_num)]
    have hsq : √(22 + (81 / 10 : ℝ) * 2) ≤ 62 / 10 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have h3 : a 3 ≤ 36 / 1000 := by
    dsimp only [a]
    have hpow : (√(3 / 100 : ℝ)) ^ 3 = (3 / 100 : ℝ) * √(3 / 100 : ℝ) := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [hpow, mul_assoc, ← Real.sqrt_mul (by norm_num)]
    have hsq : √((3 / 100 : ℝ) * (22 + (81 / 10 : ℝ) * (3 : ℕ))) ≤ 12 / 10 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hsqrt_two_pow : ∀ t : ℕ, √((2 : ℝ) ^ t) = (√2) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have htail_pt : ∀ t, 4 ≤ t → a t ≤ 2 * (1 / 4 : ℝ) ^ t := by
    intro t ht
    have h22 : √(22 + (81 / 10 : ℝ) * (t : ℝ)) ≤ 2 * (√2) ^ t := by
      calc √(22 + (81 / 10 : ℝ) * (t : ℝ))
          ≤ √(4 * (2 : ℝ) ^ t) := Real.sqrt_le_sqrt (four_mul_two_pow_ge t ht)
        _ = √4 * √((2 : ℝ) ^ t) := Real.sqrt_mul (by norm_num) _
        _ = 2 * (√2) ^ t := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, hsqrt_two_pow]
    have hprod_base : √(3 / 100 : ℝ) * √2 ≤ 1 / 4 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc a t = (√(3 / 100 : ℝ)) ^ t * √(22 + (81 / 10 : ℝ) * (t : ℝ)) := rfl
      _ ≤ (√(3 / 100 : ℝ)) ^ t * (2 * (√2) ^ t) :=
          mul_le_mul_of_nonneg_left h22 (pow_nonneg (Real.sqrt_nonneg _) t)
      _ = 2 * (√(3 / 100 : ℝ) * √2) ^ t := by rw [mul_pow]; ring
      _ ≤ 2 * (1 / 4 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod_base t) zero_le_two
  have h4_sum : ∑ t ∈ Finset.range 4, a t ≤ 5882 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    linarith
  by_cases hk4 : k ≤ 4
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk4)
      fun t _ _ ↦ ha_nn t).trans (h4_sum.trans (by norm_num))
  · have hk_gt : 4 ≤ k := Nat.le_of_not_ge hk4
    have hsplit : Finset.range k = Finset.range 4 ∪ Finset.Ico 4 k := by
      ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 k) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
    have htail_sum : ∑ t ∈ Finset.Ico 4 k, a t ≤ 1 / 96 := by
      have hgeom : ∑ t ∈ Finset.Ico 4 k, (1 / 4 : ℝ) ^ t ≤ 1 / 192 := by
        have hmap : Finset.Ico 4 k =
            (Finset.range (k - 4)).map ⟨(· + 4), add_left_injective 4⟩ := by
          ext t
          simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          exact ⟨fun ht ↦ ⟨t - 4, by omega, by omega⟩, fun ⟨i, _, _⟩ ↦ by omega⟩
        rw [hmap, Finset.sum_map]
        dsimp only [Function.Embedding.coeFn_mk]
        have hfac : ∑ i ∈ Finset.range (k - 4), (1 / 4 : ℝ) ^ (i + 4) =
            (1 / 4 : ℝ) ^ 4 * ∑ i ∈ Finset.range (k - 4), (1 / 4 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [add_comm, pow_add]
        rw [hfac, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        rw [show ((1 / 4 : ℝ) ^ (k - 4) - 1) / (1 / 4 - 1) =
            (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k - 4)) by ring]
        have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ (k - 4) := pow_nonneg (by norm_num) _
        nlinarith
      calc ∑ t ∈ Finset.Ico 4 k, a t
          ≤ ∑ t ∈ Finset.Ico 4 k, 2 * (1 / 4 : ℝ) ^ t :=
              Finset.sum_le_sum fun t ht ↦ htail_pt t (Finset.mem_Ico.mp ht).1
        _ = 2 * ∑ t ∈ Finset.Ico 4 k, (1 / 4 : ℝ) ^ t := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (1 / 192) := mul_le_mul_of_nonneg_left hgeom zero_le_two
        _ = 1 / 96 := by norm_num
    rw [hsplit, Finset.sum_union hdisj]
    linarith

private lemma exists_isSignVectorOn_vector_of_partial_coloring {α : Type*} {r : ℕ}
    {X : Finset α} (a : Fin r → α → ℝ) {γ : ℝ} (hγ : 0 < γ) {δ : ℕ → ℝ}
    (hstep : ∀ Y : Finset α, Y ⊆ X → Y.Nonempty →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ x ∉ Y, χ x = 0) ∧
        γ * (Y.card : ℝ) ≤ ∑ x ∈ Y, |χ x| ∧ ∀ i : Fin r, |∑ x ∈ Y, χ x * a i x| ≤ δ Y.card) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
      (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ X.card) ∧
      (∀ h0 : 0 < k, m ⟨0, h0⟩ = X.card) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < k,
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
      IsSignVectorOn (X : Set α) χ ∧
      ∀ i : Fin r, |∑ x ∈ X, χ x * a i x| ≤ ∑ j : Fin k, δ (m j) := by
  classical
  have hmain : ∀ n : ℕ, ∀ Y : Finset α, Y.card = n → Y ⊆ X →
      ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
        (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ Y.card) ∧
        (∀ h0 : 0 < k, m ⟨0, h0⟩ = Y.card) ∧
        (∀ j : ℕ, ∀ hj : j + 1 < k,
          (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
        IsSignVectorOn (Y : Set α) χ ∧
        ∀ i : Fin r, |∑ x ∈ Y, χ x * a i x| ≤ ∑ j : Fin k, δ (m j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hcard hYX
      by_cases hY : Y.Nonempty
      · obtain ⟨χ₀, hχ₀, hsupp₀, hmass₀, hdisc₀⟩ := hstep Y hYX hY
        let Z : Finset α := Y.filter fun x ↦ χ₀ x = 0
        have hZY : Z ⊆ Y := Finset.filter_subset _ _
        let S : Finset α := Y.filter fun x ↦ χ₀ x ≠ 0
        have hcard_part : Z.card + S.card = Y.card := Finset.card_filter_add_card_filter_not _
        have hS_mass : γ * (Y.card : ℝ) ≤ (S.card : ℝ) := by
          simpa only [S, hχ₀.sum_abs_eq_card_filter Y] using hmass₀
        have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
        have hSpos : 0 < S.card := Nat.cast_pos.mp ((mul_pos hγ hYpos).trans_le hS_mass)
        have hZlt : Z.card < n := by omega
        have hZ_geom : (Z.card : ℝ) ≤ (1 - γ) * (Y.card : ℝ) := by
          have hsum_real : (Z.card : ℝ) + (S.card : ℝ) = (Y.card : ℝ) := by
            exact_mod_cast hcard_part
          linarith
        obtain ⟨k', m', χ', hm'_bounds, hm'0, hm'_geom, hχ', hdisc'⟩ :=
          ih Z.card hZlt Z rfl (hZY.trans hYX)
        refine ⟨k' + 1, Fin.cons Y.card m', χ₀ + χ', ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.cases ⟨hY.card_pos, le_rfl⟩
            (fun i ↦ ⟨(hm'_bounds i).1, (hm'_bounds i).2.trans (Finset.card_le_card hZY)⟩) j
        · intro _; simp
        · intro j hj
          cases j with
          | zero =>
            have hk' : 0 < k' := by omega
            have hcons1 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨1, hj⟩ = m' ⟨0, hk'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨0, hk'⟩
            have hcons0 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨0, Nat.lt_of_succ_lt hj⟩ =
                Y.card := rfl
            rw [hcons1, hcons0, hm'0 hk']
            exact hZ_geom
          | succ j' =>
            have hj' : j' + 1 < k' := by omega
            have hcons1 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1 + 1, hj⟩ =
                m' ⟨j' + 1, hj'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1, hj'⟩
            have hcons0 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1, Nat.lt_of_succ_lt hj⟩ =
                m' ⟨j', Nat.lt_of_succ_lt hj'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨j', Nat.lt_of_succ_lt hj'⟩
            rw [hcons1, hcons0]
            exact hm'_geom j' hj'
        · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have hxY : x ∈ Y := Finset.mem_coe.mp hx
            by_cases hx0 : χ₀ x = 0
            · have hxZ : x ∈ (Z : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxY, hx0⟩)
              simpa [Pi.add_apply, hx0] using hχ'.1 x hxZ
            · have hxnotZ : x ∉ (Z : Set α) := by simp [Z, hx0]
              have hχ'0 : χ' x = 0 := hχ'.2 x hxnotZ
              rcases hχ₀ x with h1 | h0 | hm1
              · exact Or.inl (by simp [Pi.add_apply, h1, hχ'0])
              · exact absurd h0 hx0
              · exact Or.inr (by simp [Pi.add_apply, hm1, hχ'0])
          · have hxY : x ∉ Y := fun h ↦ hx (Finset.mem_coe.mpr h)
            have hxZ : x ∉ (Z : Set α) := fun h ↦ hxY (hZY (Finset.mem_coe.mp h))
            simp [Pi.add_apply, hsupp₀ x hxY, hχ'.2 x hxZ]
        · intro i
          have hsum_χ' : ∑ x ∈ Y, χ' x * a i x = ∑ x ∈ Z, χ' x * a i x := by
            refine (Finset.sum_subset hZY fun x _ hxZ ↦ ?_).symm
            have hxnotZ : x ∉ (Z : Set α) := fun h ↦ hxZ (Finset.mem_coe.mp h)
            rw [hχ'.2 x hxnotZ, zero_mul]
          rw [Fin.sum_univ_succ]
          calc |∑ x ∈ Y, (χ₀ + χ') x * a i x|
              = |(∑ x ∈ Y, χ₀ x * a i x) + ∑ x ∈ Y, χ' x * a i x| := by
                simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            _ = |(∑ x ∈ Y, χ₀ x * a i x) + ∑ x ∈ Z, χ' x * a i x| := by rw [hsum_χ']
            _ ≤ |∑ x ∈ Y, χ₀ x * a i x| + |∑ x ∈ Z, χ' x * a i x| := abs_add_le _ _
            _ ≤ δ Y.card + ∑ j : Fin k', δ (m' j) := add_le_add (hdisc₀ i) (hdisc' i)
      · rw [Finset.not_nonempty_iff_eq_empty] at hY
        subst hY
        refine ⟨0, Fin.elim0, 0, fun j ↦ j.elim0, fun h0 ↦ absurd h0 (Nat.not_lt_zero 0),
          fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_, fun i ↦ by simp⟩
        simp
  exact hmain X.card X rfl Finset.Subset.rfl

/-- **Spencer's Six Standard Deviations Theorem (rectangular $r \le n$ form)**: for $1 \le n$,
$r \le n$, and any real matrix $a : \mathrm{Fin}\,r \to \mathrm{Fin}\,n \to \mathbb{R}$ with
$|a_{i, j}| \le 1$, there exists a sign vector $x \in \{-1, 1\}^n$ such that
$\bigl|\sum_{j} x_j a_{i, j}\bigr| \le 6 \sqrt{n}$ for every $i \in \mathrm{Fin}\,r$. -/
theorem spencer_six_standard_deviations_of_le {r n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n)
    (a : Fin r → Fin n → ℝ) (ha : ∀ i j, |a i j| ≤ 1) :
    ∃ x : Fin n → ℝ, IsSignVector x ∧ ∀ i : Fin r, |∑ j : Fin n, x j * a i j| ≤ 6 * √n := by
  obtain ⟨k, m, x, hm_bounds, hm0, hm_geom, hx_on, hdisc⟩ :=
    exists_isSignVectorOn_vector_of_partial_coloring (X := (Finset.univ : Finset (Fin n)))
      a (γ := 97 / 100) (by norm_num) (δ := spencerDelta n)
      fun Y _ hY ↦ exists_partial_coloring_spencer hrn hn a ha hY
  have hx : IsSignVector x := isSignVectorOn_univ_iff.mp (by simpa using hx_on)
  have hm_decay : ∀ (t : ℕ) (ht : t < k), (m ⟨t, ht⟩ : ℝ) ≤ (3 / 100 : ℝ) ^ t * (n : ℝ) := by
    intro t ht
    induction t with
    | zero =>
      have h0 : 0 < k := ht
      have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
      simp [hm0 h0, hcard]
    | succ t' ih =>
      have ht' : t' < k := Nat.lt_of_succ_lt ht
      have hstep := hm_geom t' ht
      rw [show (1 - (97 / 100 : ℝ)) = 3 / 100 by norm_num] at hstep
      calc (m ⟨t' + 1, ht⟩ : ℝ)
          ≤ (3 / 100 : ℝ) * (m ⟨t', ht'⟩ : ℝ) := hstep
        _ ≤ (3 / 100 : ℝ) * ((3 / 100 : ℝ) ^ t' * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih ht') (by norm_num)
        _ = (3 / 100 : ℝ) ^ (t' + 1) * (n : ℝ) := by rw [pow_succ']; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmono := monotoneOn_spencerDelta_real hn
  have hsqrt_pow_decay : ∀ t : ℕ, √((3 / 100 : ℝ) ^ t) = (√(3 / 100 : ℝ)) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hterm_le : ∀ j : Fin k,
      spencerDelta n (m j) ≤
        √(n : ℝ) * ((√(3 / 100 : ℝ)) ^ j.val * √(22 + (81 / 10 : ℝ) * (j.val : ℝ))) := by
    intro j
    have hj_lo : 1 ≤ m j := (hm_bounds j).1
    have hj_hi : m j ≤ n := by simpa using (hm_bounds j).2
    have hm_mem : (m j : ℝ) ∈ Set.Ioc 0 (n : ℝ) :=
      ⟨Nat.cast_pos.mpr hj_lo, by exact_mod_cast hj_hi⟩
    have hpow_pos : 0 < (3 / 100 : ℝ) ^ j.val * (n : ℝ) := by positivity
    have hpow_le : (3 / 100 : ℝ) ^ j.val * (n : ℝ) ≤ (n : ℝ) :=
      mul_le_of_le_one_left hn_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hdecay : (m j : ℝ) ≤ (3 / 100 : ℝ) ^ j.val * (n : ℝ) := hm_decay j.val j.isLt
    have hle_real := hmono hm_mem ⟨hpow_pos, hpow_le⟩ hdecay
    rw [spencerDelta_eq_sqrt hj_lo hj_hi]
    refine hle_real.trans ?_
    have hdiv_eq : (n : ℝ) / ((3 / 100 : ℝ) ^ j.val * (n : ℝ)) = (100 / 3 : ℝ) ^ j.val := by
      rw [mul_comm ((3 / 100 : ℝ) ^ j.val), ← div_div, div_self hn_pos.ne', one_div, ← inv_pow]
      norm_num
    have hlog_eq : Real.log ((n : ℝ) / ((3 / 100 : ℝ) ^ j.val * (n : ℝ))) =
        (j.val : ℝ) * Real.log (100 / 3) := by
      rw [hdiv_eq, Real.log_pow]
    have hlog_bound : (23 / 10 : ℝ) * ((j.val : ℝ) * Real.log (100 / 3)) ≤
        (81 / 10 : ℝ) * (j.val : ℝ) := by
      have h := mul_le_mul_of_nonneg_left log_hundred_div_three_bound (Nat.cast_nonneg j.val)
      linarith
    calc √(((3 / 100 : ℝ) ^ j.val * (n : ℝ)) *
          (22 + (23 / 10 : ℝ) * Real.log ((n : ℝ) / ((3 / 100 : ℝ) ^ j.val * (n : ℝ)))))
        = √(((3 / 100 : ℝ) ^ j.val * (n : ℝ)) *
            (22 + (23 / 10 : ℝ) * ((j.val : ℝ) * Real.log (100 / 3)))) := by rw [hlog_eq]
      _ ≤ √(((3 / 100 : ℝ) ^ j.val * (n : ℝ)) * (22 + (81 / 10 : ℝ) * (j.val : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le)
      _ = √(n : ℝ) * ((√(3 / 100 : ℝ)) ^ j.val * √(22 + (81 / 10 : ℝ) * (j.val : ℝ))) := by
            rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul hn_pos.le,
              hsqrt_pow_decay]
            ring
  have hsum_le : ∑ j : Fin k, spencerDelta n (m j) ≤ 6 * √(n : ℝ) := by
    calc ∑ j : Fin k, spencerDelta n (m j)
        ≤ ∑ j : Fin k,
            √(n : ℝ) * ((√(3 / 100 : ℝ)) ^ j.val * √(22 + (81 / 10 : ℝ) * (j.val : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = √(n : ℝ) * ∑ j : Fin k,
            (√(3 / 100 : ℝ)) ^ j.val * √(22 + (81 / 10 : ℝ) * (j.val : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
      _ = √(n : ℝ) * ∑ t ∈ Finset.range k,
            (√(3 / 100 : ℝ)) ^ t * √(22 + (81 / 10 : ℝ) * (t : ℝ)) := by
            congr 1
            exact Fin.sum_univ_eq_sum_range
              (fun t ↦ (√(3 / 100 : ℝ)) ^ t * √(22 + (81 / 10 : ℝ) * (t : ℝ))) k
      _ ≤ √(n : ℝ) * 6 :=
            mul_le_mul_of_nonneg_left (spencer_geometric_sum_le_six k) (Real.sqrt_nonneg _)
      _ = 6 * √(n : ℝ) := mul_comm _ _
  refine ⟨x, hx, fun i ↦ ?_⟩
  simpa using (hdisc i).trans hsum_le

/-- **Spencer's Six Standard Deviations Theorem**: for every $n \ge 1$ and every real matrix
$a : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{R}$ with $|a_{i, j}| \le 1$, there exists a
sign vector $x \in \{-1, 1\}^n$ such that $\bigl|\sum_j x_j a_{i, j}\bigr| \le 6 \sqrt{n}$ for all
$i \in \mathrm{Fin}\,n$. -/
theorem spencer_six_standard_deviations {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j, |a i j| ≤ 1) :
    ∃ x : Fin n → ℝ, IsSignVector x ∧ ∀ i, |∑ j, x j * a i j| ≤ 6 * √n :=
  spencer_six_standard_deviations_of_le hn le_rfl a ha

/-- General `[Fintype]` form of **Spencer's Six Standard Deviations Theorem**: if
$1 \le |\iota|$ and $|\kappa| \le |\iota|$, any matrix $a : \kappa \to \iota \to \mathbb{R}$ with
$|a_{i, j}| \le 1$ admits a sign vector $x \in \{-1, 1\}^\iota$ with discrepancy at most
$6 \sqrt{|\iota|}$. -/
theorem spencer_six_standard_deviations_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hne : 1 ≤ Fintype.card ι) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (a : κ → ι → ℝ) (ha : ∀ i j, |a i j| ≤ 1) :
    ∃ x : ι → ℝ, IsSignVector x ∧ ∀ i : κ, |∑ j : ι, x j * a i j| ≤ 6 * √(Fintype.card ι) := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let a' : Fin (Fintype.card κ) → Fin (Fintype.card ι) → ℝ := fun i j ↦ a (eκ.symm i) (eι.symm j)
  obtain ⟨x', hx', hbound⟩ := spencer_six_standard_deviations_of_le hne hcard a'
    fun i j ↦ ha (eκ.symm i) (eι.symm j)
  refine ⟨x' ∘ eι, hx'.comp eι, fun i ↦ ?_⟩
  have heq : ∑ j : ι, (x' ∘ eι) j * a i j = ∑ j' : Fin (Fintype.card ι), x' j' * a' (eκ i) j' :=
    Fintype.sum_equiv eι (fun j ↦ (x' ∘ eι) j * a i j)
      (fun j' ↦ x' j' * a' (eκ i) j') fun j ↦ by simp [a']
  rw [heq]
  exact hbound (eκ i)

/-- Set-system form of **Spencer's Six Standard Deviations Theorem**: any finite family
$\mathcal{A} : \mathrm{Finset}\,(\mathrm{Finset}\,\alpha)$ over `[Fintype α]` with
$|\mathcal{A}| \le |\alpha|$ satisfies `HasSetDiscrepancyAtMost (𝒜 : Set (Finset α))
(6 * √(Fintype.card α))`. -/
theorem spencer_six_standard_deviations_finset {α : Type*} [Fintype α]
    (𝒜 : Finset (Finset α)) (h𝒜 : 𝒜.card ≤ Fintype.card α) :
    HasSetDiscrepancyAtMost (𝒜 : Set (Finset α)) (6 * √(Fintype.card α)) := by
  classical
  by_cases hα : Fintype.card α = 0
  · have h𝒜0 : 𝒜 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hα ▸ h𝒜))
    rw [h𝒜0, Finset.coe_empty]
    exact ⟨fun _ ↦ 1, isSignVector_const_one α, fun _ hmem ↦ False.elim hmem⟩
  · have hne : 1 ≤ Fintype.card α := Nat.pos_of_ne_zero hα
    let a : 𝒜 → α → ℝ := fun S j ↦ if j ∈ S.val then 1 else 0
    have ha : ∀ S j, |a S j| ≤ 1 := fun S j ↦ by
      dsimp only [a]; split_ifs <;> norm_num
    obtain ⟨x, hx, hbound⟩ := spencer_six_standard_deviations_fintype hne
      (by simpa [Fintype.card_coe] using h𝒜) a ha
    refine hasSetDiscrepancyAtMost_iff.mpr ⟨x, hx, fun S hS ↦ ?_⟩
    have hsum : ∑ j ∈ S, x j = ∑ j : α, x j * a ⟨S, hS⟩ j := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_; simp [a, hj]
      · intro j _ hj; simp [a, hj]
    rw [hsum]
    exact hbound ⟨S, hS⟩

/-- Set-discrepancy upper bound: if $|\mathcal{A}| \le |\alpha|$, then
$\mathrm{disc}(\mathcal{A}) \le 6 \sqrt{|\alpha|}$. -/
theorem setDiscrepancy_le_six_sqrt {α : Type*} [Fintype α]
    (𝒜 : Finset (Finset α)) (h𝒜 : 𝒜.card ≤ Fintype.card α) :
    setDiscrepancy (𝒜 : Set (Finset α)) ≤ 6 * √(Fintype.card α) :=
  setDiscrepancy_le_of_hasSetDiscrepancyAtMost (by positivity)
    (spencer_six_standard_deviations_finset 𝒜 h𝒜)

end SpencerTheorem

/-! ### Section 5: Real Hadamard Lower Bounds and Hajela Complex Sign Discrepancy -/

section HadamardAndHajela

/-- **Parseval identity for real Hadamard matrices**: for any real Hadamard matrix
$H \in M_\iota(\mathbb{R})$ (`Matrix.IsHadamard`) and any sign vector $x \in \{-1, 1\}^\iota$,
$\sum_{i \in \iota} \bigl(\sum_{j \in \iota} x_j H_{i, j}\bigr)^2 = |\iota|^2$. -/
theorem sum_sq_eq_hadamard_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHadamard) {x : ι → ℝ} (hx : IsSignVector x) :
    ∑ i : ι, (∑ j : ι, x j * H i j) ^ 2 = (Fintype.card ι : ℝ) ^ 2 := by
  calc ∑ i : ι, (∑ j : ι, x j * H i j) ^ 2
      = ∑ i : ι, ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * x j₂ * (H i j₁ * H i j₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
    _ = ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * x j₂ * ∑ i : ι, H i j₁ * H i j₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * x j₂ * ((H.conjTranspose * H) j₁ j₂) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          simp [Matrix.mul_apply]
    _ = ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * x j₂ *
          (if j₁ = j₂ then (Fintype.card ι : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [hH.conjTranspose_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> simp
    _ = ∑ j₁ : ι, x j₁ * x j₁ * (Fintype.card ι : ℝ) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; simp
    _ = ∑ _j₁ : ι, (Fintype.card ι : ℝ) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [show x j₁ * x j₁ = (x j₁) ^ 2 from (sq (x j₁)).symm, hx.sq_eq_one j₁, one_mul]
    _ = (Fintype.card ι : ℝ) ^ 2 := by simp [sq]

/-- **Unconditional real Hadamard lower bound** (general `[Fintype ι]`): for any nonempty real
Hadamard matrix $H \in M_\iota(\mathbb{R})$ and any sign vector $x \in \{-1, 1\}^\iota$, there
exists $i \in \iota$ with $\sqrt{|\iota|} \le \bigl|\sum_j x_j H_{i, j}\bigr|$. -/
theorem hadamard_discrepancy_ge_sqrt_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHadamard) {x : ι → ℝ} (hx : IsSignVector x) :
    ∃ i : ι, √(Fintype.card ι : ℝ) ≤ |∑ j : ι, x j * H i j| := by
  by_contra! hlt
  have hsq_lt : ∀ i : ι, (∑ j : ι, x j * H i j) ^ 2 < (Fintype.card ι : ℝ) := by
    intro i
    have hmul := mul_self_lt_mul_self (abs_nonneg _) (hlt i)
    rwa [← sq, sq_abs, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul
  have hsum_lt : ∑ i : ι, (∑ j : ι, x j * H i j) ^ 2 < ∑ _i : ι, (Fintype.card ι : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hsq_lt i
  rw [sum_sq_eq_hadamard_real hH hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sq]
    at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Unconditional real Hadamard lower bound**: for any $n \ge 1$, any real Hadamard matrix
$H \in M_n(\mathbb{R})$, and any sign vector $x \in \{-1, 1\}^n$, there exists $i \in
\mathrm{Fin}\,n$ with $\sqrt{n} \le \bigl|\sum_j x_j H_{i, j}\bigr|$. -/
theorem hadamard_discrepancy_ge_sqrt {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHadamard) {x : Fin n → ℝ} (hx : IsSignVector x) :
    ∃ i : Fin n, √(n : ℝ) ≤ |∑ j : Fin n, x j * H i j| := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using hadamard_discrepancy_ge_sqrt_fintype hH hx

/-- Explicit $2 \times 2$ real Hadamard matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
def hadamardMatrixTwoReal : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Explicit evaluation of `Discrepancy.hadamardMatrixTwoReal`. -/
lemma hadamardMatrixTwoReal_apply (i j : Fin 2) :
    hadamardMatrixTwoReal i j = if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- `Discrepancy.hadamardMatrixTwoReal` is a real Hadamard matrix. -/
lemma isHadamard_hadamardMatrixTwoReal : hadamardMatrixTwoReal.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hadamardMatrixTwoReal_apply, Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMatrixTwoReal_apply, one_add_one_eq_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMatrixTwoReal_apply, one_add_one_eq_two]

/-- **Hajela's real-sign complex vector balancing theorem** (derived from
`spencer_six_standard_deviations` at dimension $2n$): for every $n \in \mathbb{N}$ and every
complex matrix $a : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{C}$ with $\|a_{i, j}\| \le 1$,
there exists a real sign vector $x \in \{-1, 1\}^n$ such that
$\bigl\|\sum_j x_j \overline{a_{i, j}}\bigr\| \le 12 \sqrt{n}$ for every $i \in \mathrm{Fin}\,n$.
-/
theorem hajela_complex_sign_discrepancy_le {n : ℕ} (a : Fin n → Fin n → ℂ)
    (ha : ∀ i j, ‖a i j‖ ≤ 1) :
    ∃ x : Fin n → ℝ, IsSignVector x ∧ ∀ i : Fin n, ‖∑ j : Fin n, (x j : ℂ) * star (a i j)‖ ≤
      12 * √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩
  · let b : Fin (2 * n) → Fin (2 * n) → ℝ := fun i j ↦
      if hj : j.val < n then
        if hi : i.val < n then (a ⟨i.val, hi⟩ ⟨j.val, hj⟩).re
        else (a ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩).im
      else 0
    have hb : ∀ i j, |b i j| ≤ 1 := fun i j ↦ by
      dsimp only [b]
      split_ifs with hj hi
      · exact (Complex.abs_re_le_norm _).trans (ha ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      · exact (Complex.abs_im_le_norm _).trans (ha ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩)
      · norm_num
    obtain ⟨y, hy, hbound⟩ :=
      spencer_six_standard_deviations (show 1 ≤ 2 * n by omega) b hb
    let x : Fin n → ℝ := fun j ↦ y ⟨j.val, by omega⟩
    have hx : IsSignVector x := fun j ↦ hy ⟨j.val, by omega⟩
    refine ⟨x, hx, fun i ↦ ?_⟩
    let z : ℂ := ∑ j : Fin n, (x j : ℂ) * star (a i j)
    have hsplit : ∀ f : Fin (2 * n) → ℝ,
        (∀ j : Fin (2 * n), n ≤ j.val → f j = 0) →
        ∑ j : Fin (2 * n), f j = ∑ j : Fin n, f ⟨j.val, by omega⟩ := by
      intro f hf0
      let e : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
      · refine Finset.sum_congr rfl fun j _ ↦ rfl
      · intro j _ hj
        apply hf0 j
        by_contra! hlt
        exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hre_eq : z.re = ∑ j : Fin (2 * n), y j * b ⟨i.val, by omega⟩ j := by
      have h1 : z.re = ∑ j : Fin n, x j * (a i j).re := by
        simp [z, Complex.re_sum]
      rw [h1, hsplit (fun j ↦ y j * b ⟨i.val, by omega⟩ j) fun j hj ↦ by
        simp [b, Nat.not_lt.mpr hj]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, b, j.isLt, i.isLt]
    have him_eq : -z.im = ∑ j : Fin (2 * n), y j * b ⟨i.val + n, by omega⟩ j := by
      have h1 : -z.im = ∑ j : Fin n, x j * (a i j).im := by
        simp [z, Complex.im_sum, Finset.sum_neg_distrib]
      rw [h1, hsplit (fun j ↦ y j * b ⟨i.val + n, by omega⟩ j) fun j hj ↦ by
        simp [b, Nat.not_lt.mpr hj]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot : ¬ i.val + n < n := by omega
      simp [x, b, j.isLt, hnot]
    have hre_le : |z.re| ≤ 6 * √((2 * n : ℕ) : ℝ) := hre_eq ▸ hbound ⟨i.val, by omega⟩
    have him_le : |z.im| ≤ 6 * √((2 * n : ℕ) : ℝ) := by
      rw [← abs_neg, him_eq]
      exact hbound ⟨i.val + n, by omega⟩
    have hsq_le : ‖z‖ ^ 2 ≤ (12 * √(n : ℝ)) ^ 2 := by
      have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h1 : z.re ^ 2 ≤ 72 * (n : ℝ) := by
        have hsq := sq_le_sq' (abs_le.mp hre_le).1 (abs_le.mp hre_le).2
        calc z.re ^ 2 ≤ (6 * √((2 * n : ℕ) : ℝ)) ^ 2 := hsq
          _ = 36 * (√((2 * n : ℕ) : ℝ)) ^ 2 := by ring
          _ = 36 * (2 * (n : ℝ)) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
          _ = 72 * (n : ℝ) := by ring
      have h2 : z.im ^ 2 ≤ 72 * (n : ℝ) := by
        have hsq := sq_le_sq' (abs_le.mp him_le).1 (abs_le.mp him_le).2
        calc z.im ^ 2 ≤ (6 * √((2 * n : ℕ) : ℝ)) ^ 2 := hsq
          _ = 36 * (√((2 * n : ℕ) : ℝ)) ^ 2 := by ring
          _ = 36 * (2 * (n : ℝ)) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
          _ = 72 * (n : ℝ) := by ring
      have hrhs : (12 * √(n : ℝ)) ^ 2 = 144 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      linarith
    exact Real.le_sqrt_of_sq_le hsq_le |>.trans_eq (Real.sqrt_sq (by positivity))

end HadamardAndHajela

end Discrepancy
