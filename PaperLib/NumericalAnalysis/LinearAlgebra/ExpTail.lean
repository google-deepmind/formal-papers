module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed

/-!
# Truncated Exponential Remainders and Matrix-Weighted Gram Tail Bounds

1. **Truncated Taylor remainders `NormedSpace.expTail`**: for $a$ in a topological ring $\mathbb{A}$
   and $N \in \mathbb{N}$,
   $\mathrm{expTail}_N(a) = \exp(a) - \sum_{k=0}^{N-1} \frac{1}{k!} a^k$,
   satisfying $\mathrm{expTail}_0(a) = \exp(a)$, $\mathrm{expTail}_1(a) = \exp(a) - 1$, and
   $\mathrm{expTail}_N(a) = \sum_{k=0}^\infty \frac{1}{(k + N)!} a^{k+N} = a^N \varphi_N(a)$ via
   `NumericalAnalysis.phiSeries`, with scalar-parameter differentiation and norm-instance-free
   matrix and matrix-vector specializations.
2. **Scalar and matrix-weighted Gram exponential tails (`Real` and `Matrix`)**: scalar factorial
   tail bounds for $\sum_{k=0}^\infty r^{k+M} / (k+M)!$ and its square, and for
   $Y \in \mathbb{K}^{n \times p}$, $S \in \mathbb{K}^{p \times p}$ over an `RCLike` field,
   positive semidefinite weighted Gram terms `Matrix.gramExpTerm`, partial sums
   `Matrix.gramExpPartial`, and infinite tails `Matrix.gramExpTail`, with exact `ℓ²`
   operator-norm and Euclidean bilinear truncation bounds.

## Main declarations

- `Real.summable_pow_div_factorial_add`, `Real.tsum_pow_div_factorial_ge_le`,
  `Real.summable_pow_sq_div_factorial_sq_add`, `Real.tsum_pow_sq_div_factorial_sq_le_sq`,
  `Real.tsum_pow_sq_div_factorial_sq_ge_le`: scalar exponential tail bounds.
- `NormedSpace.expTail`, `NormedSpace.expTail_def`, `NormedSpace.expTail_eq_sub_sum`,
  `NormedSpace.expTail_zero`, `NormedSpace.expTail_succ`, `NormedSpace.expTail_apply_zero_succ`,
  `NormedSpace.expTail_zero_apply_zero`, `NormedSpace.commute_expTail`,
  `NormedSpace.hasSum_expTail`, `NormedSpace.expTail_eq_tsum`,
  `NormedSpace.expTail_eq_tsum_of_algebra`, `NormedSpace.expTail_eq_pow_mul_phiSeries`,
  `NormedSpace.expTail_eq_phiSeries_mul_pow`, `NormedSpace.norm_expTail_succ_le`:
  truncated exponential remainder, $\varphi$-series factorization, and norm bound.
- `NormedSpace.hasDerivAt_expTail_zero_smul`, `NormedSpace.hasDerivAt_expTail_succ_smul`,
  `NormedSpace.iteratedDeriv_exp_smul`, `NormedSpace.iteratedDeriv_exp_smul_zero`,
  `NormedSpace.iteratedDeriv_expTail_smul`, `NormedSpace.iteratedDeriv_expTail_smul_zero`:
  first and iterated scalar-parameter derivatives of $\theta \mapsto \mathrm{expTail}_N(\theta a)$.
- `NormedSpace.matrix_hasSum_expTail`, `NormedSpace.matrix_expTail_eq_pow_mul_phiSeries`,
  `NormedSpace.matrix_expTail_eq_phiSeries_mul_pow`,
  `NormedSpace.hasDerivAt_mulVec_expTail_zero_smul`,
  `NormedSpace.hasDerivAt_mulVec_expTail_succ_smul`,
  `NormedSpace.iteratedDeriv_mulVec_expTail_smul`,
  `NormedSpace.iteratedDeriv_mulVec_expTail_smul_zero`,
  `NormedSpace.iteratedDeriv_mulVec_exp_smul_zero`,
  `NormedSpace.hasDerivAt_mul_expTail_succ_smul_apply`,
  `NormedSpace.iteratedDeriv_mul_expTail_smul_apply_zero`:
  norm-instance-free matrix and matrix-vector specializations.
- `Matrix.gramExpTerm`, `Matrix.gramExpPartial`, `Matrix.gramExpTail`,
  `Matrix.gramExpPartial_eq_zero_of_lt`, `Matrix.posSemidef_gramExpTerm`,
  `Matrix.posSemidef_gramExpPartial`, `Matrix.summable_gramExpTerm`,
  `Matrix.posSemidef_gramExpTail`, `Matrix.gramExpTail_eq_gramExpPartial_add`,
  `Matrix.l2_opNorm_gramExpTerm_le`, `Matrix.l2_opNorm_gramExpTail_le`,
  `Matrix.norm_dotProduct_star_gramExpTail_mulVec_le`,
  `Matrix.norm_inner_gramExpTail_sub_gramExpPartial_le`:
  Gram exponential tail series, semidefiniteness, splitting, and Euclidean truncation bounds.
- `Matrix.exists_expTail_ne_zero_and_eq_zero_fin_two`,
  `Matrix.exists_gramExpTail_posSemidef_ne_zero_fin_two`: nontrivial `Fin 2` witnesses.
-/

@[expose] public section

open scoped Matrix

/-! ### Scalar Exponential Tail Bounds -/

namespace Real

/-- The shifted exponential power series $\sum_{k=0}^\infty r^{k+M} / (k+M)!$ is summable for
every $r \in \mathbb{R}$ and $M \in \mathbb{N}$. -/
theorem summable_pow_div_factorial_add (r : ℝ) (M : ℕ) :
    Summable fun k : ℕ ↦ r ^ (k + M) / ((k + M).factorial : ℝ) :=
  (Real.summable_pow_div_factorial r).comp_injective (add_left_injective M)

/-- Exponential tail bound: for $r \ge 0$ and $M \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{r^{k+M}}{(k+M)!} \le \exp(r) \frac{r^M}{M!}$. -/
theorem tsum_pow_div_factorial_ge_le {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    (∑' k : ℕ, r ^ (k + M) / ((k + M).factorial : ℝ)) ≤
      Real.exp r * (r ^ M / (M.factorial : ℝ)) := by
  have hterm (k : ℕ) :
      r ^ (k + M) / ((k + M).factorial : ℝ) ≤
        (r ^ k / (k.factorial : ℝ)) * (r ^ M / (M.factorial : ℝ)) := by
    have hfac : (k.factorial : ℝ) * (M.factorial : ℝ) ≤ ((k + M).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (k + M))
        (Nat.factorial_mul_factorial_dvd_factorial_add k M)
    rw [pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hr k) (pow_nonneg hr M))
      (by positivity) hfac
  calc ∑' k : ℕ, r ^ (k + M) / ((k + M).factorial : ℝ)
      ≤ ∑' k : ℕ, (r ^ k / (k.factorial : ℝ)) * (r ^ M / (M.factorial : ℝ)) :=
        (summable_pow_div_factorial_add r M).tsum_le_tsum hterm
          ((Real.summable_pow_div_factorial r).mul_right _)
    _ = (∑' k : ℕ, r ^ k / (k.factorial : ℝ)) * (r ^ M / (M.factorial : ℝ)) := tsum_mul_right
    _ = Real.exp r * (r ^ M / (M.factorial : ℝ)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Summability of the squared shifted exponential series
$\sum_{k=0}^\infty r^{2(k+M)} / ((k+M)!)^2$ for every $r \in \mathbb{R}$ and $M \in \mathbb{N}$. -/
theorem summable_pow_sq_div_factorial_sq_add (r : ℝ) (M : ℕ) :
    Summable fun k : ℕ ↦ r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun k ↦ |r| ^ (k + M) / ((k + M).factorial : ℝ)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (pow_nonneg (abs_nonneg r) _) (Nat.cast_nonneg _)
  have ha_sum : Summable a := summable_pow_div_factorial_add |r| M
  refine (ha_sum.mul_left (∑' j, a j)).of_nonneg_of_le (fun k ↦ by
      rw [mul_comm 2, pow_mul]; positivity) fun k ↦ ?_
  rw [show r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2) = a k * a k by
    dsimp only [a]
    rw [div_mul_div_comm, ← sq, ← sq, ← pow_mul, mul_comm (k + M) 2, pow_mul, pow_mul, sq_abs]]
  exact mul_le_mul_of_nonneg_right (ha_sum.le_tsum k fun j _ ↦ ha_nn j) (ha_nn k)

/-- Comparison of the squared shifted exponential series with the square of the linear tail:
for $r \ge 0$ and $M \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{r^{2(k+M)}}{((k+M)!)^2} \le
\left(\sum_{k=0}^\infty \frac{r^{k+M}}{(k+M)!}\right)^2$. -/
theorem tsum_pow_sq_div_factorial_sq_le_sq {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    (∑' k : ℕ, r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2)) ≤
      (∑' k : ℕ, r ^ (k + M) / ((k + M).factorial : ℝ)) ^ 2 := by
  let a : ℕ → ℝ := fun k ↦ r ^ (k + M) / ((k + M).factorial : ℝ)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)
  have ha_sum : Summable a := summable_pow_div_factorial_add r M
  have hle : ∀ k, r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2) ≤ (∑' j, a j) * a k := by
    intro k
    rw [show r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2) = a k * a k by
      dsimp only [a]; rw [div_mul_div_comm, ← sq, ← sq, ← pow_mul, mul_comm (k + M) 2]]
    exact mul_le_mul_of_nonneg_right (ha_sum.le_tsum k fun j _ ↦ ha_nn j) (ha_nn k)
  calc ∑' k : ℕ, r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2)
      ≤ ∑' k : ℕ, (∑' j, a j) * a k :=
        (summable_pow_sq_div_factorial_sq_add r M).tsum_le_tsum hle (ha_sum.mul_left _)
    _ = (∑' j, a j) * (∑' k, a k) := tsum_mul_left
    _ = (∑' k : ℕ, r ^ (k + M) / ((k + M).factorial : ℝ)) ^ 2 := (sq _).symm

/-- Squared exponential tail bound: for $r \ge 0$ and $M \in \mathbb{N}$,
$\sum_{k=0}^\infty \frac{r^{2(k+M)}}{((k+M)!)^2} \le \frac{\exp(2r)\, r^{2M}}{(M!)^2}$. -/
theorem tsum_pow_sq_div_factorial_sq_ge_le {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    (∑' k : ℕ, r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2)) ≤
      Real.exp (2 * r) * r ^ (2 * M) / ((M.factorial : ℝ) ^ 2) := by
  have hsum_nn : 0 ≤ ∑' k : ℕ, r ^ (k + M) / ((k + M).factorial : ℝ) :=
    tsum_nonneg fun k ↦ div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)
  calc ∑' k : ℕ, r ^ (2 * (k + M)) / (((k + M).factorial : ℝ) ^ 2)
      ≤ (∑' k : ℕ, r ^ (k + M) / ((k + M).factorial : ℝ)) ^ 2 :=
        tsum_pow_sq_div_factorial_sq_le_sq hr M
    _ ≤ (Real.exp r * (r ^ M / (M.factorial : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hsum_nn (tsum_pow_div_factorial_ge_le hr M) 2
    _ = Real.exp (2 * r) * r ^ (2 * M) / ((M.factorial : ℝ) ^ 2) := by
        rw [mul_pow, div_pow, ← exp_natCast_mul, Nat.cast_ofNat, ← pow_mul, mul_comm M 2,
          mul_div_assoc]

end Real

/-! ### Truncated Taylor Remainder of the Exponential Map -/

namespace NormedSpace

section Topological

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- Truncated Taylor remainder of `NormedSpace.exp` dropping the first $N$ terms:
$\mathrm{expTail}_N(a) = \exp(a) - \sum_{k=0}^{N-1} \frac{1}{k!} a^k$.
When `𝔸` carries a `ℚ`-algebra structure the subtraction uses the unique `ℚ`-algebra action;
otherwise `expTail 0 a = 1` and `expTail (N + 1) a = 0`. -/
@[no_expose]
noncomputable def expTail (N : ℕ) (a : 𝔸) : 𝔸 := by
  classical
  exact if h : Nonempty (Algebra ℚ 𝔸) then
    let _ := h.some
    NormedSpace.exp a - ∑ k ∈ Finset.range N, ((k.factorial : ℚ)⁻¹) • a ^ k
  else if N = 0 then 1 else 0

/-- Formula for `expTail` over any characteristic-zero field `𝕂` acting on `𝔸`:
$\mathrm{expTail}_N(a) = \exp(a) - \sum_{k=0}^{N-1} \frac{1}{k!} a^k$. -/
theorem expTail_eq_sub_sum (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂] [Algebra 𝕂 𝔸]
    (N : ℕ) (a : 𝔸) :
    expTail N a = NormedSpace.exp a - ∑ k ∈ Finset.range N, ((k.factorial : 𝕂)⁻¹) • a ^ k := by
  unfold expTail
  have hne : Nonempty (Algebra ℚ 𝔸) := ⟨RestrictScalars.algebra ℚ 𝕂 𝔸⟩
  rw [dite_eq_left hne]
  dsimp only
  let _ : Algebra ℚ 𝔸 := hne.some
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (inv_natCast_smul_eq 𝕂 ℚ k.factorial (a ^ k)).symm

/-- Definitional formula for `expTail` over a topological `ℚ`-algebra. -/
theorem expTail_def [Algebra ℚ 𝔸] (N : ℕ) (a : 𝔸) :
    expTail N a = NormedSpace.exp a - ∑ k ∈ Finset.range N, ((k.factorial : ℚ)⁻¹) • a ^ k :=
  expTail_eq_sub_sum ℚ N a

/-- Dropping zero terms leaves `NormedSpace.exp` unchanged: $\mathrm{expTail}_0(a) = \exp(a)$. -/
@[simp, grind =]
theorem expTail_zero (a : 𝔸) : expTail 0 a = NormedSpace.exp a := by
  obtain h | ⟨⟨_⟩⟩ := isEmpty_or_nonempty (Algebra ℚ 𝔸)
  · unfold expTail
    rw [dite_eq_right (not_nonempty_iff.mpr h), ite_eq_left rfl,
      NormedSpace.exp_of_isEmpty_algebra_rat]
  · rw [expTail_def, Finset.range_zero, Finset.sum_empty, sub_zero]

/-- Step-down recurrence for `expTail` over any characteristic-zero field `𝕂` acting on `𝔸`:
$\mathrm{expTail}_{N+1}(a) = \mathrm{expTail}_N(a) - \frac{1}{N!} a^N$. -/
theorem expTail_succ_of_algebra (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂] [Algebra 𝕂 𝔸]
    (N : ℕ) (a : 𝔸) :
    expTail (N + 1) a = expTail N a - ((N.factorial : 𝕂)⁻¹) • a ^ N := by
  rw [expTail_eq_sub_sum 𝕂, expTail_eq_sub_sum 𝕂, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- Step-down recurrence for `expTail` over a topological `ℚ`-algebra:
$\mathrm{expTail}_{N+1}(a) = \mathrm{expTail}_N(a) - \frac{1}{N!} a^N$. -/
theorem expTail_succ [Algebra ℚ 𝔸] (N : ℕ) (a : 𝔸) :
    expTail (N + 1) a = expTail N a - ((N.factorial : ℚ)⁻¹) • a ^ N :=
  expTail_succ_of_algebra ℚ N a

/-- At $0$, every positive-order exponential tail vanishes: $\mathrm{expTail}_{N+1}(0) = 0$. -/
@[simp, grind =]
theorem expTail_apply_zero_succ (N : ℕ) : expTail (N + 1) (0 : 𝔸) = 0 := by
  obtain h | ⟨⟨_⟩⟩ := isEmpty_or_nonempty (Algebra ℚ 𝔸)
  · unfold expTail
    rw [dite_eq_right (not_nonempty_iff.mpr h), ite_eq_right (Nat.succ_ne_zero N)]
  · rw [expTail_def, NormedSpace.exp_zero, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [zero_pow hk, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0

/-- At $0$, the zeroth exponential tail equals $1$: $\mathrm{expTail}_0(0) = 1$. -/
theorem expTail_zero_apply_zero : expTail 0 (0 : 𝔸) = 1 := by
  rw [expTail_zero, NormedSpace.exp_zero]

/-- Commutation preservation: if $a$ commutes with $b$ in a Hausdorff topological ring, then
$\mathrm{expTail}_N(a)$ commutes with $b$. -/
theorem commute_expTail [T2Space 𝔸] (N : ℕ) {a b : 𝔸}
    (h : Commute a b) : Commute (expTail N a) b := by
  obtain hEmpty | ⟨⟨_⟩⟩ := isEmpty_or_nonempty (Algebra ℚ 𝔸)
  · unfold expTail
    rw [dite_eq_right (not_nonempty_iff.mpr hEmpty)]
    split_ifs
    · exact Commute.one_left b
    · exact Commute.zero_left b
  · rw [expTail_def]
    exact h.exp_left.sub_left
      (Commute.sum_left (Finset.range N) _ b fun k _ ↦ (h.pow_left k).smul_left _)

/-- Every element $a$ of a Hausdorff topological ring commutes with $\mathrm{expTail}_N(a)$. -/
theorem commute_expTail_self [T2Space 𝔸] (N : ℕ) (a : 𝔸) :
    Commute (expTail N a) a :=
  commute_expTail N (Commute.refl a)

end Topological

section NormedRat

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- Convergent series representation of `expTail` in any complete normed `ℚ`-algebra:
$\sum_{k=0}^\infty \frac{1}{(k + N)!} a^{k + N} = \mathrm{expTail}_N(a)$. -/
theorem hasSum_expTail (N : ℕ) (a : 𝔸) :
    HasSum (fun k : ℕ ↦ (((k + N).factorial : ℚ)⁻¹) • a ^ (k + N)) (expTail N a) := by
  rw [expTail_def]
  refine (hasSum_nat_add_iff' N).mpr ?_
  rw [NormedSpace.exp_eq_tsum_rat]
  exact (NormedSpace.expSeries_summable' (𝕂 := ℚ) a).hasSum

/-- Infinite-sum formula for `expTail` in any complete normed `ℚ`-algebra. -/
theorem expTail_eq_tsum (N : ℕ) (a : 𝔸) :
    expTail N a = ∑' k : ℕ, (((k + N).factorial : ℚ)⁻¹) • a ^ (k + N) :=
  (hasSum_expTail N a).tsum_eq.symm

/-- Infinite-sum formula for `expTail` over any field `𝕂` acting on a complete normed
`ℚ`-algebra `𝔸`. -/
theorem expTail_eq_tsum_of_algebra (𝕂 : Type*) [Field 𝕂] [Algebra 𝕂 𝔸]
    (N : ℕ) (a : 𝔸) :
    expTail N a = ∑' k : ℕ, (((k + N).factorial : 𝕂)⁻¹) • a ^ (k + N) := by
  rw [expTail_eq_tsum]
  exact tsum_congr fun k ↦ (inv_natCast_smul_eq 𝕂 ℚ (k + N).factorial (a ^ (k + N))).symm

/-- Left $\varphi$-series factorization:
$\mathrm{expTail}_N(a) = a^N \varphi_N(a)$ in any complete normed `ℚ`-algebra. -/
theorem expTail_eq_pow_mul_phiSeries (N : ℕ) (a : 𝔸) :
    expTail N a = a ^ N * NumericalAnalysis.phiSeries N a := by
  have hmul : HasSum (fun k : ℕ ↦ (((k + N).factorial : ℚ)⁻¹) • a ^ (k + N))
      (a ^ N * NumericalAnalysis.phiSeries N a) :=
    ((NumericalAnalysis.hasSum_phiSeries N a).mul_left (a ^ N)).congr_fun fun k ↦ by
      rw [Algebra.mul_smul_comm, ← pow_add, add_comm N k]
  exact (hasSum_expTail N a).unique hmul

/-- Right $\varphi$-series factorization:
$\mathrm{expTail}_N(a) = \varphi_N(a) a^N$ in any complete normed `ℚ`-algebra. -/
theorem expTail_eq_phiSeries_mul_pow (N : ℕ) (a : 𝔸) :
    expTail N a = NumericalAnalysis.phiSeries N a * a ^ N := by
  rw [expTail_eq_pow_mul_phiSeries, ((NumericalAnalysis.commute_phiSeries_self N a).pow_right N).eq]

/-- Banach-algebra norm tail bound for positive-order `expTail`:
$\Vert \mathrm{expTail}_{N+1}(a) \Vert \le
\exp(\Vert a \Vert) \frac{\Vert a \Vert^{N+1}}{(N+1)!}$. -/
theorem norm_expTail_succ_le (N : ℕ) (a : 𝔸) :
    ‖expTail (N + 1) a‖ ≤
      Real.exp ‖a‖ * (‖a‖ ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  have hle (k : ℕ) :
      ‖(((k + (N + 1)).factorial : ℚ)⁻¹) • a ^ (k + (N + 1))‖ ≤
        ‖a‖ ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) := by
    rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' a (Nat.succ_pos _)) (Nat.cast_nonneg _)
  have hnsum :
      Summable fun k : ℕ ↦ ‖(((k + (N + 1)).factorial : ℚ)⁻¹) • a ^ (k + (N + 1))‖ :=
    (Real.summable_pow_div_factorial_add ‖a‖ (N + 1)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖expTail (N + 1) a‖
      = ‖∑' k : ℕ, (((k + (N + 1)).factorial : ℚ)⁻¹) • a ^ (k + (N + 1))‖ := by
          rw [expTail_eq_tsum]
    _ ≤ ∑' k : ℕ, ‖(((k + (N + 1)).factorial : ℚ)⁻¹) • a ^ (k + (N + 1))‖ :=
          norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' k : ℕ, ‖a‖ ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) :=
          hnsum.tsum_le_tsum hle (Real.summable_pow_div_factorial_add ‖a‖ (N + 1))
    _ ≤ Real.exp ‖a‖ * (‖a‖ ^ (N + 1) / ((N + 1).factorial : ℝ)) :=
          Real.tsum_pow_div_factorial_ge_le (norm_nonneg a) (N + 1)

end NormedRat

/-! ### Scalar-Parameter Differentiation of `expTail` -/

section Deriv

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]

/-- Right-factor derivative of $\theta \mapsto \mathrm{expTail}_0(\theta a)$:
$\frac{d}{d\theta} \mathrm{expTail}_0(\theta a) = \mathrm{expTail}_0(\theta a)\, a$. -/
theorem hasDerivAt_expTail_zero_smul (a : 𝔸) (θ : 𝕂) :
    HasDerivAt (fun t : 𝕂 ↦ expTail 0 (t • a)) (expTail 0 (θ • a) * a) θ := by
  simpa only [expTail_zero] using hasDerivAt_exp_smul_const a θ

/-- Left-factor derivative of $\theta \mapsto \mathrm{expTail}_0(\theta a)$:
$\frac{d}{d\theta} \mathrm{expTail}_0(\theta a) = a\, \mathrm{expTail}_0(\theta a)$. -/
theorem hasDerivAt_expTail_zero_smul' (a : 𝔸) (θ : 𝕂) :
    HasDerivAt (fun t : 𝕂 ↦ expTail 0 (t • a)) (a * expTail 0 (θ • a)) θ := by
  simpa only [expTail_zero] using hasDerivAt_exp_smul_const' a θ

/-- Right-factor derivative of $\theta \mapsto \mathrm{expTail}_{N+1}(\theta a)$:
$\frac{d}{d\theta} \mathrm{expTail}_{N+1}(\theta a) = \mathrm{expTail}_N(\theta a)\, a$. -/
theorem hasDerivAt_expTail_succ_smul (N : ℕ) (a : 𝔸) (θ : 𝕂) :
    HasDerivAt (fun t : 𝕂 ↦ expTail (N + 1) (t • a)) (expTail N (θ • a) * a) θ := by
  induction N with
  | zero =>
    have hfun : (fun t : 𝕂 ↦ expTail 1 (t • a)) = fun t : 𝕂 ↦ expTail 0 (t • a) - (1 : 𝔸) := by
      ext t; rw [expTail_succ_of_algebra 𝕂 0 (t • a)]; simp
    rw [hfun]
    simpa only [sub_zero] using (hasDerivAt_expTail_zero_smul a θ).sub_const (1 : 𝔸)
  | succ N ih =>
    have hfun : (fun t : 𝕂 ↦ expTail (N + 2) (t • a)) =
        fun t : 𝕂 ↦ expTail (N + 1) (t • a) -
          (((N + 1).factorial : 𝕂)⁻¹ * t ^ (N + 1)) • a ^ (N + 1) := by
      ext t; rw [expTail_succ_of_algebra 𝕂 (N + 1) (t • a), smul_pow, smul_smul]
    rw [hfun]
    have hpoly : HasDerivAt (fun t : 𝕂 ↦ (((N + 1).factorial : 𝕂)⁻¹ * t ^ (N + 1)) • a ^ (N + 1))
        ((((N.factorial : 𝕂)⁻¹) • (θ • a) ^ N) * a) θ := by
      have hsc : HasDerivAt (fun t : 𝕂 ↦ ((N + 1).factorial : 𝕂)⁻¹ * t ^ (N + 1))
          ((N.factorial : 𝕂)⁻¹ * θ ^ N) θ := by
        refine ((hasDerivAt_pow (N + 1) θ).const_mul (((N + 1).factorial : 𝕂)⁻¹)).congr_deriv ?_
        have hN1 : ((N + 1 : ℕ) : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        have hNf : (N.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp
      refine (hsc.smul_const (a ^ (N + 1))).congr_deriv ?_
      rw [smul_pow, smul_smul, pow_succ, ← smul_mul_assoc]
    refine (ih.sub hpoly).congr_deriv ?_
    rw [expTail_succ_of_algebra 𝕂 N (θ • a), sub_mul]

/-- Left-factor derivative of $\theta \mapsto \mathrm{expTail}_{N+1}(\theta a)$:
$\frac{d}{d\theta} \mathrm{expTail}_{N+1}(\theta a) = a\, \mathrm{expTail}_N(\theta a)$. -/
theorem hasDerivAt_expTail_succ_smul' (N : ℕ) (a : 𝔸) (θ : 𝕂) :
    HasDerivAt (fun t : 𝕂 ↦ expTail (N + 1) (t • a)) (a * expTail N (θ • a)) θ :=
  (hasDerivAt_expTail_succ_smul N a θ).congr_deriv
    (commute_expTail N ((Commute.refl a).smul_left θ)).eq

private theorem hasDerivAt_expTail_smul (N : ℕ) (a : 𝔸) (θ : 𝕂) :
    HasDerivAt (fun t : 𝕂 ↦ expTail N (t • a)) (expTail (N - 1) (θ • a) * a) θ := by
  cases N with
  | zero => exact hasDerivAt_expTail_zero_smul a θ
  | succ N => exact hasDerivAt_expTail_succ_smul N a θ

/-- Iterated scalar-parameter derivative of $\theta \mapsto \mathrm{expTail}_N(\theta a)$:
for all $k, N \in \mathbb{N}$ and $\theta \in \mathbb{K}$,
$\frac{d^k}{d\theta^k} \mathrm{expTail}_N(\theta a) =
\mathrm{expTail}_{\max(N - k, 0)}(\theta a)\, a^k$
(written with truncated natural subtraction `N - k`). -/
theorem iteratedDeriv_expTail_smul (k N : ℕ) (a : 𝔸) (θ : 𝕂) :
    iteratedDeriv k (fun t : 𝕂 ↦ expTail N (t • a)) θ = expTail (N - k) (θ • a) * a ^ k := by
  induction k generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : 𝕂 ↦ expTail N (t • a)) =
      fun t : 𝕂 ↦ expTail (N - k) (t • a) * a ^ k from funext ih]
    refine (((hasDerivAt_expTail_smul (N - k) a θ).mul_const (a ^ k)).congr_deriv ?_).deriv
    rw [mul_assoc, ← pow_succ', Nat.sub_sub]

/-- Evaluation of the $k$-th scalar-parameter derivative of
$\theta \mapsto \mathrm{expTail}_N(\theta a)$ at $\theta = 0$: it equals $a^k$ when $N \le k$
and $0$ when $k < N$. -/
theorem iteratedDeriv_expTail_smul_zero (k N : ℕ) (a : 𝔸) :
    iteratedDeriv k (fun t : 𝕂 ↦ expTail N (t • a)) 0 = if N ≤ k then a ^ k else 0 := by
  rw [iteratedDeriv_expTail_smul, zero_smul]
  split_ifs with hNk
  · rw [Nat.sub_eq_zero_of_le hNk, expTail_zero_apply_zero, one_mul]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hNk)).ne'
    rw [hm, expTail_apply_zero_succ, zero_mul]

/-- Iterated scalar-parameter derivative of $\theta \mapsto \exp(\theta a)$:
$\frac{d^k}{d\theta^k} \exp(\theta a) = \exp(\theta a)\, a^k$. -/
theorem iteratedDeriv_exp_smul (k : ℕ) (a : 𝔸) (θ : 𝕂) :
    iteratedDeriv k (fun t : 𝕂 ↦ NormedSpace.exp (t • a)) θ = NormedSpace.exp (θ • a) * a ^ k := by
  simpa only [expTail_zero, Nat.zero_sub] using iteratedDeriv_expTail_smul k 0 a θ

/-- Evaluation of the $k$-th scalar-parameter derivative of $\theta \mapsto \exp(\theta a)$ at
$\theta = 0$: $\left.\frac{d^k}{d\theta^k}\right|_{\theta=0} \exp(\theta a) = a^k$. -/
theorem iteratedDeriv_exp_smul_zero (k : ℕ) (a : 𝔸) :
    iteratedDeriv k (fun t : 𝕂 ↦ NormedSpace.exp (t • a)) 0 = a ^ k := by
  rw [iteratedDeriv_exp_smul, zero_smul, NormedSpace.exp_zero, one_mul]

end Deriv

/-! ### Norm-Instance-Free Matrix and Matrix-Vector Specializations -/

section MatrixNormedRat

variable {p R : Type*} [Fintype p] [DecidableEq p]
  [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- Matrix series convergence for `expTail` in the entrywise product topology, without exposing
matrix norm instances in the signature. -/
theorem matrix_hasSum_expTail (N : ℕ) (S : Matrix p p R) :
    HasSum (fun k : ℕ ↦ (((k + N).factorial : ℚ)⁻¹) • S ^ (k + N)) (expTail N S) :=
  open scoped Matrix.Norms.Operator in hasSum_expTail N S

/-- Matrix left $\varphi$-series factorization $\mathrm{expTail}_N(S) = S^N \varphi_N(S)$,
without exposing matrix norm instances in the signature. -/
theorem matrix_expTail_eq_pow_mul_phiSeries (N : ℕ) (S : Matrix p p R) :
    expTail N S = S ^ N * NumericalAnalysis.phiSeries N S :=
  open scoped Matrix.Norms.Operator in expTail_eq_pow_mul_phiSeries N S

/-- Matrix right $\varphi$-series factorization $\mathrm{expTail}_N(S) = \varphi_N(S) S^N$,
without exposing matrix norm instances in the signature. -/
theorem matrix_expTail_eq_phiSeries_mul_pow (N : ℕ) (S : Matrix p p R) :
    expTail N S = NumericalAnalysis.phiSeries N S * S ^ N :=
  open scoped Matrix.Norms.Operator in expTail_eq_phiSeries_mul_pow N S

end MatrixNormedRat

section MatrixDeriv

variable {𝕜 n p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

private theorem hasDerivAt_entry_expTail_smul (N : ℕ) (S : Matrix p p 𝕜) (l j : p) (θ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ expTail N (t • S) l j) ((expTail (N - 1) (θ • S) * S) l j) θ := by
  open scoped Matrix.Norms.L2Operator in
  let e : Matrix p p 𝕜 →L[𝕜] 𝕜 :=
    { toLinearMap :=
        { toFun := fun A ↦ A l j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      cont := continuous_id.matrix_elem l j }
  have he : ∀ A : Matrix p p 𝕜, e A = A l j := fun _ ↦ rfl
  open scoped Matrix.Norms.L2Operator in
  have h := e.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_expTail_smul N S θ)
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simpa only [Function.comp_def, he, smul_eq_mul] using h

private theorem hasDerivAt_mul_expTail_smul_apply
    (N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : n) (j : p) (θ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ (Y * expTail N (t • S)) i j)
      ((Y * expTail (N - 1) (θ • S) * S) i j) θ := by
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun l _ ↦
    (hasDerivAt_entry_expTail_smul N S l j θ).const_mul (Y i l)).congr_deriv ?_
  simpa only [Matrix.mul_apply] using
    congr_fun (congr_fun (Matrix.mul_assoc Y (expTail (N - 1) (θ • S)) S).symm i) j

private theorem hasDerivAt_mulVec_expTail_smul
    (N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (c : p → 𝕜) (θ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ Y *ᵥ (expTail N (t • S) *ᵥ c))
      (Y *ᵥ (expTail (N - 1) (θ • S) *ᵥ (S *ᵥ c))) θ := by
  rw [hasDerivAt_pi]; intro i
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun j _ ↦
    (HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_entry_expTail_smul N S j l θ).mul_const (c l)).const_mul (Y i j)).congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Y i j * ·) ?_
  exact (congr_fun (Matrix.mulVec_mulVec c (expTail (N - 1) (θ • S)) S) j).symm

/-- Derivative of the matrix-vector exponential tail action
$\theta \mapsto Y (\mathrm{expTail}_0(\theta S) c)$ without exposing matrix norm instances. -/
theorem hasDerivAt_mulVec_expTail_zero_smul
    (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (c : p → 𝕜) (θ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ Y *ᵥ (expTail 0 (t • S) *ᵥ c))
      (Y *ᵥ (expTail 0 (θ • S) *ᵥ (S *ᵥ c))) θ :=
  hasDerivAt_mulVec_expTail_smul 0 Y S c θ

/-- Derivative of the matrix-vector exponential tail action
$\theta \mapsto Y (\mathrm{expTail}_{N+1}(\theta S) c)$ without exposing matrix norm instances:
$\frac{d}{d\theta} Y (\mathrm{expTail}_{N+1}(\theta S) c) =
Y (\mathrm{expTail}_N(\theta S) (S c))$. -/
theorem hasDerivAt_mulVec_expTail_succ_smul
    (N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (c : p → 𝕜) (θ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ Y *ᵥ (expTail (N + 1) (t • S) *ᵥ c))
      (Y *ᵥ (expTail N (θ • S) *ᵥ (S *ᵥ c))) θ :=
  hasDerivAt_mulVec_expTail_smul (N + 1) Y S c θ

/-- Iterated derivative of $\theta \mapsto Y (\mathrm{expTail}_N(\theta S) c)$:
$\frac{d^k}{d\theta^k} Y (\mathrm{expTail}_N(\theta S) c) =
Y (\mathrm{expTail}_{\max(N - k, 0)}(\theta S) (S^k c))$. -/
theorem iteratedDeriv_mulVec_expTail_smul [Fintype n]
    (k N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (c : p → 𝕜) (θ : 𝕜) :
    iteratedDeriv k (fun t : 𝕜 ↦ Y *ᵥ (expTail N (t • S) *ᵥ c)) θ =
      Y *ᵥ (expTail (N - k) (θ • S) *ᵥ ((S ^ k) *ᵥ c)) := by
  induction k generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : 𝕜 ↦ Y *ᵥ (expTail N (t • S) *ᵥ c)) =
      fun t : 𝕜 ↦ Y *ᵥ (expTail (N - k) (t • S) *ᵥ ((S ^ k) *ᵥ c)) from funext ih]
    rw [(hasDerivAt_mulVec_expTail_smul (N - k) Y S ((S ^ k) *ᵥ c) θ).deriv, Nat.sub_sub,
      Matrix.mulVec_mulVec c S (S ^ k), ← pow_succ']

/-- Evaluation at $\theta = 0$ of the $k$-th derivative of
$\theta \mapsto Y (\mathrm{expTail}_N(\theta S) c)$: it equals $Y (S^k c)$ if $N \le k$ and $0$
otherwise. -/
theorem iteratedDeriv_mulVec_expTail_smul_zero [Fintype n]
    (k N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (c : p → 𝕜) :
    iteratedDeriv k (fun t : 𝕜 ↦ Y *ᵥ (expTail N (t • S) *ᵥ c)) 0 =
      if N ≤ k then Y *ᵥ ((S ^ k) *ᵥ c) else 0 := by
  rw [iteratedDeriv_mulVec_expTail_smul, zero_smul]
  split_ifs with hNk
  · rw [Nat.sub_eq_zero_of_le hNk, expTail_zero_apply_zero, Matrix.one_mulVec]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hNk)).ne'
    rw [hm, expTail_apply_zero_succ, Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- Evaluation at $\theta = 0$ of the $k$-th derivative of
$\theta \mapsto Y (\exp(\theta S) c)$: it equals $Y (S^k c)$. -/
theorem iteratedDeriv_mulVec_exp_smul_zero [Fintype n]
    (k : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (c : p → 𝕜) :
    iteratedDeriv k (fun t : 𝕜 ↦ Y *ᵥ (NormedSpace.exp (t • S) *ᵥ c)) 0 =
      Y *ᵥ ((S ^ k) *ᵥ c) := by
  simpa only [expTail_zero, Nat.zero_le, ite_true] using
    iteratedDeriv_mulVec_expTail_smul_zero k 0 Y S c

/-- Entrywise derivative of $\theta \mapsto (Y \cdot \mathrm{expTail}_{N+1}(\theta S))_{i,j}$
without exposing matrix norm instances. -/
theorem hasDerivAt_mul_expTail_succ_smul_apply
    (N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : n) (j : p) (θ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ (Y * expTail (N + 1) (t • S)) i j)
      ((Y * expTail N (θ • S) * S) i j) θ :=
  hasDerivAt_mul_expTail_smul_apply (N + 1) Y S i j θ

private theorem iteratedDeriv_mul_expTail_smul_apply
    (k N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : n) (j : p) (θ : 𝕜) :
    iteratedDeriv k (fun t : 𝕜 ↦ (Y * expTail N (t • S)) i j) θ =
      (Y * expTail (N - k) (θ • S) * S ^ k) i j := by
  induction k generalizing Y θ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : 𝕜 ↦ (Y * expTail N (t • S)) i j) =
        fun t : 𝕜 ↦ (Y * S ^ k * expTail (N - k) (t • S)) i j := by
      ext t
      rw [ih Y t, Matrix.mul_assoc Y (expTail (N - k) (t • S)) (S ^ k),
        ((commute_expTail (N - k) ((Commute.refl S).smul_left t)).pow_right k).eq,
        ← Matrix.mul_assoc]
    rw [hfun, (hasDerivAt_mul_expTail_smul_apply (N - k) (Y * S ^ k) S i j θ).deriv, Nat.sub_sub]
    have hcomm :=
      ((commute_expTail (N - (k + 1)) ((Commute.refl S).smul_left θ)).pow_right k).eq
    rw [Matrix.mul_assoc Y (S ^ k), ← hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (S ^ k) S,
      ← pow_succ]

/-- Evaluation at $\theta = 0$ of the $k$-th entrywise derivative of
$\theta \mapsto (Y \cdot \mathrm{expTail}_N(\theta S))_{i,j}$. -/
theorem iteratedDeriv_mul_expTail_smul_apply_zero
    (k N : ℕ) (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : n) (j : p) :
    iteratedDeriv k (fun t : 𝕜 ↦ (Y * expTail N (t • S)) i j) 0 =
      if N ≤ k then (Y * S ^ k) i j else 0 := by
  rw [iteratedDeriv_mul_expTail_smul_apply, zero_smul]
  split_ifs with hNk
  · rw [Nat.sub_eq_zero_of_le hNk, expTail_zero_apply_zero, Matrix.mul_one]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hNk)).ne'
    rw [hm, expTail_apply_zero_succ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

end MatrixDeriv

end NormedSpace

/-! ### Matrix-Weighted Gram Exponential Tail Series and Truncation Bounds -/

namespace Matrix

section GramDefs

open scoped ComplexOrder

variable {𝕜 n p : Type*} [RCLike 𝕜] [Fintype n] [Fintype p] [DecidableEq p]

/-- The $i$-th weighted Gram matrix term
$\frac{1}{(i!)^2} (S^i)^{\mathrm{H}} Y^{\mathrm{H}} Y S^i$ associated to $(Y, S)$. -/
def gramExpTerm (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : ℕ) : Matrix p p 𝕜 :=
  (((i.factorial : 𝕜) ^ 2)⁻¹) • ((S ^ i)ᴴ * Yᴴ * Y * S ^ i)

/-- Definitional unfolding of `Matrix.gramExpTerm`. -/
theorem gramExpTerm_def (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : ℕ) :
    gramExpTerm Y S i = (((i.factorial : 𝕜) ^ 2)⁻¹) • ((S ^ i)ᴴ * Yᴴ * Y * S ^ i) := rfl

/-- Zeroth weighted Gram matrix term: `gramExpTerm Y S 0 = Yᴴ * Y`. -/
@[simp, grind =]
theorem gramExpTerm_zero (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) :
    gramExpTerm Y S 0 = Yᴴ * Y := by simp [gramExpTerm]

/-- Finite partial sum $\sum_{i=N}^{M} \frac{1}{(i!)^2} (S^i)^{\mathrm{H}} Y^{\mathrm{H}} Y S^i$
of weighted Gram matrix terms over `Finset.Icc N M`. -/
def gramExpPartial (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N M : ℕ) : Matrix p p 𝕜 :=
  ∑ i ∈ Finset.Icc N M, gramExpTerm Y S i

/-- Definitional unfolding of `Matrix.gramExpPartial`. -/
theorem gramExpPartial_def (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N M : ℕ) :
    gramExpPartial Y S N M = ∑ i ∈ Finset.Icc N M, gramExpTerm Y S i := rfl

/-- An empty index range `M < N` yields a zero partial Gram sum. -/
theorem gramExpPartial_eq_zero_of_lt (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) {N M : ℕ}
    (h : M < N) : gramExpPartial Y S N M = 0 := by
  rw [gramExpPartial_def, Finset.Icc_eq_empty (not_le_of_gt h), Finset.sum_empty]

/-- A singleton partial Gram sum equals the single corresponding term. -/
@[simp, grind =]
theorem gramExpPartial_self (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N : ℕ) :
    gramExpPartial Y S N N = gramExpTerm Y S N := by
  rw [gramExpPartial_def, Finset.Icc_self, Finset.sum_singleton]

/-- Infinite Gram exponential tail
$\sum_{i=0}^\infty \frac{1}{((i + N)!)^2} (S^{i+N})^{\mathrm{H}} Y^{\mathrm{H}} Y S^{i+N}$
converging in the entrywise product topology on `Matrix p p 𝕜`. -/
noncomputable def gramExpTail (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N : ℕ) : Matrix p p 𝕜 :=
  ∑' i : ℕ, gramExpTerm Y S (i + N)

/-- Definitional unfolding of `Matrix.gramExpTail`. -/
theorem gramExpTail_def (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N : ℕ) :
    gramExpTail Y S N = ∑' i : ℕ, gramExpTerm Y S (i + N) := rfl

/-- Every term `gramExpTerm Y S i` is positive semidefinite. -/
theorem posSemidef_gramExpTerm (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : ℕ) :
    (gramExpTerm Y S i).PosSemidef := by
  rw [show gramExpTerm Y S i =
      (((i.factorial : ℝ) ^ 2)⁻¹ : ℝ) • ((Y * S ^ i)ᴴ * (Y * S ^ i)) by
    rw [gramExpTerm_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]; simp]
  exact (Matrix.posSemidef_conjTranspose_mul_self (Y * S ^ i)).smul (by positivity)

/-- Every term `gramExpTerm Y S i` is Hermitian. -/
theorem isHermitian_gramExpTerm (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : ℕ) :
    (gramExpTerm Y S i).IsHermitian := (posSemidef_gramExpTerm Y S i).isHermitian

/-- Every finite partial sum `gramExpPartial Y S N M` is positive semidefinite. -/
theorem posSemidef_gramExpPartial (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N M : ℕ) :
    (gramExpPartial Y S N M).PosSemidef := by
  rw [gramExpPartial_def]
  exact Finset.sum_induction _ (fun A : Matrix p p 𝕜 ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ posSemidef_gramExpTerm Y S i

/-- Every finite partial sum `gramExpPartial Y S N M` is Hermitian. -/
theorem isHermitian_gramExpPartial (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N M : ℕ) :
    (gramExpPartial Y S N M).IsHermitian := (posSemidef_gramExpPartial Y S N M).isHermitian

/-- Euclidean `ℓ²` operator-norm bound on each individual Gram term:
$\Vert \mathrm{gramExpTerm}(Y, S, i) \Vert_2 \le
\Vert Y^{\mathrm{H}} Y \Vert_2 \frac{\Vert S \Vert_2^{2i}}{(i!)^2}$. -/
theorem l2_opNorm_gramExpTerm_le (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (i : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ‖gramExpTerm Y S i‖ ≤ ‖Yᴴ * Y‖ * (‖S‖ ^ (2 * i) / ((i.factorial : ℝ) ^ 2)) := by
  open scoped Matrix.Norms.L2Operator in
  have hsc : ‖(((i.factorial : 𝕜) ^ 2)⁻¹)‖ = ((i.factorial : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, RCLike.norm_natCast]
  have hprod : ‖(S ^ i)ᴴ * Yᴴ * Y * S ^ i‖ ≤ ‖Yᴴ * Y‖ * ‖S‖ ^ (2 * i) := by
    rw [show (S ^ i)ᴴ * Yᴴ * Y * S ^ i = (S ^ i)ᴴ * (Yᴴ * Y) * S ^ i by
      simp only [Matrix.mul_assoc]]
    calc ‖(S ^ i)ᴴ * (Yᴴ * Y) * S ^ i‖
        ≤ ‖(S ^ i)ᴴ * (Yᴴ * Y)‖ * ‖S ^ i‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(S ^ i)ᴴ‖ * ‖Yᴴ * Y‖) * ‖S ^ i‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Yᴴ * Y‖ * (‖S ^ i‖ * ‖S ^ i‖) := by rw [Matrix.l2_opNorm_conjTranspose]; ring
      _ ≤ ‖Yᴴ * Y‖ * (‖S‖ ^ i * ‖S‖ ^ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (l2_opNorm_pow_le S i) (l2_opNorm_pow_le S i)
            (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
      _ = ‖Yᴴ * Y‖ * ‖S‖ ^ (2 * i) := by rw [← pow_add, two_mul]
  rw [gramExpTerm_def, norm_smul, hsc]
  calc ((i.factorial : ℝ) ^ 2)⁻¹ * ‖(S ^ i)ᴴ * Yᴴ * Y * S ^ i‖
      ≤ ((i.factorial : ℝ) ^ 2)⁻¹ * (‖Yᴴ * Y‖ * ‖S‖ ^ (2 * i)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ‖Yᴴ * Y‖ * (‖S‖ ^ (2 * i) / ((i.factorial : ℝ) ^ 2)) := by ring

/-- Summability of `gramExpTerm Y S` in the standard entrywise topology on `Matrix p p 𝕜`,
without exposing matrix norm instances in the signature. -/
theorem summable_gramExpTerm (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) :
    Summable fun i : ℕ ↦ gramExpTerm Y S i := by
  open scoped Matrix.Norms.L2Operator in
  exact (((Real.summable_pow_sq_div_factorial_sq_add ‖S‖ 0).mul_left ‖Yᴴ * Y‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun i ↦ by
      simpa only [add_zero] using l2_opNorm_gramExpTerm_le Y S i).of_norm

/-- Summability of the shifted sequence `i ↦ gramExpTerm Y S (i + N)` in the entrywise topology. -/
theorem summable_gramExpTerm_add (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N : ℕ) :
    Summable fun i : ℕ ↦ gramExpTerm Y S (i + N) :=
  (summable_gramExpTerm Y S).comp_injective (add_left_injective N)

/-- Every infinite Gram exponential tail `gramExpTail Y S N` is positive semidefinite. -/
theorem posSemidef_gramExpTail (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N : ℕ) :
    (gramExpTail Y S N).PosSemidef := by
  rw [gramExpTail_def]
  exact _root_.PosSemidef.tsum fun i ↦ posSemidef_gramExpTerm Y S (i + N)

/-- Every infinite Gram exponential tail `gramExpTail Y S N` is Hermitian. -/
theorem isHermitian_gramExpTail (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (N : ℕ) :
    (gramExpTail Y S N).IsHermitian :=
  (posSemidef_gramExpTail Y S N).isHermitian

/-- Splitting identity for the Gram exponential tail: for $N \le M + 1$,
$\mathrm{gramExpTail}(Y, S, N) = \mathrm{gramExpPartial}(Y, S, N, M) +
\mathrm{gramExpTail}(Y, S, M + 1)$. -/
theorem gramExpTail_eq_gramExpPartial_add (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) {N M : ℕ}
    (hNM : N ≤ M + 1) :
    gramExpTail Y S N = gramExpPartial Y S N M + gramExpTail Y S (M + 1) := by
  rw [gramExpTail_def, gramExpPartial_def, gramExpTail_def,
    ← (summable_gramExpTerm_add Y S N).sum_add_tsum_nat_add (M + 1 - N)]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ i + N) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - N, Finset.mem_range.mpr (by omega), by omega⟩
  · exact tsum_congr fun i ↦ congrArg (gramExpTerm Y S) (by omega)

end GramDefs

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {𝕜 n p : Type*} [RCLike 𝕜] [Fintype n] [Fintype p] [DecidableEq p]

/-- Exact Euclidean `ℓ²` operator-norm truncation bound on the Gram exponential tail:
$\Vert \mathrm{gramExpTail}(Y, S, M) \Vert_2 \le
\Vert Y^{\mathrm{H}} Y \Vert_2 \cdot
\frac{\exp(2 \Vert S \Vert_2)\, \Vert S \Vert_2^{2M}}{(M!)^2}$. -/
theorem l2_opNorm_gramExpTail_le (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜) (M : ℕ) :
    ‖gramExpTail Y S M‖ ≤
      ‖Yᴴ * Y‖ * (Real.exp (2 * ‖S‖) * ‖S‖ ^ (2 * M) / ((M.factorial : ℝ) ^ 2)) := by
  have hdom : Summable fun i : ℕ ↦
      ‖Yᴴ * Y‖ * (‖S‖ ^ (2 * (i + M)) / (((i + M).factorial : ℝ) ^ 2)) :=
    (Real.summable_pow_sq_div_factorial_sq_add ‖S‖ M).mul_left ‖Yᴴ * Y‖
  have hnorm : Summable fun i : ℕ ↦ ‖gramExpTerm Y S (i + M)‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ l2_opNorm_gramExpTerm_le Y S (i + M)
  calc ‖gramExpTail Y S M‖
      = ‖∑' i : ℕ, gramExpTerm Y S (i + M)‖ := by rw [gramExpTail_def]
    _ ≤ ∑' i : ℕ, ‖gramExpTerm Y S (i + M)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i : ℕ, ‖Yᴴ * Y‖ * (‖S‖ ^ (2 * (i + M)) / (((i + M).factorial : ℝ) ^ 2)) :=
        hnorm.tsum_le_tsum (fun i ↦ l2_opNorm_gramExpTerm_le Y S (i + M)) hdom
    _ = ‖Yᴴ * Y‖ * ∑' i : ℕ, ‖S‖ ^ (2 * (i + M)) / (((i + M).factorial : ℝ) ^ 2) := tsum_mul_left
    _ ≤ ‖Yᴴ * Y‖ * (Real.exp (2 * ‖S‖) * ‖S‖ ^ (2 * M) / ((M.factorial : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.tsum_pow_sq_div_factorial_sq_ge_le (norm_nonneg S) M) (norm_nonneg _)

/-- Euclidean bilinear tail bound on `gramExpTail Y S M`: for all $c, d \in \mathbb{K}^p$,
$\lvert \langle d, \mathrm{gramExpTail}(Y, S, M) c \rangle \rvert \le
\Vert d \Vert \Vert Y^{\mathrm{H}} Y \Vert_2 \Vert c \Vert
\frac{\exp(2 \Vert S \Vert_2)\, \Vert S \Vert_2^{2M}}{(M!)^2}$. -/
theorem norm_dotProduct_star_gramExpTail_mulVec_le (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜)
    (M : ℕ) (c d : EuclideanSpace 𝕜 p) :
    ‖⟪d, (gramExpTail Y S M).toEuclideanLin c⟫_𝕜‖ ≤
      ‖d‖ * ‖Yᴴ * Y‖ * ‖c‖ *
        (Real.exp (2 * ‖S‖) * ‖S‖ ^ (2 * M) / ((M.factorial : ℝ) ^ 2)) := by
  calc ‖⟪d, (gramExpTail Y S M).toEuclideanLin c⟫_𝕜‖
      ≤ ‖d‖ * ‖(gramExpTail Y S M).toEuclideanLin c‖ := norm_inner_le_norm _ _
    _ ≤ ‖d‖ * (‖gramExpTail Y S M‖ * ‖c‖) :=
        mul_le_mul_of_nonneg_left ((gramExpTail Y S M).l2_opNorm_mulVec c) (norm_nonneg d)
    _ ≤ ‖d‖ * ((‖Yᴴ * Y‖ * (Real.exp (2 * ‖S‖) * ‖S‖ ^ (2 * M) / ((M.factorial : ℝ) ^ 2))) *
          ‖c‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (l2_opNorm_gramExpTail_le Y S M) (norm_nonneg c))
          (norm_nonneg d)
    _ = ‖d‖ * ‖Yᴴ * Y‖ * ‖c‖ *
          (Real.exp (2 * ‖S‖) * ‖S‖ ^ (2 * M) / ((M.factorial : ℝ) ^ 2)) := by ring

/-- Euclidean bilinear truncation error bound between the infinite Gram tail `gramExpTail Y S N`
and the finite partial sum `gramExpPartial Y S N M` for $N \le M + 1$. -/
theorem norm_inner_gramExpTail_sub_gramExpPartial_le (Y : Matrix n p 𝕜) (S : Matrix p p 𝕜)
    {N M : ℕ} (hNM : N ≤ M + 1) (c d : EuclideanSpace 𝕜 p) :
    ‖⟪d, (gramExpTail Y S N - gramExpPartial Y S N M).toEuclideanLin c⟫_𝕜‖ ≤
      ‖d‖ * ‖Yᴴ * Y‖ * ‖c‖ *
        (Real.exp (2 * ‖S‖) * ‖S‖ ^ (2 * (M + 1)) / (((M + 1).factorial : ℝ) ^ 2)) := by
  rw [show gramExpTail Y S N - gramExpPartial Y S N M = gramExpTail Y S (M + 1) by
    rw [gramExpTail_eq_gramExpPartial_add Y S hNM, add_sub_cancel_left]]
  exact norm_dotProduct_star_gramExpTail_mulVec_le Y S (M + 1) c d

end L2OperatorBounds

/-! ### Nontrivial `Fin 2` Witnesses -/

section Witnesses

open scoped ComplexOrder

private def nilpotentFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private theorem nilpotentFinTwo_sq : nilpotentFinTwo ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nilpotentFinTwo, sq, Matrix.mul_apply]

private theorem nilpotentFinTwo_pow_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    nilpotentFinTwo ^ k = 0 := by
  rw [show k = 2 + (k - 2) by omega, pow_add, nilpotentFinTwo_sq, zero_mul]

/-- Nontrivial `Fin 2` witness for `NormedSpace.expTail`: the strictly upper-triangular nilpotent
matrix $S = E_{0,1} \in \mathbb{C}^{2 \times 2}$ satisfies $S \ne 0$,
$\mathrm{expTail}_1(S) = S \ne 0$, and $\mathrm{expTail}_2(S) = 0$. -/
theorem exists_expTail_ne_zero_and_eq_zero_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ,
      S ≠ 0 ∧ NormedSpace.expTail 1 S ≠ 0 ∧ NormedSpace.expTail 2 S = 0 := by
  have hne : nilpotentFinTwo ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [nilpotentFinTwo] at h01
  refine ⟨nilpotentFinTwo, hne, ?_, ?_⟩
  · have hsum : NormedSpace.expTail 1 nilpotentFinTwo = nilpotentFinTwo := by
      refine (NormedSpace.matrix_hasSum_expTail 1 nilpotentFinTwo).unique ?_
      convert hasSum_single (0 : ℕ)
          (f := fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • nilpotentFinTwo ^ (k + 1))
          fun k hk ↦ by rw [nilpotentFinTwo_pow_eq_zero (by omega), smul_zero]
      simp
    rwa [hsum]
  · refine (NormedSpace.matrix_hasSum_expTail 2 nilpotentFinTwo).unique ?_
    have hzero :
        (fun k : ℕ ↦ (((k + 2).factorial : ℚ)⁻¹) • nilpotentFinTwo ^ (k + 2)) = 0 := by
      ext k i j
      rw [nilpotentFinTwo_pow_eq_zero (by omega), smul_zero, Pi.zero_apply, Matrix.zero_apply]
    rw [hzero]; exact hasSum_zero

/-- Nontrivial `Fin 2` witness for `Matrix.gramExpTail`: taking $Y = I_2$ and $S = E_{0,1}$ yields
a nonzero positive semidefinite tail `gramExpTail Y S 1 = Sᴴ * S ≠ 0` matching its singleton
partial sum, while `gramExpTail Y S 2 = 0`. -/
theorem exists_gramExpTail_posSemidef_ne_zero_fin_two :
    ∃ (Y S : Matrix (Fin 2) (Fin 2) ℂ),
      (gramExpTail Y S 1).PosSemidef ∧ gramExpTail Y S 1 ≠ 0 ∧
      gramExpTail Y S 1 = gramExpPartial Y S 1 1 ∧ gramExpTail Y S 2 = 0 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have htail : gramExpTail I₂ nilpotentFinTwo 1 = gramExpTerm I₂ nilpotentFinTwo 1 := by
    rw [gramExpTail_def, tsum_eq_single (0 : ℕ) fun k hk ↦ by
      rw [gramExpTerm_def, nilpotentFinTwo_pow_eq_zero (by omega), Matrix.mul_zero, smul_zero]]
  refine ⟨I₂, nilpotentFinTwo, posSemidef_gramExpTail I₂ nilpotentFinTwo 1, ?_, ?_, ?_⟩
  · rw [htail]; intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [I₂, gramExpTerm, nilpotentFinTwo, Matrix.mul_apply, Matrix.conjTranspose_apply] at h11
  · rw [htail, gramExpPartial_self]
  · rw [gramExpTail_def]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [gramExpTerm_def, nilpotentFinTwo_pow_eq_zero (by omega), Matrix.mul_zero, smul_zero]

end Witnesses

end Matrix
