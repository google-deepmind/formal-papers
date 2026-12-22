module

public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Higham Error Constants, Floating-Point Matrix-Vector Residuals, and Triangular Substitution

Floating-point error constants, inverse relative rounding, matrix-vector and residual forward error
bounds, and backward error analysis for concrete floating-point forward and backward triangular
substitution (following Higham, *Accuracy and Stability of Numerical Algorithms*, Chapters 2, 3, 8):

1. **Higham's $\gamma_n$ and $\tilde{\gamma}_n$ error constants (`PaperLib.FloatingPoint`)**:
   `gammaTilde` and `triGammaConst` with positivity, monotonicity, linear upper bounds for
   $c n u \le 1/2$, algebraic composition laws, and Higham's signed product/quotient perturbation
   lemma.
2. **Inverse rounding, division, vector ops, and matrix-vector / residual bounds
   (`PaperLib.FloatingPoint`, `PaperLib.Matrix`)**: `IsFloatRoundInv`, `flDiv`, `flVecAdd`,
   `flVecSub`, `flVecCast`, `flMatVec`, and `flResidual` with componentwise, Frobenius,
   rank-refined spectral, transpose spectral, and Euclidean residual error bounds.
3. **Concrete floating-point triangular substitution and backward error
   (`PaperLib.FloatingPoint`)**: `flForwardAcc`, `flForwardSub`, `flBackSub` (via
   `Fin.revPerm`), `flForwardSubDelta`, `flBackSubDelta`, exact zero-roundoff identities,
   componentwise/Frobenius/spectral backward error theorems, and concrete `Fin 2` witnesses.

## Main declarations

- `PaperLib.FloatingPoint.gammaTilde`, `PaperLib.FloatingPoint.triGammaConst`,
  `PaperLib.FloatingPoint.gammaTilde_le_two_mul`,
  `PaperLib.FloatingPoint.triGammaConst_le_two_mul`,
  `PaperLib.FloatingPoint.mul_one_add_triGammaConst_le`,
  `PaperLib.FloatingPoint.one_add_triGammaConst_div_one_sub_le`,
  `PaperLib.FloatingPoint.abs_prod_signed_one_add_sub_one_le_triGammaConst`,
  `PaperLib.FloatingPoint.exists_theta_prod_signed_one_add`,
  `PaperLib.FloatingPoint.one_add_pow_sub_one_le_triGammaConst`.
- `PaperLib.FloatingPoint.IsFloatRoundInv`, `PaperLib.FloatingPoint.IsFloatRoundInv.abs_sub_le`,
  `PaperLib.FloatingPoint.IsFloatRound.abs_sub_le_div_one_sub`,
  `PaperLib.FloatingPoint.flDiv`, `PaperLib.FloatingPoint.flVecAdd`,
  `PaperLib.FloatingPoint.flVecSub`, `PaperLib.FloatingPoint.flVecCast`,
  `PaperLib.FloatingPoint.norm_sub_add_le_of_isFloatRoundInv`,
  `PaperLib.FloatingPoint.flMatVec`, `PaperLib.FloatingPoint.abs_mulVec_sub_flMatVec_le`,
  `PaperLib.FloatingPoint.norm_mulVec_sub_flMatVec_le_frobenius`,
  `PaperLib.FloatingPoint.norm_mulVec_sub_flMatVec_le_rank`,
  `PaperLib.FloatingPoint.norm_mulVec_sub_flMatVec_le`,
  `PaperLib.FloatingPoint.norm_transpose_mulVec_sub_flMatVec_le`,
  `PaperLib.FloatingPoint.flResidual`, `PaperLib.FloatingPoint.norm_sub_flResidual_le`,
  `PaperLib.Matrix.frobenius_and_l2_opNorm_le_of_entryAbs_le`.
- `PaperLib.FloatingPoint.flForwardAcc`, `PaperLib.FloatingPoint.flForwardSub`,
  `PaperLib.FloatingPoint.flForwardSubDelta`,
  `PaperLib.FloatingPoint.mulVec_flForwardSub_zero_pert`,
  `PaperLib.FloatingPoint.exists_backwardError_flForwardSub`,
  `PaperLib.FloatingPoint.exists_backwardError_flForwardSub_transpose`,
  `PaperLib.FloatingPoint.flBackSub`, `PaperLib.FloatingPoint.flBackSubDelta`,
  `PaperLib.FloatingPoint.mulVec_flBackSub_zero_pert`,
  `PaperLib.FloatingPoint.exists_backwardError_flBackSub`,
  `PaperLib.FloatingPoint.exists_flForwardSub_fin_two_ne_exact`,
  `PaperLib.FloatingPoint.exists_flBackSub_fin_two_ne_exact`.

## References

- Nicholas J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM,
  Philadelphia, PA, 2002, Chapters 2, 3, and 8. DOI `10.1137/1.9780898718027`.
- Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, Baltimore, MD, 2013. DOI `10.56021/9781421407944`.
* Erin Carson, Ieva Daužickaitė, *A comparison of mixed precision iterative refinement
  approaches for least-squares problems*, arXiv:2405.18363 (2024) (source licensed under CC BY
  4.0).
-/

public section

section EntryAbsNormBridge
open scoped Matrix Matrix.Norms.L2Operator
namespace PaperLib.Matrix
open _root_.Matrix

/-- If `|ΔA i j| ≤ c * |A i j|` entrywise for `A ΔA : Matrix (Fin m) (Fin n) ℝ` with `0 ≤ c`, then
the Frobenius norm of `ΔA` is at most `c` times that of `A`, and in `Matrix.Norms.L2Operator` the
spectral norm satisfies `‖ΔA‖ ≤ √(rank A) * c * ‖A‖` and `‖ΔA‖ ≤ √n * c * ‖A‖`. -/
theorem frobenius_and_l2_opNorm_le_of_entryAbs_le {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hEntry : ∀ i j, |ΔA i j| ≤ c * |A i j|) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2) ≤
      c * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ∧
    ‖ΔA‖ ≤ Real.sqrt A.rank * c * ‖A‖ ∧ ‖ΔA‖ ≤ Real.sqrt n * c * ‖A‖ := by
  have hS_A : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_ΔA : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le : ∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hEntry i j) 2
  have hfrob : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2) ≤
      c * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp
      (by rwa [Real.sq_sqrt hS_ΔA, mul_pow, Real.sq_sqrt hS_A])
  have hΔA_op : ‖ΔA‖ ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (ΔA.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul).1
  have hA_frob : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ≤ Real.sqrt A.rank * ‖A‖ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (A.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul).2
  have hrank : ‖ΔA‖ ≤ Real.sqrt A.rank * c * ‖A‖ :=
    (hΔA_op.trans (hfrob.trans (mul_le_mul_of_nonneg_left hA_frob hc))).trans_eq (by ring)
  have hsqrt_le : Real.sqrt A.rank ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr A.rank_le_width)
  exact ⟨hfrob, hrank, hrank.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsqrt_le hc) (norm_nonneg A))⟩

end PaperLib.Matrix
end EntryAbsNormBridge

namespace PaperLib.FloatingPoint
open scoped _root_.Matrix
open _root_.FloatingPoint

/-! ### Higham's $\gamma_n$ and $\tilde{\gamma}_n$ error constants -/

section GammaConstants

/-- Higham's scaled error constant $\tilde{\gamma}_n(c, u) = \frac{c n u}{1 - c n u}$. -/
@[expose] noncomputable def gammaTilde (c : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  gammaReal (c * (n : ℝ)) u

theorem gammaTilde_def (c : ℝ) (n : ℕ) (u : ℝ) :
    gammaTilde c n u = (c * (n : ℝ) * u) / (1 - c * (n : ℝ) * u) := by rfl

@[simp, grind =] theorem gammaTilde_zero_left (n : ℕ) (u : ℝ) : gammaTilde 0 n u = 0 := by
  simp [gammaTilde_def]

@[simp, grind =] theorem gammaTilde_zero_nat (c u : ℝ) : gammaTilde c 0 u = 0 := by
  simp [gammaTilde_def]

@[simp, grind =] theorem gammaTilde_zero_right (c : ℝ) (n : ℕ) : gammaTilde c n 0 = 0 := by
  simp [gammaTilde_def]

/-- Higham's standard rounding-error constant $\gamma_n(u) = \frac{n u}{1 - n u}$. -/
@[expose] noncomputable def triGammaConst (n : ℕ) (u : ℝ) : ℝ := gammaConst n u

theorem triGammaConst_def (n : ℕ) (u : ℝ) : triGammaConst n u = gammaTilde 1 n u := by
  rw [triGammaConst, gammaTilde, gammaConst_eq_gammaReal, one_mul]

@[simp, grind =] theorem triGammaConst_zero_nat (u : ℝ) : triGammaConst 0 u = 0 := gammaConst_zero u

@[simp, grind =] theorem triGammaConst_zero_right (n : ℕ) : triGammaConst n 0 = 0 :=
  gammaConst_zero_right n

@[grind =] theorem triGammaConst_eq_div (n : ℕ) (u : ℝ) :
    triGammaConst n u = ((n : ℝ) * u) / (1 - (n : ℝ) * u) := gammaConst_def n u

/-- Integer scaling identity `gammaTilde k n u = triGammaConst (k * n) u`. -/
theorem gammaTilde_natCast (k n : ℕ) (u : ℝ) :
    gammaTilde (k : ℝ) n u = triGammaConst (k * n) u := by
  rw [gammaTilde_def, triGammaConst_eq_div, Nat.cast_mul]

/-- Whenever `c * n * u ≠ 1`, `1 + gammaTilde c n u = 1 / (1 - c * n * u)`. -/
theorem one_add_gammaTilde {c u : ℝ} {n : ℕ} (hne : c * (n : ℝ) * u ≠ 1) :
    1 + gammaTilde c n u = 1 / (1 - c * (n : ℝ) * u) := one_add_gammaReal hne

/-- Whenever `n * u ≠ 1`, `1 + triGammaConst n u = 1 / (1 - n * u)`. -/
theorem one_add_triGammaConst {n : ℕ} {u : ℝ} (hne : (n : ℝ) * u ≠ 1) :
    1 + triGammaConst n u = 1 / (1 - (n : ℝ) * u) := one_add_gammaConst hne

/-- `gammaTilde c n u` is nonnegative whenever `0 ≤ c`, `0 ≤ u`, and `c * n * u < 1`. -/
theorem gammaTilde_nonneg {c u : ℝ} {n : ℕ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * (n : ℝ) * u < 1) :
    0 ≤ gammaTilde c n u := gammaReal_nonneg (mul_nonneg hc (Nat.cast_nonneg n)) hu hlt

/-- `gammaTilde c n u` is strictly positive when `0 < c`, `0 < n`, `0 < u`, and `c * n * u < 1`. -/
theorem gammaTilde_pos {c u : ℝ} {n : ℕ} (hc : 0 < c) (hn : 0 < n) (hu : 0 < u)
    (hlt : c * (n : ℝ) * u < 1) : 0 < gammaTilde c n u :=
  gammaReal_pos (mul_pos hc (Nat.cast_pos.mpr hn)) hu hlt

/-- `triGammaConst n u` is nonnegative whenever `0 ≤ u` and `n * u < 1`. -/
theorem triGammaConst_nonneg {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1) :
    0 ≤ triGammaConst n u := gammaConst_nonneg n hu hlt

/-- `triGammaConst n u` is strictly positive whenever `0 < n`, `0 < u`, and `n * u < 1`. -/
theorem triGammaConst_pos {n : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 < u) (hlt : (n : ℝ) * u < 1) :
    0 < triGammaConst n u := gammaConst_pos hn hu hlt

private lemma div_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by rw [div_le_div_iff₀ (by linarith) (sub_pos.mpr hb)]; nlinarith

/-- Monotonicity of `gammaTilde c n u` in `c` when `0 ≤ u` and `c₂ * n * u < 1`. -/
theorem gammaTilde_mono_left {c₁ c₂ u : ℝ} {n : ℕ} (hc : c₁ ≤ c₂) (hu : 0 ≤ u)
    (hlt : c₂ * (n : ℝ) * u < 1) : gammaTilde c₁ n u ≤ gammaTilde c₂ n u := by
  rw [gammaTilde_def, gammaTilde_def]
  exact div_one_sub_mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)) hu) hlt

/-- Monotonicity of `gammaTilde c n u` in `n` when `0 ≤ c`, `0 ≤ u`, and `c * n * u < 1`. -/
theorem gammaTilde_mono_nat {c u : ℝ} {m n : ℕ} (hc : 0 ≤ c) (hmn : m ≤ n) (hu : 0 ≤ u)
    (hlt : c * (n : ℝ) * u < 1) : gammaTilde c m u ≤ gammaTilde c n u :=
  gammaReal_mono_left (mul_nonneg hc (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hc) hu hlt

/-- Monotonicity of `gammaTilde c n u` in `u` when `0 ≤ c` and `c * n * u₂ < 1`. -/
theorem gammaTilde_mono_right {c u₁ u₂ : ℝ} {n : ℕ} (hc : 0 ≤ c) (hu : u₁ ≤ u₂)
    (hlt : c * (n : ℝ) * u₂ < 1) : gammaTilde c n u₁ ≤ gammaTilde c n u₂ := by
  rw [gammaTilde_def, gammaTilde_def]
  exact div_one_sub_mono (mul_le_mul_of_nonneg_left hu (mul_nonneg hc (Nat.cast_nonneg n))) hlt

/-- Monotonicity of `triGammaConst n u` in `n` when `0 ≤ u` and `n * u < 1`. -/
theorem triGammaConst_mono_nat {m n : ℕ} {u : ℝ} (hmn : m ≤ n) (hu : 0 ≤ u)
    (hlt : (n : ℝ) * u < 1) : triGammaConst m u ≤ triGammaConst n u :=
  gammaConst_mono_left hmn hu hlt

/-- Monotonicity of `triGammaConst n u` in `u` when `n * u₂ < 1`. -/
theorem triGammaConst_mono_right {n : ℕ} {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (hlt : (n : ℝ) * u₂ < 1) :
    triGammaConst n u₁ ≤ triGammaConst n u₂ := by
  rw [triGammaConst_def, triGammaConst_def]
  exact gammaTilde_mono_right zero_le_one hu (by simpa only [one_mul] using hlt)

/-- Linear upper bound `gammaTilde c n u ≤ 2 * c * n * u` when `0 ≤ c`, `0 ≤ u`, and
`c * n * u ≤ 1 / 2`. -/
theorem gammaTilde_le_two_mul {c u : ℝ} {n : ℕ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hle : c * (n : ℝ) * u ≤ 1 / 2) : gammaTilde c n u ≤ 2 * c * (n : ℝ) * u := by
  rw [gammaTilde]
  simpa only [mul_assoc] using gammaReal_le_two_mul
    (mul_nonneg hc (Nat.cast_nonneg n)) hu (by simpa only [mul_assoc] using hle)

/-- Linear upper bound `triGammaConst n u ≤ 2 * n * u` whenever `0 ≤ u` and `n * u ≤ 1 / 2`. -/
theorem triGammaConst_le_two_mul {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hle : (n : ℝ) * u ≤ 1 / 2) :
    triGammaConst n u ≤ 2 * (n : ℝ) * u := by
  rw [triGammaConst]
  simpa only [mul_assoc] using gammaConst_le_two_mul n hu hle

private lemma nat_mul_lt_one_of_add_lt_one {j k : ℕ} {u : ℝ} (hlt : ((j + k : ℕ) : ℝ) * u < 1) :
    (j : ℝ) * u < 1 := by
  rcases le_or_gt 0 u with hu | hu
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right j k)) hu).trans_lt hlt
  · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hu.le]

/-- Multiplicative composition bound `(1 + triGammaConst j u) * (1 + triGammaConst k u) ≤
1 + triGammaConst (j + k) u` whenever `(j + k) * u < 1`. -/
theorem mul_one_add_triGammaConst_le {j k : ℕ} {u : ℝ} (hlt : ((j + k : ℕ) : ℝ) * u < 1) :
    (1 + triGammaConst j u) * (1 + triGammaConst k u) ≤ 1 + triGammaConst (j + k) u := by
  have hj : (j : ℝ) * u < 1 := nat_mul_lt_one_of_add_lt_one hlt
  have hk : (k : ℝ) * u < 1 := nat_mul_lt_one_of_add_lt_one (by rwa [Nat.add_comm] at hlt)
  rw [one_add_triGammaConst hj.ne, one_add_triGammaConst hk.ne, one_add_triGammaConst hlt.ne,
    div_mul_div_comm, one_mul]
  refine one_div_le_one_div_of_le (sub_pos.mpr hlt) ?_
  have hsq : 0 ≤ (j : ℝ) * (k : ℝ) * u ^ 2 := by positivity
  push_cast; nlinarith

/-- Single-step quotient composition bound `(1 + triGammaConst k u) / (1 - u) ≤
1 + triGammaConst (k + 1) u` whenever `(k + 1) * u < 1`. -/
theorem one_add_triGammaConst_div_one_sub_le {k : ℕ} {u : ℝ} (hlt : ((k + 1 : ℕ) : ℝ) * u < 1) :
    (1 + triGammaConst k u) / (1 - u) ≤ 1 + triGammaConst (k + 1) u := by
  have hu1 : u < 1 := by
    simpa using nat_mul_lt_one_of_add_lt_one (j := 1) (k := k) (by rwa [Nat.add_comm] at hlt)
  rw [div_eq_mul_one_div, show 1 / (1 - u) = 1 + triGammaConst 1 u by
    rw [one_add_triGammaConst (by simpa using hu1.ne), Nat.cast_one, one_mul]]
  exact mul_one_add_triGammaConst_le hlt

/-- When `0 < n`, `0 ≤ u`, and `n * u < 1`, the denominator `1 - u` is strictly positive. -/
theorem one_sub_pos_of_nat_mul_lt_one {n : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 ≤ u)
    (hlt : (n : ℝ) * u < 1) : 0 < 1 - u := by
  linarith [show u ≤ (n : ℝ) * u by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hn) hu]

/-- Under `n * u < 1` and `∀ i : Fin n, |δ i| ≤ u`, every factor `1 + δ i` is strictly positive. -/
theorem one_add_pos_of_abs_le_of_nat_mul_lt_one {n : ℕ} {u : ℝ} {δ : Fin n → ℝ}
    (hlt : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) (i : Fin n) : 0 < 1 + δ i := by
  have h1u := one_sub_pos_of_nat_mul_lt_one (Nat.zero_lt_of_lt i.isLt)
    ((abs_nonneg (δ i)).trans (hδ i)) hlt
  linarith [(neg_le_neg (hδ i)).trans (neg_abs_le (δ i))]

/-- Under `n * u < 1` and `∀ i : Fin n, |δ i| ≤ u`, every factor `1 + δ i` is nonzero. -/
theorem one_add_ne_zero_of_abs_le_of_nat_mul_lt_one {n : ℕ} {u : ℝ} {δ : Fin n → ℝ}
    (hlt : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) (i : Fin n) : 1 + δ i ≠ 0 :=
  (one_add_pos_of_abs_le_of_nat_mul_lt_one hlt hδ i).ne'

/-- **Higham's signed product/quotient perturbation lemma**: if `0 ≤ u`, `n * u < 1`, and
`∀ i : Fin n, |δ i| ≤ u`, then any product of `n` factors `(1 + δ i)` or `(1 + δ i)⁻¹` (selected
by `s : Fin n → Bool`) deviates from `1` by at most `triGammaConst n u`. -/
theorem abs_prod_signed_one_add_sub_one_le_triGammaConst {n : ℕ} (δ : Fin n → ℝ) (s : Fin n → Bool)
    {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) :
    |∏ i : Fin n, (if s i then (1 + δ i) else (1 + δ i)⁻¹) - 1| ≤ triGammaConst n u := by
  simpa [triGammaConst] using
    abs_prod_one_add_signed_sub_one_le_gammaConst Finset.univ δ s hu (by simpa using hlt)
      (fun i _ ↦ hδ i)

/-- Existential form of Higham's signed product/quotient perturbation lemma. -/
theorem exists_theta_prod_signed_one_add {n : ℕ} (δ : Fin n → ℝ) (s : Fin n → Bool) {u : ℝ}
    (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) :
    ∃ θ : ℝ, |θ| ≤ triGammaConst n u ∧
      (∏ i : Fin n, if s i then (1 + δ i) else (1 + δ i)⁻¹) = 1 + θ :=
  ⟨(∏ i : Fin n, if s i then (1 + δ i) else (1 + δ i)⁻¹) - 1,
    abs_prod_signed_one_add_sub_one_le_triGammaConst δ s hu hlt hδ, by ring⟩

/-- Exponential-to-rational perturbation bound `(1 + u)^n - 1 ≤ triGammaConst n u` for `0 ≤ u` and
`n * u < 1`. -/
theorem one_add_pow_sub_one_le_triGammaConst {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 ≤ triGammaConst n u := one_add_pow_sub_one_le_gammaConst n hu hlt

end GammaConstants

/-! ### Inverse rounding model, division, vector ops, and matrix-vector / residual bounds -/

section InverseRoundingAndVectorOps

/-- Inverse relative floating-point rounding predicate: `x_hat * (1 + δ) = x` with `|δ| ≤ u`. -/
def IsFloatRoundInv (u x x_hat : ℝ) : Prop := ∃ δ : ℝ, |δ| ≤ u ∧ x_hat * (1 + δ) = x

theorem isFloatRoundInv_def (u x x_hat : ℝ) :
    IsFloatRoundInv u x x_hat = (∃ δ : ℝ, |δ| ≤ u ∧ x_hat * (1 + δ) = x) := by rfl

@[grind =] theorem isFloatRoundInv_iff (u x x_hat : ℝ) :
    IsFloatRoundInv u x x_hat ↔ ∃ δ : ℝ, |δ| ≤ u ∧ x_hat * (1 + δ) = x := Iff.rfl

/-- Every real number rounds to itself under `IsFloatRoundInv` whenever `0 ≤ u`. -/
theorem isFloatRoundInv_self {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : IsFloatRoundInv u x x :=
  ⟨0, by simpa using hu, by ring⟩

/-- Computed-value error bound `|x_hat - x| ≤ u * |x_hat|` implied by `IsFloatRoundInv`. -/
theorem IsFloatRoundInv.abs_sub_le {u x x_hat : ℝ} (h : IsFloatRoundInv u x x_hat) :
    |x_hat - x| ≤ u * |x_hat| := by
  rcases h with ⟨δ, hδ, rfl⟩
  rw [show x_hat - x_hat * (1 + δ) = -(δ * x_hat) by ring, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg x_hat)

/-- Standard rounding `IsFloatRound u x x_hat` implies `IsFloatRoundInv (u / (1 - u)) x x_hat`
whenever `0 ≤ u` and `u < 1`. -/
theorem IsFloatRound.isFloatRoundInv {u x x_hat : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (h : IsFloatRound u x x_hat) : IsFloatRoundInv (u / (1 - u)) x x_hat := by
  rcases (isFloatRound_iff u x x_hat).mp h with ⟨δ, hδ, rfl⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1δ_ge : 1 - u ≤ 1 + δ := by linarith [(neg_le_neg hδ).trans (neg_abs_le δ)]
  have h1δ_pos : 0 < 1 + δ := h1u.trans_le h1δ_ge
  refine ⟨-δ / (1 + δ), ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos h1δ_pos]; exact div_le_div₀ hu hδ h1u h1δ_ge
  · have hne : 1 + δ ≠ 0 := h1δ_pos.ne'; field_simp; ring

/-- Computed-value error bound for standard rounding when `0 ≤ u` and `u < 1`:
`|x_hat - x| ≤ (u / (1 - u)) * |x_hat|`. -/
theorem IsFloatRound.abs_sub_le_div_one_sub {u x x_hat : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (h : IsFloatRound u x x_hat) : |x_hat - x| ≤ (u / (1 - u)) * |x_hat| :=
  (IsFloatRound.isFloatRoundInv hu hu1 h).abs_sub_le

/-- Non-vacuity witness: there exist nontrivial values satisfying `IsFloatRoundInv`. -/
theorem exists_isFloatRoundInv :
    ∃ u x x_hat : ℝ, 0 < u ∧ x ≠ 0 ∧ x_hat ≠ x ∧ IsFloatRoundInv u x x_hat :=
  ⟨1 / 4, 5 / 2, 2, by norm_num, by norm_num, by norm_num, ⟨1 / 4, by norm_num, by norm_num⟩⟩

/-- Non-tautology witness: there exist values violating `IsFloatRoundInv`. -/
theorem exists_not_isFloatRoundInv : ∃ u x x_hat : ℝ, 0 < u ∧ ¬ IsFloatRoundInv u x x_hat := by
  refine ⟨1 / 4, 2, 1, by norm_num, ?_⟩
  rintro ⟨δ, hδ, heq⟩; have hδ1 : δ = 1 := by linarith
  subst hδ1; norm_num at hδ

/-- Floating-point division `fl(x / y) = (x / y) * (1 + δ)`. -/
noncomputable def flDiv (x y δ : ℝ) : ℝ := (x / y) * (1 + δ)

theorem flDiv_def (x y δ : ℝ) : flDiv x y δ = (x / y) * (1 + δ) := by rfl

@[simp, grind =] theorem flDiv_zero_pert (x y : ℝ) : flDiv x y 0 = x / y := by simp [flDiv_def]

/-- `flDiv x y δ` satisfies `IsFloatRound u (x / y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flDiv {u x y δ : ℝ} (hδ : |δ| ≤ u) : IsFloatRound u (x / y) (flDiv x y δ) :=
  (isFloatRound_iff u (x / y) (flDiv x y δ)).mpr ⟨δ, hδ, flDiv_def x y δ⟩

/-- Entrywise floating-point vector addition on `Fin n → ℝ`. -/
def flVecAdd {n : ℕ} (x y δ : Fin n → ℝ) : Fin n → ℝ := fun i ↦ flAdd (x i) (y i) (δ i)

/-- Entrywise floating-point vector subtraction on `Fin n → ℝ`. -/
def flVecSub {n : ℕ} (x y δ : Fin n → ℝ) : Fin n → ℝ := fun i ↦ flSub (x i) (y i) (δ i)

/-- Entrywise floating-point precision cast `x i * (1 + δ i)` on `Fin n → ℝ`. -/
def flVecCast {n : ℕ} (x δ : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x i * (1 + δ i)

theorem flVecAdd_def {n : ℕ} (x y δ : Fin n → ℝ) :
    flVecAdd x y δ = fun i ↦ flAdd (x i) (y i) (δ i) := by rfl

theorem flVecSub_def {n : ℕ} (x y δ : Fin n → ℝ) :
    flVecSub x y δ = fun i ↦ flSub (x i) (y i) (δ i) := by rfl

theorem flVecCast_def {n : ℕ} (x δ : Fin n → ℝ) : flVecCast x δ = fun i ↦ x i * (1 + δ i) := by rfl

@[simp, grind =] theorem flVecAdd_apply {n : ℕ} (x y δ : Fin n → ℝ) (i : Fin n) :
    flVecAdd x y δ i = (x i + y i) * (1 + δ i) := flAdd_def (x i) (y i) (δ i)

@[simp, grind =] theorem flVecSub_apply {n : ℕ} (x y δ : Fin n → ℝ) (i : Fin n) :
    flVecSub x y δ i = (x i - y i) * (1 + δ i) := flSub_def (x i) (y i) (δ i)

@[simp, grind =] theorem flVecCast_apply {n : ℕ} (x δ : Fin n → ℝ) (i : Fin n) :
    flVecCast x δ i = x i * (1 + δ i) := by rfl

@[simp, grind =] theorem flVecAdd_zero_pert {n : ℕ} (x y : Fin n → ℝ) : flVecAdd x y 0 = x + y := by
  ext i; simp

@[simp, grind =] theorem flVecSub_zero_pert {n : ℕ} (x y : Fin n → ℝ) : flVecSub x y 0 = x - y := by
  ext i; simp

@[simp, grind =] theorem flVecCast_zero_pert {n : ℕ} (x : Fin n → ℝ) : flVecCast x 0 = x := by
  ext i; simp

private lemma norm_toLp_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_le_of_abs_le {n : ℕ} {v w : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : Fin n, |v i| ≤ c * |w i|) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤
      c * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [norm_toLp_sq, mul_pow, norm_toLp_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Euclidean 2-norm forward error bound for `flVecAdd`. -/
theorem norm_flVecAdd_sub_le {n : ℕ} (x y δ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i, |δ i| ≤ u) :
    ‖WithLp.toLp 2 (flVecAdd x y δ) - (WithLp.toLp 2 x + WithLp.toLp 2 y)‖ ≤
      u * ‖WithLp.toLp 2 x + WithLp.toLp 2 y‖ :=
  norm_toLp_le_of_abs_le (v := fun i ↦ flVecAdd x y δ i - (x i + y i))
    (w := fun i ↦ x i + y i) hu fun i ↦ (isFloatRound_flAdd (hδ i)).abs_sub_le

/-- Euclidean 2-norm forward error bound for `flVecSub`. -/
theorem norm_flVecSub_sub_le {n : ℕ} (x y δ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i, |δ i| ≤ u) :
    ‖WithLp.toLp 2 (flVecSub x y δ) - (WithLp.toLp 2 x - WithLp.toLp 2 y)‖ ≤
      u * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ :=
  norm_toLp_le_of_abs_le (v := fun i ↦ flVecSub x y δ i - (x i - y i))
    (w := fun i ↦ x i - y i) hu fun i ↦ (isFloatRound_flSub (hδ i)).abs_sub_le

/-- Euclidean 2-norm forward error bound for precision casting `flVecCast`. -/
theorem norm_flVecCast_sub_le {n : ℕ} (x δ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i, |δ i| ≤ u) :
    ‖WithLp.toLp 2 (flVecCast x δ) - WithLp.toLp 2 x‖ ≤ u * ‖WithLp.toLp 2 x‖ :=
  norm_toLp_le_of_abs_le (v := fun i ↦ flVecCast x δ i - x i) (w := x) hu fun i ↦ by
    simp only [flVecCast_apply, show x i * (1 + δ i) - x i = δ i * x i by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hδ i) (abs_nonneg _)

/-- Euclidean 2-norm magnitude bound for precision casting `flVecCast`. -/
theorem norm_flVecCast_le {n : ℕ} (x δ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) :
    ‖WithLp.toLp 2 (flVecCast x δ)‖ ≤ (1 + u) * ‖WithLp.toLp 2 x‖ :=
  norm_toLp_le_of_abs_le (by linarith) fun i ↦
    ((isFloatRound_iff u (x i) (flVecCast x δ i)).mpr ⟨δ i, hδ i, rfl⟩).abs_le

/-- Euclidean 2-norm error bound under componentwise inverse rounding `IsFloatRoundInv`. -/
theorem norm_sub_le_of_isFloatRoundInv {n : ℕ} {v z : Fin n → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, IsFloatRoundInv u (v i) (z i)) :
    ‖WithLp.toLp 2 z - WithLp.toLp 2 v‖ ≤ u * ‖WithLp.toLp 2 z‖ :=
  norm_toLp_le_of_abs_le (v := fun i ↦ z i - v i) (w := z) hu fun i ↦ (h i).abs_sub_le

/-- Euclidean 2-norm vector update bound under componentwise inverse rounding `IsFloatRoundInv`. -/
theorem norm_sub_add_le_of_isFloatRoundInv {n : ℕ} {x y z : Fin n → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, IsFloatRoundInv u (x i + y i) (z i)) :
    ‖WithLp.toLp 2 z - (WithLp.toLp 2 x + WithLp.toLp 2 y)‖ ≤ u * ‖WithLp.toLp 2 z‖ :=
  norm_sub_le_of_isFloatRoundInv (v := fun i ↦ x i + y i) hu h

/-- Euclidean 2-norm vector update bound in terms of the computed vector under standard rounding. -/
theorem norm_sub_add_le_div_one_sub_of_isFloatRound {n : ℕ} {x y z : Fin n → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u < 1) (h : ∀ i, IsFloatRound u (x i + y i) (z i)) :
    ‖WithLp.toLp 2 z - (WithLp.toLp 2 x + WithLp.toLp 2 y)‖ ≤ (u / (1 - u)) * ‖WithLp.toLp 2 z‖ :=
  norm_sub_add_le_of_isFloatRoundInv (div_nonneg hu (sub_pos.mpr hu1).le)
    fun i ↦ IsFloatRound.isFloatRoundInv hu hu1 (h i)

end InverseRoundingAndVectorOps

/-! ### Floating-point matrix-vector multiplication and residual bounds -/

section MatVecAndResidual
open scoped _root_.Matrix.Norms.L2Operator

/-- Floating-point matrix-vector multiplication `fl(A x)` computed via rowwise `flDot`. -/
def flMatVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) : Fin m → ℝ := fun i ↦ flDot (fun j ↦ A i j) x (δ i) (η i)

theorem flMatVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) : flMatVec A x δ η = fun i ↦ flDot (fun j ↦ A i j) x (δ i) (η i) := by
  rfl

@[simp, grind =] theorem flMatVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) (i : Fin m) :
    flMatVec A x δ η i = flDot (fun j ↦ A i j) x (δ i) (η i) := by rfl

@[simp, grind =] theorem flMatVec_zero_pert {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : flMatVec A x 0 0 = A *ᵥ x := by ext i; simp [Matrix.mulVec, dotProduct]

private lemma entryAbs_mulVec_abs_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) : 0 ≤ ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (A.entryAbs_nonneg i _) (abs_nonneg _)

/-- Componentwise forward error bound for `flMatVec` in multiplicative `(1 + u)^n - 1` form. -/
theorem abs_mulVec_sub_flMatVec_le_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u)
    (hη : ∀ i j, |η i j| ≤ u) (i : Fin m) :
    |(A *ᵥ x - flMatVec A x δ η) i| ≤
      ((1 + u) ^ n - 1) * ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i := by
  simpa only [Pi.sub_apply, Matrix.mulVec, dotProduct, flMatVec_apply, Matrix.entryAbs_apply] using
    abs_dot_sub_flDot_le_mul (fun j ↦ A i j) x (δ i) (η i) hu (hδ i) (hη i)

/-- Componentwise forward error bound for `flMatVec`: when `0 ≤ u` and `n * u < 1`,
`|(A *ᵥ x - flMatVec A x δ η) i| ≤ triGammaConst n u * (|A| *ᵥ |x|) i`. -/
theorem abs_mulVec_sub_flMatVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) (i : Fin m) :
    |(A *ᵥ x - flMatVec A x δ η) i| ≤
      triGammaConst n u * ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i :=
  (abs_mulVec_sub_flMatVec_le_mul A x δ η hu hδ hη i).trans
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_triGammaConst hu hlt)
      (entryAbs_mulVec_abs_nonneg A x i))

private lemma row_entryAbs_mulVec_le_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i ≤
      ‖(WithLp.toLp 2 (fun j ↦ A i j) : EuclideanSpace ℝ (Fin n))‖ *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  let aAbs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |A i j|)
  let xAbs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |x j|)
  have hinner : @inner ℝ _ _ aAbs xAbs = ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i := by
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [aAbs, xAbs, mul_comm]
  have hna : ‖aAbs‖ = ‖(WithLp.toLp 2 (fun j ↦ A i j) : EuclideanSpace ℝ (Fin n))‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_toLp_sq, norm_toLp_sq]; exact Finset.sum_congr rfl fun j _ ↦ sq_abs (A i j)
  have hnx : ‖xAbs‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_toLp_sq, norm_toLp_sq]; exact Finset.sum_congr rfl fun j _ ↦ sq_abs (x j)
  rw [← hinner, ← hna, ← hnx]; exact real_inner_le_norm aAbs xAbs

private lemma norm_toLp_le_of_abs_le_entryAbs_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) {v : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c * ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ≤
      c * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  have hF_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (norm_nonneg _))).mp ?_
  rw [norm_toLp_sq, mul_pow, mul_pow, Real.sq_sqrt hF_nn]
  have hsum_eq : c ^ 2 * (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ i : Fin m, (c * ‖(WithLp.toLp 2 (fun j ↦ A i j) : EuclideanSpace ℝ (Fin n))‖ *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← norm_toLp_sq (fun j ↦ A i j)]; ring
  rw [hsum_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : |v i| ≤ c * ‖(WithLp.toLp 2 (fun j ↦ A i j) : EuclideanSpace ℝ (Fin n))‖ *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
    (hv i).trans <|
      (mul_le_mul_of_nonneg_left (row_entryAbs_mulVec_le_norm A x i) hc).trans_eq (by ring)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hrow 2

private lemma frobenius_le_sqrt_rank_and_width {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ≤ Real.sqrt A.rank * ‖A‖ ∧
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ≤ Real.sqrt n * ‖A‖ := by
  have h1 : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ≤ Real.sqrt A.rank * ‖A‖ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (A.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul).2
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr A.rank_le_width)) (norm_nonneg A))⟩

/-- Euclidean Frobenius-norm bound for floating-point matrix-vector multiplication:
`‖toLp 2 (A *ᵥ x - flMatVec A x δ η)‖ ≤ triGammaConst n u * ‖A‖_F * ‖toLp 2 x‖`. -/
theorem norm_mulVec_sub_flMatVec_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) :
    ‖WithLp.toLp 2 (A *ᵥ x - flMatVec A x δ η)‖ ≤
      triGammaConst n u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * ‖WithLp.toLp 2 x‖ :=
  norm_toLp_le_of_abs_le_entryAbs_mulVec A x (triGammaConst_nonneg hu hlt)
    (abs_mulVec_sub_flMatVec_le A x δ η hu hlt hδ hη)

/-- Rank-refined Euclidean spectral-norm bound for `flMatVec` in `Matrix.Norms.L2Operator`:
`‖toLp 2 (A *ᵥ x - flMatVec A x δ η)‖ ≤ √(rank A) * triGammaConst n u * ‖A‖ * ‖toLp 2 x‖`. -/
theorem norm_mulVec_sub_flMatVec_le_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) :
    ‖WithLp.toLp 2 (A *ᵥ x - flMatVec A x δ η)‖ ≤
      Real.sqrt A.rank * triGammaConst n u * ‖A‖ * ‖WithLp.toLp 2 x‖ :=
  (norm_mulVec_sub_flMatVec_le_frobenius A x δ η hu hlt hδ hη).trans <|
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (frobenius_le_sqrt_rank_and_width A).1
        (triGammaConst_nonneg hu hlt))
      (norm_nonneg _)).trans_eq (by ring)

/-- Euclidean spectral-norm bound for floating-point matrix-vector multiplication:
`‖toLp 2 (A *ᵥ x - flMatVec A x δ η)‖ ≤ √n * triGammaConst n u * ‖A‖ * ‖toLp 2 x‖`. -/
theorem norm_mulVec_sub_flMatVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) :
    ‖WithLp.toLp 2 (A *ᵥ x - flMatVec A x δ η)‖ ≤
      Real.sqrt n * triGammaConst n u * ‖A‖ * ‖WithLp.toLp 2 x‖ :=
  (norm_mulVec_sub_flMatVec_le_frobenius A x δ η hu hlt hδ hη).trans <|
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (frobenius_le_sqrt_rank_and_width A).2
        (triGammaConst_nonneg hu hlt))
      (norm_nonneg _)).trans_eq (by ring)

/-- Euclidean spectral-norm bound for transposed matrix-vector multiplication `fl(Aᵀ r)` with
`A : Matrix (Fin m) (Fin n) ℝ`: since `rank(Aᵀ) = rank(A) ≤ n`, the dimensional factor is `√n`
while the inner-product constant is `triGammaConst m u`. -/
theorem norm_transpose_mulVec_sub_flMatVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (δ η : Fin n → Fin m → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (m : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ r - flMatVec Aᵀ r δ η)‖ ≤
      Real.sqrt n * triGammaConst m u * ‖A‖ * ‖WithLp.toLp 2 r‖ := by
  have hfrob := norm_mulVec_sub_flMatVec_le_frobenius Aᵀ r δ η hu hlt hδ hη
  have hsum : (∑ i : Fin n, ∑ j : Fin m, (Aᵀ i j) ^ 2) =
      ∑ j : Fin m, ∑ i : Fin n, (A j i) ^ 2 := by rw [Finset.sum_comm]; rfl
  rw [hsum] at hfrob
  exact hfrob.trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (frobenius_le_sqrt_rank_and_width A).2 (triGammaConst_nonneg hu hlt))
    (norm_nonneg _)).trans_eq (by ring)

/-- Floating-point linear residual `fl(b - A x) = flVecSub b (flMatVec A x δ η) ζ`. -/
def flResidual {m n : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) (ζ : Fin m → ℝ) : Fin m → ℝ := flVecSub b (flMatVec A x δ η) ζ

theorem flResidual_def {m n : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) (ζ : Fin m → ℝ) :
    flResidual b A x δ η ζ = flVecSub b (flMatVec A x δ η) ζ := by rfl

@[simp, grind =] theorem flResidual_apply {m n : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) (ζ : Fin m → ℝ) (i : Fin m) :
    flResidual b A x δ η ζ i = (b i - flMatVec A x δ η i) * (1 + ζ i) :=
  flVecSub_apply b (flMatVec A x δ η) ζ i

@[simp, grind =] theorem flResidual_zero_pert {m n : ℕ} (b : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : flResidual b A x 0 0 0 = b - A *ᵥ x := by
  rw [flResidual_def, flMatVec_zero_pert, flVecSub_zero_pert]

/-- With zero rounding perturbations, `WithLp.toLp 2 (flResidual b A x 0 0 0)` coincides with
`Matrix.linearResidual`. -/
theorem toLp_flResidual_zero_pert {m n : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : WithLp.toLp 2 (flResidual b A x 0 0 0) =
      A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x) := by
  rw [flResidual_zero_pert, Matrix.linearResidual_toLp]

/-- Componentwise forward error bound for `flResidual`: when `0 ≤ u` and `(n + 1) * u < 1`,
`|(b - A *ᵥ x - flResidual b A x δ η ζ) i| ≤ triGammaConst (n + 1) u * (|A| *ᵥ |x|) i + u * |b i|`.
-/
theorem abs_sub_flResidual_le {m n : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) (ζ : Fin m → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hlt : ((n + 1 : ℕ) : ℝ) * u < 1) (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u)
    (hζ : ∀ i, |ζ i| ≤ u) (i : Fin m) :
    |((b - A *ᵥ x) - flResidual b A x δ η ζ) i| ≤
      triGammaConst (n + 1) u * ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i + u * |b i| := by
  set yHat : ℝ := flMatVec A x δ η i; set y : ℝ := (A *ᵥ x) i
  set M : ℝ := ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i
  have hM_nn : 0 ≤ M := entryAbs_mulVec_abs_nonneg A x i
  have herr : |y - yHat| ≤ ((1 + u) ^ n - 1) * M :=
    abs_mulVec_sub_flMatVec_le_mul A x δ η hu hδ hη i
  have hy_le : |y| ≤ M := by
    simp only [y, M, Matrix.mulVec, dotProduct, Matrix.entryAbs_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
  have hyHat_le : |yHat| ≤ (1 + u) ^ n * M := by
    have htri : |yHat| - |y| ≤ |y - yHat| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hid : ((b - A *ᵥ x) - flResidual b A x δ η ζ) i =
      ((yHat - y) + yHat * ζ i) - b i * ζ i := by
    simp only [Pi.sub_apply, flResidual_apply, yHat, y]; ring
  have hpart1 : |(yHat - y) + yHat * ζ i| ≤ triGammaConst (n + 1) u * M := by
    have h1 : |(yHat - y) + yHat * ζ i| ≤ ((1 + u) ^ (n + 1) - 1) * M := by
      calc |(yHat - y) + yHat * ζ i| ≤ |yHat - y| + |yHat * ζ i| := abs_add_le _ _
        _ = |y - yHat| + |yHat| * |ζ i| := by rw [abs_sub_comm, abs_mul]
        _ ≤ ((1 + u) ^ n - 1) * M + ((1 + u) ^ n * M) * u :=
            add_le_add herr (mul_le_mul hyHat_le (hζ i) (abs_nonneg _) (by positivity))
        _ = ((1 + u) ^ (n + 1) - 1) * M := by rw [pow_succ]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_triGammaConst hu hlt) hM_nn)
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add hpart1
    (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hζ i) (abs_nonneg _)))

/-- Euclidean 2-norm forward error bound for `flResidual`: when `0 ≤ u`, `1 ≤ n`, and
`2 * n * u < 1`, the residual error is bounded by
`√n * gammaTilde 2 n u * (‖A‖ * ‖toLp 2 x‖ + ‖toLp 2 b‖)`. -/
theorem norm_sub_flResidual_le {m n : ℕ} (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) (ζ : Fin m → ℝ) {u : ℝ} (hu : 0 ≤ u) (hn : 1 ≤ n)
    (hlt : 2 * (n : ℝ) * u < 1) (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u)
    (hζ : ∀ i, |ζ i| ≤ u) :
    ‖WithLp.toLp 2 ((b - A *ᵥ x) - flResidual b A x δ η ζ)‖ ≤
      Real.sqrt n * gammaTilde 2 n u * (‖A‖ * ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 b‖) := by
  have h2n_lt : ((2 * n : ℕ) : ℝ) * u < 1 := by simpa [Nat.cast_mul] using hlt
  have hn1_le : n + 1 ≤ 2 * n := by omega
  have hn1_lt : ((n + 1 : ℕ) : ℝ) * u < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn1_le) hu).trans_lt h2n_lt
  have hg_le : triGammaConst (n + 1) u ≤ gammaTilde 2 n u := by
    rw [show gammaTilde 2 n u = triGammaConst (2 * n) u by simpa using gammaTilde_natCast 2 n u]
    exact triGammaConst_mono_nat hn1_le hu h2n_lt
  have hg_nn : 0 ≤ gammaTilde 2 n u := gammaTilde_nonneg (by norm_num) hu hlt
  let v₁ : Fin m → ℝ := fun i ↦ (flMatVec A x δ η i - (A *ᵥ x) i) + flMatVec A x δ η i * ζ i
  let v₂ : Fin m → ℝ := fun i ↦ -(b i * ζ i)
  have hsplit : WithLp.toLp 2 ((b - A *ᵥ x) - flResidual b A x δ η ζ) =
      WithLp.toLp 2 v₁ + WithLp.toLp 2 v₂ := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply, flResidual_apply, v₁, v₂]; ring
  have hv₁_abs : ∀ i, |v₁ i| ≤
      gammaTilde 2 n u * ((Matrix.entryAbs A) *ᵥ fun j ↦ |x j|) i := fun i ↦ by
    have h := abs_sub_flResidual_le 0 A x δ η ζ hu hn1_lt hδ hη hζ i
    have hv₁_eq : |((0 - A *ᵥ x) - flResidual 0 A x δ η ζ) i| = |v₁ i| := by
      congr 1; simp only [Pi.sub_apply, Pi.zero_apply, flResidual_apply, v₁]; ring
    simp only [Pi.zero_apply, abs_zero, mul_zero, add_zero] at h
    exact (hv₁_eq ▸ h).trans (mul_le_mul_of_nonneg_right hg_le (entryAbs_mulVec_abs_nonneg A x i))
  have hv₁_norm : ‖WithLp.toLp 2 v₁‖ ≤
      Real.sqrt n * gammaTilde 2 n u * ‖A‖ * ‖WithLp.toLp 2 x‖ :=
    (norm_toLp_le_of_abs_le_entryAbs_mulVec A x hg_nn hv₁_abs).trans <|
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (frobenius_le_sqrt_rank_and_width A).2 hg_nn)
        (norm_nonneg _)).trans_eq (by ring)
  have hv₂_norm : ‖WithLp.toLp 2 v₂‖ ≤ Real.sqrt n * gammaTilde 2 n u * ‖WithLp.toLp 2 b‖ := by
    have h1 : ‖WithLp.toLp 2 v₂‖ ≤ u * ‖WithLp.toLp 2 b‖ :=
      norm_toLp_le_of_abs_le (w := b) hu fun i ↦ by
        simp only [v₂, abs_neg, abs_mul]; rw [mul_comm |b i|]
        exact mul_le_mul_of_nonneg_right (hζ i) (abs_nonneg _)
    have hsqrt1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    have hu_le_g : u ≤ gammaTilde 2 n u := by
      rw [gammaTilde_def, le_div_iff₀ (sub_pos.mpr hlt)]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      nlinarith [show 0 ≤ 2 * (n : ℝ) * u ^ 2 by positivity]
    have hu_le : u ≤ Real.sqrt n * gammaTilde 2 n u := by
      simpa only [one_mul] using mul_le_mul hsqrt1 hu_le_g hu (Real.sqrt_nonneg n)
    exact h1.trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _))
  rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add hv₁_norm hv₂_norm).trans_eq (by ring))

end MatVecAndResidual

/-! ### Concrete floating-point triangular substitution and backward error analysis -/

section TriangularSubstitution
open scoped _root_.Matrix.Norms.L2Operator

/-- Left-to-right row accumulation for forward substitution: starting from `s₀ = b_i`, step `k`
computes `s_{k+1} = (s_k - l_row k * x_prev k * (1 + δ_row k)) * (1 + η_row k)`. -/
def flForwardAcc {m : ℕ} (b_i : ℝ) (l_row x_prev δ_row η_row : Fin m → ℝ) : ℝ :=
  Fin.foldl m (fun s k ↦ flSub s (flMul (l_row k) (x_prev k) (δ_row k)) (η_row k)) b_i

theorem flForwardAcc_def {m : ℕ} (b_i : ℝ) (l_row x_prev δ_row η_row : Fin m → ℝ) :
    flForwardAcc b_i l_row x_prev δ_row η_row =
      Fin.foldl m (fun s k ↦ flSub s (flMul (l_row k) (x_prev k) (δ_row k)) (η_row k)) b_i := by
  rfl

@[simp, grind =] theorem flForwardAcc_zero (b_i : ℝ) (l_row x_prev δ_row η_row : Fin 0 → ℝ) :
    flForwardAcc b_i l_row x_prev δ_row η_row = b_i := by rfl

@[simp, grind =] theorem flForwardAcc_succ {m : ℕ} (b_i : ℝ)
    (l_row x_prev δ_row η_row : Fin (m + 1) → ℝ) :
    flForwardAcc b_i l_row x_prev δ_row η_row =
      (flForwardAcc b_i (Fin.init l_row) (Fin.init x_prev) (Fin.init δ_row) (Fin.init η_row) -
        l_row (Fin.last m) * x_prev (Fin.last m) * (1 + δ_row (Fin.last m))) *
        (1 + η_row (Fin.last m)) := by
  rw [flForwardAcc_def, Fin.foldl_succ_last, flSub_def, flMul_def]; rfl

@[simp, grind =] theorem flForwardAcc_zero_pert {m : ℕ} (b_i : ℝ) (l_row x_prev : Fin m → ℝ) :
    flForwardAcc b_i l_row x_prev 0 0 = b_i - ∑ k : Fin m, l_row k * x_prev k := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hinit0 : Fin.init (0 : Fin (r + 1) → ℝ) = 0 := by ext k; rfl
    rw [flForwardAcc_succ, hinit0, ih, Fin.sum_univ_castSucc]; simp [Fin.init]; ring

private lemma flForwardAcc_backward_eq {m : ℕ} (b_i : ℝ) (l_row x_prev δ_row η_row : Fin m → ℝ)
    (hη : ∀ k : Fin m, 1 + η_row k ≠ 0) :
    flForwardAcc b_i l_row x_prev δ_row η_row * (∏ r : Fin m, (1 + η_row r)⁻¹) +
      ∑ k : Fin m, l_row k * x_prev k *
        ((1 + δ_row k) * ∏ r : Fin m, if r < k then (1 + η_row r)⁻¹ else 1) = b_i := by
  induction m with
  | zero => simp
  | succ q ih =>
    have ih_step := ih (Fin.init l_row) (Fin.init x_prev) (Fin.init δ_row) (Fin.init η_row)
      (fun k ↦ hη k.castSucc)
    set sPrev := flForwardAcc b_i (Fin.init l_row) (Fin.init x_prev)
      (Fin.init δ_row) (Fin.init η_row)
    set P := ∏ r : Fin q, (1 + η_row r.castSucc)⁻¹
    rw [flForwardAcc_succ, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hterm_s : (sPrev - l_row (Fin.last q) * x_prev (Fin.last q) *
        (1 + δ_row (Fin.last q))) * (1 + η_row (Fin.last q)) * (P * (1 + η_row (Fin.last q))⁻¹) =
        sPrev * P - l_row (Fin.last q) * x_prev (Fin.last q) * ((1 + δ_row (Fin.last q)) * P) := by
      have hmul_inv := mul_inv_cancel₀ (hη (Fin.last q))
      linear_combination (sPrev - l_row (Fin.last q) * x_prev (Fin.last q) *
        (1 + δ_row (Fin.last q))) * P * hmul_inv
    have hprod_last : (∏ r : Fin (q + 1), if r < Fin.last q then (1 + η_row r)⁻¹ else 1) = P := by
      rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_last, P]
    have hsum_cast : (∑ k : Fin q, l_row k.castSucc * x_prev k.castSucc *
        ((1 + δ_row k.castSucc) *
          ∏ r : Fin (q + 1), if r < k.castSucc then (1 + η_row r)⁻¹ else 1)) =
        ∑ k : Fin q, Fin.init l_row k * Fin.init x_prev k *
          ((1 + Fin.init δ_row k) *
            ∏ r : Fin q, if r < k then (1 + Fin.init η_row r)⁻¹ else 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.prod_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff, not_lt_of_ge (Fin.le_last _), ↓reduceIte, mul_one,
        Fin.init]
    have hP_init : (∏ r : Fin q, (1 + Fin.init η_row r)⁻¹) = P := rfl
    rw [hP_init] at ih_step; rw [hterm_s, hprod_last, hsum_cast]; linarith

/-- Concrete recursive floating-point forward substitution solving `L x = b` for lower-triangular
`L : Matrix (Fin n) (Fin n) ℝ`, with multiplication errors `δ`, subtraction errors `η`, and
diagonal division errors `ζ`. -/
noncomputable def flForwardSub : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →
    (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _, _, _, _ => 0
  | n + 1, L, b, δ, η, ζ =>
    let xPrev := flForwardSub (L.submatrix Fin.castSucc Fin.castSucc) (fun i ↦ b i.castSucc)
      (fun i j ↦ δ i.castSucc j.castSucc) (fun i j ↦ η i.castSucc j.castSucc) (fun i ↦ ζ i.castSucc)
    let sLast := flForwardAcc (b (Fin.last n)) (fun k ↦ L (Fin.last n) k.castSucc) xPrev
      (fun k ↦ δ (Fin.last n) k.castSucc) (fun k ↦ η (Fin.last n) k.castSucc)
    Fin.snoc xPrev (flDiv sLast (L (Fin.last n) (Fin.last n)) (ζ (Fin.last n)))

@[simp, grind =] theorem flForwardSub_zero (L : Matrix (Fin 0) (Fin 0) ℝ) (b : Fin 0 → ℝ)
    (δ η : Fin 0 → Fin 0 → ℝ) (ζ : Fin 0 → ℝ) : flForwardSub L b δ η ζ = 0 := by rfl

@[simp, grind =] theorem flForwardSub_succ_castSucc {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : Fin (n + 1) → ℝ)
    (δ η : Fin (n + 1) → Fin (n + 1) → ℝ) (ζ : Fin (n + 1) → ℝ) (i : Fin n) :
    flForwardSub L b δ η ζ i.castSucc =
      flForwardSub (L.submatrix Fin.castSucc Fin.castSucc) (fun r ↦ b r.castSucc)
        (fun r c ↦ δ r.castSucc c.castSucc) (fun r c ↦ η r.castSucc c.castSucc)
        (fun r ↦ ζ r.castSucc) i := by
  conv_lhs => unfold flForwardSub
  exact Fin.snoc_castSucc _ _ i

@[simp, grind =] theorem flForwardSub_succ_last {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ) (δ η : Fin (n + 1) → Fin (n + 1) → ℝ) (ζ : Fin (n + 1) → ℝ) :
    flForwardSub L b δ η ζ (Fin.last n) = flDiv
      (flForwardAcc (b (Fin.last n)) (fun k : Fin n ↦ L (Fin.last n) k.castSucc)
        (fun k : Fin n ↦ flForwardSub L b δ η ζ k.castSucc)
        (fun k : Fin n ↦ δ (Fin.last n) k.castSucc) (fun k : Fin n ↦ η (Fin.last n) k.castSucc))
      (L (Fin.last n) (Fin.last n)) (ζ (Fin.last n)) := by
  rw [funext (flForwardSub_succ_castSucc L b δ η ζ)]
  conv_lhs => unfold flForwardSub
  exact Fin.snoc_last _ _

/-- Explicit row-by-row recurrence satisfied by `flForwardSub`: at row `i : Fin n`, `flForwardSub`
accumulates `s_i` over `k < i` via `flForwardAcc` and divides by `L i i` via `flDiv`. -/
theorem flForwardSub_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) (i : Fin n) :
    flForwardSub L b δ η ζ i = flDiv
      (flForwardAcc (b i) (fun k : Fin i.val ↦ L i ⟨k.val, k.isLt.trans i.isLt⟩)
        (fun k : Fin i.val ↦ flForwardSub L b δ η ζ ⟨k.val, k.isLt.trans i.isLt⟩)
        (fun k : Fin i.val ↦ δ i ⟨k.val, k.isLt.trans i.isLt⟩)
        (fun k : Fin i.val ↦ η i ⟨k.val, k.isLt.trans i.isLt⟩)) (L i i) (ζ i) := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.lastCases (by rw [flForwardSub_succ_last]; rfl) (fun j ↦ ?_) i
    rw [flForwardSub_succ_castSucc, ih]; congr 1; congr 1; ext k
    exact (flForwardSub_succ_castSucc L b δ η ζ ⟨k.val, k.isLt.trans j.isLt⟩).symm

/-- Explicit lower-triangular backward perturbation matrix `ΔL` such that
`(L + ΔL) *ᵥ flForwardSub L b δ η ζ = b`. -/
noncomputable def flForwardSubDelta {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j < i then L i j * ((1 + δ i j) *
      (∏ r : Fin i.val, if r.val < j.val then (1 + η i ⟨r.val, r.isLt.trans i.isLt⟩)⁻¹ else 1) - 1)
    else if j = i then L i i * ((1 + ζ i)⁻¹ *
      (∏ r : Fin i.val, (1 + η i ⟨r.val, r.isLt.trans i.isLt⟩)⁻¹) - 1)
    else 0

theorem flForwardSubDelta_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (δ η : Fin n → Fin n → ℝ)
    (ζ : Fin n → ℝ) : flForwardSubDelta L δ η ζ = Matrix.of fun i j ↦
      if j < i then L i j * ((1 + δ i j) * (∏ r : Fin i.val,
        if r.val < j.val then (1 + η i ⟨r.val, r.isLt.trans i.isLt⟩)⁻¹ else 1) - 1)
      else if j = i then L i i * ((1 + ζ i)⁻¹ *
        (∏ r : Fin i.val, (1 + η i ⟨r.val, r.isLt.trans i.isLt⟩)⁻¹) - 1)
      else 0 := by rfl

/-- `flForwardSubDelta L δ η ζ` is lower triangular. -/
theorem flForwardSubDelta_isLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) :
    (flForwardSubDelta L δ η ζ).IsLowerTriangular := fun i j hij ↦ by
  have hij' : i < j := hij; simp [flForwardSubDelta_def, not_lt_of_gt hij', hij'.ne']

@[simp, grind =] theorem flForwardSubDelta_zero_pert {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    flForwardSubDelta L 0 0 0 = 0 := by
  ext i j; rw [flForwardSubDelta_def]
  simp only [Matrix.of_apply, Pi.zero_apply, add_zero, inv_one, ite_self, Finset.prod_const_one,
    mul_one, sub_self, mul_zero, Matrix.zero_apply]

private lemma flForwardSubDelta_entry_le {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) (hζ : ∀ i, |ζ i| ≤ u)
    (i j : Fin n) : |flForwardSubDelta L δ η ζ i j| ≤ triGammaConst n u * |L i j| := by
  rw [flForwardSubDelta_def, Matrix.of_apply]; split_ifs with hji hjeq
  · rw [abs_mul, mul_comm |L i j|]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    let d : Fin i.val → ℝ := fun r ↦
      if r.val < j.val then η i ⟨r.val, r.isLt.trans i.isLt⟩ else if r.val = j.val then δ i j else 0
    let s : Fin i.val → Bool := fun r ↦ decide (j.val ≤ r.val)
    have hi_lt := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hu).trans_lt hlt
    have hd_le : ∀ r : Fin i.val, |d r| ≤ u := fun r ↦ by
      dsimp only [d]; split_ifs
      · exact hη i _
      · exact hδ i j
      · simpa using hu
    have hprod_eq : (∏ r : Fin i.val, if s r then (1 + d r) else (1 + d r)⁻¹) =
        (1 + δ i j) * ∏ r : Fin i.val,
          if r.val < j.val then (1 + η i ⟨r.val, r.isLt.trans i.isLt⟩)⁻¹ else 1 := by
      let r₀ : Fin i.val := ⟨j.val, hji⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun r : Fin i.val ↦ if r.val < j.val then (1 + η i ⟨r.val, r.isLt.trans i.isLt⟩)⁻¹
            else 1) (Finset.mem_univ r₀)]
      have hr₀_lhs : (if s r₀ then (1 + d r₀) else (1 + d r₀)⁻¹) = 1 + δ i j := by simp [s, d, r₀]
      have hr₀_rhs : (if r₀.val < j.val then (1 + η i ⟨r₀.val, r₀.isLt.trans i.isLt⟩)⁻¹
          else 1) = 1 := by simp [r₀]
      rw [hr₀_lhs, hr₀_rhs, one_mul]; congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_ne : r.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      by_cases hrj : r.val < j.val <;>
        simp [s, d, hrj, hr_ne, not_le_of_gt, le_of_not_gt]
    rw [← hprod_eq]
    exact (abs_prod_signed_one_add_sub_one_le_triGammaConst d s hu hi_lt hd_le).trans
      (triGammaConst_mono_nat i.isLt.le hu hlt)
  · subst hjeq; rw [abs_mul, mul_comm |L j j|]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    let d : Fin (j.val + 1) → ℝ :=
      Fin.snoc (fun r : Fin j.val ↦ η j ⟨r.val, r.isLt.trans j.isLt⟩) (ζ j)
    let s : Fin (j.val + 1) → Bool := fun _ ↦ false
    have hj1_lt : ((j.val + 1 : ℕ) : ℝ) * u < 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt) hu).trans_lt hlt
    have hd_le : ∀ r : Fin (j.val + 1), |d r| ≤ u :=
      Fin.lastCases (by simp [d, hζ j]) (fun r ↦ by simp [d, hη j _])
    have hprod_eq : (∏ r : Fin (j.val + 1), if s r then (1 + d r) else (1 + d r)⁻¹) =
        (1 + ζ j)⁻¹ * ∏ r : Fin j.val, (1 + η j ⟨r.val, r.isLt.trans j.isLt⟩)⁻¹ := by
      rw [Fin.prod_univ_castSucc]; simp [s, d, mul_comm]
    rw [← hprod_eq]
    exact (abs_prod_signed_one_add_sub_one_le_triGammaConst d s hu hj1_lt hd_le).trans
      (triGammaConst_mono_nat j.isLt hu hlt)
  · rw [abs_zero]; exact mul_nonneg (triGammaConst_nonneg hu hlt) (abs_nonneg _)

private lemma mulVec_add_flForwardSubDelta {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) (hη : ∀ i j, 1 + η i j ≠ 0)
    (hζ : ∀ i, 1 + ζ i ≠ 0) :
    (L + flForwardSubDelta L δ η ζ) *ᵥ flForwardSub L b δ η ζ = b := by
  set xHat := flForwardSub L b δ η ζ; set ΔL := flForwardSubDelta L δ η ζ; ext i
  set lRow : Fin i.val → ℝ := fun k ↦ L i ⟨k.val, k.isLt.trans i.isLt⟩
  set xPrev : Fin i.val → ℝ := fun k ↦ xHat ⟨k.val, k.isLt.trans i.isLt⟩
  set δRow : Fin i.val → ℝ := fun k ↦ δ i ⟨k.val, k.isLt.trans i.isLt⟩
  set ηRow : Fin i.val → ℝ := fun k ↦ η i ⟨k.val, k.isLt.trans i.isLt⟩
  set s := flForwardAcc (b i) lRow xPrev δRow ηRow
  have hs_eq : L i i * xHat i * (1 + ζ i)⁻¹ = s := by
    have hLii := hdiag i; have hζi := hζ i
    have hx_div : xHat i = (s / L i i) * (1 + ζ i) :=
      (flForwardSub_apply L b δ η ζ i).trans (flDiv_def _ _ _)
    rw [hx_div]; field_simp
  have hacc := flForwardAcc_backward_eq (b i) lRow xPrev δRow ηRow (fun k ↦ hη i _)
  have hacc' : L i i * xHat i * (1 + ζ i)⁻¹ * (∏ r : Fin i.val, (1 + ηRow r)⁻¹) +
      ∑ k : Fin i.val, lRow k * xPrev k *
        ((1 + δRow k) * ∏ r : Fin i.val, if r < k then (1 + ηRow r)⁻¹ else 1) = b i := by
    rwa [hs_eq]
  change ∑ j : Fin n, (L i j + ΔL i j) * xHat j = b i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag_term : (L i i + ΔL i i) * xHat i =
      L i i * xHat i * (1 + ζ i)⁻¹ * ∏ r : Fin i.val, (1 + ηRow r)⁻¹ := by
    simp only [ΔL, flForwardSubDelta_def, Matrix.of_apply, lt_irrefl, ↓reduceIte, ηRow]; ring
  have hoff_sum : (∑ j ∈ Finset.univ.erase i, (L i j + ΔL i j) * xHat j) =
      ∑ k : Fin i.val, lRow k * xPrev k *
        ((1 + δRow k) * ∏ r : Fin i.val, if r < k then (1 + ηRow r)⁻¹ else 1) := by
    have hfilter : (∑ j ∈ Finset.univ.erase i, (L i j + ΔL i j) * xHat j) =
        ∑ j ∈ Finset.univ.filter (· < i), (L i j + ΔL i j) * xHat j := by
      refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩) (fun j hj hnot ↦ ?_)).symm
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hnotlt : ¬ j < i := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hij : i < j := lt_of_le_of_ne (le_of_not_gt hnotlt) hj_ne.symm
      have hΔ0 : ΔL i j = 0 := flForwardSubDelta_isLowerTriangular L δ η ζ hij
      rw [hL hij, hΔ0, add_zero, zero_mul]
    rw [hfilter]
    refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (· < i)) ↦
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin i.val)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun k _ ↦ ⟨⟨k.val, k.isLt.trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩) (fun j hj ↦ ?_)
    have hji : j < i := (Finset.mem_filter.mp hj).2
    simp only [ΔL, flForwardSubDelta_def, Matrix.of_apply, hji, ↓reduceIte, lRow, xPrev, δRow, ηRow]
    simp only [Fin.lt_def]; ring
  rw [hdiag_term, hoff_sum]; exact hacc'

/-- With zero rounding perturbations, `flForwardSub L b 0 0 0` solves `L *ᵥ x = b` exactly whenever
`L` is lower triangular with nonzero diagonal entries. -/
@[simp, grind =] theorem mulVec_flForwardSub_zero_pert {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (b : Fin n → ℝ) :
    L *ᵥ flForwardSub L b 0 0 0 = b := by
  have h := mulVec_add_flForwardSubDelta hL hdiag b 0 0 0
    (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num)
  rwa [flForwardSubDelta_zero_pert, add_zero] at h

/-- **Backward error theorem for floating-point forward substitution**: if `0 ≤ u`, `n * u < 1`,
all rounding perturbations have magnitude `≤ u`, and `L` is lower triangular with nonzero diagonal,
then there exists lower-triangular `ΔL` with `|ΔL i j| ≤ triGammaConst n u * |L i j|`,
`(L + ΔL) *ᵥ flForwardSub L b δ η ζ = b`, `‖ΔL‖_F ≤ triGammaConst n u * ‖L‖_F`, and
`‖ΔL‖ ≤ √n * triGammaConst n u * ‖L‖`. -/
theorem exists_backwardError_flForwardSub {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) (hζ : ∀ i, |ζ i| ≤ u) :
    ∃ ΔL : Matrix (Fin n) (Fin n) ℝ,
      ΔL.IsLowerTriangular ∧ (∀ i j, |ΔL i j| ≤ triGammaConst n u * |L i j|) ∧
      (L + ΔL) *ᵥ flForwardSub L b δ η ζ = b ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (ΔL i j) ^ 2) ≤
        triGammaConst n u * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (L i j) ^ 2) ∧
      ‖ΔL‖ ≤ Real.sqrt n * triGammaConst n u * ‖L‖ := by
  have hEntry := flForwardSubDelta_entry_le L δ η ζ hu hlt hδ hη hζ
  obtain ⟨hfrob, -, hop⟩ :=
    PaperLib.Matrix.frobenius_and_l2_opNorm_le_of_entryAbs_le (triGammaConst_nonneg hu hlt) hEntry
  exact ⟨flForwardSubDelta L δ η ζ, flForwardSubDelta_isLowerTriangular L δ η ζ, hEntry,
    mulVec_add_flForwardSubDelta hL hdiag b δ η ζ
      (fun i j ↦ one_add_ne_zero_of_abs_le_of_nat_mul_lt_one hlt (hη i) j)
      (one_add_ne_zero_of_abs_le_of_nat_mul_lt_one hlt hζ), hfrob, hop⟩

/-- Forward-substitution backward error for `Rᵀ y = b` when `R` is upper triangular with nonzero
diagonal: yields lower-triangular `ΔL` with `(Rᵀ + ΔL) *ᵥ flForwardSub Rᵀ b δ η ζ = b` and
`‖ΔL‖ ≤ √n * triGammaConst n u * ‖R‖`. -/
theorem exists_backwardError_flForwardSub_transpose {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hdiag : ∀ i, R i i ≠ 0) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) (hζ : ∀ i, |ζ i| ≤ u) :
    ∃ ΔL : Matrix (Fin n) (Fin n) ℝ,
      ΔL.IsLowerTriangular ∧ (∀ i j, |ΔL i j| ≤ triGammaConst n u * |R j i|) ∧
      (Rᵀ + ΔL) *ᵥ flForwardSub Rᵀ b δ η ζ = b ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (ΔL i j) ^ 2) ≤
        triGammaConst n u * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (R i j) ^ 2) ∧
      ‖ΔL‖ ≤ Real.sqrt n * triGammaConst n u * ‖R‖ := by
  obtain ⟨ΔL, htri, hentry, hsol, hfrob, hop⟩ :=
    exists_backwardError_flForwardSub hR.transpose (fun i ↦ hdiag i) b δ η ζ hu hlt hδ hη hζ
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (Rᵀ i j) ^ 2) = ∑ i : Fin n, ∑ j : Fin n, (R i j) ^ 2 := by
    rw [Finset.sum_comm]; rfl
  have hnorm_t : ‖Rᵀ‖ = ‖R‖ := by
    simp
  rw [hsum] at hfrob; rw [hnorm_t] at hop; exact ⟨ΔL, htri, hentry, hsol, hfrob, hop⟩

/-- Concrete floating-point backward substitution solving `U x = b` for upper-triangular
`U : Matrix (Fin n) (Fin n) ℝ` via order-reversing `Fin.revPerm` conjugation of `flForwardSub`. -/
noncomputable def flBackSub {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ flForwardSub (U.submatrix Fin.revPerm Fin.revPerm)
    (fun r ↦ b (Fin.revPerm r)) (fun r c ↦ δ (Fin.revPerm r) (Fin.revPerm c))
    (fun r c ↦ η (Fin.revPerm r) (Fin.revPerm c)) (fun r ↦ ζ (Fin.revPerm r)) (Fin.revPerm i)

theorem flBackSub_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) : flBackSub U b δ η ζ =
      fun i ↦ flForwardSub (U.submatrix Fin.revPerm Fin.revPerm)
        (fun r ↦ b (Fin.revPerm r)) (fun r c ↦ δ (Fin.revPerm r) (Fin.revPerm c))
        (fun r c ↦ η (Fin.revPerm r) (Fin.revPerm c)) (fun r ↦ ζ (Fin.revPerm r))
        (Fin.revPerm i) := by rfl

/-- Explicit row-by-row recurrence satisfied by `flBackSub`: row `i` accumulates over the indices
strictly above `i` (in descending order) and divides by `U i i`. -/
theorem flBackSub_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) (i : Fin n) :
    flBackSub U b δ η ζ i = flDiv (flForwardAcc (b i)
      (fun k : Fin i.rev.val ↦ U i (⟨k.val, k.isLt.trans i.rev.isLt⟩ : Fin n).rev)
      (fun k : Fin i.rev.val ↦ flBackSub U b δ η ζ (⟨k.val, k.isLt.trans i.rev.isLt⟩ : Fin n).rev)
      (fun k : Fin i.rev.val ↦ δ i (⟨k.val, k.isLt.trans i.rev.isLt⟩ : Fin n).rev)
      (fun k : Fin i.rev.val ↦ η i (⟨k.val, k.isLt.trans i.rev.isLt⟩ : Fin n).rev))
      (U i i) (ζ i) := by
  conv_lhs => unfold flBackSub
  rw [flForwardSub_apply]
  simp only [Fin.revPerm_apply, Matrix.submatrix_apply, Fin.rev_rev, flBackSub_def]; rfl

/-- Explicit upper-triangular backward perturbation matrix `ΔU` such that
`(U + ΔU) *ᵥ flBackSub U b δ η ζ = b`. -/
noncomputable def flBackSubDelta {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (flForwardSubDelta (U.submatrix Fin.revPerm Fin.revPerm)
    (fun r c ↦ δ (Fin.revPerm r) (Fin.revPerm c)) (fun r c ↦ η (Fin.revPerm r) (Fin.revPerm c))
    (fun r ↦ ζ (Fin.revPerm r))).submatrix Fin.revPerm Fin.revPerm

theorem flBackSubDelta_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (δ η : Fin n → Fin n → ℝ)
    (ζ : Fin n → ℝ) : flBackSubDelta U δ η ζ =
      (flForwardSubDelta (U.submatrix Fin.revPerm Fin.revPerm)
        (fun r c ↦ δ (Fin.revPerm r) (Fin.revPerm c)) (fun r c ↦ η (Fin.revPerm r) (Fin.revPerm c))
        (fun r ↦ ζ (Fin.revPerm r))).submatrix Fin.revPerm Fin.revPerm := by rfl

private lemma isLowerTriangular_submatrix_revPerm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) : (U.submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular :=
  fun _ _ hij ↦ hU (Fin.rev_lt_rev.mpr hij)

/-- `flBackSubDelta U δ η ζ` is upper triangular. -/
theorem flBackSubDelta_isUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) :
    (flBackSubDelta U δ η ζ).IsUpperTriangular := fun i j hji ↦ by
  rw [flBackSubDelta_def, Matrix.submatrix_apply]
  exact flForwardSubDelta_isLowerTriangular _ _ _ _ (Fin.rev_lt_rev.mpr hji)

@[simp, grind =] theorem flBackSubDelta_zero_pert {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    flBackSubDelta U 0 0 0 = 0 := by
  rw [flBackSubDelta_def]
  have h0₂ : (fun r c : Fin n ↦ (0 : Fin n → Fin n → ℝ) (Fin.revPerm r) (Fin.revPerm c)) = 0 := rfl
  have h0₁ : (fun r : Fin n ↦ (0 : Fin n → ℝ) (Fin.revPerm r)) = 0 := rfl
  rw [h0₂, h0₁, flForwardSubDelta_zero_pert]; ext i j; rfl

private lemma mulVec_submatrix_revPerm_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y b : Fin n → ℝ)
    (h : M *ᵥ y = fun r ↦ b (Fin.revPerm r)) :
    M.submatrix Fin.revPerm Fin.revPerm *ᵥ (fun i ↦ y (Fin.revPerm i)) = b := by
  ext i; have hi := congrFun h (Fin.revPerm i)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.revPerm_apply,
    Fin.rev_rev] at hi ⊢
  rw [← hi]
  simpa only [Fin.revPerm_apply] using Equiv.sum_comp Fin.revPerm fun j ↦ M i.rev j * y j

/-- With zero rounding perturbations, `flBackSub U b 0 0 0` solves `U *ᵥ x = b` exactly whenever
`U` is upper triangular with nonzero diagonal entries. -/
@[simp, grind =] theorem mulVec_flBackSub_zero_pert {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i ≠ 0) (b : Fin n → ℝ) :
    U *ᵥ flBackSub U b 0 0 0 = b := by
  rw [flBackSub_def]
  have h0₂ : (fun r c : Fin n ↦ (0 : Fin n → Fin n → ℝ) (Fin.revPerm r) (Fin.revPerm c)) = 0 := rfl
  have h0₁ : (fun r : Fin n ↦ (0 : Fin n → ℝ) (Fin.revPerm r)) = 0 := rfl
  rw [h0₂, h0₁]
  have hsol := mulVec_flForwardSub_zero_pert (isLowerTriangular_submatrix_revPerm hU)
    (fun _ ↦ hdiag _) (fun r ↦ b (Fin.revPerm r))
  have hsub : (U.submatrix Fin.revPerm Fin.revPerm).submatrix Fin.revPerm Fin.revPerm = U := by
    ext i j; simp
  simpa only [hsub] using mulVec_submatrix_revPerm_eq _ _ b hsol

/-- **Backward error theorem for floating-point backward substitution**: if `0 ≤ u`, `n * u < 1`,
all rounding perturbations have magnitude `≤ u`, and `U` is upper triangular with nonzero diagonal,
then there exists upper-triangular `ΔU` with `|ΔU i j| ≤ triGammaConst n u * |U i j|`,
`(U + ΔU) *ᵥ flBackSub U b δ η ζ = b`, `‖ΔU‖_F ≤ triGammaConst n u * ‖U‖_F`, and
`‖ΔU‖ ≤ √n * triGammaConst n u * ‖U‖`. -/
theorem exists_backwardError_flBackSub {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i ≠ 0) (b : Fin n → ℝ)
    (δ η : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : (n : ℝ) * u < 1)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) (hζ : ∀ i, |ζ i| ≤ u) :
    ∃ ΔU : Matrix (Fin n) (Fin n) ℝ,
      ΔU.IsUpperTriangular ∧ (∀ i j, |ΔU i j| ≤ triGammaConst n u * |U i j|) ∧
      (U + ΔU) *ᵥ flBackSub U b δ η ζ = b ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (ΔU i j) ^ 2) ≤
        triGammaConst n u * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (U i j) ^ 2) ∧
      ‖ΔU‖ ≤ Real.sqrt n * triGammaConst n u * ‖U‖ := by
  let L := U.submatrix Fin.revPerm Fin.revPerm
  let δ' : Fin n → Fin n → ℝ := fun r c ↦ δ (Fin.revPerm r) (Fin.revPerm c)
  let η' : Fin n → Fin n → ℝ := fun r c ↦ η (Fin.revPerm r) (Fin.revPerm c)
  let ζ' : Fin n → ℝ := fun r ↦ ζ (Fin.revPerm r)
  let ΔU := flBackSubDelta U δ η ζ
  have hEntryL := flForwardSubDelta_entry_le L δ' η' ζ' hu hlt
    (fun _ _ ↦ hδ _ _) (fun _ _ ↦ hη _ _) (fun _ ↦ hζ _)
  have hEntry : ∀ i j, |ΔU i j| ≤ triGammaConst n u * |U i j| := fun i j ↦ by
    have h1 := hEntryL (Fin.revPerm i) (Fin.revPerm j)
    have hLij : L (Fin.revPerm i) (Fin.revPerm j) = U i j := by simp [L]
    rwa [hLij] at h1
  obtain ⟨hfrob, -, hop⟩ :=
    PaperLib.Matrix.frobenius_and_l2_opNorm_le_of_entryAbs_le (triGammaConst_nonneg hu hlt) hEntry
  have hsolL := mulVec_add_flForwardSubDelta (isLowerTriangular_submatrix_revPerm hU)
    (fun _ ↦ hdiag _) (fun r ↦ b (Fin.revPerm r)) δ' η' ζ'
    (fun _ c ↦ one_add_ne_zero_of_abs_le_of_nat_mul_lt_one hlt (fun _ ↦ hη _ _) c)
    (one_add_ne_zero_of_abs_le_of_nat_mul_lt_one hlt (fun _ ↦ hζ _))
  have hsol : (U + ΔU) *ᵥ flBackSub U b δ η ζ = b := by
    have hadd : (L + flForwardSubDelta L δ' η' ζ').submatrix Fin.revPerm Fin.revPerm = U + ΔU := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply, L, Fin.revPerm_apply,
        Fin.rev_rev]; rfl
    rw [← hadd, flBackSub_def]; exact mulVec_submatrix_revPerm_eq _ _ b hsolL
  exact ⟨ΔU, flBackSubDelta_isUpperTriangular U δ η ζ, hEntry, hsol, hfrob, hop⟩

/-- Concrete `Fin 2` witness for `flForwardSub`: a lower-triangular `2 × 2` system with nonzero
off-diagonal entry and unit roundoff `u = 1 / 8` where `flForwardSub` differs strictly from the
exact solution while `ΔL` is nonzero, lower triangular, and satisfies the backward error bounds. -/
theorem exists_flForwardSub_fin_two_ne_exact :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (u : ℝ)
      (δ η : Fin 2 → Fin 2 → ℝ) (ζ : Fin 2 → ℝ) (ΔL : Matrix (Fin 2) (Fin 2) ℝ),
      0 < u ∧ (2 : ℝ) * u < 1 ∧ L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ L 1 0 ≠ 0 ∧
      flForwardSub L b δ η ζ ≠ flForwardSub L b 0 0 0 ∧ ΔL ≠ 0 ∧ ΔL.IsLowerTriangular ∧
      (∀ i j, |ΔL i j| ≤ triGammaConst 2 u * |L i j|) ∧
      (L + ΔL) *ᵥ flForwardSub L b δ η ζ = b ∧
      ‖ΔL‖ ≤ Real.sqrt 2 * triGammaConst 2 u * ‖L‖ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  let b : Fin 2 → ℝ := ![1, 2]; let u : ℝ := 1 / 8; have hu : 0 ≤ u := by norm_num [u]
  have hL : L.IsLowerTriangular := fun i j hij ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (show i < j from hij))
  have hdiag : ∀ i : Fin 2, L i i ≠ 0 := fun i ↦ by simp [L]
  obtain ⟨ΔL, htri, hEntry, hsol, -, hop⟩ := exists_backwardError_flForwardSub hL hdiag b
    (fun _ _ ↦ u) (fun _ _ ↦ u) (fun _ ↦ u) hu (by norm_num [u])
    (fun _ _ ↦ (abs_of_nonneg hu).le) (fun _ _ ↦ (abs_of_nonneg hu).le)
    (fun _ ↦ (abs_of_nonneg hu).le)
  set xHat := flForwardSub L b (fun _ _ ↦ u) (fun _ _ ↦ u) (fun _ ↦ u)
  have hx0_pert : xHat 0 = 9 / 8 := by
    dsimp only [xHat]; rw [flForwardSub_apply]; simp [flForwardAcc_zero, flDiv_def, L, b, u]
    norm_num
  have hx0_exact : flForwardSub L b 0 0 0 0 = 1 := by
    rw [flForwardSub_apply]; simp [flForwardAcc_zero, flDiv_def, L, b]
  have hne_sol : xHat ≠ flForwardSub L b 0 0 0 := fun h ↦ by
    linarith [congrFun h 0, hx0_pert, hx0_exact]
  have hΔL_ne : ΔL ≠ 0 := fun h0 ↦ by
    have hrow0 : (L *ᵥ xHat) 0 = b 0 := by simpa [h0] using congrFun hsol 0
    have hlhs : (L *ᵥ xHat) 0 = xHat 0 := by simp [Matrix.mulVec, dotProduct, L]
    have hb0 : b 0 = 1 := rfl
    linarith [hrow0, hlhs, hx0_pert, hb0]
  exact ⟨L, b, u, _, _, _, ΔL, by norm_num [u], by norm_num [u], hL, hdiag,
    by norm_num [L], hne_sol, hΔL_ne, htri, hEntry, hsol, hop⟩

/-- Concrete `Fin 2` witness for `flBackSub`: an upper-triangular `2 × 2` system with nonzero
off-diagonal entry and unit roundoff `u = 1 / 8` where `flBackSub` differs strictly from the exact
solution while `ΔU` is nonzero, upper triangular, and satisfies the backward error bounds. -/
theorem exists_flBackSub_fin_two_ne_exact :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (u : ℝ)
      (δ η : Fin 2 → Fin 2 → ℝ) (ζ : Fin 2 → ℝ) (ΔU : Matrix (Fin 2) (Fin 2) ℝ),
      0 < u ∧ (2 : ℝ) * u < 1 ∧ U.IsUpperTriangular ∧ (∀ i, U i i ≠ 0) ∧ U 0 1 ≠ 0 ∧
      flBackSub U b δ η ζ ≠ flBackSub U b 0 0 0 ∧ ΔU ≠ 0 ∧ ΔU.IsUpperTriangular ∧
      (∀ i j, |ΔU i j| ≤ triGammaConst 2 u * |U i j|) ∧
      (U + ΔU) *ᵥ flBackSub U b δ η ζ = b ∧
      ‖ΔU‖ ≤ Real.sqrt 2 * triGammaConst 2 u * ‖U‖ := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  let b : Fin 2 → ℝ := ![2, 1]; let u : ℝ := 1 / 8; have hu : 0 ≤ u := by norm_num [u]
  have hU : U.IsUpperTriangular := fun i j hji ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (show j < i from hji))
  have hdiag : ∀ i : Fin 2, U i i ≠ 0 := fun i ↦ by simp [U]
  obtain ⟨ΔU, htri, hEntry, hsol, -, hop⟩ := exists_backwardError_flBackSub hU hdiag b
    (fun _ _ ↦ u) (fun _ _ ↦ u) (fun _ ↦ u) hu (by norm_num [u])
    (fun _ _ ↦ (abs_of_nonneg hu).le) (fun _ _ ↦ (abs_of_nonneg hu).le)
    (fun _ ↦ (abs_of_nonneg hu).le)
  set xHat := flBackSub U b (fun _ _ ↦ u) (fun _ _ ↦ u) (fun _ ↦ u)
  have hrev1 : (1 : Fin 2).rev = 0 := by decide
  have hx1_pert : xHat 1 = 9 / 8 := by
    dsimp only [xHat]; rw [flBackSub_apply, hrev1]
    simp [flForwardAcc_zero, flDiv_def, U, b, u]; norm_num
  have hx1_exact : flBackSub U b 0 0 0 1 = 1 := by
    rw [flBackSub_apply, hrev1]; simp [flForwardAcc_zero, flDiv_def, U, b]
  have hne_sol : xHat ≠ flBackSub U b 0 0 0 := fun h ↦ by
    linarith [congrFun h 1, hx1_pert, hx1_exact]
  have hΔU_ne : ΔU ≠ 0 := fun h0 ↦ by
    have hrow1 : (U *ᵥ xHat) 1 = b 1 := by simpa [h0] using congrFun hsol 1
    have hlhs : (U *ᵥ xHat) 1 = xHat 1 := by simp [Matrix.mulVec, dotProduct, U]
    have hb1 : b 1 = 1 := rfl
    linarith [hrow1, hlhs, hx1_pert, hb1]
  exact ⟨U, b, u, _, _, _, ΔU, by norm_num [u], by norm_num [u], hU, hdiag,
    by norm_num [U], hne_sol, hΔU_ne, htri, hEntry, hsol, hop⟩

end TriangularSubstitution
end PaperLib.FloatingPoint
