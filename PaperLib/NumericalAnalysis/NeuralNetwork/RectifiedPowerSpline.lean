module

public import PaperLib.NumericalAnalysis.NeuralNetwork.RectifiedPowerApprox
public import PaperLib.Analysis.Sobolev.EuclidBoxSobolev

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Multivariate Cardinal B-Splines and Sparse Rectified-Power Spline-Taylor Circuits

Constructs univariate cardinal $B$-splines of order $p$, exact forward-difference arithmetic for
$\sigma_p(x) = \max(x, 0)^p$ ($p \ge 2$), universal sparse-masked architectures
(`SparseChainMask`), and the multivariate cardinal $B$-spline + Taylor polynomial realization
circuit on `NeuralNetwork.maskedReluPowEuclidClass`, strictly under standard Lean axioms.

## Main declarations

- Cardinal $B$-splines: `NeuralNetwork.cardinalBSpline`, support/partition/smoothness/bound
  lemmas (`cardinalBSpline_eq_zero_of_nonpos`, `cardinalBSpline_eq_zero_of_ge`,
  `sum_cardinalBSpline_eq_one`, `contDiff_cardinalBSpline`,
  `abs_iteratedDeriv_cardinalBSpline_le`, `card_active_bspline_indices_le`).
- Forward-difference $\sigma_p$ arithmetic: `fdLinearCoeff`, `fdLinearConst`,
  `reluPow_fdLinear_eq`, `fdQuadCoeff`, `fdQuadConst`, `reluPow_fdQuad_eq`, `fdMulCoeff`,
  `mul_eq_fd_reluPow`.
- Sparse masks & $B$-spline–Taylor circuit: `SparseLayerMask`, `SparseChainMask`,
  `bsplineTaylorTemplate`, `bsplineTaylorActiveCount`, `bsplineTaylorSlot`,
  `exists_maskedReluPowEuclid_eq_bsplineTaylorSum`.

## References

* Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu, Ming Zheng, et al., *Neural Frailty Machine:
  Beyond proportional hazard assumption in neural survival regressions*, arXiv:2303.10358 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NeuralNetwork

open scoped BigOperators ContDiff Polynomial

/-! ### 1. Univariate Cardinal B-Spline -/

section CardinalBSpline

/-- Univariate cardinal $B$-spline $N_p(t)$ of degree $p \in \mathbb{N}$, realized as an
alternating finite difference of shifted rectified powers $\sigma_p(t - j)$. -/
def cardinalBSpline (p : ℕ) (t : ℝ) : ℝ :=
  (Nat.factorial p : ℝ)⁻¹ * ∑ j ∈ Finset.range (p + 2),
    (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) * reluPow p (t - j)

theorem cardinalBSpline_def (p : ℕ) (t : ℝ) :
    cardinalBSpline p t = (Nat.factorial p : ℝ)⁻¹ * ∑ j ∈ Finset.range (p + 2),
      (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) * reluPow p (t - j) := by rfl

@[simp, grind =] theorem cardinalBSpline_apply (p : ℕ) (t : ℝ) :
    cardinalBSpline p t = (Nat.factorial p : ℝ)⁻¹ * ∑ j ∈ Finset.range (p + 2),
      (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) * reluPow p (t - j) := cardinalBSpline_def p t

private lemma fwdDiff_iter_natCast (k : ℕ) (g : ℝ → ℝ) : (fwdDiff (1 : ℝ))^[k] g 0 =
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * g j := by
  simpa [nsmul_eq_mul, zsmul_eq_mul] using fwdDiff_iter_eq_sum_shift (1 : ℝ) g k 0

private lemma sum_alt_choose_eq_fwdDiff (q : ℕ) (g : ℝ → ℝ) :
    ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * g j =
      (-1 : ℝ) ^ q * (fwdDiff (1 : ℝ))^[q] g 0 := by
  rw [fwdDiff_iter_natCast, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (-1 : ℝ) ^ j = (-1 : ℝ) ^ q * (-1 : ℝ) ^ (q - j) by
    rw [← pow_add, show q + (q - j) = 2 * (q - j) + j by omega, pow_add, pow_mul]; simp]; ring

private lemma sum_alternating_choose_mul_sub_pow {q r : ℕ} (hrq : r < q) (t : ℝ) :
    ∑ j ∈ Finset.range (q + 1),
      (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * (t - (j : ℝ)) ^ r = 0 := by
  let P : Polynomial ℝ := (Polynomial.C t - Polynomial.X) ^ r
  have hdeg : P.natDegree < q := (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left r
    (by compute_degree! : (Polynomial.C t - Polynomial.X).natDegree ≤ 1))).trans_lt (by omega)
  simpa only [show ∀ j : ℕ, P.eval (j : ℝ) = (t - (j : ℝ)) ^ r from fun j ↦ by simp [P],
    congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0, Pi.zero_apply, mul_zero] using
    sum_alt_choose_eq_fwdDiff q P.eval

private lemma sum_alternating_choose_mul_sub_pow_self (q : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (q + 1),
      (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * (t - (j : ℝ)) ^ q = (Nat.factorial q : ℝ) := by
  let P : Polynomial ℝ := (Polynomial.X - Polynomial.C t) ^ q
  have hfd := congrFun P.fwdDiff_iter_degree_eq_factorial 0
  rw [(Polynomial.monic_X_sub_C t).natDegree_pow q, Polynomial.natDegree_X_sub_C, mul_one,
    ((Polynomial.monic_X_sub_C t).pow q).leadingCoeff, Pi.smul_apply, Pi.natCast_apply,
    smul_eq_mul, one_mul] at hfd
  have hev (j : ℕ) : (t - (j : ℝ)) ^ q = (-1 : ℝ) ^ q * P.eval (j : ℝ) := by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      ← mul_pow]; ring_nf
  simp_rw [hev, mul_left_comm _ ((-1 : ℝ) ^ q), ← Finset.mul_sum,
    sum_alt_choose_eq_fwdDiff q P.eval, hfd, ← mul_assoc, ← sq, ← pow_mul, mul_comm q 2, pow_mul]
  simp

private lemma sum_range_alternating_choose_succ (p m : ℕ) (hm : m ≤ p) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose p m : ℝ) := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring

/-- `cardinalBSpline p` belongs to `ContDiff ℝ m` whenever `m + 1 ≤ p`. -/
theorem contDiff_cardinalBSpline {m p : ℕ} (hmp : m + 1 ≤ p) :
    ContDiff ℝ m (cardinalBSpline p) := by
  rw [funext (cardinalBSpline_def p)]; exact contDiff_const.mul (ContDiff.sum fun _ _ ↦
    contDiff_const.mul ((contDiff_reluPow hmp).comp (contDiff_id.sub contDiff_const)))

private lemma iteratedDeriv_reluPow {r p : ℕ} (hrp : r + 1 ≤ p) (t : ℝ) :
    iteratedDeriv r (reluPow p) t = (p.descFactorial r : ℝ) * reluPow (p - r) t := by
  induction r generalizing p t with | zero => simp | succ r ih =>
    have hdesc : p.descFactorial (r + 1) = p * (p - 1).descFactorial r := by
      have h := Nat.succ_descFactorial_succ (p - 1) r; rwa [Nat.sub_add_cancel (by omega)] at h
    rw [iteratedDeriv_succ', deriv_reluPow (by omega), iteratedDeriv_const_mul_field, ih (by omega),
      ← mul_assoc, show (p : ℝ) * ((p - 1).descFactorial r : ℝ) = (p.descFactorial (r + 1) : ℝ)
        from by exact_mod_cast hdesc.symm, show p - 1 - r = p - (r + 1) by omega]

private lemma iteratedDeriv_cardinalBSpline_eq {p r : ℕ} (hrp : r + 1 ≤ p) (t : ℝ) :
    iteratedDeriv r (cardinalBSpline p) t = (Nat.factorial (p - r) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (p + 2), (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) *
        reluPow (p - r) (t - j) := by
  let tm : ℕ → ℝ → ℝ := fun j y ↦ (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) * reluPow p (y - j)
  have hsum : iteratedDeriv r (∑ j ∈ Finset.range (p + 2), tm j) t = (∑ j ∈ Finset.range (p + 2),
      (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) * reluPow (p - r) (t - j)) *
        (p.descFactorial r : ℝ) := by
    rw [iteratedDeriv_sum (f := tm) fun j _ ↦ (contDiff_const.mul
        ((contDiff_reluPow hrp).comp (contDiff_id.sub contDiff_const))).contDiffAt, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [tm, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const, iteratedDeriv_reluPow hrp]; ring
  have hfact : (Nat.factorial p : ℝ)⁻¹ * (p.descFactorial r : ℝ) =
      (Nat.factorial (p - r) : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (by
    have hfac : ((p - r).factorial : ℝ) * (p.descFactorial r : ℝ) = (p.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial (by omega : r ≤ p)
    rw [mul_assoc, mul_comm (p.descFactorial r : ℝ), hfac,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))])
  rw [show cardinalBSpline p = fun x ↦ (p.factorial : ℝ)⁻¹ *
        (∑ j ∈ Finset.range (p + 2), tm j) x from
      funext fun x ↦ by rw [cardinalBSpline_def, Finset.sum_apply],
    iteratedDeriv_const_mul_field, hsum, ← mul_assoc, mul_right_comm, hfact]

/-- For `r + 1 ≤ p`, the `r`-th derivative of `cardinalBSpline p` vanishes on `(-∞, 0]`. -/
theorem iteratedDeriv_cardinalBSpline_eq_zero_of_nonpos {p r : ℕ} (hrp : r + 1 ≤ p)
    {t : ℝ} (ht : t ≤ 0) : iteratedDeriv r (cardinalBSpline p) t = 0 := by
  rw [iteratedDeriv_cardinalBSpline_eq hrp t, Finset.sum_eq_zero (fun j _ ↦ by
    rw [reluPow_of_nonpos (by omega : 1 ≤ p - r)
      (by linarith [show (0 : ℝ) ≤ j by exact_mod_cast Nat.zero_le j]), mul_zero]), mul_zero]

/-- For `r + 1 ≤ p`, the `r`-th derivative of `cardinalBSpline p` vanishes on `[p + 1, ∞)`. -/
theorem iteratedDeriv_cardinalBSpline_eq_zero_of_ge {p r : ℕ} (hrp : r + 1 ≤ p)
    {t : ℝ} (ht : (p + 1 : ℝ) ≤ t) : iteratedDeriv r (cardinalBSpline p) t = 0 := by
  rw [iteratedDeriv_cardinalBSpline_eq hrp t, Finset.sum_congr rfl (fun j hj ↦ by
    have : (j : ℝ) ≤ p + 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [reluPow_of_nonneg (p - r) (by linarith)]),
    sum_alternating_choose_mul_sub_pow (by omega) t, mul_zero]

/-- `cardinalBSpline p` vanishes on `(-∞, 0]` for `1 ≤ p`. -/
theorem cardinalBSpline_eq_zero_of_nonpos {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : t ≤ 0) :
    cardinalBSpline p t = 0 :=
  (congrFun (iteratedDeriv_zero (f := cardinalBSpline p)) t).symm.trans
    (iteratedDeriv_cardinalBSpline_eq_zero_of_nonpos hp ht)

/-- `cardinalBSpline p` vanishes on `[p + 1, ∞)` for `1 ≤ p`. -/
theorem cardinalBSpline_eq_zero_of_ge {p : ℕ} (_hp : 1 ≤ p) {t : ℝ} (ht : (p + 1 : ℝ) ≤ t) :
    cardinalBSpline p t = 0 :=
  (congrFun (iteratedDeriv_zero (f := cardinalBSpline p)) t).symm.trans
    (iteratedDeriv_cardinalBSpline_eq_zero_of_ge ‹1 ≤ p› ht)

/-- Partition of unity for shifted cardinal $B$-splines on `[0, 1]`. -/
theorem sum_cardinalBSpline_eq_one {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k : Fin (N + p), cardinalBSpline p (N * x - (k : ℝ) + p) = 1 := by
  let t : ℝ := N * x; let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ)
  let g : ℕ → ℝ := fun m ↦ reluPow p (t + p - (m : ℝ))
  have htN : t ≤ N := by simpa [t] using mul_le_of_le_one_right (by positivity) hx1
  have hre j (hj : j ∈ Finset.range (p + 2)) : ∑ k ∈ Finset.range (N + p), c j * g (k + j) =
      ∑ m ∈ Finset.range (N + p), if j ≤ m then c j * g m else 0 := by
    have hjN : j ≤ N + p := by have := Finset.mem_range.mp hj; omega
    have hhi : ∑ k ∈ Finset.range j, c j * g (N + p - j + k + j) = 0 := Finset.sum_eq_zero fun k _
      ↦ by rw [show g (N + p - j + k + j) = 0 from reluPow_of_nonpos hp (by
        have : (N : ℝ) + p ≤ ↑(N + p - j + k + j) := by exact_mod_cast (by omega : N + p ≤ _)
        linarith), mul_zero]
    conv_lhs => rw [show N + p = (N + p - j) + j by omega, Finset.sum_range_add, hhi, add_zero]
    conv_rhs => rw [show N + p = j + (N + p - j) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun m hm ↦ ite_eq_right_iff.mpr fun _ ↦
        absurd (Finset.mem_range.mp hm) (by omega)), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_comm j k]
  have hpart m (_ : m ∈ Finset.range (N + p)) :
      (∑ j ∈ Finset.range (p + 2), if j ≤ m then c j * g m else 0) =
      if m ≤ p then (-1 : ℝ) ^ m * (Nat.choose p m : ℝ) * (t + p - (m : ℝ)) ^ p else 0 := by
    by_cases hm : m ≤ p
    · simp only [hm, ↓reduceIte, ← Finset.sum_filter, show (Finset.range (p + 2)).filter (· ≤ m) =
          Finset.range (m + 1) by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
        ← Finset.sum_mul, c, g, sum_range_alternating_choose_succ p m hm]
      rw [reluPow_of_nonneg p
        (by linarith [show 0 ≤ t from by positivity, show (m : ℝ) ≤ p by exact_mod_cast hm])]
    · have hbin : ∑ j ∈ Finset.range (p + 2), c j = 0 := by
        simpa [c, zero_pow (by omega : p + 1 ≠ 0)] using (add_pow (-1 : ℝ) 1 (p + 1)).symm
      simp only [hm, ↓reduceIte]; rw [Finset.sum_congr rfl (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hj) (by omega)), ← Finset.sum_mul, hbin, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ cardinalBSpline p (t - (k : ℝ) + p))]
  simp_rw [cardinalBSpline_def, ← Finset.mul_sum]
  rw [show (∑ k ∈ Finset.range (N + p), ∑ j ∈ Finset.range (p + 2),
        (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) * reluPow p (t - (k : ℝ) + p - (j : ℝ))) =
      ∑ j ∈ Finset.range (p + 2), ∑ k ∈ Finset.range (N + p), c j * g (k + j) from
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp only [c, g, Nat.cast_add,
        show t - (k : ℝ) + p - (j : ℝ) = t + p - ((k : ℝ) + j) by ring]),
    Finset.sum_congr rfl hre, Finset.sum_comm, Finset.sum_congr rfl hpart, ← Finset.sum_filter,
    show (Finset.range (N + p)).filter (· ≤ p) = Finset.range (p + 1) by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    sum_alternating_choose_mul_sub_pow_self p (t + p),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

/-- Uniform bound on all derivatives of `cardinalBSpline p` of order `r ≤ m` when `m + 1 ≤ p`. -/
theorem abs_iteratedDeriv_cardinalBSpline_le {m p r : ℕ} (hmp : m + 1 ≤ p) (hrm : r ≤ m)
    (t : ℝ) : |iteratedDeriv r (cardinalBSpline p) t| ≤ ((2 * (p + 1)) ^ (p + 1) : ℝ) := by
  have hrp : r + 1 ≤ p := by omega
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [iteratedDeriv_cardinalBSpline_eq_zero_of_nonpos hrp ht0, abs_zero]; positivity
  rcases le_or_gt (p + 1 : ℝ) t with htp | htp
  · rw [iteratedDeriv_cardinalBSpline_eq_zero_of_ge hrp htp, abs_zero]; positivity
  rw [iteratedDeriv_cardinalBSpline_eq hrp t, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum : |∑ j ∈ Finset.range (p + 2), (-1 : ℝ) ^ j * (Nat.choose (p + 1) j : ℝ) *
      reluPow (p - r) (t - j)| ≤ (2 : ℝ) ^ (p + 1) * ((p : ℝ) + 1) ^ (p + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, show ∑ j ∈ Finset.range (p + 2), (Nat.choose (p + 1) j : ℝ) =
        (2 : ℝ) ^ (p + 1) from by simpa [one_add_one_eq_two] using
          (add_pow (1 : ℝ) 1 (p + 1)).symm]))
    have hj_le : (j : ℝ) ≤ p + 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (reluPow_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (((reluPow_le_abs_pow (p - r) (t - j)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) _)).trans
      (pow_le_pow_right₀ (by linarith) (by omega : p - r ≤ p + 1))) (Nat.cast_nonneg _)
  exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (p - r))) hsum
    (abs_nonneg _) zero_le_one).trans_eq (by rw [one_mul, ← mul_pow])

/-- At most `p + 2` integer translates `k : Fin (N + p)` can have `t - k + p ∈ [0, p + 1]`. -/
theorem card_active_bspline_indices_le (p N : ℕ) (t : ℝ) :
    Set.ncard {k : Fin (N + p) | t - (k : ℝ) + p ∈ Set.Icc 0 ((p : ℝ) + 1)} ≤ p + 2 := by
  classical
  let F := {k : Fin (N + p) | t - (k : ℝ) + p ∈ Set.Icc 0 ((p : ℝ) + 1)}.toFinset
  rw [Set.ncard_eq_toFinset_card']; change F.card ≤ p + 2
  by_cases hne : F.Nonempty
  · let k₀ := F.min' hne; have hk₀ := Set.mem_toFinset.mp (F.min'_mem hne)
    refine (Finset.card_image_of_injective F Fin.val_injective).symm.trans_le
      ((Finset.card_le_card (fun m hm ↦ ?_ : F.image Fin.val ⊆ Finset.Icc k₀.val
        (k₀.val + p + 1))).trans_eq (by rw [Nat.card_Icc]; omega))
    obtain ⟨k, hkF, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨F.min'_le k hkF, by exact_mod_cast
      (by linarith [(Set.mem_toFinset.mp hkF).1, hk₀.2] : (k : ℝ) ≤ (k₀ : ℝ) + p + 1)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

end CardinalBSpline

/-! ### 2. Exact Forward-Difference Arithmetic with $\sigma_p$ -/

section ForwardDiffArith

/-- Coefficients expressing `u` on `[0, ∞)` as an affine combination of `reluPow p (u + j)`. -/
def fdLinearCoeff (p : ℕ) (j : Fin p) : ℝ :=
  (Nat.factorial p : ℝ)⁻¹ * (-1 : ℝ) ^ (p - 1 - j.val) * (Nat.choose (p - 1) j.val : ℝ)

theorem fdLinearCoeff_def (p : ℕ) (j : Fin p) : fdLinearCoeff p j =
    (Nat.factorial p : ℝ)⁻¹ * (-1 : ℝ) ^ (p - 1 - j.val) * (Nat.choose (p - 1) j.val : ℝ) := by
  rfl

/-- Constant term paired with `fdLinearCoeff` so `fdLinearConst p + ∑ j, c_j σ_p(u + j) = u`. -/
def fdLinearConst (p : ℕ) : ℝ := -∑ j : Fin p, fdLinearCoeff p j * (j.val : ℝ) ^ p

theorem fdLinearConst_def (p : ℕ) :
    fdLinearConst p = -∑ j : Fin p, fdLinearCoeff p j * (j.val : ℝ) ^ p := by rfl

/-- Coefficients expressing `u^2` on `[0, ∞)` as an affine combination of `reluPow p (u + j)`. -/
def fdQuadCoeff (p : ℕ) (j : Fin p) : ℝ :=
  (2 / (Nat.factorial p : ℝ)) *
      (if j.val ≤ p - 2 then (-1 : ℝ) ^ (p - 2 - j.val) * (Nat.choose (p - 2) j.val : ℝ) else 0) -
    (2 * (p : ℝ) * (∑ i ∈ Finset.range (p - 1),
      (-1 : ℝ) ^ (p - 2 - i) * (Nat.choose (p - 2) i : ℝ) * (i : ℝ) ^ (p - 1)) /
      (Nat.factorial p : ℝ)) * fdLinearCoeff p j

theorem fdQuadCoeff_def (p : ℕ) (j : Fin p) :
    fdQuadCoeff p j = (2 / (Nat.factorial p : ℝ)) *
        (if j.val ≤ p - 2 then (-1 : ℝ) ^ (p - 2 - j.val) * (Nat.choose (p - 2) j.val : ℝ)
          else 0) -
      (2 * (p : ℝ) * (∑ i ∈ Finset.range (p - 1),
        (-1 : ℝ) ^ (p - 2 - i) * (Nat.choose (p - 2) i : ℝ) * (i : ℝ) ^ (p - 1)) /
        (Nat.factorial p : ℝ)) * fdLinearCoeff p j := by rfl

/-- Constant term paired with `fdQuadCoeff` so `fdQuadConst p + ∑ j, c_j σ_p(u + j) = u^2`. -/
def fdQuadConst (p : ℕ) : ℝ := -∑ j : Fin p, fdQuadCoeff p j * (j.val : ℝ) ^ p

theorem fdQuadConst_def (p : ℕ) :
    fdQuadConst p = -∑ j : Fin p, fdQuadCoeff p j * (j.val : ℝ) ^ p := by rfl

private lemma sum_fin_shift_pow (k p : ℕ) (hk : k < p) (u : ℝ) :
    ∑ j : Fin p, (if j.val ≤ k then (-1 : ℝ) ^ (k - j.val) * (Nat.choose k j.val : ℝ) else 0) *
      (u + (j.val : ℝ)) ^ p = ∑ r ∈ Finset.range (p + 1),
      (Nat.choose p r : ℝ) * ((fwdDiff (1 : ℝ))^[k] (fun y : ℝ ↦ y ^ (p - r)) 0) * u ^ r := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j ≤ k then (-1 : ℝ) ^ (k - j) *
    (Nat.choose k j : ℝ) else 0) * (u + (j : ℝ)) ^ p)]
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, show (Finset.range p).filter (· ≤ k) =
    Finset.range (k + 1) by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    fun j : ℕ ↦ add_pow u (j : ℝ) p, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fwdDiff_iter_natCast, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_fwdDiff_tail_eq_zero {p s : ℕ} (hs : s ≤ p) (x : ℝ) :
    ∑ k ∈ Finset.range (p - s), (Nat.choose p (s + 1 + k) : ℝ) *
      ((fwdDiff (1 : ℝ))^[p - s] (fun y : ℝ ↦ y ^ (p - (s + 1 + k))) 0) * x ^ (s + 1 + k) = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by rw [fwdDiff_iter_pow_eq_zero_of_lt
    (by have := Finset.mem_range.mp hk; omega : p - (s + 1 + k) < p - s)]; simp

/-- Exact `reluPow p` linear identity representation on `[0, ∞)` for `1 ≤ p`. -/
theorem reluPow_fdLinear_eq {p : ℕ} (hp : 1 ≤ p) {u : ℝ} (hu : 0 ≤ u) :
    fdLinearConst p + ∑ j : Fin p, fdLinearCoeff p j * reluPow p (u + j) = u := by
  simp_rw [fun j : Fin p ↦ reluPow_of_nonneg p (by positivity : 0 ≤ u + (j : ℝ)),
    fdLinearConst_def, fdLinearCoeff_def]
  have hS (x : ℝ) : ∑ j : Fin p, ((Nat.factorial p : ℝ)⁻¹ * (-1 : ℝ) ^ (p - 1 - j.val) *
      (Nat.choose (p - 1) j.val : ℝ)) * (x + (j.val : ℝ)) ^ p =
      (Nat.factorial p : ℝ)⁻¹ * ∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℝ) *
        ((fwdDiff (1 : ℝ))^[p - 1] (fun y : ℝ ↦ y ^ (p - r)) 0) * x ^ r := by
    rw [← sum_fin_shift_pow (p - 1) p (by omega) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; ring
  have hpoly (x : ℝ) : ∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℝ) *
      ((fwdDiff (1 : ℝ))^[p - 1] (fun y : ℝ ↦ y ^ (p - r)) 0) * x ^ r =
      ((fwdDiff (1 : ℝ))^[p - 1] (fun y : ℝ ↦ y ^ p) 0) + (p.factorial : ℝ) * x := by
    rw [show p + 1 = 2 + (p - 1) by omega, Finset.sum_range_add, sum_fwdDiff_tail_eq_zero hp x,
      add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    have hf : (p : ℝ) * ((p - 1).factorial : ℝ) = (p.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : p ≠ 0)
    simp [fwdDiff_iter_eq_factorial, hf]
  have h0 := hS 0; simp only [zero_add] at h0; rw [hS u, h0, hpoly u, hpoly 0]
  simp only [mul_zero, add_zero]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]; ring

/-- Exact `reluPow p` quadratic identity representation on `[0, ∞)` for `2 ≤ p`. -/
theorem reluPow_fdQuad_eq {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : 0 ≤ u) :
    fdQuadConst p + ∑ j : Fin p, fdQuadCoeff p j * reluPow p (u + j) = u ^ 2 := by
  have hrel (j : Fin p) : reluPow p (u + j) = (u + (j.val : ℝ)) ^ p :=
    reluPow_of_nonneg p (by positivity)
  let c1 : ℝ := (p : ℝ) * ((fwdDiff (1 : ℝ))^[p - 2] (fun y : ℝ ↦ y ^ (p - 1)) 0)
  have hc1 : (∑ i ∈ Finset.range (p - 1), (-1 : ℝ) ^ (p - 2 - i) * (Nat.choose (p - 2) i : ℝ) *
      (i : ℝ) ^ (p - 1)) = (fwdDiff (1 : ℝ))^[p - 2] (fun y : ℝ ↦ y ^ (p - 1)) 0 := by
    rw [fwdDiff_iter_natCast, show p - 1 = (p - 2) + 1 by omega]
  let S2 (x : ℝ) : ℝ := ∑ j : Fin p, (if j.val ≤ p - 2 then
    (-1 : ℝ) ^ (p - 2 - j.val) * (Nat.choose (p - 2) j.val : ℝ) else 0) * (x + (j.val : ℝ)) ^ p
  have hS2 (x : ℝ) : S2 x = ((fwdDiff (1 : ℝ))^[p - 2] (fun y : ℝ ↦ y ^ p) 0) +
      c1 * x + (Nat.factorial p : ℝ) / 2 * x ^ 2 := by
    have hn : (p - 2).factorial * (2 * Nat.choose p 2) = p.factorial := by
      have h := Nat.factorial_mul_descFactorial (by omega : 2 ≤ p)
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h; exact h
    have hc2 : (Nat.choose p 2 : ℝ) * ((p - 2).factorial : ℝ) = (p.factorial : ℝ) / 2 := by
      linarith [show ((p - 2).factorial : ℝ) * (2 * (Nat.choose p 2 : ℝ)) = (p.factorial : ℝ)
        from by exact_mod_cast hn]
    dsimp only [S2]; rw [sum_fin_shift_pow (p - 2) p (by omega) x, show p + 1 = 3 + (p - 2) by
      omega, Finset.sum_range_add, sum_fwdDiff_tail_eq_zero hp x, add_zero, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, pow_zero, mul_one,
      Nat.choose_one_right, pow_one, mul_assoc, fwdDiff_iter_eq_factorial, Pi.natCast_apply]
    simp only [c1, ← hc2]; ring
  have hQ (x : ℝ) : ∑ j : Fin p, fdQuadCoeff p j * (x + (j.val : ℝ)) ^ p =
      (2 / (p.factorial : ℝ)) * S2 x - (2 * c1 / (p.factorial : ℝ)) *
        ∑ j : Fin p, fdLinearCoeff p j * (x + (j.val : ℝ)) ^ p := by
    simp_rw [fdQuadCoeff_def, sub_mul, Finset.sum_sub_distrib, hc1, mul_assoc, ← Finset.mul_sum]
    dsimp only [S2, c1]
  have hlin : ∑ j : Fin p, fdLinearCoeff p j * (u + (j.val : ℝ)) ^ p =
      u + ∑ j : Fin p, fdLinearCoeff p j * (0 + (j.val : ℝ)) ^ p := by
    have h := reluPow_fdLinear_eq (by omega : 1 ≤ p) hu
    simp_rw [hrel, fdLinearConst_def] at h; simp only [zero_add]; linarith
  simp_rw [hrel, fdQuadConst_def]
  rw [show (-∑ j : Fin p, fdQuadCoeff p j * (j.val : ℝ) ^ p) +
        ∑ j : Fin p, fdQuadCoeff p j * (u + (j.val : ℝ)) ^ p =
      (∑ j : Fin p, fdQuadCoeff p j * (u + (j.val : ℝ)) ^ p) -
        ∑ j : Fin p, fdQuadCoeff p j * (0 + (j.val : ℝ)) ^ p by simp [sub_eq_add_neg, add_comm],
    hQ u, hQ 0, hS2 u, hS2 0, hlin]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]; ring

/-- Coefficients for 1-hidden-layer exact `reluPow p` multiplication on `[-R, R]^2`. -/
def fdMulCoeff (p : ℕ) (R : ℝ) (j : Fin p) : ℝ :=
  (1 / 4 : ℝ) * fdQuadCoeff p j - R * fdLinearCoeff p j

theorem fdMulCoeff_def (p : ℕ) (R : ℝ) (j : Fin p) :
    fdMulCoeff p R j = (1 / 4 : ℝ) * fdQuadCoeff p j - R * fdLinearCoeff p j := by rfl

/-- Exact 1-hidden-layer `reluPow p` multiplication identity on `[-R, R]^2` for `2 ≤ p`. -/
theorem mul_eq_fd_reluPow {p : ℕ} (hp : 2 ≤ p) {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    ∑ j : Fin p, fdMulCoeff p R j * reluPow p (u + v + 2 * R + j) -
      ∑ j : Fin p, fdMulCoeff p R j * reluPow p (u - v + 2 * R + j) = u * v := by
  have hub := abs_le.mp hu; have hvb := abs_le.mp hv
  have hexp (s : ℝ) (hs : 0 ≤ s) : ∑ j : Fin p, fdMulCoeff p R j * reluPow p (s + j) =
      (1 / 4 : ℝ) * (s ^ 2 - fdQuadConst p) - R * (s - fdLinearConst p) := by
    simp_rw [fdMulCoeff_def, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ j : Fin p, fdQuadCoeff p j * reluPow p (s + j) = s ^ 2 - fdQuadConst p from
        by linarith [reluPow_fdQuad_eq hp hs],
      show ∑ j : Fin p, fdLinearCoeff p j * reluPow p (s + j) = s - fdLinearConst p from
        by linarith [reluPow_fdLinear_eq (by omega : 1 ≤ p) hs]]
  rw [hexp _ (by linarith), hexp _ (by linarith)]; ring

end ForwardDiffArith

/-! ### 3. Sparse Weight-Bias Masks and Parameterization -/

section SparseMask

/-- Boolean sparsity mask on the weights and biases of an `AffineLayer d_in d_out`. -/
@[ext] structure SparseLayerMask (d_in d_out : ℕ) where
  /-- Active-weight indicator `(i, j) ↦ weightMask i j`. -/
  weightMask : Fin d_out → Fin d_in → Bool
  /-- Active-bias indicator `i ↦ biasMask i`. -/
  biasMask : Fin d_out → Bool

namespace SparseLayerMask

/-- Flattened active-parameter predicate matching `AffineLayer.ofParams` indexing. -/
def entryMask {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out)
    (q : Fin (d_out * (d_in + 1))) : Bool :=
  let p := finProdFinEquiv.symm q; Fin.lastCases (L.biasMask p.1) (L.weightMask p.1) p.2

/-- Finset of active flattened parameter positions of `L`. -/
def activeFinset {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out) :
    Finset (Fin (d_out * (d_in + 1))) := Finset.univ.filter fun q ↦ L.entryMask q = true

/-- Number of active scalar parameters in `L`. -/
def activeCount {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out) : ℕ := L.activeFinset.card

/-- Map each flattened layer index `q` to its active slot in `Fin L.activeCount`, or `none`. -/
def slot {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out)
    (q : Fin (d_out * (d_in + 1))) : Option (Fin L.activeCount) :=
  if h : q ∈ L.activeFinset then some ((L.activeFinset.orderIsoOfFin rfl).symm ⟨q, h⟩) else none

/-- Compatibility of an `AffineLayer` with a `SparseLayerMask`: masked entries vanish. -/
def Matches {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out)
    (A : AffineLayer d_in d_out) : Prop :=
  (∀ i j, L.weightMask i j = false → A.weight i j = 0) ∧
    (∀ i, L.biasMask i = false → A.bias i = 0)

theorem matches_def {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out)
    (A : AffineLayer d_in d_out) : L.Matches A ↔
      (∀ i j, L.weightMask i j = false → A.weight i j = 0) ∧
        (∀ i, L.biasMask i = false → A.bias i = 0) := by rfl

private def layerParams {d_in d_out : ℕ} (A : AffineLayer d_in d_out)
    (q : Fin (d_out * (d_in + 1))) : ℝ :=
  let p := finProdFinEquiv.symm q; Fin.lastCases (A.bias p.1) (A.weight p.1) p.2

theorem exists_params_of_matches {d_in d_out : ℕ} {L : SparseLayerMask d_in d_out}
    {A : AffineLayer d_in d_out} (hL : L.Matches A) :
    ∃ θ : Fin L.activeCount → ℝ, AffineLayer.ofParams (fun q ↦ (L.slot q).elim 0 θ) = A := by
  refine ⟨fun r ↦ layerParams A (L.activeFinset.orderIsoOfFin rfl r).val, ?_⟩
  rw [show (fun q ↦ (L.slot q).elim 0 fun r ↦ layerParams A
        (L.activeFinset.orderIsoOfFin rfl r).val) = layerParams A from funext fun q ↦ by
    by_cases hq : q ∈ L.activeFinset <;> simp only [slot, hq, ↓reduceDIte]
    · exact congrArg (layerParams A)
        (congrArg Subtype.val ((L.activeFinset.orderIsoOfFin rfl).apply_symm_apply ⟨q, hq⟩))
    · have hf : L.entryMask q = false := by
        rw [activeFinset, Finset.mem_filter] at hq; cases h : L.entryMask q <;> simp_all
      rcases heq : finProdFinEquiv.symm q with ⟨i, r⟩; dsimp only [layerParams, entryMask] at hf ⊢
      rw [heq] at hf ⊢; induction r using Fin.lastCases with
      | last => simp only [Fin.lastCases_last] at hf ⊢; exact (hL.2 i hf).symm
      | cast j => simp only [Fin.lastCases_castSucc] at hf ⊢; exact (hL.1 i j hf).symm]
  ext i j <;> simp [layerParams, AffineLayer.weight_ofParams, AffineLayer.bias_ofParams]

theorem activeCount_le {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out)
    (sup : Fin d_out → Finset (Fin d_in)) (hsup : ∀ i j, L.weightMask i j = true → j ∈ sup i) :
    L.activeCount ≤ ∑ i : Fin d_out, ((sup i).card + 1) := by
  classical
  refine (Finset.card_le_card (fun q hq ↦ ?_ : L.activeFinset ⊆ Finset.univ.biUnion fun i ↦
    insert (finProdFinEquiv (i, Fin.last d_in))
      ((sup i).image fun j ↦ finProdFinEquiv (i, j.castSucc)))).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)))
  rw [activeFinset, Finset.mem_filter] at hq; have hq' := hq.2; dsimp only [entryMask] at hq'
  rcases heq : finProdFinEquiv.symm q with ⟨i, r⟩; rw [heq] at hq'
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
  have hqeq : finProdFinEquiv (i, r) = q := by rw [← heq, Equiv.apply_symm_apply]
  induction r using Fin.lastCases with
  | last => rw [← hqeq]; exact Finset.mem_insert_self _ _
  | cast j => simp only [Fin.lastCases_castSucc] at hq'
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hsup i j hq', hqeq⟩)

theorem le_activeCount_of_allBias {d_in d_out : ℕ} (L : SparseLayerMask d_in d_out)
    (hbias : ∀ i, L.biasMask i = true) : d_out ≤ L.activeCount := by
  let f : Fin d_out → Fin (d_out * (d_in + 1)) := fun i ↦ finProdFinEquiv (i, Fin.last d_in)
  refine (by simp : d_out = ((Finset.univ : Finset (Fin d_out)).map ⟨f, fun _ _ h ↦
    congrArg Prod.fst (finProdFinEquiv.injective h)⟩).card).trans_le ?_
  refine Finset.card_le_card fun q hq ↦ ?_
  rcases Finset.mem_map.mp hq with ⟨i, _, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change Fin.lastCases (L.biasMask (finProdFinEquiv.symm (f i)).1)
    (L.weightMask (finProdFinEquiv.symm (f i)).1) (finProdFinEquiv.symm (f i)).2 = true
  have hs : finProdFinEquiv.symm (f i) = (i, Fin.last d_in) := finProdFinEquiv.symm_apply_apply _
  rw [hs, Fin.lastCases_last]; exact hbias i

end SparseLayerMask

/-- Chain of boolean sparsity masks matching an `ANNChain d_in d_out`. -/
inductive SparseChainMask : ℕ → ℕ → Type
  /-- Single sparse layer mask. -/
  | single {d_in d_out : ℕ} (layer : SparseLayerMask d_in d_out) : SparseChainMask d_in d_out
  /-- Prepending a sparse layer mask before a tail mask chain. -/
  | cons {d_in k d_out : ℕ} (head : SparseLayerMask d_in k)
      (tail : SparseChainMask k d_out) : SparseChainMask d_in d_out

namespace SparseChainMask

/-- Zero-parameter template `ANNChain` having the exact layer dimensions of `M`. -/
def zeroChain : {d_in d_out : ℕ} → SparseChainMask d_in d_out → ANNChain d_in d_out
  | _, _, single _ => ANNChain.single ⟨0, 0⟩
  | _, _, cons _ tail => ANNChain.cons ⟨0, 0⟩ tail.zeroChain

/-- Zero-parameter template `ANN` having the exact layer dimensions of `M`. -/
@[expose] def zeroANN {d_in d_out : ℕ} (M : SparseChainMask d_in d_out) : ANN :=
  ⟨d_in, d_out, M.zeroChain⟩

@[simp] theorem zeroANN_inDim {d_in d_out : ℕ} (M : SparseChainMask d_in d_out) :
    M.zeroANN.inDim = d_in := by rfl

@[simp] theorem zeroANN_outDim {d_in d_out : ℕ} (M : SparseChainMask d_in d_out) :
    M.zeroANN.outDim = d_out := by rfl

/-- Total number of active parameters across all layers of `M`. -/
def activeCount : {d_in d_out : ℕ} → SparseChainMask d_in d_out → ℕ
  | _, _, single L => L.activeCount
  | _, _, cons head tail => head.activeCount + tail.activeCount

/-- Map each flattened parameter index of `M.zeroChain` to an active slot or `none`. -/
def slot : {d_in d_out : ℕ} → (M : SparseChainMask d_in d_out) →
    Fin M.zeroChain.paramCount → Option (Fin M.activeCount)
  | _, _, single L, q => L.slot q
  | _, _, cons head tail, q => Fin.addCases
      (fun p ↦ (head.slot p).map (Fin.castAdd tail.activeCount))
      (fun q' ↦ (tail.slot q').map (Fin.natAdd head.activeCount)) q

/-- Compatibility predicate: `c` vanishes wherever `M` is `false`. -/
inductive Matches : {d_in d_out : ℕ} → SparseChainMask d_in d_out → ANNChain d_in d_out → Prop
  /-- Single layer compatibility. -/
  | single {d_in d_out : ℕ} {L : SparseLayerMask d_in d_out} {A : AffineLayer d_in d_out} :
      L.Matches A → Matches (single L) (ANNChain.single A)
  /-- Cons chain compatibility. -/
  | cons {d_in k d_out : ℕ} {head : SparseLayerMask d_in k} {tail : SparseChainMask k d_out}
      {A : AffineLayer d_in k} {c : ANNChain k d_out} :
      head.Matches A → Matches tail c → Matches (cons head tail) (ANNChain.cons A c)

private lemma option_elim_map {α β : Type*} (o : Option α) (f : α → β) (g : β → ℝ) :
    (o.map f).elim 0 g = o.elim 0 (fun r ↦ g (f r)) := by cases o <;> rfl

private lemma slot_cons_left {d_in k d_out : ℕ} (head : SparseLayerMask d_in k)
    (tail : SparseChainMask k d_out) (θ_h : Fin head.activeCount → ℝ)
    (θ_t : Fin tail.activeCount → ℝ) (p : Fin (k * (d_in + 1))) :
    ((cons head tail).slot (Fin.castAdd tail.zeroChain.paramCount p)).elim 0
      (Fin.addCases θ_h θ_t) = (head.slot p).elim 0 θ_h := by
  have hs : (cons head tail).slot (Fin.castAdd tail.zeroChain.paramCount p) =
      (head.slot p).map (Fin.castAdd tail.activeCount) := by
    exact @Fin.addCases_left (k * (d_in + 1)) tail.zeroChain.paramCount
      (fun _ ↦ Option (Fin (head.activeCount + tail.activeCount)))
      (fun p ↦ (head.slot p).map (Fin.castAdd tail.activeCount))
      (fun q' ↦ (tail.slot q').map (Fin.natAdd head.activeCount)) p
  rw [hs]
  cases head.slot p with
  | none => rfl
  | some r => dsimp only [Option.map, Option.elim]; exact Fin.addCases_left r

private lemma slot_cons_right {d_in k d_out : ℕ} (head : SparseLayerMask d_in k)
    (tail : SparseChainMask k d_out) (θ_h : Fin head.activeCount → ℝ)
    (θ_t : Fin tail.activeCount → ℝ) (q' : Fin tail.zeroChain.paramCount) :
    ((cons head tail).slot (Fin.natAdd (k * (d_in + 1)) q')).elim 0
      (Fin.addCases θ_h θ_t) = (tail.slot q').elim 0 θ_t := by
  have hs : (cons head tail).slot (Fin.natAdd (k * (d_in + 1)) q') =
      (tail.slot q').map (Fin.natAdd head.activeCount) := by
    exact @Fin.addCases_right (k * (d_in + 1)) tail.zeroChain.paramCount
      (fun _ ↦ Option (Fin (head.activeCount + tail.activeCount)))
      (fun p ↦ (head.slot p).map (Fin.castAdd tail.activeCount))
      (fun q' ↦ (tail.slot q').map (Fin.natAdd head.activeCount)) q'
  rw [hs]
  cases tail.slot q' with
  | none => rfl
  | some r => dsimp only [Option.map, Option.elim]; exact Fin.addCases_right r

/-- Every `ANNChain` matching `M` is parameterized by `M.slot` on `Fin M.activeCount → ℝ`. -/
theorem exists_params_of_matches : {d_in d_out : ℕ} → {M : SparseChainMask d_in d_out} →
    {c : ANNChain d_in d_out} → M.Matches c →
    ∃ θ : Fin M.activeCount → ℝ, M.zeroChain.ofParams (fun q ↦ (M.slot q).elim 0 θ) = c
  | _, _, single L, _, Matches.single hL =>
    let ⟨θ, hθ⟩ := SparseLayerMask.exists_params_of_matches hL; ⟨θ, congrArg ANNChain.single hθ⟩
  | d_in, _, @cons _ k _ head tail, _, Matches.cons hhead htail => by
    obtain ⟨θ_h, hθ_h⟩ := SparseLayerMask.exists_params_of_matches hhead
    obtain ⟨θ_t, hθ_t⟩ := exists_params_of_matches htail
    refine ⟨Fin.addCases θ_h θ_t, ?_⟩
    exact congrArg₂ ANNChain.cons
      ((congrArg AffineLayer.ofParams (funext (slot_cons_left head tail θ_h θ_t))).trans hθ_h)
      ((congrArg tail.zeroChain.ofParams (funext (slot_cons_right head tail θ_h θ_t))).trans hθ_t)

/-- Any realization of an `ANNChain d 1` matching `M` belongs to `maskedReluPowEuclidClass`. -/
theorem mem_maskedReluPowEuclidClass_of_matches {p d : ℕ} (M : SparseChainMask d 1)
    {c : ANNChain d 1} (hc : M.Matches c) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f = fun x ↦ c.realize (reluPow p) x.ofLp 0) :
    f ∈ maskedReluPowEuclidClass p d M.activeCount M.zeroANN rfl rfl M.slot := by
  obtain ⟨θ, hθ⟩ := exists_params_of_matches hc; refine ⟨θ, funext fun x ↦ ?_⟩; rw [hf]
  exact congrArg (fun ch : ANNChain d 1 ↦ ch.realize (reluPow p) x.ofLp 0) hθ.symm

/-- Predicate that every neuron across all layers of `M` has an active bias
(`biasMask = true`). -/
inductive HasAllBiases : {d_in d_out : ℕ} → SparseChainMask d_in d_out → Prop
  /-- Single layer all-bias condition. -/
  | single {d_in d_out : ℕ} {L : SparseLayerMask d_in d_out} :
      (∀ i, L.biasMask i = true) → HasAllBiases (single L)
  /-- Cons chain all-bias condition. -/
  | cons {d_in k d_out : ℕ} {head : SparseLayerMask d_in k} {tail : SparseChainMask k d_out} :
      (∀ i, head.biasMask i = true) → HasAllBiases tail → HasAllBiases (cons head tail)

theorem length_le_activeCount_of_hasPosDims : {d_in d_out : ℕ} →
    (M : SparseChainMask d_in d_out) → M.zeroANN.HasPosDims → M.HasAllBiases →
    M.zeroANN.length ≤ M.activeCount
  | _, _, single L, hpos, HasAllBiases.single hbias =>
    (ANN.outDim_pos_of_hasPosDims hpos).trans_le (L.le_activeCount_of_allBias hbias)
  | _, _, cons head tail, hpos, HasAllBiases.cons hhead htail => by
    have hpt : tail.zeroANN.HasPosDims :=
      (by simpa [zeroANN, zeroChain] using hpos : 0 < _ ∧ tail.zeroChain.HasPosDims).2
    have h1 := (ANN.inDim_pos_of_hasPosDims hpt).trans_le (head.le_activeCount_of_allBias hhead)
    have h2 := length_le_activeCount_of_hasPosDims tail hpt htail
    change tail.zeroANN.length + 1 ≤ head.activeCount + tail.activeCount; omega

theorem dimAt_le_activeCount_of_hasAllBiases : {d_in d_out : ℕ} →
    (M : SparseChainMask d_in d_out) → M.HasAllBiases →
    ∀ l, 1 ≤ l → l ≤ M.zeroANN.length → M.zeroANN.dimAt l ≤ M.activeCount
  | _, _, single L, HasAllBiases.single hbias, l, _, hllen => by
    have : l = 1 := by change l ≤ 1 at hllen; omega
    subst this; exact L.le_activeCount_of_allBias hbias
  | _, _, cons head tail, HasAllBiases.cons hhead htail, l, hl1, hllen => by
    rcases Nat.eq_or_lt_of_le hl1 with rfl | hl2
    · exact (head.le_activeCount_of_allBias hhead).trans (Nat.le_add_right _ _)
    · obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      exact (dimAt_le_activeCount_of_hasAllBiases tail htail l' (by omega)
        (by change l' + 1 ≤ tail.zeroANN.length + 1 at hllen; omega)).trans (Nat.le_add_left _ _)

end SparseChainMask

end SparseMask

section SparseBuilders

private def mkLayerMask {α β : Type*} [DecidableEq α] {nα nβ : ℕ}
    (eα : α ≃ Fin nα) (eβ : β ≃ Fin nβ) (sup : β → Finset α) : SparseLayerMask nα nβ where
  weightMask i j := decide (eα.symm j ∈ sup (eβ.symm i)); biasMask _ := true

private def mkAffineLayer {α β : Type*} {nα nβ : ℕ} (eα : α ≃ Fin nα)
    (eβ : β ≃ Fin nβ) (wb : β → (α → ℝ) × ℝ) : AffineLayer nα nβ where
  weight i j := (wb (eβ.symm i)).1 (eα.symm j); bias i := (wb (eβ.symm i)).2

private lemma mkLayerMask_matches_mkAffineLayer {α β : Type*}
    [DecidableEq α] {nα nβ : ℕ} (eα : α ≃ Fin nα) (eβ : β ≃ Fin nβ) (sup : β → Finset α)
    (wb : β → (α → ℝ) × ℝ) (hz : ∀ y x, x ∉ sup y → (wb y).1 x = 0) :
    (mkLayerMask eα eβ sup).Matches (mkAffineLayer eα eβ wb) :=
  ⟨fun _ _ h ↦ hz _ _ (by simpa [mkLayerMask] using h), fun _ h ↦ by simp [mkLayerMask] at h⟩

private lemma activeCount_mkLayerMask_le_mul {α β : Type*} [Fintype β]
    [DecidableEq α] {nα nβ : ℕ} (eα : α ≃ Fin nα) (eβ : β ≃ Fin nβ) (sup : β → Finset α)
    (K : ℕ) (hK : ∀ y : β, (sup y).card + 1 ≤ K) :
    (mkLayerMask eα eβ sup).activeCount ≤ Fintype.card β * K := by
  refine ((mkLayerMask eα eβ sup).activeCount_le (fun i ↦ (sup (eβ.symm i)).image eα)
    fun i j hij ↦ Finset.mem_image.mpr ⟨eα.symm j, by simpa [mkLayerMask] using hij,
      eα.apply_symm_apply j⟩).trans ?_
  simp_rw [Finset.card_image_of_injective _ eα.injective, Equiv.sum_comp eβ.symm
    (fun y : β ↦ (sup y).card + 1)]
  exact (Finset.sum_le_sum fun y _ ↦ hK y).trans_eq (by simp [Finset.sum_const])

private lemma eval_mkAffineLayer {α β : Type*} [Fintype α] {nα nβ : ℕ}
    (eα : α ≃ Fin nα) (eβ : β ≃ Fin nβ) (wb : β → (α → ℝ) × ℝ) (v : α → ℝ) (i : Fin nβ) :
    (mkAffineLayer eα eβ wb).eval (fun j ↦ v (eα.symm j)) i =
      (∑ x : α, (wb (eβ.symm i)).1 x * v x) + (wb (eβ.symm i)).2 := by
  simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, mkAffineLayer]
  rw [Equiv.sum_comp eα.symm (fun x ↦ (wb (eβ.symm i)).1 x * v x)]

end SparseBuilders

/-! ### 4. Multivariate Cardinal B-Spline and Taylor Sparse Network -/

section BSplineTaylor

/-- Scoped `Fintype` instance on bounded multi-indices `{η : Fin d → ℕ // ∑ i, η i < m}`. -/
scoped instance instFintypeMultiIndexLt (d m : ℕ) : Fintype {η : Fin d → ℕ // ∑ i, η i < m} :=
  Fintype.ofEquiv {η : Fin d → Fin m // ∑ i, (η i).val < m}
    ⟨fun η ↦ ⟨fun i ↦ (η.val i).val, η.property⟩, fun η ↦ ⟨fun i ↦ ⟨η.val i, Nat.lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) η.property⟩, η.property⟩,
      fun _ ↦ by ext i; rfl, fun _ ↦ by ext i; rfl⟩

private abbrev MonomCode (d m : ℕ) := {η : Fin d → Fin m // ∑ i, (η i).val < m}

private instance instFintypeMonomCode (d m : ℕ) : Fintype (MonomCode d m) := Subtype.fintype _

private instance instDecidableEqFunFin (k q : ℕ) : DecidableEq (Fin k → Fin q) :=
  @Fintype.decidablePiFintype (Fin k) (fun _ ↦ Fin q) _ _

private instance instDecidableEqMonomCode (d m : ℕ) : DecidableEq (MonomCode d m) :=
  fun a b ↦ by
    have := instDecidableEqFunFin d m
    exact decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

private def multiIndexFinEquiv (d m : ℕ) : {η : Fin d → ℕ // ∑ i, η i < m} ≃ MonomCode d m :=
  ⟨fun η ↦ ⟨fun i ↦ ⟨η.val i, Nat.lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)) η.property⟩, η.property⟩, fun η ↦ ⟨fun i ↦ (η.val i).val, η.property⟩,
    fun _ ↦ by ext i; rfl, fun _ ↦ by ext i; rfl⟩

private def peelMonom {d m : ℕ} (η : MonomCode d m) : Option (Fin d × MonomCode d m) :=
  ((List.finRange d).find? fun i ↦ decide (0 < (η.val i).val)).map fun i₀ ↦
    let η' := Function.update η.val i₀ ⟨(η.val i₀).val - 1, by omega⟩
    (i₀, ⟨η', (Finset.sum_le_sum fun i _ ↦ by
      rcases eq_or_ne i i₀ with rfl | hi <;> simp [η', *]).trans_lt η.property⟩)

private lemma peelMonom_of_sum_pos {d m : ℕ} {η : MonomCode d m} (hpos : 0 < ∑ i, (η.val i).val) :
    ∃ i₀ η', peelMonom η = some (i₀, η') ∧ ∑ i, (η'.val i).val + 1 = ∑ i, (η.val i).val ∧
      ∀ u : Fin d → ℝ, ∏ i, u i ^ (η.val i).val = (∏ i, u i ^ (η'.val i).val) * u i₀ := by
  cases hfind : (List.finRange d).find? fun i ↦ decide (0 < (η.val i).val) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (Finset.sum_eq_zero fun i _ ↦ by
      have h := hfind i (List.mem_finRange i)
      simpa [decide_eq_true_eq, not_lt, Nat.le_zero] using h) hpos.ne'
  | some i₀ =>
    have hi₀ : 0 < (η.val i₀).val := by
      simpa [decide_eq_true_eq] using List.find?_some hfind
    let η' : Fin d → Fin m := Function.update η.val i₀ ⟨(η.val i₀).val - 1, by omega⟩
    have hne_upd i (hi : i ∈ Finset.univ.erase i₀) : η' i = η.val i :=
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ η.val
    have hsum_lt : ∑ i, (η' i).val < m := (Finset.sum_le_sum fun i _ ↦ by
      rcases eq_or_ne i i₀ with rfl | hi <;> simp [η', *]).trans_lt η.property
    have hpeel : peelMonom η = some (i₀, ⟨η', hsum_lt⟩) := by
      dsimp only [peelMonom]; rw [hfind]; rfl
    refine ⟨i₀, ⟨η', hsum_lt⟩, hpeel, ?_, fun u ↦ ?_⟩
    · change (∑ i, (η' i).val) + 1 = ∑ i, (η.val i).val
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        Finset.sum_congr rfl fun i hi ↦ congrArg Fin.val (hne_upd i hi)]
      simp only [η', Function.update_self]; omega
    · change ∏ i, u i ^ (η.val i).val = (∏ i, u i ^ (η' i).val) * u i₀
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        Finset.prod_congr rfl fun i hi ↦ congrArg (fun x : Fin m ↦ u i ^ x.val) (hne_upd i hi),
        mul_right_comm]; congr 1
      simp only [η', Function.update_self, Fin.val_mk, ← pow_succ, Nat.sub_add_cancel hi₀]

private def injW {α γ : Type*} [Fintype γ] [DecidableEq α] (f : γ → α) (c : γ → ℝ) (x : α) :
    ℝ :=
  (Finset.univ.filter fun q : γ ↦ f q = x).sum fun q ↦ c q

private lemma injW_zero {α γ : Type*} [DecidableEq α] {f : γ → α} {c : γ → ℝ}
    {x : α} [Fintype γ] (hmem : ∀ q, f q ≠ x) : injW f c x = 0 := by
  rw [injW, Finset.filter_eq_empty_iff.mpr fun q _ ↦ hmem q, Finset.sum_empty]

private lemma injW_zero_not_mem {α γ : Type*} [Fintype γ] [DecidableEq α] {f : γ → α}
    {c : γ → ℝ} {x : α} (hx : x ∉ Finset.univ.image f) : injW f c x = 0 :=
  injW_zero fun q hq ↦ hx (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩)

private lemma sum_injW {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (f : γ → α) (hf : Function.Injective f) (c : γ → ℝ) (v : α → ℝ) :
    ∑ x : α, injW f c x * v x = ∑ q : γ, c q * v (f q) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun x _ hx ↦ by rw [injW_zero_not_mem hx, zero_mul]), Finset.sum_image fun _ _ _ _ h ↦ hf h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfilt : (Finset.univ.filter fun r : γ ↦ f r = f q) = {q} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hf.eq_iff]
  rw [injW, hfilt, Finset.sum_singleton]

private def splineDepth (d m : ℕ) : ℕ := max d (m - 1)

private abbrev Node1Idx (p d N : ℕ) := (Fin d × Fin (N + p) × Fin (p + 2)) ⊕ (Fin d × Fin p)

private abbrev MidNodeIdx (p d m N t : ℕ) := ((Fin (min t d) → Fin (N + p)) × Fin 2 × Fin p) ⊕
  (Fin d × Fin (N + p) × Fin p) ⊕ (Fin d × Fin p) ⊕ (MonomCode d m × Fin 2 × Fin p)

private instance instDecidableEqMidNodeIdx (p d m N t : ℕ) : DecidableEq (MidNodeIdx p d m N t)
  | Sum.inl a, Sum.inl b => decidable_of_iff (a.1 = b.1 ∧ a.2 = b.2) (by simp [Prod.ext_iff])
  | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => decidable_of_iff (a = b) (by simp)
  | Sum.inr (Sum.inr (Sum.inl a)), Sum.inr (Sum.inr (Sum.inl b)) =>
      decidable_of_iff (a = b) (by simp)
  | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr (Sum.inr (Sum.inr b)) =>
      decidable_of_iff (a.1 = b.1 ∧ a.2 = b.2) (by simp [Prod.ext_iff])
  | Sum.inl _, Sum.inr _ => isFalse (by simp)
  | Sum.inr _, Sum.inl _ => isFalse (by simp)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isFalse (by simp)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isFalse (by simp)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr _)) => isFalse (by simp)
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inl _)) => isFalse (by simp)

private abbrev FinalProdIdx (p d N : ℕ) := (Fin d → Fin (N + p)) × Fin 2 × Fin p

private def eNode0 (d : ℕ) : Fin d ≃ Fin d := Equiv.refl _

private def eNode1 (p d N : ℕ) := Fintype.equivFin (Node1Idx p d N)

private def eMid (p d m N t : ℕ) := Fintype.equivFin (MidNodeIdx p d m N t)

private def eFinal (p d N : ℕ) := Fintype.equivFin (FinalProdIdx p d N)

private def eOut : Fin 1 ≃ Fin 1 := Equiv.refl _

private abbrev fBsAtom (p d N : ℕ) (i : Fin d) (k : Fin (N + p)) :
    Fin (p + 2) → Node1Idx p d N := fun j ↦ Sum.inl (i, k, j)

private abbrev fCoordAtom (p d N : ℕ) (i : Fin d) (j : Fin p) : Node1Idx p d N := Sum.inr (i, j)

private abbrev fBsProd (p d m N t : ℕ) (k : Fin (min t d) → Fin (N + p)) :
    Fin 2 × Fin p → MidNodeIdx p d m N t := fun q ↦ Sum.inl (k, q)

private abbrev fBsPass (p d m N t : ℕ) (i : Fin d) (ki : Fin (N + p)) :
    Fin p → MidNodeIdx p d m N t := fun j ↦ Sum.inr (Sum.inl (i, ki, j))

private abbrev fCoordMid (p d m N t : ℕ) (i : Fin d) :
    Fin p → MidNodeIdx p d m N t := fun j ↦ Sum.inr (Sum.inr (Sum.inl (i, j)))

private abbrev fMonomMid (p d m N t : ℕ) (η : MonomCode d m) :
    Fin 2 × Fin p → MidNodeIdx p d m N t := fun q ↦ Sum.inr (Sum.inr (Sum.inr (η, q)))

private def sup01 (p d N : ℕ) : Node1Idx p d N → Finset (Fin d)
  | Sum.inl (i, _, _) => {i} | Sum.inr (i, _) => {i}

private def sup0Mid (p d m N : ℕ) : MidNodeIdx p d m N 0 → Finset (Node1Idx p d N)
  | Sum.inl _ => ∅ | Sum.inr (Sum.inl (i, ki, _)) => Finset.univ.image (fBsAtom p d N i ki)
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => Finset.univ.image (fCoordAtom p d N i)
  | Sum.inr (Sum.inr (Sum.inr _)) => ∅

private def supStep (p d m N t : ℕ) : MidNodeIdx p d m N (t + 1) → Finset (MidNodeIdx p d m N t)
  | Sum.inl (k, _, _) => Finset.univ.image (fBsProd p d m N t fun i ↦ k (Fin.castLE (by omega) i))
      ∪ if htd : t + 1 ≤ d then Finset.univ.image (fBsPass p d m N t ⟨t, htd⟩ (k ⟨t, by omega⟩))
      else ∅
  | Sum.inr (Sum.inl (i, ki, _)) => Finset.univ.image (fBsPass p d m N t i ki)
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => Finset.univ.image (fCoordMid p d m N t i)
  | Sum.inr (Sum.inr (Sum.inr (η, _, _))) =>
    let deg := ∑ i, (η.val i).val
    if deg ≤ t then Finset.univ.image (fMonomMid p d m N t η)
    else if deg = t + 1 then match peelMonom η with
      | some (i₀, η') =>
        Finset.univ.image (fMonomMid p d m N t η') ∪ Finset.univ.image (fCoordMid p d m N t i₀)
      | none => ∅
    else ∅

private def supFinal (p d m N L₀ : ℕ) : FinalProdIdx p d N → Finset (MidNodeIdx p d m N L₀)
  | (k, _, _) =>
    Finset.univ.image (fBsProd p d m N L₀ fun i ↦ k (Fin.castLE (min_le_right L₀ d) i)) ∪
      Finset.univ.image (fun q : MonomCode d m × Fin 2 × Fin p ↦ Sum.inr (Sum.inr (Sum.inr q)))

private def supOut (p d N : ℕ) : Fin 1 → Finset (FinalProdIdx p d N) | _ => Finset.univ

private def midMaskChain (p d m N : ℕ) :
    (t rem : ℕ) → SparseChainMask (Fintype.card (MidNodeIdx p d m N t)) 1
  | t, 0 => .cons (mkLayerMask (eMid p d m N t) (eFinal p d N) (supFinal p d m N t))
      (.single (mkLayerMask (eFinal p d N) eOut (supOut p d N)))
  | t, rem + 1 => .cons (mkLayerMask (eMid p d m N t) (eMid p d m N (t + 1)) (supStep p d m N t))
      (midMaskChain p d m N (t + 1) rem)

private def bsplineTaylorMask (p d m N : ℕ) : SparseChainMask d 1 :=
  .cons (mkLayerMask (eNode0 d) (eNode1 p d N) (sup01 p d N)) (.cons
    (mkLayerMask (eNode1 p d N) (eMid p d m N 0) (sup0Mid p d m N))
    (midMaskChain p d m N 0 (splineDepth d m)))

/-- Fixed sparse template `ANN` depending only on `(p, d, m, N)` for realizing multivariate
cardinal $B$-spline + Taylor sums. -/
def bsplineTaylorTemplate (p d m N : ℕ) : ANN := (bsplineTaylorMask p d m N).zeroANN

/-- Active parameter count of `bsplineTaylorTemplate p d m N`. -/
def bsplineTaylorActiveCount (p d m N : ℕ) : ℕ := (bsplineTaylorMask p d m N).activeCount

/-- Parameter slot assignment of `bsplineTaylorTemplate p d m N`. -/
def bsplineTaylorSlot (p d m N : ℕ) :
    Fin (bsplineTaylorTemplate p d m N).chain.paramCount →
      Option (Fin (bsplineTaylorActiveCount p d m N)) := (bsplineTaylorMask p d m N).slot

theorem bsplineTaylorTemplate_inDim (p d m N : ℕ) :
    (bsplineTaylorTemplate p d m N).inDim = d := by rfl

theorem bsplineTaylorTemplate_outDim (p d m N : ℕ) :
    (bsplineTaylorTemplate p d m N).outDim = 1 := by rfl

private lemma midMaskChain_length (p d m N t rem : ℕ) :
    (midMaskChain p d m N t rem).zeroANN.length = rem + 2 := by
  induction rem generalizing t with | zero => rfl | succ rem ih => exact congrArg (· + 1) (ih _)

theorem bsplineTaylorTemplate_length_le (p d m N : ℕ) :
    (bsplineTaylorTemplate p d m N).length ≤ d + m + 4 := by
  have h := midMaskChain_length p d m N 0 (splineDepth d m)
  change (midMaskChain p d m N 0 (splineDepth d m)).zeroANN.length + 1 + 1 ≤ _
  dsimp only [splineDepth] at h ⊢; omega

private lemma midMaskChain_hasPosDims {p d m N : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (t rem : ℕ) :
    (midMaskChain p d m N t rem).zeroANN.HasPosDims := by
  have hmid s : 0 < Fintype.card (MidNodeIdx p d m N s) :=
    @Fintype.card_pos _ _ ⟨Sum.inr (Sum.inr (Sum.inl (⟨0, hd⟩, ⟨0, hp⟩)))⟩
  induction rem generalizing t with
  | zero =>
    rw [midMaskChain, SparseChainMask.zeroANN, ANN.hasPosDims_mk]
    dsimp [SparseChainMask.zeroChain]; rw [ANNChain.hasPosDims_cons, ANNChain.hasPosDims_single]
    exact ⟨hmid t, @Fintype.card_pos _ _ ⟨(fun _ ↦ ⟨0, by omega⟩, 0, ⟨0, hp⟩)⟩, Nat.one_pos⟩
  | succ rem ih =>
    rw [midMaskChain, SparseChainMask.zeroANN, ANN.hasPosDims_mk]
    dsimp [SparseChainMask.zeroChain]; rw [ANNChain.hasPosDims_cons]; exact ⟨hmid t, ih _⟩

theorem bsplineTaylorTemplate_hasPosDims {p d m N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (_hm : 1 ≤ m)
    (_hN : 1 ≤ N) : (bsplineTaylorTemplate p d m N).HasPosDims := by
  unfold bsplineTaylorTemplate bsplineTaylorMask
  rw [SparseChainMask.zeroANN, ANN.hasPosDims_mk]; dsimp only [SparseChainMask.zeroChain]
  rw [ANNChain.hasPosDims_cons, ANNChain.hasPosDims_cons]
  exact ⟨hd, @Fintype.card_pos _ _ ⟨Sum.inr (⟨0, hd⟩, ⟨0, by omega⟩)⟩,
    midMaskChain_hasPosDims (by omega) hd 0 (splineDepth d m)⟩

private lemma midMaskChain_hasAllBiases (p d m N : ℕ) :
    ∀ t rem, (midMaskChain p d m N t rem).HasAllBiases
  | _, 0 => .cons (fun _ ↦ rfl) (.single fun _ ↦ rfl)
  | t, rem + 1 => .cons (fun _ ↦ rfl) (midMaskChain_hasAllBiases p d m N (t + 1) rem)

private lemma bsplineTaylorMask_hasAllBiases (p d m N : ℕ) :
    (bsplineTaylorMask p d m N).HasAllBiases :=
  .cons (fun _ ↦ rfl) (.cons (fun _ ↦ rfl) (midMaskChain_hasAllBiases _ _ _ _ _ _))

theorem bsplineTaylorTemplate_length_le_activeCount {p d m N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (bsplineTaylorTemplate p d m N).length ≤ bsplineTaylorActiveCount p d m N :=
  SparseChainMask.length_le_activeCount_of_hasPosDims (bsplineTaylorMask p d m N)
    (bsplineTaylorTemplate_hasPosDims hp hd hm hN) (bsplineTaylorMask_hasAllBiases p d m N)

theorem two_le_bsplineTaylorActiveCount {p d m N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hN : 1 ≤ N) : 2 ≤ bsplineTaylorActiveCount p d m N := by
  have hlen : 4 ≤ (bsplineTaylorTemplate p d m N).length := by
    change 4 ≤ (midMaskChain p d m N 0 (splineDepth d m)).zeroANN.length + 1 + 1
    rw [midMaskChain_length]; omega
  exact (by omega : 2 ≤ 4).trans
    (hlen.trans (bsplineTaylorTemplate_length_le_activeCount hp hd hm hN))

theorem bsplineTaylorTemplate_dimAt_le_activeCount {p d m N : ℕ} (hp : 2 ≤ p) (_hd : 1 ≤ d)
    (_hm : 1 ≤ m) (_hN : 1 ≤ N) (l : ℕ) :
    (bsplineTaylorTemplate p d m N).dimAt l ≤ bsplineTaylorActiveCount p d m N := by
  by_cases hl0 : l = 0
  · subst hl0; rw [ANN.dimAt_zero, bsplineTaylorTemplate_inDim]
    have hd_n1 : d ≤ Fintype.card (Node1Idx p d N) := by
      have : d ≤ d * p := Nat.le_mul_of_pos_right d (by omega)
      simp [Node1Idx, Fintype.card_sum, Fintype.card_prod]; omega
    exact hd_n1.trans (SparseChainMask.dimAt_le_activeCount_of_hasAllBiases
      (bsplineTaylorMask p d m N) (bsplineTaylorMask_hasAllBiases p d m N) 1 le_rfl
      (bsplineTaylorTemplate p d m N).one_le_length)
  · by_cases hle : l ≤ (bsplineTaylorTemplate p d m N).length
    · exact SparseChainMask.dimAt_le_activeCount_of_hasAllBiases (bsplineTaylorMask p d m N)
        (bsplineTaylorMask_hasAllBiases p d m N) l (by omega) hle
    · rw [ANN.dimAt_eq_zero_of_gt _ (by omega)]; exact Nat.zero_le _

/-- Explicit polynomial-in-`(1/ε)` parameter constant `C(d, m, p) ≥ 1` bounding
`bsplineTaylorActiveCount p d m N ≤ bsplineTaylorParamConst d m p * N ^ d`. -/
def bsplineTaylorParamConst (d m p : ℕ) : ℕ :=
  let M := (p + 1) ^ d * (2 * p) + d * (p + 1) * (p + 2) + d * p + m ^ d * (2 * p) + 1
  (d + m + 4) * M * (3 * p + 5 + 2 * p * m ^ d)

theorem one_le_bsplineTaylorParamConst (d m p : ℕ) : 1 ≤ bsplineTaylorParamConst d m p := by
  unfold bsplineTaylorParamConst; dsimp only
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

private lemma card_monomCode_le (d m : ℕ) : Fintype.card (MonomCode d m) ≤ m ^ d :=
  (Fintype.card_subtype_le _).trans_eq (by simp)

private lemma pow_add_le_mul_pow {p d k N : ℕ} (hN : 1 ≤ N) (hkd : k ≤ d) :
    (N + p) ^ k ≤ (p + 1) ^ d * N ^ d :=
  ((Nat.pow_le_pow_right (by omega) hkd).trans (Nat.pow_le_pow_left (by nlinarith) d)).trans_eq
    (Nat.mul_pow _ _ _)

theorem bsplineTaylorActiveCount_le {p d m N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hN : 1 ≤ N) :
    bsplineTaylorActiveCount p d m N ≤ bsplineTaylorParamConst d m p * N ^ d := by
  let M := (p + 1) ^ d * (2 * p) + d * (p + 1) * (p + 2) + d * p + m ^ d * (2 * p) + 1
  let K := 3 * p + 5 + 2 * p * m ^ d
  have hK1 : 1 ≤ K := by omega
  have h1Nd : 1 ≤ N ^ d := Nat.one_le_pow d N hN; have hmd : 1 ≤ m ^ d := Nat.one_le_pow d m hm
  have hNd : N + p ≤ (p + 1) * N ^ d := by have := Nat.le_self_pow (by omega : d ≠ 0) N; nlinarith
  have h1d : (N + p) ^ d * (2 * p) ≤ (p + 1) ^ d * (2 * p) * N ^ d :=
    (Nat.mul_le_mul_right (2 * p) (pow_add_le_mul_pow (p := p) hN le_rfl)).trans_eq
      (mul_right_comm _ _ _)
  have hmk {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] {nα nβ : ℕ} (eα : α ≃ Fin nα)
      (eβ : β ≃ Fin nβ) (sup : β → Finset α) (hc : Fintype.card β ≤ M * N ^ d)
      (hK : ∀ y : β, (sup y).card + 1 ≤ K) : (mkLayerMask eα eβ sup).activeCount ≤ M * K * N ^ d :=
    (activeCount_mkLayerMask_le_mul eα eβ sup K hK).trans
      ((Nat.mul_le_mul_right K hc).trans_eq (by ring))
  have hI {α γ : Type} [Fintype α] [DecidableEq γ] (f : α → γ) (h : Fintype.card α ≤ 2 * p) :
      (Finset.univ.image f).card + 1 ≤ K :=
    (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_univ.trans_le h))).trans (by omega)
  have hU {α₁ α₂ γ : Type} [Fintype α₁] [Fintype α₂] [DecidableEq γ] (f₁ : α₁ → γ) (f₂ : α₂ → γ)
      (h₁ : Fintype.card α₁ ≤ 2 * p) (h₂ : Fintype.card α₂ ≤ 2 * p * m ^ d) :
      ((Finset.univ.image f₁) ∪ (Finset.univ.image f₂)).card + 1 ≤ K :=
    (Nat.succ_le_succ ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (Finset.card_univ.trans_le h₁))
      (Finset.card_image_le.trans (Finset.card_univ.trans_le h₂))))).trans (by omega)
  have hcNode1 : Fintype.card (Node1Idx p d N) ≤ M * N ^ d := by
    have := Nat.mul_le_mul_right (p + 2) (Nat.mul_le_mul_left d hNd)
    simp only [Node1Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (by nlinarith [Nat.le_mul_of_pos_right (d * p) h1Nd] :
      _ ≤ (d * (p + 1) * (p + 2) + d * p) * N ^ d).trans (Nat.mul_le_mul_right _ (by omega))
  have hcMid t : Fintype.card (MidNodeIdx p d m N t) ≤ M * N ^ d := by
    have := Nat.mul_le_mul_right (2 * p) (pow_add_le_mul_pow (p := p) hN (Nat.min_le_right t d))
    have := (Nat.mul_le_mul_right p (Nat.mul_le_mul_left d hNd)).trans
      (Nat.mul_le_mul_left (d * ((p + 1) * N ^ d)) (by omega : p ≤ p + 2))
    have := (Nat.mul_le_mul_right (2 * p) (card_monomCode_le d m)).trans
      (Nat.le_mul_of_pos_right _ h1Nd)
    simp only [MidNodeIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact (by nlinarith [Nat.le_mul_of_pos_right (d * p) h1Nd] : _ ≤ ((p + 1) ^ d * (2 * p) +
      d * (p + 1) * (p + 2) + d * p + m ^ d * (2 * p)) * N ^ d).trans
      (Nat.mul_le_mul_right _ (by omega))
  have h01 := hmk (eNode0 d) (eNode1 p d N) (sup01 p d N) hcNode1 fun y ↦ by
    rcases y with ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp [sup01, K] <;> omega
  have h0Mid := hmk (eNode1 p d N) (eMid p d m N 0) (sup0Mid p d m N) (hcMid 0) <| by
    rintro (⟨_, _, _⟩ | ⟨i, ki, _⟩ | ⟨i, _⟩ | ⟨_, _, _⟩) <;> dsimp only [sup0Mid]
    · simpa using hK1
    · exact hI (fBsAtom p d N i ki) (by simp; omega)
    · exact hI (fCoordAtom p d N i) (by simp; omega)
    · simpa using hK1
  have hmid_tail : ∀ t rem,
      (midMaskChain p d m N t rem).activeCount ≤ (rem + 2) * M * K * N ^ d := by
    intro t rem; induction rem generalizing t with
    | zero =>
      have hfin := hmk (eMid p d m N t) (eFinal p d N) (supFinal p d m N t)
        (by simpa [FinalProdIdx] using h1d.trans (Nat.mul_le_mul_right (N ^ d) (by omega)))
        fun ⟨k, _, _⟩ ↦ hU _ _ (by simp) (by simpa [Fintype.card_prod, Fintype.card_fin] using
          (Nat.mul_le_mul_right (2 * p) (card_monomCode_le d m)).trans_eq (mul_comm _ _))
      have hout : (mkLayerMask (eFinal p d N) eOut (supOut p d N)).activeCount ≤ M * K * N ^ d :=
        (activeCount_mkLayerMask_le_mul _ _ _ (M * K * N ^ d) fun _ ↦ by
          simp only [supOut, Finset.card_univ, FinalProdIdx, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin]
          calc (N + p) ^ d * (2 * p) + 1 ≤ ((p + 1) ^ d * (2 * p) + 1) * N ^ d := by nlinarith
            _ ≤ M * N ^ d := Nat.mul_le_mul_right _ (by omega)
            _ ≤ M * K * N ^ d := (Nat.le_mul_of_pos_right _ hK1).trans_eq (by ring)).trans_eq
              (by simp)
      exact (Nat.add_le_add hfin hout).trans_eq (by ring)
    | succ rem ih =>
      have hs := hmk (eMid p d m N t) (eMid p d m N (t + 1)) (supStep p d m N t)
        (hcMid (t + 1)) <| by
        rintro (⟨k, s, j⟩ | ⟨i, ki, j⟩ | ⟨i, j⟩ | ⟨η, s, j⟩) <;> dsimp only [supStep]
        · split_ifs
          · exact hU _ _ (by simp) (by simp; nlinarith [hmd])
          · simp only [Finset.union_empty]; exact hI _ (by simp)
        · exact hI (fBsPass p d m N t i ki) (by simp; omega)
        · exact hI (fCoordMid p d m N t i) (by simp; omega)
        · split_ifs
          · exact hI (fMonomMid p d m N t η) (by simp)
          · cases peelMonom η with
            | none => simpa using hK1
            | some _ => exact hU _ _ (by simp) (by simp; nlinarith [hmd])
          · simpa using hK1
      exact (Nat.add_le_add hs (ih (t + 1))).trans_eq (by ring)
  unfold bsplineTaylorActiveCount bsplineTaylorMask
  have hdepth : splineDepth d m + 4 ≤ d + m + 4 := by dsimp [splineDepth]; omega
  change (mkLayerMask _ _ _).activeCount +
    ((mkLayerMask _ _ _).activeCount + (midMaskChain _ _ _ _ _ _).activeCount) ≤ _
  calc _ ≤ M * K * N ^ d + (M * K * N ^ d + (splineDepth d m + 2) * M * K * N ^ d) :=
        Nat.add_le_add h01 (Nat.add_le_add h0Mid (hmid_tail 0 (splineDepth d m)))
    _ = (splineDepth d m + 4) * M * K * N ^ d := by ring
    _ ≤ bsplineTaylorParamConst d m p * N ^ d := by
      unfold bsplineTaylorParamConst; dsimp only [M, K]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdepth))

private def signFin2 (s : Fin 2) : ℝ := if s = 0 then 1 else -1

private def readMul {α : Type*} (p : ℕ) (R : ℝ) (g : Fin 2 × Fin p → α) (v : α → ℝ) : ℝ :=
  (∑ j : Fin p, fdMulCoeff p R j * v (g (0, j))) - ∑ j : Fin p, fdMulCoeff p R j * v (g (1, j))

private def readPass {α : Type*} (p : ℕ) (R : ℝ) (g : Fin p → α) (v : α → ℝ) : ℝ :=
  (fdLinearConst p - R) + ∑ j : Fin p, fdLinearCoeff p j * v (g j)

private def mulPairWB {α : Type*} (l₁ l₂ : (α → ℝ) × ℝ) (shift : ℝ) (s : Fin 2) (j : ℕ) :
    (α → ℝ) × ℝ :=
  (fun x ↦ l₁.1 x + signFin2 s * l₂.1 x, l₁.2 + signFin2 s * l₂.2 + shift + (j : ℝ))

private abbrev actWB {α : Type*} [Fintype α] (p : ℕ) (wb : (α → ℝ) × ℝ) (v : α → ℝ) : ℝ :=
  reluPow p ((∑ x, wb.1 x * v x) + wb.2)

private lemma mulPairWB_eval {α : Type*} [Fintype α] (l₁ l₂ : (α → ℝ) × ℝ) (shift : ℝ)
    (s : Fin 2) (j : ℕ) (v : α → ℝ) : (∑ x : α, (mulPairWB l₁ l₂ shift s j).1 x * v x) +
      (mulPairWB l₁ l₂ shift s j).2 = ((∑ x : α, l₁.1 x * v x) + l₁.2) +
        signFin2 s * ((∑ x : α, l₂.1 x * v x) + l₂.2) + shift + (j : ℝ) := by
  dsimp only [mulPairWB]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma mulPairWB_zero {α : Type*} {l₁ l₂ : (α → ℝ) × ℝ} {shift : ℝ} {s : Fin 2}
    {j : ℕ} {x : α} (h₁ : l₁.1 x = 0) (h₂ : l₂.1 x = 0) :
    (mulPairWB l₁ l₂ shift s j).1 x = 0 := by
  dsimp only [mulPairWB]; rw [h₁, h₂, mul_zero, add_zero]

private lemma mulPair_eval_read {α β : Type*} [Fintype α] {p : ℕ} (hp : 2 ≤ p) {u w R : ℝ}
    (hu : |u| ≤ R) (hw : |w| ≤ R) (val : α → ℝ) (g : Fin 2 × Fin p → β) (wb : β → (α → ℝ) × ℝ)
    (hf : ∀ s j, (∑ x, (wb (g (s, j))).1 x * val x) + (wb (g (s, j))).2 =
      u + signFin2 s * w + 2 * R + (j.val : ℝ)) :
    readMul p R g (fun y ↦ actWB p (wb y) val) = u * w := by
  dsimp only [readMul, actWB]
  simp_rw [fun j ↦ by simpa [signFin2] using congrArg (reluPow p) (hf 0 j),
    fun j ↦ by simpa [signFin2, sub_eq_add_neg] using congrArg (reluPow p) (hf 1 j)]
  exact mul_eq_fd_reluPow hp hu hw

private lemma pass_read {α β : Type*} [Fintype α] {p : ℕ} (hp : 1 ≤ p) {u R : ℝ}
    (hu : |u| ≤ R) (val : α → ℝ) (g : Fin p → β) (wb : β → (α → ℝ) × ℝ)
    (hf : ∀ j, (∑ x, (wb (g j)).1 x * val x) + (wb (g j)).2 = u + R + (j.val : ℝ)) :
    readPass p R g (fun y ↦ actWB p (wb y) val) = u := by
  dsimp only [readPass, actWB]; simp_rw [hf]
  linarith [reluPow_fdLinear_eq hp (by linarith [(abs_le.mp hu).1] : 0 ≤ u + R)]

private lemma readMul_zero {α β : Type*} [Fintype α] {p : ℕ} (hp : 1 ≤ p) {R : ℝ}
    (g : Fin 2 × Fin p → β) (wb : β → (α → ℝ) × ℝ) (v : α → ℝ)
    (hz : ∀ s j, wb (g (s, j)) = (0, 0)) : readMul p R g (fun y ↦ actWB p (wb y) v) = 0 := by
  simp [readMul, actWB, hz, reluPow_of_nonpos hp le_rfl]

private lemma multidimAct_mkAffineLayer {α β : Type*} [Fintype α] {nα nβ : ℕ}
    (eα : α ≃ Fin nα) (eβ : β ≃ Fin nβ) (p : ℕ) (wb : β → (α → ℝ) × ℝ) (v : α → ℝ) :
    multidimAct (reluPow p) ((mkAffineLayer eα eβ wb).eval fun j ↦ v (eα.symm j)) =
      fun i ↦ actWB p (wb (eβ.symm i)) v := by ext i; rw [multidimAct_apply, eval_mkAffineLayer]

private def mulC (p : ℕ) (R : ℝ) : Fin 2 × Fin p → ℝ := fun q ↦ signFin2 q.1 * fdMulCoeff p R q.2

private lemma sum_injW_mul {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (f : Fin 2 × Fin p → α) (hf : Function.Injective f) (R : ℝ) (v : α → ℝ) :
    ∑ x : α, injW f (mulC p R) x * v x = readMul p R f v := by
  rw [sum_injW f hf]; simp only [mulC, mul_assoc, readMul, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [signFin2, sub_eq_add_neg]

private lemma sum_injW_pass {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (f : Fin p → α) (hf : Function.Injective f) (R : ℝ) (v : α → ℝ) :
    (∑ x : α, injW f (fdLinearCoeff p) x * v x) + (fdLinearConst p - R) = readPass p R f v := by
  rw [sum_injW f hf, readPass, add_comm]

private def splineB (p : ℕ) : ℝ := ((2 * (p + 1)) ^ (p + 1) : ℝ)

private def splineR (p d : ℕ) : ℝ := (splineB p) ^ d

private lemma one_le_splineB (p : ℕ) : 1 ≤ splineB p := by
  unfold splineB; norm_cast; exact Nat.one_le_pow _ _ (by omega)

private lemma one_le_splineR (p d : ℕ) : 1 ≤ splineR p d := one_le_pow₀ (one_le_splineB p)

private lemma abs_unit_le_splineR (p d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x| ≤ splineR p d := (abs_of_nonneg hx0 ▸ hx1).trans (one_le_splineR p d)

private lemma abs_cardinalBSpline_le_splineB {p : ℕ} (hp : 1 ≤ p) (y : ℝ) :
    |cardinalBSpline p y| ≤ splineB p := by
  simpa only [iteratedDeriv_zero, splineB] using
    abs_iteratedDeriv_cardinalBSpline_le (m := 0) (p := p) (r := 0) hp le_rfl y

private lemma abs_cardinalBSpline_le_splineR {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (y : ℝ) :
    |cardinalBSpline p y| ≤ splineR p d :=
  (abs_cardinalBSpline_le_splineB hp y).trans (le_self_pow₀ (one_le_splineB p) (by omega))

private def bsProdVal (p d N : ℕ) (t_vec : Fin d → ℝ) (s : ℕ)
    (k : Fin (min s d) → Fin (N + p)) : ℝ := ∏ i : Fin (min s d),
  cardinalBSpline p ((N : ℝ) * t_vec (Fin.castLE (min_le_right s d) i) - ((k i).val : ℝ) + p)

private lemma abs_bsProdVal_le {p d N s : ℕ} (hp : 1 ≤ p) (t_vec : Fin d → ℝ)
    (k : Fin (min s d) → Fin (N + p)) : |bsProdVal p d N t_vec s k| ≤ splineR p d := by
  rw [bsProdVal, Finset.abs_prod]
  exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    abs_cardinalBSpline_le_splineB hp _).trans_eq (by simp)).trans
      (pow_le_pow_right₀ (one_le_splineB p) (min_le_right s d))

private lemma abs_monom_le_one {d m : ℕ} (t_vec : Fin d → ℝ) (ht0 : ∀ i, 0 ≤ t_vec i)
    (ht1 : ∀ i, t_vec i ≤ 1) (η : MonomCode d m) : |∏ i : Fin d, t_vec i ^ (η.val i).val| ≤ 1 :=
  (abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ht0 i) _)).trans_le
    (Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (ht0 i) _) fun i _ ↦ pow_le_one₀ (ht0 i) (ht1 i))

private def wb01 (p d N : ℕ) (a b : Fin d → ℝ) : Node1Idx p d N → (Fin d → ℝ) × ℝ
  | Sum.inl (i, ki, j) => (fun i' ↦ if i' = i then (N : ℝ) / (b i - a i) else 0,
      -(N : ℝ) * a i / (b i - a i) - (ki.val : ℝ) + p - (j.val : ℝ))
  | Sum.inr (i, j) =>
    (fun i' ↦ if i' = i then 1 / (b i - a i) else 0, -a i / (b i - a i) + (j.val : ℝ))

private def bsWeight (p : ℕ) (j : Fin (p + 2)) : ℝ :=
  (Nat.factorial p : ℝ)⁻¹ * (-1 : ℝ) ^ j.val * (Nat.choose (p + 1) j.val : ℝ)

private def spec0Mid (p d m N : ℕ) : MidNodeIdx p d m N 0 → (Node1Idx p d N → ℝ) × ℝ
  | Sum.inl (_, s, j) => mulPairWB (0, 1) (0, 1) (2 * splineR p d) s j.val
  | Sum.inr (Sum.inl (i, ki, j)) =>
    (injW (fBsAtom p d N i ki) (bsWeight p), splineR p d + (j.val : ℝ))
  | Sum.inr (Sum.inr (Sum.inl (i, j))) =>
    (injW (fCoordAtom p d N i) (fdLinearCoeff p), fdLinearConst p + splineR p d + (j.val : ℝ))
  | Sum.inr (Sum.inr (Sum.inr (η, s, j))) =>
    if ∑ i, (η.val i).val = 0 then mulPairWB (0, 1) (0, 1) (2 * splineR p d) s j.val else (0, 0)

private def specStep (p d m N t : ℕ) : MidNodeIdx p d m N (t + 1) → (MidNodeIdx p d m N t → ℝ) × ℝ
  | Sum.inl (k, s, j) => mulPairWB
      (injW (fBsProd p d m N t fun i ↦ k (Fin.castLE (by omega) i)) (mulC p (splineR p d)), 0)
      (if htd : t + 1 ≤ d then (injW (fBsPass p d m N t ⟨t, htd⟩ (k ⟨t, by omega⟩))
        (fdLinearCoeff p), fdLinearConst p - splineR p d) else (0, 1)) (2 * splineR p d) s j.val
  | Sum.inr (Sum.inl (i, ki, j)) =>
    (injW (fBsPass p d m N t i ki) (fdLinearCoeff p), fdLinearConst p + (j.val : ℝ))
  | Sum.inr (Sum.inr (Sum.inl (i, j))) =>
    (injW (fCoordMid p d m N t i) (fdLinearCoeff p), fdLinearConst p + (j.val : ℝ))
  | Sum.inr (Sum.inr (Sum.inr (η, s, j))) =>
    let deg := ∑ i, (η.val i).val
    if deg ≤ t then mulPairWB (injW (fMonomMid p d m N t η) (mulC p (splineR p d)), 0) (0, 1)
      (2 * splineR p d) s j.val
    else if deg = t + 1 then match peelMonom η with
      | some (i₀, η') => mulPairWB (injW (fMonomMid p d m N t η') (mulC p (splineR p d)), 0)
        (injW (fCoordMid p d m N t i₀) (fdLinearCoeff p), fdLinearConst p - splineR p d)
        (2 * splineR p d) s j.val
      | none => (0, 0)
    else (0, 0)

private def specFinal (p d m N L₀ : ℕ) (R_fin : ℝ)
    (c_kη : (Fin d → Fin (N + p)) → MonomCode d m → ℝ) :
    FinalProdIdx p d N → (MidNodeIdx p d m N L₀ → ℝ) × ℝ
  | (k, s, j) => mulPairWB (injW (fBsProd p d m N L₀ fun i ↦ k (Fin.castLE (min_le_right L₀ d) i))
      (mulC p (splineR p d)), 0) (fun x ↦ ∑ η : MonomCode d m, c_kη k η *
      injW (fMonomMid p d m N L₀ η) (mulC p (splineR p d)) x, 0) (2 * R_fin) s j.val

private def midRealizeChain (p d m N : ℕ) (R_fin : ℝ)
    (c_kη : (Fin d → Fin (N + p)) → MonomCode d m → ℝ) :
    (t rem : ℕ) → ANNChain (Fintype.card (MidNodeIdx p d m N t)) 1
  | t, 0 => .cons (mkAffineLayer (eMid p d m N t) (eFinal p d N) (specFinal p d m N t R_fin c_kη))
      (.single (mkAffineLayer (eFinal p d N) eOut
        (fun _ ↦ (fun (_, s, j) ↦ signFin2 s * fdMulCoeff p R_fin j, 0))))
  | t, rem + 1 => .cons (mkAffineLayer (eMid p d m N t) (eMid p d m N (t + 1)) (specStep p d m N t))
      (midRealizeChain p d m N R_fin c_kη (t + 1) rem)

private def bsplineTaylorRealizeChain (p d m N : ℕ) (a b : Fin d → ℝ) (R_fin : ℝ)
    (c_kη : (Fin d → Fin (N + p)) → MonomCode d m → ℝ) : ANNChain d 1 :=
  .cons (mkAffineLayer (eNode0 d) (eNode1 p d N) (wb01 p d N a b)) (.cons
    (mkAffineLayer (eNode1 p d N) (eMid p d m N 0) (spec0Mid p d m N))
    (midRealizeChain p d m N R_fin c_kη 0 (splineDepth d m)))

private lemma layer0Mid_matches (p d m N : ℕ) :
    (mkLayerMask (eNode1 p d N) (eMid p d m N 0) (sup0Mid p d m N)).Matches
      (mkAffineLayer (eNode1 p d N) (eMid p d m N 0) (spec0Mid p d m N)) := by
  refine mkLayerMask_matches_mkAffineLayer _ _ _ _ fun y x hx ↦ ?_
  rcases y with ⟨_, _, _⟩ | ⟨i, ki, _⟩ | ⟨i, _⟩ | ⟨η, _, _⟩ <;> first
    | exact mulPairWB_zero rfl rfl | exact injW_zero_not_mem hx
    | (dsimp only [spec0Mid]; split_ifs <;> first | exact mulPairWB_zero rfl rfl | rfl)

private lemma layerStep_matches (p d m N t : ℕ) :
    (mkLayerMask (eMid p d m N t) (eMid p d m N (t + 1)) (supStep p d m N t)).Matches
      (mkAffineLayer (eMid p d m N t) (eMid p d m N (t + 1)) (specStep p d m N t)) := by
  refine mkLayerMask_matches_mkAffineLayer _ _ _ _ fun y x hx ↦ ?_
  rcases y with ⟨k, s, j⟩ | ⟨i, ki, j⟩ | ⟨i, j⟩ | ⟨η, s, j⟩
  · dsimp only [specStep, supStep] at hx ⊢; split_ifs at hx ⊢
    · rw [Finset.mem_union, not_or] at hx
      exact mulPairWB_zero (injW_zero_not_mem hx.1) (injW_zero_not_mem hx.2)
    · rw [Finset.union_empty] at hx; exact mulPairWB_zero (injW_zero_not_mem hx) rfl
  · exact injW_zero_not_mem hx
  · exact injW_zero_not_mem hx
  · dsimp only [specStep, supStep] at hx ⊢; split_ifs at hx ⊢
    · exact mulPairWB_zero (injW_zero_not_mem hx) rfl
    · cases hp1 : peelMonom η with | none => rfl | some _ =>
        rw [hp1] at hx; dsimp only at hx ⊢; rw [Finset.mem_union, not_or] at hx
        exact mulPairWB_zero (injW_zero_not_mem hx.1) (injW_zero_not_mem hx.2)
    · rfl

private lemma midMaskChain_matches (p d m N : ℕ) (R_fin : ℝ)
    (c_kη : (Fin d → Fin (N + p)) → MonomCode d m → ℝ) :
    ∀ t rem, (midMaskChain p d m N t rem).Matches (midRealizeChain p d m N R_fin c_kη t rem)
  | t, 0 => .cons (mkLayerMask_matches_mkAffineLayer _ _ _ _ fun (k, s, j) x hx ↦ by
      dsimp only [specFinal, supFinal] at hx ⊢; rw [Finset.mem_union, not_or] at hx
      refine mulPairWB_zero (injW_zero_not_mem hx.1) (Finset.sum_eq_zero fun η _ ↦ ?_)
      rw [injW_zero_not_mem fun h ↦ hx.2 (let ⟨q, _, hq⟩ := Finset.mem_image.mp h
        Finset.mem_image.mpr ⟨(η, q), Finset.mem_univ _, hq⟩), mul_zero])
    (.single (mkLayerMask_matches_mkAffineLayer _ _ _ _ fun _ x hx ↦ absurd (Finset.mem_univ x) hx))
  | t, rem + 1 => .cons (layerStep_matches p d m N t)
      (midMaskChain_matches p d m N R_fin c_kη _ rem)

private structure MidStateOk (p d m N : ℕ) (t_vec : Fin d → ℝ) (t : ℕ)
    (v : MidNodeIdx p d m N t → ℝ) : Prop where
  bsProd : ∀ k, readMul p (splineR p d) (fBsProd p d m N t k) v = bsProdVal p d N t_vec t k
  bsPass : ∀ i ki, readPass p (splineR p d) (fBsPass p d m N t i ki) v =
    cardinalBSpline p ((N : ℝ) * t_vec i - (ki.val : ℝ) + p)
  coordPass : ∀ i, readPass p (splineR p d) (fCoordMid p d m N t i) v = t_vec i
  monom : ∀ η : MonomCode d m, readMul p (splineR p d) (fMonomMid p d m N t η) v =
    if ∑ i, (η.val i).val ≤ t then ∏ i, t_vec i ^ (η.val i).val else 0

private lemma layer0Mid_ok {p d m N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (t_vec : Fin d → ℝ)
    (ht0 : ∀ i, 0 ≤ t_vec i) (ht1 : ∀ i, t_vec i ≤ 1) (v₁ : Node1Idx p d N → ℝ)
    (hv_bs : ∀ i ki j, v₁ (Sum.inl (i, ki, j)) =
      reluPow p ((N : ℝ) * t_vec i - (ki.val : ℝ) + p - (j.val : ℝ)))
    (hv_coord : ∀ i j, v₁ (Sum.inr (i, j)) = reluPow p (t_vec i + (j.val : ℝ))) :
    MidStateOk p d m N t_vec 0 fun y ↦ actWB p (spec0Mid p d m N y) v₁ := by
  have h1R : |(1 : ℝ)| ≤ splineR p d := (abs_one (α := ℝ)).symm ▸ one_le_splineR p d
  have h1p : 1 ≤ p := by omega
  refine ⟨fun k ↦ ?_, fun i ki ↦ ?_, fun i ↦ ?_, fun η ↦ ?_⟩
  · rw [bsProdVal, ← Equiv.prod_comp (finCongr (Nat.zero_min d).symm), Fin.prod_univ_zero,
      ← one_mul (1 : ℝ)]
    exact mulPair_eval_read hp h1R h1R v₁ _ _ fun s j ↦ by
      dsimp only [spec0Mid]; rw [mulPairWB_eval]; simp
  · refine pass_read h1p (abs_cardinalBSpline_le_splineR h1p hd _) v₁ _ _ fun j ↦ by
      dsimp only [spec0Mid]; rw [sum_injW _ (fun _ _ h ↦ by cases h; rfl)]
      rw [show (∑ q : Fin (p + 2), bsWeight p q * v₁ (fBsAtom p d N i ki q)) =
          cardinalBSpline p ((N : ℝ) * t_vec i - (ki.val : ℝ) + p) from by
        rw [cardinalBSpline_def, ← Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ (-1 : ℝ) ^ q *
          (Nat.choose (p + 1) q : ℝ) * reluPow p ((N : ℝ) * t_vec i - (ki.val : ℝ) + p - q)),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by simp only [fBsAtom, hv_bs, bsWeight]; ring]; ring
  · refine pass_read h1p (abs_unit_le_splineR p d (ht0 i) (ht1 i)) v₁ _ _ fun j ↦ by
      dsimp only [spec0Mid]; rw [sum_injW _ (fun _ _ h ↦ by cases h; rfl)]
      simp_rw [hv_coord]; linarith [reluPow_fdLinear_eq h1p (ht0 i)]
  · by_cases h0 : ∑ i, (η.val i).val = 0
    · rw [ite_eq_left_iff.mpr (by omega), Finset.prod_eq_one fun i _ ↦ by
          simp [Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans_eq h0)], ← one_mul (1 : ℝ)]
      exact mulPair_eval_read hp h1R h1R v₁ _ _ fun s j ↦ by
        dsimp only [spec0Mid]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc), mulPairWB_eval]
        simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd (Nat.eq_zero_of_le_zero hc) h0]
      exact readMul_zero h1p _ _ v₁ fun s j ↦ by
        dsimp only [spec0Mid, fMonomMid]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]

private lemma midStateOk_step {p d m N t : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (t_vec : Fin d → ℝ)
    (ht0 : ∀ i, 0 ≤ t_vec i) (ht1 : ∀ i, t_vec i ≤ 1) {v : MidNodeIdx p d m N t → ℝ}
    (hv : MidStateOk p d m N t_vec t v) :
    MidStateOk p d m N t_vec (t + 1) fun y ↦ actWB p (specStep p d m N t y) v := by
  have h1R : |(1 : ℝ)| ≤ splineR p d := (abs_one (α := ℝ)).symm ▸ one_le_splineR p d
  have h1p : 1 ≤ p := by omega
  have hle_t i := abs_unit_le_splineR p d (ht0 i) (ht1 i)
  have hle_bs := abs_cardinalBSpline_le_splineR (p := p) (d := d) h1p hd
  have hbs_prod k := (add_zero _).trans ((sum_injW_mul (fBsProd p d m N t k)
    (fun _ _ h ↦ by cases h; rfl) (splineR p d) v).trans (hv.bsProd k))
  have hbs_pass i ki := (sum_injW_pass (fBsPass p d m N t i ki)
    (fun _ _ h ↦ by cases h; rfl) (splineR p d) v).trans (hv.bsPass i ki)
  have hcoord i := (sum_injW_pass (fCoordMid p d m N t i)
    (fun _ _ h ↦ by cases h; rfl) (splineR p d) v).trans (hv.coordPass i)
  have hmonom η := (add_zero _).trans ((sum_injW_mul (fMonomMid p d m N t η)
    (fun _ _ h ↦ by cases h; rfl) (splineR p d) v).trans (hv.monom η))
  refine ⟨fun k ↦ ?_, fun i ki ↦ ?_, fun i ↦ ?_, fun η ↦ ?_⟩
  · by_cases htd : t + 1 ≤ d
    · rw [show bsProdVal p d N t_vec (t + 1) k = bsProdVal p d N t_vec t
          (fun i ↦ k (Fin.castLE (by omega) i)) * cardinalBSpline p
            ((N : ℝ) * t_vec ⟨t, htd⟩ - ((k ⟨t, by omega⟩).val : ℝ) + p) by
        rw [bsProdVal, bsProdVal, ← Equiv.prod_comp (finCongr (by omega : t + 1 = min (t + 1) d)),
          Fin.prod_univ_castSucc, ← Equiv.prod_comp (finCongr (by omega : t = min t d))]; congr 1]
      exact mulPair_eval_read hp (abs_bsProdVal_le h1p t_vec _) (hle_bs _) v _ _ fun s j ↦ by
        dsimp only [specStep]; simp only [htd, ↓reduceDIte, mulPairWB_eval, hbs_prod, hbs_pass]
    · rw [show bsProdVal p d N t_vec (t + 1) k =
          bsProdVal p d N t_vec t (fun i ↦ k (Fin.castLE (by omega) i)) by
        rw [bsProdVal, bsProdVal, ← Equiv.prod_comp (finCongr (by omega : min t d = min (t + 1) d))]
        exact Finset.prod_congr rfl fun _ _ ↦ rfl, ← mul_one (bsProdVal p d N t_vec t _)]
      exact mulPair_eval_read hp (abs_bsProdVal_le h1p t_vec _) h1R v _ _ fun s j ↦ by
        dsimp only [specStep]; simp only [htd, ↓reduceDIte, mulPairWB_eval, hbs_prod]; simp
  · exact pass_read h1p (hle_bs _) v _ _ fun j ↦ by dsimp [specStep]; linarith [hbs_pass i ki]
  · exact pass_read h1p (hle_t i) v _ _ fun j ↦ by dsimp [specStep]; linarith [hcoord i]
  · by_cases hle : ∑ i, (η.val i).val ≤ t
    · rw [ite_eq_left_iff.mpr (by omega), ← mul_one (∏ i, t_vec i ^ (η.val i).val)]
      exact mulPair_eval_read hp ((abs_monom_le_one t_vec ht0 ht1 η).trans (one_le_splineR p d))
        h1R v _ _ fun s j ↦ by
          dsimp only [specStep]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hle hc),
            mulPairWB_eval, hmonom, ite_eq_left_iff.mpr (fun hc ↦ absurd hle hc)]; simp
    · by_cases heq : ∑ i, (η.val i).val = t + 1
      · obtain ⟨i₀, η', hpeel, hdeg', hprod⟩ :=
          peelMonom_of_sum_pos (by omega : 0 < ∑ i, (η.val i).val)
        rw [ite_eq_left_iff.mpr (by omega), hprod t_vec]
        exact mulPair_eval_read hp ((abs_monom_le_one t_vec ht0 ht1 η').trans
            (one_le_splineR p d)) (hle_t i₀) v _ _ fun s j ↦ by
          dsimp only [specStep]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
            ite_eq_left_iff.mpr (fun hc ↦ absurd heq hc), hpeel]; dsimp only
          rw [mulPairWB_eval, hmonom, ite_eq_left_iff.mpr (fun hc ↦ absurd (by omega) hc), hcoord]
      · rw [ite_eq_right_iff.mpr (by omega)]
        exact readMul_zero h1p _ _ v fun s j ↦ by
          dsimp only [specStep, fMonomMid]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
            ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]

private lemma midRealizeChain_eval {p d m N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (R_fin : ℝ)
    (c_kη : (Fin d → Fin (N + p)) → MonomCode d m → ℝ) (t_vec : Fin d → ℝ)
    (ht0 : ∀ i, 0 ≤ t_vec i) (ht1 : ∀ i, t_vec i ≤ 1) (hR_fin : splineR p d ≤ R_fin)
    (hR_c : ∀ k, |∑ η : MonomCode d m, c_kη k η * ∏ i, t_vec i ^ (η.val i).val| ≤ R_fin) :
    ∀ (t rem : ℕ) (_htL : d ≤ t + rem) (_hmL : m - 1 ≤ t + rem)
      (v : MidNodeIdx p d m N t → ℝ), MidStateOk p d m N t_vec t v →
      (midRealizeChain p d m N R_fin c_kη t rem).realize (reluPow p)
        (fun j ↦ v ((eMid p d m N t).symm j)) 0 = ∑ k : Fin d → Fin (N + p),
          (∏ i : Fin d, cardinalBSpline p ((N : ℝ) * t_vec i - ((k i).val : ℝ) + p)) *
            ∑ η : MonomCode d m, c_kη k η * ∏ i : Fin d, t_vec i ^ (η.val i).val := by
  have h1p : 1 ≤ p := by omega
  intro t rem _htL _hmL v hv; induction rem generalizing t with
  | zero =>
    rw [midRealizeChain, ANNChain.realize_cons, ANNChain.realize_single,
      multidimAct_mkAffineLayer, eval_mkAffineLayer _ _ _ (fun y ↦ actWB p (specFinal _ _ _ _ _
        _ _ y) v), add_zero]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, show signFin2 0 = 1 by simp [signFin2],
      show signFin2 1 = -1 by simp [signFin2], neg_mul, one_mul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∏ i : Fin d, cardinalBSpline p ((N : ℝ) * t_vec i - ((k i).val : ℝ) + p) =
        bsProdVal p d N t_vec t (fun i ↦ k (Fin.castLE (min_le_right t d) i)) by
      rw [bsProdVal, ← Equiv.prod_comp (finCongr (by omega : d = min t d))]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl]
    refine mulPair_eval_read hp ((abs_bsProdVal_le h1p t_vec _).trans hR_fin) (hR_c k)
      v (fun q ↦ (k, q)) (specFinal p d m N t R_fin c_kη) fun s j ↦ ?_
    dsimp only [specFinal]; rw [mulPairWB_eval, add_zero, add_zero,
      sum_injW_mul _ (fun _ _ h ↦ by cases h; rfl), hv.bsProd]
    have hsum_mon : (∑ x : MidNodeIdx p d m N t, (∑ η : MonomCode d m, c_kη k η *
        injW (fMonomMid p d m N t η) (mulC p (splineR p d)) x) * v x) =
        ∑ η : MonomCode d m, c_kη k η * ∏ i : Fin d, t_vec i ^ (η.val i).val := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [← Finset.mul_sum, sum_injW_mul _ (fun _ _ h ↦ by cases h; rfl), hv.monom,
        ite_eq_left_iff.mpr fun hc ↦ absurd (by have := η.property; omega) hc]
    exact congrArg (fun x ↦ bsProdVal p d N t_vec t (fun i ↦ k (Fin.castLE (min_le_right t d) i)) +
      signFin2 s * x + 2 * R_fin + (j.val : ℝ)) hsum_mon
  | succ rem ih =>
    rw [midRealizeChain, ANNChain.realize_cons, multidimAct_mkAffineLayer]
    exact ih (t + 1) (by omega) (by omega) _ (midStateOk_step hp hd t_vec ht0 ht1 hv)

/-- Realization of arbitrary multivariate cardinal $B$-spline + Taylor sums on `euclidBox a b`
within the fixed architecture `bsplineTaylorTemplate p d m N`. -/
theorem exists_maskedReluPowEuclid_eq_bsplineTaylorSum {p d m N : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (_hm : 1 ≤ m) (_hN : 1 ≤ N)
    (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (coeffs : (Fin d → Fin (N + p)) → {η : Fin d → ℕ // ∑ i, η i < m} → ℝ) :
    ∃ f ∈ maskedReluPowEuclidClass p d (bsplineTaylorActiveCount p d m N)
        (bsplineTaylorTemplate p d m N) (bsplineTaylorTemplate_inDim p d m N)
        (bsplineTaylorTemplate_outDim p d m N) (bsplineTaylorSlot p d m N),
      ∀ x ∈ MeasureTheory.euclidBox a b,
        f x = ∑ k : Fin d → Fin (N + p),
          (∏ i : Fin d, cardinalBSpline p
            ((N : ℝ) * ((x.ofLp i - a i) / (b i - a i)) - ((k i).val : ℝ) + p)) *
          ∑ η : {η : Fin d → ℕ // ∑ i, η i < m},
            coeffs k η * ∏ i : Fin d, ((x.ofLp i - a i) / (b i - a i)) ^ η.val i := by
  let c_kη : (Fin d → Fin (N + p)) → MonomCode d m → ℝ :=
    fun k η ↦ coeffs k ((multiIndexFinEquiv d m).symm η)
  let R_fin : ℝ := max (splineR p d)
    (∑ k : Fin d → Fin (N + p), ∑ η : MonomCode d m, |c_kη k η|)
  refine ⟨fun x ↦ (bsplineTaylorRealizeChain p d m N a b R_fin c_kη).realize (reluPow p)
      x.ofLp 0, ?_, fun x hx ↦ ?_⟩
  · refine SparseChainMask.mem_maskedReluPowEuclidClass_of_matches _ (.cons
      (mkLayerMask_matches_mkAffineLayer _ _ _ _ fun y i' hi' ↦ by
        rcases y with ⟨i, _, _⟩ | ⟨i, _⟩ <;>
          (simp only [sup01, Finset.mem_singleton] at hi'; dsimp only [wb01]
           exact ite_eq_right_iff.mpr fun h ↦ absurd h hi'))
      (.cons (layer0Mid_matches p d m N) (midMaskChain_matches p d m N R_fin c_kη 0 _))) rfl
  · rw [MeasureTheory.mem_euclidBox] at hx
    let t_vec : Fin d → ℝ := fun i ↦ (x.ofLp i - a i) / (b i - a i)
    have ht0 i : 0 ≤ t_vec i := div_nonneg (sub_nonneg.mpr (hx i).1) (sub_pos.mpr (hab i)).le
    have ht1 i : t_vec i ≤ 1 :=
      div_le_one_of_le₀ (sub_le_sub_right (hx i).2 (a i)) (sub_pos.mpr (hab i)).le
    have hR_c k : |∑ η : MonomCode d m, c_kη k η * ∏ i, t_vec i ^ (η.val i).val| ≤ R_fin :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ (abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (abs_monom_le_one t_vec ht0 ht1 η)))).trans
        ((Finset.single_le_sum (f := fun k' ↦ ∑ η : MonomCode d m, |c_kη k' η|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
            (le_max_right _ _))
    let v₁ : Node1Idx p d N → ℝ := fun y ↦ actWB p (wb01 p d N a b y) x.ofLp
    have hv₁_bs i ki (j : Fin (p + 2)) : v₁ (Sum.inl (i, ki, j)) =
        reluPow p ((N : ℝ) * t_vec i - (ki.val : ℝ) + p - (j.val : ℝ)) := by
      dsimp only [v₁, actWB, wb01, t_vec]; simp [Finset.sum_ite_eq']
      congr 1; field_simp [(sub_pos.mpr (hab i)).ne']; ring
    have hv₁_coord i (j : Fin p) : v₁ (Sum.inr (i, j)) = reluPow p (t_vec i + (j.val : ℝ)) := by
      dsimp only [v₁, actWB, wb01, t_vec]; simp [Finset.sum_ite_eq']
      congr 1; field_simp [(sub_pos.mpr (hab i)).ne']; ring
    have hev := midRealizeChain_eval hp hd R_fin c_kη t_vec ht0 ht1 (le_max_left _ _) hR_c 0
      (splineDepth d m) (by dsimp [splineDepth]; omega) (by dsimp [splineDepth]; omega)
      (fun y ↦ actWB p (spec0Mid p d m N y) v₁)
      (layer0Mid_ok hp hd t_vec ht0 ht1 v₁ hv₁_bs hv₁_coord)
    dsimp only; rw [bsplineTaylorRealizeChain, ANNChain.realize_cons]
    change (ANNChain.cons _ _).realize (reluPow p) (multidimAct (reluPow p)
      ((mkAffineLayer (eNode0 d) (eNode1 p d N) (wb01 p d N a b)).eval
        fun j ↦ x.ofLp ((eNode0 d).symm j))) 0 = _
    rw [multidimAct_mkAffineLayer, ANNChain.realize_cons,
      show (fun i ↦ actWB p (wb01 p d N a b ((eNode1 p d N).symm i)) x.ofLp) =
        fun j ↦ v₁ ((eNode1 p d N).symm j) from rfl, multidimAct_mkAffineLayer, hev]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (Fintype.sum_equiv (multiIndexFinEquiv d m).symm
      (fun η ↦ c_kη k η * ∏ i : Fin d, t_vec i ^ (η.val i).val)
      (fun η ↦ coeffs k η * ∏ i : Fin d, t_vec i ^ η.val i) fun _ ↦ rfl)

end BSplineTaylor

end NeuralNetwork

end
