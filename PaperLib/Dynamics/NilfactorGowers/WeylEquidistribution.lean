module

public import PaperLib.Dynamics.NilfactorGowers.MalcevEquidistribution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quantitative Exponential Sums, Van der Corput, and Vinogradov Recurrence

Under standard Lean axioms, quantitative exponential-sum infrastructure supporting the proof of
`QuotientGroup.green_tao_nilmanifold_equidistribution`: the additive character
`AddCircle.charExp`, geometric sum bounds, polynomial smoothness-norm algebra, van der Corput's
differencing inequality, and Vinogradov's linear recurrence lemma.

## Main declarations

* `AddCircle.charExp`, `AddCircle.four_mul_norm_le_norm_one_sub_charExp`,
  `AddCircle.norm_sum_charExp_nsmul_le`.
* `AddCircle.eq_binomPoly_of_iterFwdDiff_eq_zero`, `AddCircle.smoothnessNorm_le_iff`,
  `AddCircle.smoothnessNorm_binomPoly_add_shift_le`.
* `AddCircle.van_der_corput_avg`, `AddCircle.vinogradov_linear_recurrence`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Real

namespace AddCircle

/-! ### Section 1: Circle Exponential Character and Geometric Sums -/

private lemma cexp_two_pi_I_add_int (x : ℝ) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((x + (m : ℝ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (m : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Canonical unitary character $e(x) = \exp(2\pi i x)$ on $\mathbb{R}/\mathbb{Z}$. -/
noncomputable def charExp (x : AddCircle (1 : ℝ)) : ℂ :=
  Quotient.liftOn' x (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) fun a b hab ↦ by
    have hsub : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.leftRel_apply (s := AddSubgroup.zmultiples (1 : ℝ))).mp hab
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    simp only [zsmul_eq_mul, mul_one] at hm
    rw [show b = a + (m : ℝ) by linarith]
    exact (cexp_two_pi_I_add_int a m).symm

lemma charExp_def (t : ℝ) :
    charExp (t : AddCircle (1 : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := rfl

@[simp, grind =] theorem charExp_mk (t : ℝ) :
    charExp (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := rfl

@[simp, grind =] theorem charExp_zero : charExp 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, charExp_mk]; simp

@[simp, grind =] theorem charExp_add (x y : AddCircle (1 : ℝ)) :
    charExp (x + y) = charExp x * charExp y := by
  refine QuotientAddGroup.induction_on x fun a ↦ QuotientAddGroup.induction_on y fun b ↦ ?_
  rw [← QuotientAddGroup.mk_add, charExp_mk, charExp_mk, charExp_mk, Complex.ofReal_add, mul_add,
    Complex.exp_add]

@[simp, grind =] theorem charExp_neg (x : AddCircle (1 : ℝ)) :
    charExp (-x) = star (charExp x) := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  rw [← QuotientAddGroup.mk_neg, charExp_mk, charExp_mk, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

@[simp, grind =] theorem charExp_sub (x y : AddCircle (1 : ℝ)) :
    charExp (x - y) = charExp x * star (charExp y) := by
  rw [sub_eq_add_neg, charExp_add, charExp_neg]

@[simp] theorem charExp_nsmul (n : ℕ) (x : AddCircle (1 : ℝ)) :
    charExp (n • x) = (charExp x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, charExp_add, ih, pow_succ]

@[simp] theorem charExp_zsmul (m : ℤ) (x : AddCircle (1 : ℝ)) :
    charExp (m • x) = (charExp x) ^ m := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  rw [← QuotientAddGroup.mk_zsmul, charExp_mk, charExp_mk, ← Complex.exp_intCast_mul]
  congr 1; simp [zsmul_eq_mul]; ring

@[simp] theorem norm_charExp (x : AddCircle (1 : ℝ)) : ‖charExp x‖ = 1 := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  rw [charExp_mk, show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
    ↑(2 * Real.pi * a) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem continuous_charExp : Continuous charExp := by
  refine Continuous.quotient_liftOn' ?_ _
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma mk_eq_sub_round (a : ℝ) :
    (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (a - (round a : ℝ)) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨round a, by simp [zsmul_eq_mul]⟩

private lemma norm_one_sub_cexp_two_pi_I (r : ℝ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 2 * |Real.sin (Real.pi * r)| := by
  have hident : 1 - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) =
      -Complex.exp (Real.pi * Complex.I * (r : ℂ)) *
        (2 * Complex.I * Complex.sin (Real.pi * (r : ℂ))) := by
    rw [Complex.sin, show 2 * Real.pi * Complex.I * (r : ℂ) =
      Real.pi * Complex.I * (r : ℂ) + Real.pi * Complex.I * (r : ℂ) by ring, Complex.exp_add]
    have hmul : Complex.exp (Real.pi * Complex.I * (r : ℂ)) *
        Complex.exp (-(Real.pi * Complex.I * (r : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp1 : -(↑Real.pi * (r : ℂ)) * Complex.I = -(Real.pi * Complex.I * (r : ℂ)) := by ring
    have hexp2 : ↑Real.pi * (r : ℂ) * Complex.I = Real.pi * Complex.I * (r : ℂ) := by ring
    rw [hexp1, hexp2]
    have hsin : 2 * Complex.I *
        ((Complex.exp (-(Real.pi * Complex.I * (r : ℂ))) -
          Complex.exp (Real.pi * Complex.I * (r : ℂ))) * Complex.I / 2) =
        Complex.exp (Real.pi * Complex.I * (r : ℂ)) -
          Complex.exp (-(Real.pi * Complex.I * (r : ℂ))) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsin]; linear_combination -hmul
  rw [hident, norm_mul, norm_neg,
    show Real.pi * Complex.I * (r : ℂ) = ↑(Real.pi * r) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]

theorem norm_charExp_sub_one_le (x : AddCircle (1 : ℝ)) :
    ‖charExp x - 1‖ ≤ 2 * Real.pi * ‖x‖ := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  set r : ℝ := a - (round a : ℝ)
  have hnorm : ‖(QuotientAddGroup.mk a : AddCircle (1 : ℝ))‖ = |r| := by
    rw [AddCircle.norm_eq]; simp [r]
  rw [hnorm, mk_eq_sub_round a, charExp_mk, norm_sub_rev, norm_one_sub_cexp_two_pi_I r]
  have hle : |Real.sin (Real.pi * r)| ≤ |Real.pi * r| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hle
  linarith

/-- Lower bound $4 \|x\|_{\mathbb{R}/\mathbb{Z}} \le |1 - e(x)|$. -/
theorem four_mul_norm_le_norm_one_sub_charExp (x : AddCircle (1 : ℝ)) :
    4 * ‖x‖ ≤ ‖1 - charExp x‖ := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  set r : ℝ := a - (round a : ℝ)
  have hnorm : ‖(QuotientAddGroup.mk a : AddCircle (1 : ℝ))‖ = |r| := by
    rw [AddCircle.norm_eq]; simp [r]
  have hr_half : |r| ≤ 1 / 2 := by simpa [r] using abs_sub_round a
  rw [hnorm, mk_eq_sub_round a, charExp_mk, norm_one_sub_cexp_two_pi_I r]
  have habs_sin : |Real.sin (Real.pi * r)| = Real.sin (Real.pi * |r|) := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hr) (by nlinarith [Real.pi_pos, abs_of_nonneg hr]))]
    · rw [abs_of_neg hr, mul_neg, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hr.le)
          (by nlinarith [Real.pi_pos, abs_of_neg hr]))]
  rw [habs_sin]
  have hsin_le := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg r))
    (by nlinarith [Real.pi_pos])
  have hcancel : 2 * (2 / Real.pi * (Real.pi * |r|)) = 4 * |r| := by
    field_simp [Real.pi_pos.ne']; ring
  linarith

/-- Geometric sum bound $|\sum_{n=1}^N e(n\alpha)| \le \min(N, (2\|\alpha\|)^{-1})$. -/
theorem norm_sum_charExp_nsmul_le (N : ℕ) (α : AddCircle (1 : ℝ)) :
    ‖∑ n ∈ Finset.Icc 1 N, charExp ((n : ℕ) • α)‖ ≤ (N : ℝ) ∧
      (α ≠ 0 → ‖∑ n ∈ Finset.Icc 1 N, charExp ((n : ℕ) • α)‖ ≤ 1 / (2 * ‖α‖)) := by
  refine ⟨(norm_sum_le _ _).trans (by simp [Nat.card_Icc]), fun hα ↦ ?_⟩
  set z : ℂ := charExp α
  have hz_ne : z ≠ 1 := fun hz1 ↦ by
    have h0 : 4 * ‖α‖ ≤ 0 := by simpa [z, hz1] using four_mul_norm_le_norm_one_sub_charExp α
    linarith [norm_pos_iff.mpr hα]
  have hsum : ∑ n ∈ Finset.Icc 1 N, charExp ((n : ℕ) • α) =
      z * ∑ k ∈ Finset.range N, z ^ k := by
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [charExp_nsmul, add_comm 1 k, pow_succ']
  rw [hsum, geom_sum_eq hz_ne, norm_mul, show ‖z‖ = 1 from norm_charExp α, one_mul, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_pow, norm_charExp, one_pow, norm_one]; norm_num)
  have hden_pos : 0 < 4 * ‖α‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hα)
  have hden : 4 * ‖α‖ ≤ ‖z - 1‖ := by
    rw [norm_sub_rev]; exact four_mul_norm_le_norm_one_sub_charExp α
  exact (div_le_div₀ (by norm_num) hnum hden_pos hden).trans_eq (by
    have hna : ‖α‖ ≠ 0 := (norm_pos_iff.mpr hα).ne'
    field_simp [hna]; ring)

/-! ### Section 2: Forward Differences, Binomial Polynomials, and Smoothness Norms -/

theorem iterFwdDiff_add (j : ℕ) (P Q : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun m ↦ P m + Q m) n = iterFwdDiff j P n + iterFwdDiff j Q n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [iterFwdDiff_succ, ih]; abel

theorem iterFwdDiff_neg (j : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun m ↦ -P m) n = -iterFwdDiff j P n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [iterFwdDiff_succ, ih]; abel

theorem iterFwdDiff_sub (j : ℕ) (P Q : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun m ↦ P m - Q m) n = iterFwdDiff j P n - iterFwdDiff j Q n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [iterFwdDiff_succ, ih]; abel

theorem iterFwdDiff_nsmul (j k : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun m ↦ k • P m) n = k • iterFwdDiff j P n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [iterFwdDiff_succ, ih, smul_sub]

theorem iterFwdDiff_zsmul (j : ℕ) (k : ℤ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun m ↦ k • P m) n = k • iterFwdDiff j P n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [iterFwdDiff_succ, ih, smul_sub]

theorem iterFwdDiff_const (j : ℕ) (hj : 1 ≤ j) (c : AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j (fun _ ↦ c) n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  clear hj
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [iterFwdDiff_succ, ih, ih, sub_self]

theorem iterFwdDiff_binomPoly_eq_zero_of_gt {s k : ℕ} (hk : s < k)
    (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff k (binomPoly s α) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  clear hk
  induction m generalizing n with
  | zero =>
    rw [add_zero, iterFwdDiff_succ, iterFwdDiff_binomPoly α s le_rfl (n + 1),
      iterFwdDiff_binomPoly α s le_rfl n]
    simp
  | succ m ih =>
    rw [show s + 1 + (m + 1) = (s + 1 + m) + 1 by omega, iterFwdDiff_succ, ih, ih, sub_self]

/-- Characterization of degree-$s$ binomial phase polynomials by vanishing of the $(s+1)$-th
forward difference. -/
theorem eq_binomPoly_of_iterFwdDiff_eq_zero :
    ∀ {s : ℕ} {P : ℤ → AddCircle (1 : ℝ)},
      (∀ n : ℤ, iterFwdDiff (s + 1) P n = 0) →
      P = binomPoly s (fun j ↦ iterFwdDiff j P 0)
  | 0, P, h0 => by
    funext n
    simp only [binomPoly_zero_deg, iterFwdDiff_zero]
    have hstep (m : ℤ) : P (m + 1) = P m := sub_eq_zero.mp (h0 m)
    refine Int.induction_on n rfl (fun k ih ↦ by rw [hstep, ih]) (fun k ih ↦ ?_)
    have := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
    rw [← this, ih]
  | s + 1, P, h0 => by
    let ΔP : ℤ → AddCircle (1 : ℝ) := fun n ↦ P (n + 1) - P n
    have hΔ_shift (j : ℕ) (n : ℤ) : iterFwdDiff j ΔP n = iterFwdDiff (j + 1) P n := by
      induction j generalizing n with
      | zero => rfl
      | succ j ih =>
        rw [iterFwdDiff_succ, ih, ih, ← iterFwdDiff_succ (j + 1)]
    have hΔ : ΔP = binomPoly s (fun j ↦ iterFwdDiff j ΔP 0) :=
      eq_binomPoly_of_iterFwdDiff_eq_zero fun n ↦ by rw [hΔ_shift]; exact h0 n
    let Q : ℤ → AddCircle (1 : ℝ) := binomPoly (s + 1) (fun j ↦ iterFwdDiff j P 0)
    have hdiff (n : ℤ) : P (n + 1) - P n = Q (n + 1) - Q n := by
      change ΔP n = iterFwdDiff 1 Q n
      rw [hΔ, iterFwdDiff_binomPoly _ 1 (by omega) n, binomPoly_def]
      rw [show Finset.Icc 1 (s + 1) = (Finset.range (s + 1)).map
          ⟨Nat.succ, Nat.succ_injective⟩ by
        ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨i, hi, hij⟩ ↦ by omega⟩]
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hΔ_shift]
    have hconst (n : ℤ) : P n - Q n = P 0 - Q 0 := by
      have hstep (m : ℤ) : P (m + 1) - Q (m + 1) = P m - Q m := by
        have h1 := congrArg (· + P m - Q (m + 1)) (hdiff m)
        abel_nf at h1 ⊢; exact h1
      refine Int.induction_on n rfl (fun k ih ↦ by rw [hstep, ih]) (fun k ih ↦ ?_)
      have := hstep (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
      rw [← this, ih]
    funext n
    have hQ0 : Q 0 = P 0 := by simp [Q]
    exact sub_eq_zero.mp (by rw [hconst n, hQ0, sub_self])

theorem smoothnessNorm_nonneg (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    0 ≤ smoothnessNorm s N P := by
  rw [smoothnessNorm_def, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem smoothnessNorm_le_iff {s N : ℕ} {P : ℤ → AddCircle (1 : ℝ)} {M : ℝ} (hM : 0 ≤ M) :
    smoothnessNorm s N P ≤ M ↔
      ∀ j ∈ Finset.Icc 1 s, (N : ℝ) ^ j * ‖iterFwdDiff j P 0‖ ≤ M := by
  rw [smoothnessNorm_def, Finset.fold_max_le]; simp [hM]

theorem smoothnessNorm_add_le (s N : ℕ) (P Q : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ P n + Q n) ≤
      smoothnessNorm s N P + smoothnessNorm s N Q := by
  refine (smoothnessNorm_le_iff (add_nonneg (smoothnessNorm_nonneg _ _ _)
    (smoothnessNorm_nonneg _ _ _))).mpr fun j hj ↦ ?_
  rw [iterFwdDiff_add]
  have hP := (smoothnessNorm_le_iff (smoothnessNorm_nonneg s N P)).mp le_rfl j hj
  have hQ := (smoothnessNorm_le_iff (smoothnessNorm_nonneg s N Q)).mp le_rfl j hj
  calc (N : ℝ) ^ j * ‖iterFwdDiff j P 0 + iterFwdDiff j Q 0‖
    _ ≤ (N : ℝ) ^ j * (‖iterFwdDiff j P 0‖ + ‖iterFwdDiff j Q 0‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ smoothnessNorm s N P + smoothnessNorm s N Q := by linarith

theorem smoothnessNorm_neg (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ -P n) = smoothnessNorm s N P := by
  rw [smoothnessNorm_def, smoothnessNorm_def]
  exact Finset.fold_congr fun j _ ↦ by rw [iterFwdDiff_neg, norm_neg]

theorem smoothnessNorm_sub_le (s N : ℕ) (P Q : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ P n - Q n) ≤
      smoothnessNorm s N P + smoothnessNorm s N Q := by
  simpa [sub_eq_add_neg, smoothnessNorm_neg] using smoothnessNorm_add_le s N P (fun n ↦ -Q n)

theorem smoothnessNorm_nsmul_le (s N k : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ k • P n) ≤ (k : ℝ) * smoothnessNorm s N P := by
  refine (smoothnessNorm_le_iff (mul_nonneg (Nat.cast_nonneg k)
    (smoothnessNorm_nonneg _ _ _))).mpr fun j hj ↦ ?_
  rw [iterFwdDiff_nsmul]
  have hP := (smoothnessNorm_le_iff (smoothnessNorm_nonneg s N P)).mp le_rfl j hj
  calc (N : ℝ) ^ j * ‖k • iterFwdDiff j P 0‖
    _ ≤ (N : ℝ) ^ j * ((k : ℝ) * ‖iterFwdDiff j P 0‖) :=
        mul_le_mul_of_nonneg_left (norm_nsmul_le (n := k) (a := iterFwdDiff j P 0)) (by positivity)
    _ = (k : ℝ) * ((N : ℝ) ^ j * ‖iterFwdDiff j P 0‖) := by ring
    _ ≤ (k : ℝ) * smoothnessNorm s N P := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg k)

theorem smoothnessNorm_zsmul_le (s N : ℕ) (k : ℤ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ k • P n) ≤ (k.natAbs : ℝ) * smoothnessNorm s N P := by
  cases k with
  | ofNat m => simpa using smoothnessNorm_nsmul_le s N m P
  | negSucc m =>
    have hfun : (fun n ↦ Int.negSucc m • P n) = fun n ↦ -((m + 1) • P n) :=
      funext fun n ↦ negSucc_zsmul _ _
    rw [hfun, smoothnessNorm_neg]
    simpa [Int.natAbs_negSucc] using smoothnessNorm_nsmul_le s N (m + 1) P

theorem smoothnessNorm_add_const (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ P n + c) = smoothnessNorm s N P := by
  rw [smoothnessNorm_def, smoothnessNorm_def]
  exact Finset.fold_congr fun j hj ↦ by
    rw [iterFwdDiff_add, iterFwdDiff_const j (Finset.mem_Icc.mp hj).1, add_zero]

theorem natAbs_ring_choose_le (h : ℤ) (k : ℕ) :
    (Ring.choose h k).natAbs ≤ (h.natAbs + k) ^ k := by
  have hsmeval : ∀ n : ℕ, (descPochhammer ℤ n).smeval h = ∏ i ∈ Finset.range n, (h - (i : ℤ)) := by
    intro n; induction n with
    | zero => simp [descPochhammer_zero]
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
      simp
  have hmul : (k.factorial : ℤ) * Ring.choose h k =
      ∏ i ∈ Finset.range k, (h - (i : ℤ)) := by
    have h1 := (Ring.descPochhammer_eq_factorial_smul_choose h k).symm
    rw [nsmul_eq_mul, hsmeval] at h1
    exact h1
  have habs : k.factorial * (Ring.choose h k).natAbs =
      ∏ i ∈ Finset.range k, (h - (i : ℤ)).natAbs := by
    have hprod : ∀ s : Finset ℕ, (∏ i ∈ s, (h - (i : ℤ))).natAbs =
        ∏ i ∈ s, (h - (i : ℤ)).natAbs := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Int.natAbs_mul, ih, Finset.prod_insert ha]
    have := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_natCast, hprod] at this
    exact this
  have hle_prod : ∏ i ∈ Finset.range k, (h - (i : ℤ)).natAbs ≤ (h.natAbs + k) ^ k := by
    calc ∏ i ∈ Finset.range k, (h - (i : ℤ)).natAbs
      _ ≤ ∏ _ ∈ Finset.range k, (h.natAbs + k) :=
          Finset.prod_le_prod fun i hi ↦ by
            have := Finset.mem_range.mp hi
            have h1 := Int.natAbs_sub_le h (i : ℤ)
            simp only [Int.natAbs_natCast] at h1; omega
      _ = (h.natAbs + k) ^ k := by simp
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans (habs ▸ hle_prod)

/-- Binomial-polynomial shift identity: $P(n + h)$ expressed as a binomial polynomial in $n$. -/
theorem binomPoly_add_shift (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) (h n : ℤ) :
    binomPoly s α (n + h) =
      binomPoly s (fun j ↦ ∑ m ∈ Finset.Icc j s, Ring.choose h (m - j) • α m) n := by
  have h1 (m : ℕ) : Ring.choose (n + h) m =
      ∑ j ∈ Finset.range (m + 1), Ring.choose n j * Ring.choose h (m - j) := by
    rw [Ring.add_choose_eq m (Commute.all n h), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose n a * Ring.choose h b)]
  simp only [binomPoly_def]
  calc ∑ m ∈ Finset.range (s + 1), Ring.choose (n + h) m • α m
    _ = ∑ m ∈ Finset.range (s + 1),
          ∑ j ∈ Finset.range (m + 1), (Ring.choose n j * Ring.choose h (m - j)) • α m :=
        Finset.sum_congr rfl fun m _ ↦ by rw [h1 m, Finset.sum_smul]
    _ = ∑ j ∈ Finset.range (s + 1),
          ∑ m ∈ Finset.Icc j s, (Ring.choose n j * Ring.choose h (m - j)) • α m := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p _ q _ heq ↦ ?_)
          (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
        · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, rfl⟩; rfl
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
          exact ⟨⟨p.2, p.1⟩, by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    _ = ∑ j ∈ Finset.range (s + 1),
          Ring.choose n j • ∑ m ∈ Finset.Icc j s, Ring.choose h (m - j) • α m :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ mul_smul _ _ _

theorem smoothnessNorm_binomPoly_add_shift_le {s N : ℕ} {h : ℤ} (hN : 1 ≤ N)
    (α : ℕ → AddCircle (1 : ℝ)) (hh : (h.natAbs : ℝ) ≤ (N : ℝ)) :
    smoothnessNorm s N (fun n ↦ binomPoly s α (n + h)) ≤
      ((s + 1 : ℝ) ^ (s + 1)) * smoothnessNorm s N (binomPoly s α) := by
  have hfun : (fun n ↦ binomPoly s α (n + h)) =
      binomPoly s (fun j ↦ ∑ m ∈ Finset.Icc j s, Ring.choose h (m - j) • α m) :=
    funext fun n ↦ binomPoly_add_shift s α h n
  rw [hfun]
  have hM := smoothnessNorm_nonneg s N (binomPoly s α)
  refine (smoothnessNorm_le_iff (mul_nonneg (by positivity) hM)).mpr fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
  rw [iterFwdDiff_binomPoly_zero hjs]
  have hhN : h.natAbs ≤ N := by exact_mod_cast hh
  have hchoose (k : ℕ) (hk : k ≤ s) :
      ((Ring.choose h k).natAbs : ℝ) ≤ ((s + 1 : ℝ) ^ k) * (N : ℝ) ^ k := by
    have hnat : (Ring.choose h k).natAbs ≤ ((s + 1) * N) ^ k :=
      (natAbs_ring_choose_le h k).trans (Nat.pow_le_pow_left (by
        have : s ≤ s * N := Nat.le_mul_of_pos_right s (by omega)
        nlinarith) k)
    have hcast : ((Ring.choose h k).natAbs : ℝ) ≤ (((s + 1) * N : ℕ) : ℝ) ^ k := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, mul_pow] using hcast
  have hterm (m : ℕ) (hm : m ∈ Finset.Icc j s) :
      (N : ℝ) ^ j * ‖Ring.choose h (m - j) • α m‖ ≤
        (s + 1 : ℝ) ^ s * smoothnessNorm s N (binomPoly s α) := by
    have hjm := (Finset.mem_Icc.mp hm).1
    have hms := (Finset.mem_Icc.mp hm).2
    have hαm : (N : ℝ) ^ m * ‖α m‖ ≤ smoothnessNorm s N (binomPoly s α) := by
      have := (smoothnessNorm_le_iff hM).mp le_rfl m (Finset.mem_Icc.mpr ⟨by omega, hms⟩)
      rwa [iterFwdDiff_binomPoly_zero hms] at this
    have hzn : ‖Ring.choose h (m - j) • α m‖ ≤ ((Ring.choose h (m - j)).natAbs : ℝ) * ‖α m‖ := by
      have h1 := norm_zsmul_le (n := Ring.choose h (m - j)) (a := α m)
      simpa [Int.norm_eq_abs, Int.cast_abs] using h1
    have hpow_le : (s + 1 : ℝ) ^ (m - j) ≤ (s + 1 : ℝ) ^ s :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc (N : ℝ) ^ j * ‖Ring.choose h (m - j) • α m‖
      _ ≤ (N : ℝ) ^ j * (((Ring.choose h (m - j)).natAbs : ℝ) * ‖α m‖) :=
          mul_le_mul_of_nonneg_left hzn (by positivity)
      _ ≤ (N : ℝ) ^ j * ((((s + 1 : ℝ) ^ (m - j)) * (N : ℝ) ^ (m - j)) * ‖α m‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hchoose (m - j) (by omega)) (norm_nonneg _)) (by positivity)
      _ = (s + 1 : ℝ) ^ (m - j) * ((N : ℝ) ^ m * ‖α m‖) := by
          rw [show (N : ℝ) ^ m = (N : ℝ) ^ j * (N : ℝ) ^ (m - j) by
            rw [← pow_add, Nat.add_sub_cancel' hjm]]; ring
      _ ≤ (s + 1 : ℝ) ^ s * smoothnessNorm s N (binomPoly s α) :=
          mul_le_mul hpow_le hαm (by positivity) (by positivity)
  calc (N : ℝ) ^ j * ‖∑ m ∈ Finset.Icc j s, Ring.choose h (m - j) • α m‖
    _ ≤ (N : ℝ) ^ j * ∑ m ∈ Finset.Icc j s, ‖Ring.choose h (m - j) • α m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ m ∈ Finset.Icc j s, (N : ℝ) ^ j * ‖Ring.choose h (m - j) • α m‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ Finset.Icc j s, ((s + 1 : ℝ) ^ s * smoothnessNorm s N (binomPoly s α)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc j s).card : ℝ) * ((s + 1 : ℝ) ^ s * smoothnessNorm s N (binomPoly s α)) := by
        simp
    _ ≤ (s + 1 : ℝ) * ((s + 1 : ℝ) ^ s * smoothnessNorm s N (binomPoly s α)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Finset.Icc j s).card ≤ s + 1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
    _ = (s + 1 : ℝ) ^ (s + 1) * smoothnessNorm s N (binomPoly s α) := by rw [pow_succ']; ring

/-! ### Section 3: Van der Corput Differencing Inequality -/

private lemma norm_sum_Icc_shift_sub_le {N m : ℕ} (hN : 1 ≤ N) {c : ℤ → ℂ}
    (hc : ∀ k : ℤ, ‖c k‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 N, c ((n : ℤ) + (m : ℤ)) - ∑ n ∈ Finset.Icc 1 N, c (n : ℤ)‖ ≤
      2 * (m : ℝ) := by
  have hre : ∑ n ∈ Finset.Icc 1 N, c ((n : ℤ) + (m : ℤ)) =
      ∑ k ∈ Finset.Icc (1 + m) (N + m), c (k : ℤ) := by
    refine Finset.sum_nbij (· + m) (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun k hk ↦ ⟨k - m, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp only; omega⟩)
      (fun n _ ↦ by push_cast; rfl)
  rw [hre]
  have hdiff : ∑ k ∈ Finset.Icc (1 + m) (N + m), c (k : ℤ) - ∑ n ∈ Finset.Icc 1 N, c (n : ℤ) =
      ∑ k ∈ Finset.Icc (N + 1) (N + m), c (k : ℤ) - ∑ n ∈ Finset.Icc 1 m, c (n : ℤ) := by
    have h1 : Finset.Icc 1 (N + m) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h2 : Finset.Icc 1 (N + m) = Finset.Icc 1 m ∪ Finset.Icc (1 + m) (N + m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + m)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc 1 m) (Finset.Icc (1 + m) (N + m)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hs1 : ∑ k ∈ Finset.Icc 1 (N + m), c (k : ℤ) =
        ∑ n ∈ Finset.Icc 1 N, c (n : ℤ) + ∑ k ∈ Finset.Icc (N + 1) (N + m), c (k : ℤ) := by
      rw [h1, Finset.sum_union hd1]
    have hs2 : ∑ k ∈ Finset.Icc 1 (N + m), c (k : ℤ) =
        ∑ n ∈ Finset.Icc 1 m, c (n : ℤ) + ∑ k ∈ Finset.Icc (1 + m) (N + m), c (k : ℤ) := by
      rw [h2, Finset.sum_union hd2]
    linear_combination hs1 - hs2
  rw [hdiff]
  have hcard1 : (Finset.Icc (N + 1) (N + m)).card = m := by rw [Nat.card_Icc]; omega
  have hcard2 : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
  have hb1 : ‖∑ k ∈ Finset.Icc (N + 1) (N + m), c (k : ℤ)‖ ≤ (m : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hc _).trans (by simp [hcard1]))
  have hb2 : ‖∑ n ∈ Finset.Icc 1 m, c (n : ℤ)‖ ≤ (m : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hc _).trans (by simp [hcard2]))
  linarith [norm_sub_le (∑ k ∈ Finset.Icc (N + 1) (N + m), c (k : ℤ))
    (∑ n ∈ Finset.Icc 1 m, c (n : ℤ))]

/-- Van der Corput differencing inequality for bounded sequences on $[1, N]$. -/
theorem van_der_corput_avg {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ 1) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2 ≤
      6 * ((H : ℝ) / (N : ℝ)) + 1 / (H : ℝ) +
        (2 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h : ℤ)) * star (a (n : ℤ))‖ := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hH_pos : (0 : ℝ) < H := by positivity
  have hH_ne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (n : ℤ)
  set T : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
    ((H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a ((n : ℤ) + (h : ℤ)))
  have hST : ‖S - T‖ ≤ 2 * (H : ℝ) / (N : ℝ) := by
    have hrewrite : S - T = (N : ℂ)⁻¹ * (H : ℂ)⁻¹ *
        ∑ h ∈ Finset.Icc 1 H,
          (∑ n ∈ Finset.Icc 1 N, a (n : ℤ) - ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h : ℤ))) := by
      dsimp only [S, T]
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
      congr 1
      have hinner (n : ℕ) : a (n : ℤ) - (H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a ((n : ℤ) + (h : ℤ)) =
          (H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, (a (n : ℤ) - a ((n : ℤ) + (h : ℤ))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hH_ne]
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_sub_distrib _ _
    rw [hrewrite, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast,
      Complex.norm_natCast]
    have hsum_le : ‖∑ h ∈ Finset.Icc 1 H,
        (∑ n ∈ Finset.Icc 1 N, a (n : ℤ) - ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h : ℤ)))‖ ≤
        (H : ℝ) * (2 * (H : ℝ)) := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * (H : ℝ)) fun h hh ↦ ?_).trans
          (by simp [Nat.card_Icc]))
      rw [norm_sub_rev]
      exact (norm_sum_Icc_shift_sub_le hN ha).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2) zero_le_two)
    calc (N : ℝ)⁻¹ * (H : ℝ)⁻¹ * ‖_‖
      _ ≤ (N : ℝ)⁻¹ * (H : ℝ)⁻¹ * ((H : ℝ) * (2 * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (H : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne', hH_pos.ne']
  have hS_le1 : ‖S‖ ≤ 1 := by
    dsimp only [S]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ ↦ ha _)) (by positivity)).trans ?_
    simp [Nat.card_Icc, inv_mul_cancel₀ hN_pos.ne']
  have hT_le1 : ‖T‖ ≤ 1 := by
    dsimp only [T]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hinner (n : ℕ) : ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a ((n : ℤ) + (h : ℤ))‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ ha _)) (by positivity)).trans ?_
      simp [Nat.card_Icc, inv_mul_cancel₀ hH_pos.ne']
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ ↦ hinner n)) (by positivity)).trans ?_
    simp [Nat.card_Icc, inv_mul_cancel₀ hN_pos.ne']
  have hS2_le : ‖S‖ ^ 2 ≤ ‖T‖ ^ 2 + 4 * (H : ℝ) / (N : ℝ) := by
    rcases le_or_gt ‖S‖ ‖T‖ with hle | hlt
    · have hsq : ‖S‖ ^ 2 ≤ ‖T‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hnn : 0 ≤ 4 * (H : ℝ) / (N : ℝ) := by positivity
      linarith
    · have htri : ‖S‖ - ‖T‖ ≤ ‖S - T‖ := norm_sub_norm_le S T
      have hdiff_le : ‖S‖ - ‖T‖ ≤ 2 * (H : ℝ) / (N : ℝ) := htri.trans hST
      have hsum_le : ‖S‖ + ‖T‖ ≤ 2 := by linarith
      have hmul : (‖S‖ + ‖T‖) * (‖S‖ - ‖T‖) ≤ 2 * (2 * (H : ℝ) / (N : ℝ)) :=
        mul_le_mul hsum_le hdiff_le (by linarith) (by positivity)
      have h4 : 2 * (2 * (H : ℝ) / (N : ℝ)) = 4 * (H : ℝ) / (N : ℝ) := by ring
      nlinarith
  let b (n : ℕ) : ℂ := (H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a ((n : ℤ) + (h : ℤ))
  have hCS : ‖T‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    have h1 : ‖T‖ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ := by
      dsimp only [T, b]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have h2 : (∑ n ∈ Finset.Icc 1 N, ‖b n‖) ^ 2 ≤
        (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖b n‖)
      simpa [Nat.card_Icc] using hcs
    calc ‖T‖ ^ 2 ≤ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (N : ℝ)⁻¹ ^ 2 * (∑ n ∈ Finset.Icc 1 N, ‖b n‖) ^ 2 := mul_pow _ _ 2
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by field_simp [hN_pos.ne']
  have hexpand : (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 : ℝ) : ℂ) =
      (H : ℂ)⁻¹ ^ 2 * ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ)))) := by
    have hb_sq (n : ℕ) : (‖b n‖ ^ 2 : ℂ) =
        (H : ℂ)⁻¹ ^ 2 * ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
          a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))) := by
      rw [← Complex.mul_conj', sq]
      dsimp only [b]
      rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum, mul_mul_mul_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [Finset.mul_sum]; rfl
    push_cast
    simp_rw [hb_sq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm : ∑ h₁ ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 H,
        a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))) =
        ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 N,
          a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.mul_sum]
  let g (d : ℕ) : ℝ :=
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (d : ℤ)) * star (a (n : ℤ))‖
  have hprod_le1 (x y : ℤ) : ‖a x * star (a y)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_left (ha y) (norm_nonneg _)).trans (by simpa using ha x)
  have hshift_prod (m d : ℕ) (hm : m ≤ H) :
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          a ((n : ℤ) + (m : ℤ) + (d : ℤ)) * star (a ((n : ℤ) + (m : ℤ))) -
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          a ((n : ℤ) + (d : ℤ)) * star (a (n : ℤ))‖ ≤ 2 * (H : ℝ) / (N : ℝ) := by
    let c (k : ℤ) : ℂ := a (k + (d : ℤ)) * star (a k)
    have hc (k : ℤ) : ‖c k‖ ≤ 1 := hprod_le1 _ _
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have hle := norm_sum_Icc_shift_sub_le (m := m) hN hc
    have hmH : (m : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hm
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, c ((n : ℤ) + (m : ℤ)) -
            ∑ n ∈ Finset.Icc 1 N, c (n : ℤ)‖
      _ ≤ (N : ℝ)⁻¹ * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (N : ℝ)⁻¹ * (2 * (H : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (H : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
  have hpair (h₁ h₂ : ℕ) (hh₁ : h₁ ∈ Finset.Icc 1 H) (hh₂ : h₂ ∈ Finset.Icc 1 H) :
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ)))‖ ≤
        (if h₁ = h₂ then 1 else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs + 2 * (H : ℝ) / (N : ℝ)) := by
    by_cases heq : h₁ = h₂
    · simp only [heq, ↓reduceIte]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ hprod_le1 _ _)) (by positivity)).trans ?_
      simp [Nat.card_Icc, inv_mul_cancel₀ hN_pos.ne']
    · simp only [heq, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hd : ((h₁ : ℤ) - (h₂ : ℤ)).natAbs = h₂ - h₁ := by omega
        rw [hd]
        have hconj : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ)))‖ =
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              a ((n : ℤ) + (h₁ : ℤ) + ((h₂ - h₁ : ℕ) : ℤ)) * star (a ((n : ℤ) + (h₁ : ℤ)))‖ := by
          rw [← norm_star, Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
          congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_mul, Complex.conj_conj, mul_comm]
          have h2eq : (h₁ : ℤ) + ((h₂ - h₁ : ℕ) : ℤ) = (h₂ : ℤ) := by omega
          rw [add_assoc, h2eq]
        rw [hconj]
        have hsp := hshift_prod h₁ (h₂ - h₁) (Finset.mem_Icc.mp hh₁).2
        linarith [norm_sub_norm_le
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            a ((n : ℤ) + (h₁ : ℤ) + ((h₂ - h₁ : ℕ) : ℤ)) * star (a ((n : ℤ) + (h₁ : ℤ))))
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            a ((n : ℤ) + ((h₂ - h₁ : ℕ) : ℤ)) * star (a (n : ℤ)))]
      · have hd : ((h₁ : ℤ) - (h₂ : ℤ)).natAbs = h₁ - h₂ := by omega
        rw [hd]
        have hrew : ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))) =
            ∑ n ∈ Finset.Icc 1 N,
              a ((n : ℤ) + (h₂ : ℤ) + ((h₁ - h₂ : ℕ) : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))) :=
          Finset.sum_congr rfl fun n _ ↦ by
            have h1eq : (h₂ : ℤ) + ((h₁ - h₂ : ℕ) : ℤ) = (h₁ : ℤ) := by omega
            rw [add_assoc, h1eq]
        rw [hrew]
        have hsp := hshift_prod h₂ (h₁ - h₂) (Finset.mem_Icc.mp hh₂).2
        linarith [norm_sub_norm_le
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            a ((n : ℤ) + (h₂ : ℤ) + ((h₁ - h₂ : ℕ) : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))))
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            a ((n : ℤ) + ((h₁ - h₂ : ℕ) : ℤ)) * star (a (n : ℤ)))]
  have hT2 : ‖T‖ ^ 2 ≤ 1 / (H : ℝ) + 2 * (H : ℝ) / (N : ℝ) +
      (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 H, g d := by
    have hnorm_exp : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 =
        ‖(((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine hCS.trans ?_
    rw [hnorm_exp, hexpand, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hsum_pair :
        ‖∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            a ((n : ℤ) + (h₁ : ℤ)) * star (a ((n : ℤ) + (h₂ : ℤ))))‖ ≤
        (H : ℝ) + (H : ℝ) ^ 2 * (2 * (H : ℝ) / (N : ℝ)) +
          2 * (H : ℝ) * ∑ d ∈ Finset.Icc 1 H, g d := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun h₁ hh₁ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ hh₂ ↦ hpair h₁ h₂ hh₁ hh₂)).trans ?_)
      have hsplit : ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
          (if h₁ = h₂ then (1 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs + 2 * (H : ℝ) / (N : ℝ)) ≤
          (H : ℝ) + (H : ℝ) ^ 2 * (2 * (H : ℝ) / (N : ℝ)) +
            ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
              (if h₁ = h₂ then (0 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs) := by
        have hpoint (h₁ h₂ : ℕ) :
            (if h₁ = h₂ then (1 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs + 2 * (H : ℝ) / (N : ℝ)) ≤
            (if h₁ = h₂ then (1 : ℝ) else 0) + (2 * (H : ℝ) / (N : ℝ)) +
              (if h₁ = h₂ then (0 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs) := by
          split_ifs <;> linarith [show (0 : ℝ) ≤ 2 * (H : ℝ) / (N : ℝ) by positivity]
        refine (Finset.sum_le_sum fun h₁ _ ↦ Finset.sum_le_sum fun h₂ _ ↦ hpoint h₁ h₂).trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
        have hdiag : ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
            (if h₁ = h₂ then (1 : ℝ) else 0) = (H : ℝ) := by
          calc ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, (if h₁ = h₂ then (1 : ℝ) else 0)
            _ = ∑ h₁ ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_congr rfl fun h₁ hh₁ ↦ by simp [hh₁]
            _ = (H : ℝ) := by simp [Nat.card_Icc]
        rw [hdiag]; linarith
      refine hsplit.trans ?_
      have hcount : ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
          (if h₁ = h₂ then (0 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs) ≤
          2 * (H : ℝ) * ∑ d ∈ Finset.Icc 1 H, g d := by
        have h1 (h₁ : ℕ) (hh₁ : h₁ ∈ Finset.Icc 1 H) :
            ∑ h₂ ∈ Finset.Icc 1 H, (if h₁ = h₂ then (0 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs) ≤
            2 * ∑ d ∈ Finset.Icc 1 H, g d := by
          have hle : ∑ h₂ ∈ Finset.Icc 1 H,
              (if h₁ = h₂ then (0 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs) =
              ∑ h₂ ∈ (Finset.Icc 1 H).filter (· < h₁), g (h₁ - h₂) +
              ∑ h₂ ∈ (Finset.Icc 1 H).filter (h₁ < ·), g (h₂ - h₁) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 H) (p := (· < h₁))]
            congr 1
            · refine Finset.sum_congr rfl fun h₂ hh₂ ↦ ?_
              have hlt := (Finset.mem_filter.mp hh₂).2
              rw [ite_eq_right_iff.mpr (fun heq ↦ by omega),
                show ((h₁ : ℤ) - (h₂ : ℤ)).natAbs = h₁ - h₂ by omega]
            · rw [← Finset.sum_filter_add_sum_filter_not (p := (h₁ < ·))]
              have hzero : ∑ h₂ ∈ ((Finset.Icc 1 H).filter (¬ · < h₁)).filter (¬ h₁ < ·),
                  (if h₁ = h₂ then (0 : ℝ) else g ((h₁ : ℤ) - (h₂ : ℤ)).natAbs) = 0 :=
                Finset.sum_eq_zero fun h₂ hh₂ ↦ by
                  simp only [Finset.mem_filter] at hh₂
                  exact ite_eq_left_iff.mpr fun hne ↦ by omega
              rw [hzero, add_zero]
              have hfilt : ((Finset.Icc 1 H).filter (¬ · < h₁)).filter (h₁ < ·) =
                  (Finset.Icc 1 H).filter (h₁ < ·) := by
                ext x; simp only [Finset.mem_filter]; constructor
                · rintro ⟨⟨hx, _⟩, hgt⟩; exact ⟨hx, hgt⟩
                · rintro ⟨hx, hgt⟩; exact ⟨⟨hx, by omega⟩, hgt⟩
              rw [hfilt]; refine Finset.sum_congr rfl fun h₂ hh₂ ↦ ?_
              have hgt := (Finset.mem_filter.mp hh₂).2
              rw [ite_eq_right_iff.mpr (fun heq ↦ by omega),
                show ((h₁ : ℤ) - (h₂ : ℤ)).natAbs = h₂ - h₁ by omega]
          rw [hle]
          have hb1 : ∑ h₂ ∈ (Finset.Icc 1 H).filter (· < h₁), g (h₁ - h₂) ≤
              ∑ d ∈ Finset.Icc 1 H, g d := by
            have hinj : Set.InjOn (fun h₂ ↦ h₁ - h₂)
                ((Finset.Icc 1 H).filter (· < h₁) : Set ℕ) := fun x hx y hy hxy ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
              dsimp only at hxy; omega
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ norm_nonneg _
            obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp hd
            simp only [Finset.mem_filter, Finset.mem_Icc] at hh₂ hh₁ ⊢; omega
          have hb2 : ∑ h₂ ∈ (Finset.Icc 1 H).filter (h₁ < ·), g (h₂ - h₁) ≤
              ∑ d ∈ Finset.Icc 1 H, g d := by
            have hinj : Set.InjOn (fun h₂ ↦ h₂ - h₁)
                ((Finset.Icc 1 H).filter (h₁ < ·) : Set ℕ) := fun x hx y hy hxy ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
              dsimp only at hxy; omega
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ norm_nonneg _
            obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp hd
            simp only [Finset.mem_filter, Finset.mem_Icc] at hh₂ hh₁ ⊢; omega
          linarith
        calc ∑ h₁ ∈ Finset.Icc 1 H, _
          _ ≤ ∑ _ ∈ Finset.Icc 1 H, (2 * ∑ d ∈ Finset.Icc 1 H, g d) := Finset.sum_le_sum h1
          _ = 2 * (H : ℝ) * ∑ d ∈ Finset.Icc 1 H, g d := by simp [Nat.card_Icc]; ring
      linarith
    calc (H : ℝ)⁻¹ ^ 2 * ‖_‖
      _ ≤ (H : ℝ)⁻¹ ^ 2 * ((H : ℝ) + (H : ℝ) ^ 2 * (2 * (H : ℝ) / (N : ℝ)) +
            2 * (H : ℝ) * ∑ d ∈ Finset.Icc 1 H, g d) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = 1 / (H : ℝ) + 2 * (H : ℝ) / (N : ℝ) +
            (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 H, g d := by
          field_simp [hH_pos.ne']
  have hdiv : 6 * ((H : ℝ) / (N : ℝ)) = 4 * (H : ℝ) / (N : ℝ) + 2 * (H : ℝ) / (N : ℝ) := by ring
  linarith [hS2_le, hT2, hdiv]

/-! ### Section 4: Vinogradov Linear Recurrence Lemma -/

private lemma card_range_coprime_close_le {q : ℕ} (hq : 1 ≤ q) {m : ℤ}
    (hcop : Nat.Coprime m.natAbs q) (c' : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (((Finset.range q).filter fun j : ℕ ↦
        ‖(((c' + ((j : ℕ) : ℝ) * (m : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤ R).card : ℝ) ≤
      2 * R * (q : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set A : ℤ := ⌈(q : ℝ) * (-c' - R)⌉
  set B : ℤ := ⌊(q : ℝ) * (-c' + R)⌋
  let S := (Finset.range q).filter fun j : ℕ ↦
    ‖(((c' + ((j : ℕ) : ℝ) * (m : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤ R
  let φ : ℕ → ℤ := fun j ↦
    ((j : ℤ) * m) - round (c' + (j : ℝ) * (m : ℝ) / (q : ℝ)) * (q : ℤ)
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hφ
    have hj₁q : j₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have hj₂q : j₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    have hdvd : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * m := by
      refine ⟨round (c' + (j₁ : ℝ) * (m : ℝ) / (q : ℝ)) -
          round (c' + (j₂ : ℝ) * (m : ℝ) / (q : ℝ)), ?_⟩
      dsimp only [φ] at hφ; linarith
    have hcop_int : IsCoprime (q : ℤ) m := by
      have : IsCoprime (q : ℤ) (m.natAbs : ℤ) := hcop.symm.isCoprime
      rcases Int.natAbs_eq m with hm | hm
      · rwa [← hm] at this
      · rw [show m = -(m.natAbs : ℤ) by omega]; exact this.neg_right
    have hdvd' : (q : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      hcop_int.dvd_of_dvd_mul_right hdvd
    obtain ⟨k, hk⟩ := hdvd'
    have hlt : |(j₁ : ℤ) - (j₂ : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      have hmul : (q : ℤ) ≤ |(q : ℤ) * k| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < q)]
        exact le_mul_of_one_le_right (by omega) hk1
      rw [← hk] at hmul; omega
    rw [hk0, mul_zero] at hk; omega
  have hmaps : ∀ j ∈ S, φ j ∈ Finset.Icc A B := by
    intro j hj
    have hclose : ‖(((c' + (j : ℝ) * (m : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤ R :=
      (Finset.mem_filter.mp hj).2
    rw [AddCircle.norm_eq] at hclose
    simp only [inv_one, one_mul, mul_one] at hclose
    have habs : |(φ j : ℝ) + (q : ℝ) * c'| ≤ (q : ℝ) * R := by
      have heq : (φ j : ℝ) + (q : ℝ) * c' =
          (q : ℝ) * (c' + (j : ℝ) * (m : ℝ) / (q : ℝ) -
            (round (c' + (j : ℝ) * (m : ℝ) / (q : ℝ)) : ℝ)) := by
        dsimp only [φ]; push_cast; field_simp [hq_pos.ne']; ring
      rw [heq, abs_mul, abs_of_pos hq_pos]
      exact mul_le_mul_of_nonneg_left hclose hq_pos.le
    rw [abs_le] at habs
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hcard_le : S.card ≤ (Finset.Icc A B).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  rcases le_or_gt A B with hAB | hBA
  · have hcard_Icc : ((Finset.Icc A B).card : ℝ) = (B : ℝ) - (A : ℝ) + 1 := by
      rw [Int.card_Icc]; have : (0 : ℤ) ≤ B + 1 - A := by omega
      have hcast : ((B + 1 - A).toNat : ℤ) = B + 1 - A := Int.toNat_of_nonneg this
      have hr : (((B + 1 - A).toNat : ℕ) : ℝ) = ((B + 1 - A : ℤ) : ℝ) := by exact_mod_cast hcast
      push_cast at hr; linarith
    have hA_ge : (q : ℝ) * (-c' - R) ≤ (A : ℝ) := Int.le_ceil _
    have hB_le : (B : ℝ) ≤ (q : ℝ) * (-c' + R) := Int.floor_le _
    calc (S.card : ℝ) ≤ ((Finset.Icc A B).card : ℝ) := Nat.cast_le.mpr hcard_le
      _ = (B : ℝ) - (A : ℝ) + 1 := hcard_Icc
      _ ≤ 2 * R * (q : ℝ) + 1 := by linarith
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (not_le.mpr hBA)
    rw [hemp, Finset.card_empty] at hcard_le
    have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero hcard_le
    rw [hS0, Nat.cast_zero]; positivity

/-- **Vinogradov Linear Recurrence Lemma** (Green–Tao Lemma 3.2): if
$\|h\beta + c\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon$ on a subset $S \subseteq [1, N]$ of
density $\ge \eta$, with $\eta N \ge 32$ and $\varepsilon \le \eta / 64$, then there exists
$1 \le q \le 4 / \eta$ with $\|q\beta\|_{\mathbb{R}/\mathbb{Z}} \le 32 \varepsilon / (\eta N)$. -/
theorem vinogradov_linear_recurrence {N : ℕ} {η ε : ℝ} {β c : ℝ} {S : Finset ℕ}
    (hN : 1 ≤ N) (hη : 0 < η) (hε : 0 < ε) (hηN : 32 ≤ η * (N : ℝ)) (hεη : ε ≤ η / 64)
    (hS_sub : S ⊆ Finset.Icc 1 N) (hS_card : η * (N : ℝ) ≤ (S.card : ℝ))
    (hclose : ∀ h ∈ S, ‖(((h : ℝ) * β + c : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4 / η ∧
      ‖(((q : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤ 32 * ε / (η * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hη_le1 : η ≤ 1 := by
    have hcard_le : (S.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hS_sub
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : S.card ≤ N)
    nlinarith
  set P : ℕ := ⌊η * (N : ℝ) / (16 * ε)⌋₊
  have hratio_ge : 4 * (N : ℝ) ≤ η * (N : ℝ) / (16 * ε) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * ε)]
    nlinarith
  have hP_ge2 : 2 ≤ P := Nat.le_floor (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_ge_half : η * (N : ℝ) / (32 * ε) ≤ (P : ℝ) := by
    have hlt := Nat.lt_floor_add_one (η * (N : ℝ) / (16 * ε))
    have hge2 : (2 : ℝ) ≤ η * (N : ℝ) / (16 * ε) := by
      linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have h1 : (η * (N : ℝ) / (16 * ε)) / 2 ≤ (P : ℝ) := by linarith
    have h2 : (η * (N : ℝ) / (16 * ε)) / 2 = η * (N : ℝ) / (32 * ε) := by ring
    linarith
  have hP_le : (P : ℝ) ≤ η * (N : ℝ) / (16 * ε) := Nat.floor_le (by positivity)
  have hinvP_le : 1 / (P : ℝ) ≤ 32 * ε / (η * (N : ℝ)) := by
    rw [div_le_div_iff₀ hP_pos (by positivity : (0 : ℝ) < η * (N : ℝ))]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ε)).mp hP_ge_half
    linarith
  have hinvP_le_halfN : 1 / (P : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
    refine hinvP_le.trans ?_
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < η * (N : ℝ)) (by positivity)]
    nlinarith
  obtain ⟨q₀, hq₀1, hq₀P, hq₀_approx⟩ := dirichlet_approx β (by omega : 1 ≤ P)
  set m₀ : ℤ := round ((q₀ : ℝ) * β)
  set g : ℕ := Nat.gcd m₀.natAbs q₀
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 ↦ by
    have := Nat.gcd_eq_zero_iff.mp h0; omega)
  set q : ℕ := q₀ / g
  set m : ℤ := m₀ / (g : ℤ)
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.gcd_le_right _ (by omega)) (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqP : q ≤ P := (Nat.div_le_self q₀ g).trans hq₀P
  have hcop : Nat.Coprime m.natAbs q := by
    have hm_abs : m.natAbs = m₀.natAbs / g := by
      dsimp only [m]
      rw [Int.natAbs_ediv_of_dvd (by
        have hd : g ∣ m₀.natAbs := Nat.gcd_dvd_left _ _
        exact Int.natCast_dvd.mpr hd), Int.natAbs_natCast]
    rw [hm_abs]
    exact Nat.coprime_div_gcd_div_gcd (by omega)
  have hg_mul_q : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m₀.natAbs q₀)
  have hg_mul_m : (g : ℝ) * (m : ℝ) = (m₀ : ℝ) := by
    have hd : (g : ℤ) ∣ m₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left m₀.natAbs q₀)
    exact_mod_cast Int.mul_ediv_cancel' hd
  set θ : ℝ := (q : ℝ) * β - (m : ℝ)
  have hθ_le : |θ| ≤ 1 / (P : ℝ) := by
    rw [AddCircle.norm_eq] at hq₀_approx
    simp only [inv_one, one_mul, mul_one] at hq₀_approx
    have hmul : (g : ℝ) * θ = (q₀ : ℝ) * β - (m₀ : ℝ) := by
      dsimp only [θ]; rw [mul_sub, ← mul_assoc, hg_mul_q, hg_mul_m]
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    have h1 : (g : ℝ) * |θ| ≤ 1 / (P : ℝ) := by
      rwa [← abs_of_pos (by positivity : (0 : ℝ) < (g : ℝ)), ← abs_mul, hmul]
    nlinarith [abs_nonneg θ]
  have hq_norm : ‖(((q : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1 / (P : ℝ) := by
    have hmk : (((q : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) = (θ : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      exact ⟨m, by dsimp only [θ]; simp [zsmul_eq_mul]⟩
    rw [hmk]
    have hle : ‖(θ : AddCircle (1 : ℝ))‖ ≤ |θ| := by
      rw [AddCircle.norm_eq]; simp only [inv_one, one_mul, mul_one]; simpa using round_le θ 0
    exact hle.trans hθ_le
  have hblock (a : ℕ) :
      ((S.filter fun h ↦ a ≤ h ∧ h < a + q).card : ℝ) ≤ 2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1 := by
    let T := (Finset.range q).filter fun j : ℕ ↦
      ‖((((a : ℝ) * β + c + (j : ℝ) * (m : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        ε + 1 / (P : ℝ)
    have hcard_le : (S.filter fun h ↦ a ≤ h ∧ h < a + q).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun h ↦ h - a) (fun h hh ↦ ?_)
        (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter] at hh
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hclose_h := hclose h hh.1
        set j : ℕ := h - a
        have hj_lt : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : j ≤ q)
        have hdecomp : ((h : ℝ) * β + c) - ((a : ℝ) * β + c + (j : ℝ) * (m : ℝ) / (q : ℝ)) =
            (j : ℝ) * θ / (q : ℝ) := by
          have hha : (h : ℝ) = (a : ℝ) + (j : ℝ) := by exact_mod_cast (by omega : h = a + j)
          rw [hha]; dsimp only [θ]; field_simp [hq_pos.ne']; ring
        have hmk_sub :
            ((((a : ℝ) * β + c + (j : ℝ) * (m : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
            ((((h : ℝ) * β + c : ℝ) : AddCircle (1 : ℝ))) -
              ((((j : ℝ) * θ / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
          rw [← QuotientAddGroup.mk_sub]; congr 1; linarith
        rw [hmk_sub]
        have herr : ‖((((j : ℝ) * θ / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤ 1 / (P : ℝ) := by
          have hle1 : ‖((((j : ℝ) * θ / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤
              |(j : ℝ) * θ / (q : ℝ)| := by
            rw [AddCircle.norm_eq]; simp only [inv_one, one_mul, mul_one]; simpa using round_le _ 0
          refine hle1.trans ?_
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hq_pos]
          rw [div_le_iff₀ hq_pos]
          calc (j : ℝ) * |θ| ≤ (q : ℝ) * |θ| :=
                mul_le_mul_of_nonneg_right hj_lt (abs_nonneg θ)
            _ ≤ (q : ℝ) * (1 / (P : ℝ)) := mul_le_mul_of_nonneg_left hθ_le hq_pos.le
            _ = 1 / (P : ℝ) * (q : ℝ) := mul_comm _ _
        exact (norm_sub_le _ _).trans (add_le_add hclose_h herr)
      · simp only [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
        dsimp only at heq; omega
    exact (Nat.cast_le.mpr hcard_le).trans
      (card_range_coprime_close_le hq1 hcop ((a : ℝ) * β + c) (by positivity))
  by_cases hqN : N < q
  · exfalso
    have hcov : S = S.filter (fun h ↦ 1 ≤ h ∧ h < 1 + q) := by
      ext h; simp only [Finset.mem_filter]
      exact ⟨fun hh ↦ ⟨hh, by have := Finset.mem_Icc.mp (hS_sub hh); omega⟩, fun h ↦ h.1⟩
    have hSb : (S.card : ℝ) ≤ 2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1 := by
      rw [hcov]; exact hblock 1
    have hq_le_P : (q : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hqP
    have hterm1 : 2 * ε * (q : ℝ) ≤ η * (N : ℝ) / 8 := by
      calc 2 * ε * (q : ℝ) ≤ 2 * ε * (P : ℝ) := mul_le_mul_of_nonneg_left hq_le_P (by positivity)
        _ ≤ 2 * ε * (η * (N : ℝ) / (16 * ε)) := mul_le_mul_of_nonneg_left hP_le (by positivity)
        _ = η * (N : ℝ) / 8 := by field_simp [hε.ne']; ring
    have hterm2 : 2 * (1 / (P : ℝ)) * (q : ℝ) ≤ 2 := by
      calc 2 * (1 / (P : ℝ)) * (q : ℝ) ≤ 2 * (1 / (P : ℝ)) * (P : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le_P (by positivity)
        _ = 2 := by field_simp [hP_pos.ne']
    linarith
  · push Not at hqN
    set K : ℕ := N / q + 1
    have hcov : S ⊆ (Finset.range K).biUnion fun b ↦
        S.filter fun h ↦ 1 + b * q ≤ h ∧ h < 1 + b * q + q := by
      intro h hh
      have hhIcc := Finset.mem_Icc.mp (hS_sub hh)
      rw [Finset.mem_biUnion]
      refine ⟨(h - 1) / q, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hh, ?_, ?_⟩⟩
      · have h1 : (h - 1) / q ≤ N / q := Nat.div_le_div_right (by omega)
        dsimp only [K]; omega
      · have := Nat.div_mul_le_self (h - 1) q; omega
      · have hdm := Nat.div_add_mod (h - 1) q
        have hlt := Nat.mod_lt (h - 1) (by omega : 0 < q)
        rw [mul_comm] at hdm; omega
    have hScard_le : (S.card : ℝ) ≤ (K : ℝ) * (2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1) := by
      have h1 : S.card ≤ ∑ b ∈ Finset.range K,
          (S.filter fun h ↦ 1 + b * q ≤ h ∧ h < 1 + b * q + q).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      calc (S.card : ℝ) ≤ ∑ b ∈ Finset.range K,
            ((S.filter fun h ↦ 1 + b * q ≤ h ∧ h < 1 + b * q + q).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _ ∈ Finset.range K, (2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1) :=
            Finset.sum_le_sum fun b _ ↦ hblock (1 + b * q)
        _ = (K : ℝ) * (2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1) := by simp; ring
    have hK_le : (K : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) := by
      have h1 : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        exact_mod_cast Nat.div_mul_le_self N q
      have h2 : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (Nat.cast_le.mpr hqN)
      have h2N : 2 * (N : ℝ) / (q : ℝ) = (N : ℝ) / (q : ℝ) + (N : ℝ) / (q : ℝ) := by ring
      dsimp only [K]; push_cast; linarith
    have hmain : (S.card : ℝ) ≤
        4 * ε * (N : ℝ) + 4 * (N : ℝ) * (1 / (P : ℝ)) + 2 * (N : ℝ) / (q : ℝ) := by
      calc (S.card : ℝ) ≤ (K : ℝ) * (2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1) := hScard_le
        _ ≤ (2 * (N : ℝ) / (q : ℝ)) * (2 * (ε + 1 / (P : ℝ)) * (q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 4 * ε * (N : ℝ) + 4 * (N : ℝ) * (1 / (P : ℝ)) + 2 * (N : ℝ) / (q : ℝ) := by
            field_simp [hq_pos.ne']; ring
    have h4eps : 4 * ε * (N : ℝ) ≤ η * (N : ℝ) / 16 := by nlinarith
    have h4invP : 4 * (N : ℝ) * (1 / (P : ℝ)) ≤ 2 := by
      calc 4 * (N : ℝ) * (1 / (P : ℝ)) ≤ 4 * (N : ℝ) * (1 / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hinvP_le_halfN (by positivity)
        _ = 2 := by field_simp [hN_pos.ne']; ring
    have hq_bound : (q : ℝ) ≤ 4 / η := by
      have h78 : (7 / 8) * (η * (N : ℝ)) ≤ 2 * (N : ℝ) / (q : ℝ) := by linarith
      rw [le_div_iff₀ hη]
      have hmul := (le_div_iff₀ hq_pos).mp h78
      nlinarith
    exact ⟨q, hq1, hq_bound, hq_norm.trans hinvP_le⟩

end AddCircle
