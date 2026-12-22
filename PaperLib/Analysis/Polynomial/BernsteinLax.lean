module

public import PaperLib.Analysis.Polynomial.Norm
public import TauCeti.Algebra.Polynomial.ConjReciprocal

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugate-Reciprocal Reflection, Bernstein–Walsh Growth, and Bernstein–Lax–Malik Bounds

This module develops the degree-$n$ conjugate-reciprocal reflection $P^{*,n}$ on $\mathbb{C}[X]$
and the unit-circle extremal inequalities of Bernstein, Walsh, Lax, Malik, Visser–Jain, and
Ankeny–Rivlin, together with sharpness on $X^n + 1$.

## Main declarations

- `Polynomial.conjReverse`, `Polynomial.coeff_conjReverse`, `Polynomial.conjReverse_conjReverse`,
  `Polynomial.eval_conjReverse_of_ne_zero`, `Polynomial.conjReverse_mul`,
  `Polynomial.circleSupNorm_conjReverse`,
  `Polynomial.norm_eval_derivative_conjReverse_of_norm_eq_one`,
  `Polynomial.mul_norm_eval_derivative_le_conjReverse`,
  `Polynomial.norm_eval_le_norm_eval_conjReverse`.
- `Polynomial.norm_eval_le_max_one_norm_pow_mul_circleSupNorm`,
  `Polynomial.norm_eval_derivative_add_conjReverse_le`, `Polynomial.circleSupNorm_derivative_le`,
  `Polynomial.circleSupNorm_derivative_eq_iff`,
  `Polynomial.circleSupNorm_derivative_le_of_eval_ne_zero_lt`,
  `Polynomial.circleSupNorm_derivative_le_half_of_eval_ne_zero_ball`,
  `Polynomial.norm_eval_add_norm_eval_conjReverse_le`, `Polynomial.norm_eval_le_ankeny_rivlin`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

private lemma natDegree_le_of_forall_coeff_gt_eq_zero {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (h : ∀ k > n, p.coeff k = 0) : p.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr h

private lemma sum_range_succ_coeff_mul_pow {p : ℂ[X]} {n : ℕ} (h : ∀ k > n, p.coeff k = 0)
    (z : ℂ) : p.eval z = ∑ k ∈ Finset.range (n + 1), p.coeff k * z ^ k := by
  rw [eval_eq_sum]; refine sum_eq_of_subset _ (fun _ ↦ by simp) fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff]; by_contra! hgt; exact mem_support_iff.mp hk (h k hgt)

private lemma pow_sub_eq_pow_mul_inv_pow {z : ℂ} (hz : z ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    z ^ (n - k) = z ^ n * z⁻¹ ^ k := by
  rw [inv_pow]
  exact (mul_inv_cancel_right₀ (pow_ne_zero k hz) (z ^ (n - k))).symm.trans
    (by rw [← pow_add, Nat.sub_add_cancel hk])

private lemma exists_unit_phase {w u : ℂ} (hu : ‖u‖ = 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ w = (‖w‖ : ℂ) * ω * u := by
  by_cases hw : w = 0; · exact ⟨1, norm_one, by simp [hw]⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨w / ((‖w‖ : ℂ) * u), ?_, ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_of_nonneg hw_pos.le, hu, mul_one, div_self hw_pos.ne']
  · field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne', norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)]

private lemma eval_sub_C_ne_zero_of_norm_lt_one {p : ℂ[X]} {r : ℝ} {ω : ℂ} (hr : 1 < r)
    (hω : ‖ω‖ = 1) (hp0 : p ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) :
    (p - C ((r : ℂ) * starRingEnd ℂ ω * (p.circleSupNorm : ℂ))).eval w ≠ 0 := fun h0 ↦ by
  have hM : 0 < p.circleSupNorm := circleSupNorm_pos_iff.mpr hp0
  have hle := sub_eq_zero.mp (by simpa using h0) ▸
    norm_eval_le_circleSupNorm_of_norm_le_one (p := p) hw.le
  have hnorm : ‖(r : ℂ) * starRingEnd ℂ ω * (p.circleSupNorm : ℂ)‖ = r * p.circleSupNorm := by
    simp [hω, abs_of_pos (lt_trans zero_lt_one hr), abs_of_pos hM]
  linarith [lt_mul_of_one_lt_left hM hr]

private lemma le_of_forall_gt_one_mul_le {a b : ℝ} (hb : 0 < b) (h : ∀ r > (1 : ℝ), a ≤ r * b) :
    a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr := h (1 + ε / b) (by linarith [div_pos hε hb])
  have hid : (1 + ε / b) * b = b + ε := by field_simp [hb.ne']
  linarith

/-! ### Degree-`n` Conjugate-Reciprocal Reflection -/

section ConjReverse

/-- The degree-$n$ conjugate-reciprocal polynomial
$P^{*,n}(X) = \sum_{j=0}^n \overline{a_{n-j}}\,X^j \in \mathbb{C}[X]$. -/
def conjReverse (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j (starRingEnd ℂ (p.coeff (n - j)))

/-- Unfolding equation for `Polynomial.conjReverse`. -/
theorem conjReverse_def (n : ℕ) (p : ℂ[X]) : p.conjReverse n =
    ∑ j ∈ Finset.range (n + 1), monomial j (starRingEnd ℂ (p.coeff (n - j))) := rfl

/-- Coefficient formula for `Polynomial.conjReverse`. -/
@[simp, grind =] theorem coeff_conjReverse (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    (p.conjReverse n).coeff j = if j ≤ n then starRingEnd ℂ (p.coeff (n - j)) else 0 := by
  rw [conjReverse_def, finsetSum_coeff]; simp_rw [coeff_monomial_apply]
  by_cases hj : j ≤ n
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) j]; simp [hj, Nat.lt_succ_of_le hj]
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)

/-- Every coefficient of `p.conjReverse n` strictly above degree `n` vanishes. -/
theorem coeff_conjReverse_eq_zero_of_gt {n : ℕ} {p : ℂ[X]} {j : ℕ} (hj : j > n) :
    (p.conjReverse n).coeff j = 0 := by simp [coeff_conjReverse, show ¬ j ≤ n by omega]

/-- The degree of `p.conjReverse n` is at most `n`. -/
theorem degree_conjReverse_le (n : ℕ) (p : ℂ[X]) : (p.conjReverse n).degree ≤ n :=
  (degree_le_iff_coeff_zero _ _).mpr fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt (Nat.cast_lt.mp hj)

/-- The degree-`n` conjugate-reciprocal reflection of the zero polynomial is zero. -/
@[simp, grind =] theorem conjReverse_zero (n : ℕ) : (0 : ℂ[X]).conjReverse n = 0 := by
  ext j; simp [coeff_conjReverse]

/-- Degree-`n` conjugate-reciprocal reflection of `monomial k c` for `k ≤ n`. -/
@[simp, grind =] theorem conjReverse_monomial {n k : ℕ} (hk : k ≤ n) (c : ℂ) :
    (monomial k c).conjReverse n = monomial (n - k) (starRingEnd ℂ c) := by
  ext j
  rw [coeff_conjReverse, coeff_monomial_apply, coeff_monomial_apply]
  split_ifs <;> first | omega | simp

/-- Degree-`n` conjugate-reciprocal reflection of a constant polynomial `C c`. -/
@[simp, grind =] theorem conjReverse_C (n : ℕ) (c : ℂ) :
    (C c).conjReverse n = monomial n (starRingEnd ℂ c) := by
  simpa [monomial_zero_left] using conjReverse_monomial (Nat.zero_le n) c

/-- Degree-`n` conjugate-reciprocal reflection of the unit polynomial `1`. -/
@[simp, grind =] theorem conjReverse_one (n : ℕ) : (1 : ℂ[X]).conjReverse n = X ^ n := by
  rw [← C_1, conjReverse_C, map_one, monomial_one_right_eq_X_pow]

/-- Degree-`n` conjugate-reciprocal reflection of `X ^ k` for `k ≤ n`. -/
@[simp, grind =] theorem conjReverse_X_pow {n k : ℕ} (hk : k ≤ n) :
    (X ^ k : ℂ[X]).conjReverse n = X ^ (n - k) := by
  rw [← monomial_one_right_eq_X_pow, conjReverse_monomial hk, map_one, monomial_one_right_eq_X_pow]

/-- Bridge between `TauCeti.conjReciprocalPolynomials` and `Polynomial.conjReverse`. -/
theorem mem_conjReciprocalPolynomials_iff_conjReverse_eq_self {n : ℕ} {p : ℂ[X]} :
    p ∈ TauCeti.conjReciprocalPolynomials n ↔
      (∀ m > n, p.coeff m = 0) ∧ p.conjReverse n = p := by
  rw [TauCeti.mem_conjReciprocalPolynomials_iff]
  constructor
  · rintro ⟨hdeg, hsym⟩
    refine ⟨fun m hm ↦ hdeg m (by exact_mod_cast hm), ?_⟩
    ext j
    rw [coeff_conjReverse]; split_ifs with hj
    · exact (hsym j (n - j) (by omega)).symm
    · exact (hdeg j (by omega)).symm
  · rintro ⟨hdeg, hfix⟩
    refine ⟨fun m hm ↦ hdeg m (by omega), fun i j hij ↦ ?_⟩
    obtain ⟨hi, rfl⟩ : i ≤ n ∧ j = n - i := ⟨by omega, by omega⟩
    simpa [coeff_conjReverse, hi] using (congrArg (fun q : ℂ[X] ↦ q.coeff i) hfix).symm

/-- Additivity of `Polynomial.conjReverse`. -/
@[simp, grind =] theorem conjReverse_add (n : ℕ) (p q : ℂ[X]) :
    (p + q).conjReverse n = p.conjReverse n + q.conjReverse n := by
  ext j; by_cases hj : j ≤ n <;> simp [coeff_conjReverse, hj]

/-- Negation law for `Polynomial.conjReverse`. -/
@[simp, grind =] theorem conjReverse_neg (n : ℕ) (p : ℂ[X]) :
    (-p).conjReverse n = -(p.conjReverse n) := by
  ext j; by_cases hj : j ≤ n <;> simp [coeff_conjReverse, hj]

/-- Subtraction law for `Polynomial.conjReverse`. -/
@[simp, grind =] theorem conjReverse_sub (n : ℕ) (p q : ℂ[X]) :
    (p - q).conjReverse n = p.conjReverse n - q.conjReverse n := by
  rw [sub_eq_add_neg, conjReverse_add, conjReverse_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `Polynomial.conjReverse`. -/
theorem conjReverse_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℂ[X]) :
    (∑ i ∈ s, f i).conjReverse n = ∑ i ∈ s, (f i).conjReverse n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, conjReverse_add, ih, Finset.sum_insert ha]

/-- Conjugate-linearity of `Polynomial.conjReverse`: $(c P)^{*,n} = \overline{c}\,P^{*,n}$. -/
@[simp, grind =] theorem conjReverse_smul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    (c • p).conjReverse n = starRingEnd ℂ c • p.conjReverse n := by
  ext j; by_cases hj : j ≤ n <;> simp [coeff_conjReverse, hj]

/-- Constant-polynomial conjugate-linearity for `Polynomial.conjReverse`. -/
@[simp, grind =] theorem conjReverse_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    (C c * p).conjReverse n = C (starRingEnd ℂ c) * p.conjReverse n := by
  rw [← smul_eq_C_mul, conjReverse_smul, smul_eq_C_mul]

/-- Real-scalar homogeneity of `Polynomial.conjReverse`. -/
@[simp, grind =] theorem conjReverse_real_smul (n : ℕ) (r : ℝ) (p : ℂ[X]) :
    (r • p).conjReverse n = r • p.conjReverse n := by
  ext j; by_cases hj : j ≤ n <;> simp [coeff_conjReverse, hj, Algebra.smul_def]

/-- Involution law: if all coefficients of `p` above `n` vanish, then $(p^{*,n})^{*,n} = p$. -/
theorem conjReverse_conjReverse {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0) :
    (p.conjReverse n).conjReverse n = p := by
  ext j; by_cases hj : j ≤ n
  · simp [coeff_conjReverse, hj, show n - (n - j) = j by omega]
  · simp [coeff_conjReverse, hj, hdeg j (by omega)]

/-- Punctured-plane evaluation: $P^{*,n}(z) = z^n \overline{P(1 / \overline{z})}$ for `z ≠ 0` when
all coefficients of `p` above `n` vanish. -/
theorem eval_conjReverse_of_ne_zero {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ}
    (hz : z ≠ 0) :
    (p.conjReverse n).eval z = z ^ n * starRingEnd ℂ (p.eval (starRingEnd ℂ z)⁻¹) := by
  rw [sum_range_succ_coeff_mul_pow (fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj),
    sum_range_succ_coeff_mul_pow hdeg, map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, coeff_conjReverse, ite_eq_left (Nat.sub_le n k),
    show n - (n - k) = k by omega, map_mul, map_pow, map_inv₀, Complex.conj_conj,
    pow_sub_eq_pow_mul_inv_pow hz (by omega)]
  ring

/-- Graded multiplicativity $(p q)^{*, n + m} = p^{*,n} q^{*,m}$ under degree bounds `n` and `m`. -/
theorem conjReverse_mul {n m : ℕ} {p q : ℂ[X]} (hp : ∀ j > n, p.coeff j = 0)
    (hq : ∀ j > m, q.coeff j = 0) :
    (p * q).conjReverse (n + m) = p.conjReverse n * q.conjReverse m := by
  refine eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_)
  intro z hz
  have hpq : ∀ j > n + m, (p * q).coeff j = 0 := fun j hj ↦ by
    by_contra hne
    have := (le_natDegree_of_mem_supp j (mem_support_iff.mpr hne)).trans (natDegree_mul_le.trans
      (add_le_add (natDegree_le_of_forall_coeff_gt_eq_zero hp)
        (natDegree_le_of_forall_coeff_gt_eq_zero hq)))
    omega
  rw [Set.mem_ofPred_eq, eval_conjReverse_of_ne_zero hpq hz.2, eval_mul, eval_mul,
    eval_conjReverse_of_ne_zero hp hz.2, eval_conjReverse_of_ne_zero hq hz.2, map_mul, pow_add]
  ring

/-- Graded power law `(p ^ k).conjReverse (k * n) = (p.conjReverse n) ^ k`. -/
theorem conjReverse_pow {n : ℕ} {p : ℂ[X]} (hp : ∀ j > n, p.coeff j = 0) (k : ℕ) :
    (p ^ k).conjReverse (k * n) = (p.conjReverse n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpk : ∀ j > k * n, (p ^ k).coeff j = 0 := fun j hj ↦ by
      by_contra hne
      have hle := (le_natDegree_of_mem_supp j (mem_support_iff.mpr hne)).trans
        (natDegree_pow_le.trans (Nat.mul_le_mul_left k
          (natDegree_le_of_forall_coeff_gt_eq_zero hp)))
      omega
    rw [pow_succ, Nat.succ_mul, conjReverse_mul hpk hp, ih, pow_succ]

/-- Degree-`2` conjugate-reciprocal reflection fixes the indeterminate `X`. -/
@[simp, grind =] theorem conjReverse_two_X : (X : ℂ[X]).conjReverse 2 = X := by
  simpa using conjReverse_X_pow (n := 2) (k := 1) (by omega)

/-- Self-reflection of `X ^ 2 + 1` under degree-`2` conjugate-reciprocal reflection. -/
theorem conjReverse_two_X_sq_add_one : (X ^ 2 + 1 : ℂ[X]).conjReverse 2 = X ^ 2 + 1 := by
  rw [conjReverse_add, conjReverse_X_pow (by omega), conjReverse_one, Nat.sub_self, pow_zero,
    add_comm]

/-! ### Unit-Circle Modulus, Derivative Duality, and Root Inversion -/

/-- On `‖z‖ = 1`, $P^{*,n}(z) = z^n \overline{P(z)}$ when coefficients of `p` above `n` vanish. -/
theorem eval_conjReverse_of_norm_eq_one {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (p.conjReverse n).eval z = z ^ n * starRingEnd ℂ (p.eval z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hinv : (starRingEnd ℂ z)⁻¹ = z := inv_eq_of_mul_eq_one_right
    (by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one])
  rw [eval_conjReverse_of_ne_zero hdeg hz0, hinv]

/-- Pointwise modulus preservation $|P^{*,n}(z)| = |P(z)|$ on `‖z‖ = 1`. -/
theorem norm_eval_conjReverse_of_norm_eq_one {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖(p.conjReverse n).eval z‖ = ‖p.eval z‖ := by
  rw [eval_conjReverse_of_norm_eq_one hdeg hz, norm_mul, norm_pow, hz, one_pow, one_mul,
    Complex.norm_conj]

/-- Unit-circle uniform norm invariance $\|P^{*,n}\|_{\mathbb{T}} = \|P\|_{\mathbb{T}}$ when all
coefficients of `p` above `n` vanish. -/
@[simp, grind =] theorem circleSupNorm_conjReverse {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) : (p.conjReverse n).circleSupNorm = p.circleSupNorm :=
  le_antisymm
    (circleSupNorm_le_iff.mpr fun _ hz ↦ (norm_eval_conjReverse_of_norm_eq_one hdeg hz).trans_le
      (norm_eval_le_circleSupNorm_of_norm_eq_one hz))
    (circleSupNorm_le_iff.mpr fun _ hz ↦
      (norm_eval_conjReverse_of_norm_eq_one hdeg hz).symm.trans_le
        (norm_eval_le_circleSupNorm_of_norm_eq_one hz))

/-- Unit-circle derivative duality $z (P^{*,n})'(z) = n P^{*,n}(z) - z^n \overline{z P'(z)}$. -/
theorem mul_eval_derivative_conjReverse_of_norm_eq_one {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    z * (p.conjReverse n).derivative.eval z =
      (n : ℂ) * (p.conjReverse n).eval z - z ^ n * starRingEnd ℂ (z * p.derivative.eval z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hzbar : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one])
  have hsum_deriv : ∀ q : ℂ[X], (∀ m > n, q.coeff m = 0) →
      z * q.derivative.eval z = ∑ k ∈ Finset.range (n + 1), (k : ℂ) * q.coeff k * z ^ k :=
    fun q hq ↦ by
      have hq_eq : q = ∑ k ∈ Finset.range (n + 1), monomial k (q.coeff k) := by
        ext m; rw [finsetSum_coeff]; simp_rw [coeff_monomial_apply]
        by_cases hm : m ≤ n
        · rw [Finset.sum_ite_eq (Finset.range (n + 1)) m]; simp [Nat.lt_succ_of_le hm]
        · rw [hq m (by omega), Finset.sum_eq_zero fun k hk ↦
            ite_eq_right (by rw [Finset.mem_range] at hk; omega)]
      conv_lhs => rw [hq_eq]
      rw [map_sum derivative, ← coe_evalRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | k; · simp
      simp only [coe_evalRingHom, derivative_monomial, eval_monomial, pow_succ]; push_cast; ring
  have hcr_deg : ∀ m > n, (p.conjReverse n).coeff m = 0 := fun _ hm ↦
    coeff_conjReverse_eq_zero_of_gt hm
  rw [hsum_deriv (p.conjReverse n) hcr_deg, sum_range_succ_coeff_mul_pow hcr_deg,
    hsum_deriv p hdeg, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun j ↦ (j : ℂ) * (p.conjReverse n).coeff j * z ^ j),
    ← Finset.sum_range_reflect (fun j ↦ (n : ℂ) * ((p.conjReverse n).coeff j * z ^ j)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, coeff_conjReverse,
    ite_eq_left (Nat.sub_le n k), show n - (n - k) = k by omega, map_mul, map_natCast, map_pow,
    hzbar]
  rw [Nat.cast_sub hkn, pow_sub_eq_pow_mul_inv_pow hz0 hkn]; ring

/-- Unit-circle derivative modulus duality: for `‖z‖ = 1` and `∀ j > n, p.coeff j = 0`,
$|(P^{*,n})'(z)| = |n P(z) - z P'(z)|$. -/
theorem norm_eval_derivative_conjReverse_of_norm_eq_one {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ = ‖(n : ℂ) * p.eval z - z * p.derivative.eval z‖ := by
  have h1 := congrArg norm (mul_eval_derivative_conjReverse_of_norm_eq_one hdeg hz)
  rw [norm_mul, hz, one_mul, eval_conjReverse_of_norm_eq_one hdeg hz] at h1
  have hrhs : (n : ℂ) * (z ^ n * starRingEnd ℂ (p.eval z)) -
      z ^ n * starRingEnd ℂ (z * p.derivative.eval z) =
      z ^ n * starRingEnd ℂ ((n : ℂ) * p.eval z - z * p.derivative.eval z) := by
    simp only [map_sub, map_mul, map_natCast]; ring
  rwa [hrhs, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj] at h1

/-- Root inversion for `z ≠ 0`: `(p.conjReverse n).eval z = 0 ↔ p.eval (starRingEnd ℂ z)⁻¹ = 0`. -/
theorem eval_conjReverse_eq_zero_iff {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ}
    (hz : z ≠ 0) : (p.conjReverse n).eval z = 0 ↔ p.eval (starRingEnd ℂ z)⁻¹ = 0 := by
  rw [eval_conjReverse_of_ne_zero hdeg hz, mul_eq_zero, or_iff_right (pow_ne_zero n hz),
    map_eq_zero]

/-- If `p` is root-free on `{|w| < k}` ($k > 0$) with coefficients above `n` vanishing, every root
`r` of `p.conjReverse n` satisfies `‖r‖ ≤ k⁻¹`. -/
theorem norm_le_inv_of_isRoot_conjReverse {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0)
    {k : ℝ} (hk : 0 < k) (hzero : ∀ w : ℂ, ‖w‖ < k → p.eval w ≠ 0) {r : ℂ}
    (hr : (p.conjReverse n).IsRoot r) : ‖r‖ ≤ k⁻¹ := by
  by_cases hr0 : r = 0; · simp [hr0, inv_nonneg.mpr hk.le]
  by_contra! hgt
  refine hzero _ ?_ ((eval_conjReverse_eq_zero_iff hdeg hr0).mp hr)
  rw [norm_inv, Complex.norm_conj]; exact inv_lt_of_inv_lt₀ hk hgt

private lemma apollonius_multiset_sum {n : ℕ} {k : ℝ} (hk : 1 ≤ k) {s : Multiset ℂ}
    (hcard : Multiset.card s ≤ n) (hs : ∀ v ∈ s, k * ‖v‖ ≤ ‖1 - v‖) :
    k * ‖s.sum‖ ≤ ‖(n : ℂ) - s.sum‖ := by
  let ξ := s.sum
  have hsub_nξ : Complex.normSq ((n : ℂ) - ξ) = (n : ℝ) ^ 2 + Complex.normSq ξ - 2 * n * ξ.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im]; ring
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · have hre_sum : ∀ t : Multiset ℂ, t.sum.re = (t.map Complex.re).sum := fun t ↦ by
      induction t using Multiset.induction_on with | empty => simp | cons a t ih => simp [ih]
    have hre_le : ∀ v ∈ s, v.re ≤ 1 / 2 := fun v hv ↦ by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (by simpa using hs v hv) 2
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im] at hsq
      linarith
    have h1 : (s.map Complex.re).sum ≤ Multiset.card s * (1 / 2) := by
      simpa using Multiset.sum_map_le_sum_map Complex.re (fun _ : ℂ ↦ (1 : ℝ) / 2) hre_le
    have h2 : (Multiset.card s : ℝ) ≤ n := by exact_mod_cast hcard
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, hsub_nξ]
    nlinarith [hre_sum s, Nat.cast_nonneg (α := ℝ) n]
  · let c : ℝ := (k ^ 2 - 1)⁻¹
    have hk2 : 0 < k ^ 2 - 1 := by nlinarith
    have hc_pos : 0 < c := inv_pos.mpr hk2
    have hkc : (k ^ 2 - 1) * c = 1 := mul_inv_cancel₀ hk2.ne'
    have hdisk : ∀ v ∈ s, ‖v + (c : ℂ)‖ ≤ k * c := fun v hv ↦ by
      have hsq := pow_le_pow_left₀ (by positivity) (hs v hv) 2
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq]
      refine le_of_mul_le_mul_left ?_ hk2
      have h1 : Complex.normSq (1 - v) = 1 + Complex.normSq v - 2 * v.re := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im]; ring
      have h2 : (k ^ 2 - 1) * Complex.normSq (v + (c : ℂ)) =
          (k ^ 2 - 1) * Complex.normSq v + 2 * v.re + c := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im]
        linear_combination (c + 2 * v.re) * hkc
      have h3 : (k ^ 2 - 1) * (k * c) ^ 2 = 1 + c := by
        linear_combination (k ^ 2 * c + 1) * hkc
      linarith
    have hsum_add : ∀ t : Multiset ℂ, ‖t.sum + (Multiset.card t : ℂ) * (c : ℂ)‖ ≤
        (t.map fun v ↦ ‖v + (c : ℂ)‖).sum := fun t ↦ by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons v t ih =>
        rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
          Multiset.sum_cons, show v + t.sum + ((Multiset.card t : ℂ) + 1) * (c : ℂ) =
            (v + (c : ℂ)) + (t.sum + (Multiset.card t : ℂ) * (c : ℂ)) by ring]
        exact (norm_add_le _ _).trans (add_le_add_right ih _)
    have hsum_disk : ‖ξ + (n : ℂ) * (c : ℂ)‖ ≤ (n : ℝ) * (k * c) := by
      have hsplit : ξ + (n : ℂ) * (c : ℂ) = (ξ + (Multiset.card s : ℂ) * (c : ℂ)) +
          ((n - Multiset.card s : ℕ) : ℂ) * (c : ℂ) := by
        rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hcard]
      have hmap_le : (s.map fun v ↦ ‖v + (c : ℂ)‖).sum ≤ Multiset.card s * (k * c) := by
        simpa using Multiset.sum_map_le_sum_map (fun v ↦ ‖v + (c : ℂ)‖) (fun _ : ℂ ↦ k * c) hdisk
      have hle1 : ‖ξ + (Multiset.card s : ℂ) * (c : ℂ)‖ ≤ Multiset.card s * (k * c) :=
        (hsum_add s).trans hmap_le
      have hle2 : ((n - Multiset.card s : ℕ) : ℝ) * c ≤ (n - Multiset.card s : ℕ) * (k * c) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc_pos.le hk_gt.le) (Nat.cast_nonneg _)
      have hnat : (Multiset.card s : ℝ) + ((n - Multiset.card s : ℕ) : ℝ) = n := by
        exact_mod_cast Nat.add_sub_of_le hcard
      have htri := norm_add_le (ξ + (Multiset.card s : ℂ) * (c : ℂ))
        (((n - Multiset.card s : ℕ) : ℂ) * (c : ℂ))
      rw [← hsplit, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg hc_pos.le] at htri
      nlinarith
    have hsq_sum := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum_disk 2) hk2.le
    rw [← Complex.normSq_eq_norm_sq] at hsq_sum
    have hiden1 : (k ^ 2 - 1) * Complex.normSq (ξ + (n : ℂ) * (c : ℂ)) =
        (k ^ 2 - 1) * Complex.normSq ξ + (n : ℝ) ^ 2 * c + 2 * n * ξ.re := by
      have hnorm_add : Complex.normSq (ξ + (n : ℂ) * (c : ℂ)) =
          Complex.normSq ξ + (n : ℝ) ^ 2 * c ^ 2 + 2 * n * c * ξ.re := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
          Complex.ofReal_im]; ring
      rw [hnorm_add]
      linear_combination ((n : ℝ) ^ 2 * c + 2 * n * ξ.re) * hkc
    have hiden2 : (k ^ 2 - 1) * ((n : ℝ) * (k * c)) ^ 2 = (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * c := by
      linear_combination (n : ℝ) ^ 2 * (k ^ 2 * c + 1) * hkc
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, hsub_nξ]
    linarith

private lemma mul_norm_le_norm_sub_of_roots_ge {n : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hdeg : p.natDegree ≤ n) {k : ℝ} (hk : 1 ≤ k) (hroots : ∀ α ∈ p.roots, k ≤ ‖α‖)
    {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    k * ‖p.derivative.eval z‖ ≤ ‖(n : ℂ) * p.eval z - z * p.derivative.eval z‖ := by
  let s : Multiset ℂ := p.roots.map fun α ↦ z / (z - α)
  have hs_sum : s.sum = z * (p.derivative.eval z / p.eval z) := by
    dsimp only [s]
    rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz, ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by ring)
  have hbound : k * ‖s.sum‖ ≤ ‖(n : ℂ) - s.sum‖ := by
    refine apollonius_multiset_sum hk ?_ ?_
    · simpa [s, IsAlgClosed.card_roots_eq_natDegree] using hdeg
    · intro v hv
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hv
      have hzα : z - α ≠ 0 := sub_ne_zero.mpr fun h ↦ hpz (h ▸ (mem_roots hp0).mp hα)
      rw [show 1 - z / (z - α) = -α / (z - α) by field_simp [hzα]; ring, norm_div, norm_div,
        norm_neg, hz, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hroots α hα) (norm_nonneg _)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hid1 : p.derivative.eval z = z⁻¹ * s.sum * p.eval z := by
    rw [hs_sum]; field_simp [hpz, hz0]
  have hid2 : (n : ℂ) * p.eval z - z * p.derivative.eval z = ((n : ℂ) - s.sum) * p.eval z := by
    rw [hs_sum]; field_simp [hpz]
  rw [hid2, hid1, norm_mul ((n : ℂ) - s.sum), norm_mul (z⁻¹ * s.sum), norm_mul z⁻¹, norm_inv, hz,
    inv_one, one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg (p.eval z))

/-- Unit-circle derivative comparison: if coefficients of `p` above `n` vanish and `p(w) ≠ 0` on
`{|w| < k}` (`1 ≤ k`), then `k * ‖p.derivative.eval z‖ ≤ ‖(p.conjReverse n).derivative.eval z‖` on
`‖z‖ = 1`. -/
theorem mul_norm_eval_derivative_le_conjReverse {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) {k : ℝ} (hk : 1 ≤ k)
    (hzero : ∀ w : ℂ, ‖w‖ < k → p.eval w ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    k * ‖p.derivative.eval z‖ ≤ ‖(p.conjReverse n).derivative.eval z‖ := by
  have hp0 : p ≠ 0 := fun h ↦ hzero 0 (by simp; linarith) (by simp [h])
  have hroots : ∀ α ∈ p.roots, k ≤ ‖α‖ := fun α hα ↦ by
    by_contra! hlt; exact hzero α hlt ((mem_roots hp0).mp hα)
  have hopen : ∀ w ∈ Metric.sphere (0 : ℂ) 1, p.eval w ≠ 0 →
      k * ‖p.derivative.eval w‖ ≤ ‖(p.conjReverse n).derivative.eval w‖ := fun w hw hpw ↦ by
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    rw [norm_eval_derivative_conjReverse_of_norm_eq_one hdeg hw1]
    exact mul_norm_le_norm_sub_of_roots_ge hp0 (natDegree_le_of_forall_coeff_gt_eq_zero hdeg)
      hk hroots hw1 hpw
  by_cases hpz : p.eval z ≠ 0
  · exact hopen z (mem_sphere_zero_iff_norm.mpr hz) hpz
  · push Not at hpz
    let γ : ℝ → ℂ := fun t ↦ z * Complex.exp ((t : ℂ) * Complex.I)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ by simp [γ, hz, Complex.norm_exp_ofReal_mul_I]
    have hfin : {t ∈ Set.Ioo (0 : ℝ) 1 | p.eval (γ t) = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := γ) (p.roots.finite_toSet.subset ?_) ?_
      · rintro _ ⟨t, ⟨_, hpt⟩, rfl⟩; exact (mem_roots hp0).mpr hpt
      · intro t₁ ht₁ t₂ ht₂ heq
        have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hz0 heq)
        have him : t₁ = t₂ + (m : ℝ) * (2 * π) := by
          simpa [Complex.ext_iff, mul_assoc] using congrArg Complex.im hm
        have hm0 : m = 0 := by
          by_contra hm_ne
          rcases lt_or_gt_of_ne hm_ne with hmlt | hmgt
          · nlinarith [(by exact_mod_cast Int.le_sub_one_of_lt hmlt : (m : ℝ) ≤ -1),
              Real.two_le_pi, ht₁.1.1, ht₁.1.2, ht₂.1.1, ht₂.1.2]
          · nlinarith [(by exact_mod_cast hmgt : (1 : ℝ) ≤ m), Real.two_le_pi, ht₁.1.1,
              ht₁.1.2, ht₂.1.1, ht₂.1.2]
        subst hm0; simpa using him
    let ψ : ℝ → ℝ := fun t ↦ k * ‖p.derivative.eval (γ t)‖ -
      ‖(p.conjReverse n).derivative.eval (γ t)‖
    have hcont : Continuous ψ := by fun_prop
    suffices ∀ ε > (0 : ℝ), ψ 0 ≤ 0 + ε by
      simpa [ψ, hγ0, sub_nonpos] using le_of_forall_pos_le_add this
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp (hcont.tendsto 0) ε hε
    have hr_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    obtain ⟨t, ht_Ioo, ht_nroot⟩ := ((Set.Ioo_infinite hr_pos).sdiff hfin).nonempty
    have ht_sub : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨ht_Ioo.1, ht_Ioo.2.trans_le ((min_le_right _ _).trans (by norm_num))⟩
    have hle_t : ψ t ≤ 0 := sub_nonpos.mpr
      (hopen (γ t) (mem_sphere_zero_iff_norm.mpr (hγ_norm t)) fun h0 ↦ ht_nroot ⟨ht_sub, h0⟩)
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
      exact ht_Ioo.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
    have hclose := hδ_lt hdist; rw [Real.dist_eq] at hclose
    linarith [abs_lt.mp hclose]

/-- Exterior modulus comparison: if `p` has coefficients vanishing above `n` and has no roots in
the open unit disk `{|w| < 1}`, then `|p(z)| ≤ |p^{*,n}(z)|` for every `z` with `1 ≤ ‖z‖`. -/
theorem norm_eval_le_norm_eval_conjReverse {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0)
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z‖ ≤ ‖(p.conjReverse n).eval z‖ := by
  have hp0 : p ≠ 0 := fun h ↦ hzero 0 (by simp) (by simp [h])
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdeg_le : p.natDegree ≤ n := natDegree_le_of_forall_coeff_gt_eq_zero hdeg
  have hroots : ∀ α ∈ p.roots, 1 ≤ ‖α‖ := fun α hα ↦ by
    by_contra! hlt; exact hzero α hlt ((mem_roots hp0).mp hα)
  have hfac_eval : ∀ w : ℂ, p.eval w = p.leadingCoeff * (p.roots.map fun α ↦ w - α).prod := by
    intro w; conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [eval_multiset_prod, Multiset.map_map]
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  rw [eval_conjReverse_of_ne_zero hdeg hz0, norm_mul, norm_pow, Complex.norm_conj,
    hfac_eval z, hfac_eval (starRingEnd ℂ z)⁻¹, norm_mul, norm_mul,
    show ‖z‖ ^ n = ‖z‖ ^ (n - p.natDegree) * ‖z‖ ^ Multiset.card p.roots by
      rw [hcard, ← pow_add, Nat.sub_add_cancel hdeg_le]]
  have hmul_prod : ∀ s : Multiset ℂ, (∀ α ∈ s, 1 ≤ ‖α‖) →
      ‖(s.map fun α ↦ z - α).prod‖ ≤
        ‖z‖ ^ Multiset.card s * ‖(s.map fun α ↦ (starRingEnd ℂ z)⁻¹ - α).prod‖ := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      have hα1 : 1 ≤ ‖α‖ := hs α (Multiset.mem_cons_self α s)
      have hchord : ‖z - α‖ ≤ ‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - α‖ := by
        have hzbar0 : starRingEnd ℂ z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz0])
        rw [← Complex.norm_conj z, ← norm_mul, mul_sub, mul_inv_cancel₀ hzbar0,
          ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        have hdiff : Complex.normSq (1 - starRingEnd ℂ z * α) - Complex.normSq (z - α) =
            (Complex.normSq z - 1) * (Complex.normSq α - 1) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        have hz_sq : 1 ≤ Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]; nlinarith
        have hα_sq : 1 ≤ Complex.normSq α := by rw [Complex.normSq_eq_norm_sq]; nlinarith
        nlinarith
      calc ‖z - α‖ * ‖(Multiset.map (fun α ↦ z - α) s).prod‖
          ≤ (‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - α‖) *
              (‖z‖ ^ s.card * ‖(Multiset.map (fun α ↦ (starRingEnd ℂ z)⁻¹ - α) s).prod‖) :=
            mul_le_mul hchord (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
              (norm_nonneg _) (by positivity)
        _ = ‖z‖ * ‖z‖ ^ s.card * (‖(starRingEnd ℂ z)⁻¹ - α‖ *
              ‖(Multiset.map (fun α ↦ (starRingEnd ℂ z)⁻¹ - α) s).prod‖) := by ring
  have h1 := mul_le_mul_of_nonneg_left (hmul_prod p.roots hroots) (norm_nonneg p.leadingCoeff)
  have hpow1 : 1 ≤ ‖z‖ ^ (n - p.natDegree) := one_le_pow₀ hz
  have hrhs_nn : 0 ≤ ‖z‖ ^ p.roots.card * ‖p.leadingCoeff‖ *
      ‖(p.roots.map fun α ↦ (starRingEnd ℂ z)⁻¹ - α).prod‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hpow1 hrhs_nn]

end ConjReverse

/-! ### Bernstein–Walsh, Bernstein, Lax–Malik, and Ankeny–Rivlin Inequalities -/

section BernsteinLaxMalik

/-- **Bernstein–Walsh radial growth inequality**: if all coefficients of `p : ℂ[X]` above `n`
vanish, then $|p(z)| \le \max(1, |z|)^n \|p\|_{\mathbb{T}}$ for every $z \in \mathbb{C}$. -/
theorem norm_eval_le_max_one_norm_pow_mul_circleSupNorm {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) (z : ℂ) :
    ‖p.eval z‖ ≤ max 1 ‖z‖ ^ n * p.circleSupNorm := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [max_eq_left hz, one_pow, one_mul]; exact norm_eval_le_circleSupNorm_of_norm_le_one hz
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv_le : ‖(starRingEnd ℂ z)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_conj]; exact inv_le_one_of_one_le₀ hz.le
    have hid := congrArg norm (eval_conjReverse_of_ne_zero (p := p.conjReverse n) (n := n)
      (fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj) hz0)
    rw [conjReverse_conjReverse hdeg, norm_mul, norm_pow, Complex.norm_conj] at hid
    rw [hid, max_eq_right hz.le, ← circleSupNorm_conjReverse hdeg]
    exact mul_le_mul_of_nonneg_left (norm_eval_le_circleSupNorm_of_norm_le_one hinv_le)
      (by positivity)

private lemma norm_eval_derivative_le_mul_circleSupNorm_aux {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.derivative.eval z‖ ≤ (n : ℝ) * p.circleSupNorm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (natDegree_le_of_forall_coeff_gt_eq_zero hdeg))]
    simp
  by_cases hp0 : p = 0; · simp [hp0]
  by_contra! hgt
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  let M : ℝ := p.circleSupNorm
  let c : ℂ := p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))
  have hc_norm : M < ‖c‖ := by
    dsimp only [c]; rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, hz, one_pow, mul_one]
    exact (lt_div_iff₀' (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hgt
  let F : ℂ[X] := p - C c * X ^ n
  have hF_deriv_z : F.derivative.eval z = 0 := by
    simp only [F, derivative_sub, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
      zero_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    dsimp only [c]; field_simp [Nat.cast_ne_zero.mpr hn0, pow_ne_zero (n - 1) hz0]; ring
  have hFn_ne : F.coeff n ≠ 0 := by
    simp only [F, coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, sub_ne_zero]
    exact fun heq ↦ ((p.norm_coeff_le_circleSupNorm n).trans_lt hc_norm).ne (congrArg norm heq)
  have hF0 : F ≠ 0 := fun h0 ↦ hFn_ne (by simp [h0])
  have hF_ne_zero : ∀ w : ℂ, 1 ≤ ‖w‖ → F.eval w ≠ 0 := fun w hw1 hw ↦ by
    have hp_w : ‖p.eval w‖ ≤ ‖w‖ ^ n * M := by
      simpa [max_eq_right hw1] using norm_eval_le_max_one_norm_pow_mul_circleSupNorm hdeg w
    have hFw : p.eval w = c * w ^ n := sub_eq_zero.mp (by simpa [F] using hw)
    have hstrict : ‖w‖ ^ n * M < ‖c * w ^ n‖ := by
      rw [norm_mul, norm_pow, mul_comm ‖c‖]
      exact mul_lt_mul_of_pos_left hc_norm (pow_pos (by linarith) n)
    linarith [hFw ▸ hp_w]
  have hFz : F.eval z ≠ 0 := hF_ne_zero z hz.ge
  have hsum_zero : (F.roots.map fun α ↦ (z / (z - α)).re).sum = 0 := by
    have hre_sum : ∀ t : Multiset ℂ, t.sum.re = (t.map Complex.re).sum := fun t ↦ by
      induction t using Multiset.induction_on with | empty => simp | cons a t ih => simp [ih]
    have hs : (F.roots.map fun α ↦ z / (z - α)).sum = z * (F.derivative.eval z / F.eval z) := by
      rw [(IsAlgClosed.splits F).eval_derivative_div_eval_of_ne_zero hFz,
        ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by ring)
    have h := congrArg Complex.re hs
    rw [hre_sum, Multiset.map_map, hF_deriv_z, zero_div, mul_zero, Complex.zero_re] at h
    exact h
  have hterm_pos : ∀ α ∈ F.roots, 0 < (z / (z - α)).re := fun α hα ↦ by
    have hα_lt : ‖α‖ < 1 := by
      by_contra! h1; exact hF_ne_zero α h1 ((mem_roots hF0).mp hα)
    have hzα : z - α ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by rw [← h, hz] at hα_lt; exact lt_irrefl 1 hα_lt
    rw [Complex.div_re, ← add_div]
    have hden : 0 < Complex.normSq (z - α) := Complex.normSq_pos.mpr hzα
    have hnum : z.re * (z - α).re + z.im * (z - α).im = 1 - (z * starRingEnd ℂ α).re := by
      have hnsq : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    have hre_lt : (z * starRingEnd ℂ α).re < 1 :=
      (Complex.re_le_norm _).trans_lt
        (by rw [norm_mul, Complex.norm_conj, hz, one_mul]; exact hα_lt)
    exact div_pos (by linarith) hden
  have hcard_pos : 0 < F.roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact (Nat.pos_of_ne_zero hn0).trans_le (le_natDegree_of_ne_zero hFn_ne)
  obtain ⟨α₀, hα₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
  have hsum_pos : 0 < (F.roots.map fun α ↦ (z / (z - α)).re).sum := by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hα₀
    rw [ht, Multiset.map_cons, Multiset.sum_cons]
    refine add_pos_of_pos_of_nonneg (hterm_pos α₀ hα₀) (Multiset.sum_nonneg fun r hr ↦ ?_)
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hr
    exact (hterm_pos α (ht ▸ Multiset.mem_cons_of_mem hα)).le
  linarith

/-- **Lax–de Bruijn derivative sum inequality**: if all coefficients of `p : ℂ[X]` above `n`
vanish, then $|P'(z)| + |(P^{*,n})'(z)| \le n \|P\|_{\mathbb{T}}$ for every $z$ with `‖z‖ = 1`. -/
theorem norm_eval_derivative_add_conjReverse_le {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.derivative.eval z‖ + ‖(p.conjReverse n).derivative.eval z‖ ≤
      (n : ℝ) * p.circleSupNorm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (natDegree_le_of_forall_coeff_gt_eq_zero hdeg))]
    simp [conjReverse_C]
  by_cases hp0 : p = 0; · simp [hp0]
  let M : ℝ := p.circleSupNorm
  have hM : 0 < M := circleSupNorm_pos_iff.mpr hp0
  let A : ℝ := ‖(p.conjReverse n).derivative.eval z‖
  have hcr_deg : ∀ j > n, (p.conjReverse n).coeff j = 0 := fun _ hj ↦
    coeff_conjReverse_eq_zero_of_gt hj
  have hA_le : A ≤ (n : ℝ) * M := by
    simpa [A, M, circleSupNorm_conjReverse hdeg] using
      norm_eval_derivative_le_mul_circleSupNorm_aux hcr_deg hz
  obtain ⟨ω, hω_norm, hω_eq⟩ := exists_unit_phase
    (w := (p.conjReverse n).derivative.eval z) (u := z ^ (n - 1)) (by simp [hz])
  refine le_of_forall_gt_one_mul_le (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hM)
    fun r hr ↦ ?_
  let G : ℂ[X] := p - C ((r : ℂ) * starRingEnd ℂ ω * (M : ℂ))
  have hG_deg : ∀ j > n, G.coeff j = 0 := fun j hj ↦ by
    simp [G, hdeg j hj, coeff_C, show j ≠ 0 by omega]
  have hmalik1 := mul_norm_eval_derivative_le_conjReverse hG_deg le_rfl
    (fun _ hw ↦ eval_sub_C_ne_zero_of_norm_lt_one hr hω_norm hp0 hw) hz
  rw [one_mul] at hmalik1
  have hG_cr : G.conjReverse n = p.conjReverse n - monomial n ((r : ℂ) * ω * (M : ℂ)) := by
    rw [conjReverse_sub, conjReverse_C]; congr 2; simp [mul_assoc]
  have hG_cr_deriv : (G.conjReverse n).derivative.eval z =
      ((A - r * (n : ℝ) * M : ℝ) : ℂ) * ω * z ^ (n - 1) := by
    rw [hG_cr, derivative_sub, derivative_monomial, eval_sub, eval_monomial, hω_eq]
    dsimp only [A]; push_cast; ring
  have hG_cr_norm : ‖(G.conjReverse n).derivative.eval z‖ = r * ((n : ℝ) * M) - A := by
    rw [hG_cr_deriv, norm_mul, norm_mul, hω_norm, mul_one, norm_pow, hz, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have : 1 * ((n : ℝ) * M) ≤ r * ((n : ℝ) * M) :=
      mul_le_mul_of_nonneg_right hr.le (by positivity)
    rw [abs_of_nonpos (by linarith)]; ring
  have hG_deriv : G.derivative = p.derivative := by simp [G]
  rw [hG_deriv, hG_cr_norm] at hmalik1; linarith

/-- **Bernstein's pointwise derivative inequality**: $|P'(z)| \le n \|P\|_{\mathbb{T}}$ on `‖z‖ = 1`
when all coefficients of `p` above `n` vanish. -/
theorem norm_eval_derivative_le_mul_circleSupNorm {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.derivative.eval z‖ ≤ (n : ℝ) * p.circleSupNorm :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (norm_eval_derivative_add_conjReverse_le hdeg hz)

/-- **Bernstein's unit-circle derivative inequality**:
$\|P'\|_{\mathbb{T}} \le n \|P\|_{\mathbb{T}}$ when coefficients above `n` vanish. -/
theorem circleSupNorm_derivative_le {n : ℕ} {p : ℂ[X]} (hdeg : ∀ k > n, p.coeff k = 0) :
    p.derivative.circleSupNorm ≤ (n : ℝ) * p.circleSupNorm :=
  circleSupNorm_le_iff.mpr fun _ hz ↦ norm_eval_derivative_le_mul_circleSupNorm hdeg hz

/-- Closed-disk form of Bernstein's derivative inequality on `‖z‖ ≤ 1`. -/
theorem norm_eval_derivative_le_mul_circleSupNorm_of_norm_le_one {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖p.derivative.eval z‖ ≤ (n : ℝ) * p.circleSupNorm :=
  (norm_eval_le_circleSupNorm_of_norm_le_one hz).trans (circleSupNorm_derivative_le hdeg)

private lemma exists_unit_vector_re_pos {m : ℕ} (hm : 2 ≤ m) {z₀ W : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hW : W ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (starRingEnd ℂ z₀ * u).re < 0 ∧ 0 < (u ^ m * W).re := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let W' : ℂ := (-z₀) ^ m * W
  have hW' : W' ≠ 0 := mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr
    (norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)))) hW
  suffices ∃ θ : ℝ, 0 < Real.cos θ ∧ 0 < (Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) * W').re by
    obtain ⟨θ, hcos, hre⟩ := this
    let u : ℂ := -z₀ * Complex.exp ((θ : ℂ) * Complex.I)
    refine ⟨u, by simp [u, hz₀, Complex.norm_exp_ofReal_mul_I], ?_, ?_⟩
    · have hprod : starRingEnd ℂ z₀ * u = -Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp only [u]
        calc starRingEnd ℂ z₀ * (-z₀ * Complex.exp ((θ : ℂ) * Complex.I))
            = -(z₀ * starRingEnd ℂ z₀) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
          _ = -Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [Complex.mul_conj]; simp [Complex.normSq_eq_norm_sq, hz₀]
      rw [hprod, Complex.neg_re, Complex.exp_ofReal_mul_I_re]; linarith
    · have hpow : u ^ m * W = Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) * W' := by
        dsimp only [u, W']
        rw [mul_pow, ← Complex.exp_natCast_mul, show (m : ℂ) * ((θ : ℂ) * Complex.I) =
          ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]; ring
      rwa [hpow]
  by_cases hre : 0 < W'.re
  · exact ⟨0, by norm_num, by simpa using hre⟩
  have hθ_mem : 3 * π / (4 * (m : ℝ)) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity),
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)⟩
  have hθ_neg_mem : -(3 * π / (4 * (m : ℝ))) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hθ_mem.2], by linarith [hθ_mem.1]⟩
  have hcos : Real.cos (3 * π / 4) = -√2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hsin : Real.sin (3 * π / 4) = √2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hexp_re : ∀ φ : ℝ, (Complex.exp ((φ : ℂ) * Complex.I) * W').re =
      Real.cos φ * W'.re - Real.sin φ * W'.im := fun φ ↦ by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsqrt2 : (0 : ℝ) < √2 := by positivity
  rcases le_or_gt W'.im 0 with him | him
  · have hsum_neg : W'.re + W'.im < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hre) with hlt | heq; · linarith
      linarith [lt_of_le_of_ne him fun h0 ↦ hW' (Complex.ext heq h0)]
    refine ⟨3 * π / (4 * (m : ℝ)), Real.cos_pos_of_mem_Ioo hθ_mem, ?_⟩
    rw [show (m : ℝ) * (3 * π / (4 * (m : ℝ))) = 3 * π / 4 by field_simp [hm_pos.ne'],
      hexp_re, hcos, hsin]; nlinarith
  · refine ⟨-(3 * π / (4 * (m : ℝ))), Real.cos_pos_of_mem_Ioo hθ_neg_mem, ?_⟩
    rw [show (m : ℝ) * -(3 * π / (4 * (m : ℝ))) = -(3 * π / 4) by field_simp [hm_pos.ne'],
      hexp_re, Real.cos_neg, Real.sin_neg, hcos, hsin]; nlinarith [not_lt.mp hre]

private lemma eq_C_of_boundary_max_and_deriv_eq_zero {S : ℂ[X]} {z₀ : ℂ} {M : ℝ}
    (hz₀ : ‖z₀‖ = 1) (hbound : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖S.eval w‖ ≤ M)
    (hval : S.eval z₀ = M) (hderiv : S.derivative.eval z₀ = 0) :
    S = C (M : ℂ) := by
  by_contra hne
  have hQ0 : S - C (M : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨H, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (S - C (M : ℂ)) hQ0 z₀
  set m := (S - C (M : ℂ)).rootMultiplicity z₀
  have hHz0 : H.eval z₀ ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
  have hm2 : 2 ≤ m := by
    by_contra! hlt
    interval_cases m
    · have hev := congrArg (eval z₀) hfac; simp [hval] at hev; exact hHz0 hev.symm
    · have hder := congrArg (fun P : ℂ[X] ↦ P.derivative.eval z₀) hfac
      simp [derivative_mul, hderiv] at hder; exact hHz0 hder.symm
  obtain ⟨u, hu_norm, hu_inward, hu_pos⟩ := exists_unit_vector_re_pos hm2 hz₀ hHz0
  let φ : ℝ → ℝ := fun t ↦ (u ^ m * H.eval (z₀ + (t : ℂ) * u)).re
  have hcont : Continuous φ := by fun_prop
  have hφ0 : 0 < φ 0 := by simpa [φ] using hu_pos
  obtain ⟨δ, hδ, hδ_pos⟩ :=
    Metric.eventually_nhds_iff.mp ((hcont.tendsto 0).eventually (lt_mem_nhds hφ0))
  let c : ℝ := -(starRingEnd ℂ z₀ * u).re
  let ε : ℝ := min (δ / 2) c
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by dsimp [c]; linarith)
  have hε_lt_δ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_le_c : ε ≤ c := min_le_right _ _
  have hw_norm : ‖z₀ + (ε : ℂ) * u‖ ≤ 1 := by
    have hsq : ‖z₀ + (ε : ℂ) * u‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq z₀, hz₀,
        Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq u, hu_norm]
      have hre_term : (z₀ * starRingEnd ℂ ((ε : ℂ) * u)).re = -ε * c := by
        dsimp only [c]
        simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      rw [hre_term]; nlinarith
    nlinarith [norm_nonneg (z₀ + (ε : ℂ) * u)]
  have hev := congrArg (eval (z₀ + (ε : ℂ) * u)) hfac
  simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, add_sub_cancel_left, mul_pow] at hev
  have hSev : S.eval (z₀ + (ε : ℂ) * u) =
      (M : ℂ) + ((ε ^ m : ℝ) : ℂ) * (u ^ m * H.eval (z₀ + (ε : ℂ) * u)) := by
    push_cast; linear_combination hev
  have hS_re : (S.eval (z₀ + (ε : ℂ) * u)).re = M + ε ^ m * φ ε := by
    have hre := congrArg Complex.re hSev
    rwa [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  linarith [mul_pos (pow_pos hε_pos m) (hδ_pos hε_lt_δ),
    (Complex.re_le_norm (S.eval (z₀ + (ε : ℂ) * u))).trans (hbound _ hw_norm)]

/-- **Equality characterization in Bernstein's unit-circle inequality**: for $n \ge 1$ and
$p \in \mathbb{C}[X]$ with coefficients vanishing above $n$,
$\|p'\|_{\mathbb{T}} = n \|p\|_{\mathbb{T}}$ holds if and only if $p(X) = a_n X^n$. -/
theorem circleSupNorm_derivative_eq_iff {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) :
    p.derivative.circleSupNorm = (n : ℝ) * p.circleSupNorm ↔ p = monomial n (p.coeff n) := by
  constructor
  · intro heq
    by_cases hp0 : p = 0; · simp [hp0]
    let M : ℝ := p.circleSupNorm
    have hM : 0 < M := circleSupNorm_pos_iff.mpr hp0
    obtain ⟨z₀, hz₀, hmax⟩ := p.derivative.exists_norm_eq_one_norm_eval_eq_circleSupNorm
    rw [heq] at hmax
    have hsum := norm_eval_derivative_add_conjReverse_le hdeg hz₀
    have hcr_deriv_norm : ‖(p.conjReverse n).derivative.eval z₀‖ = 0 :=
      le_antisymm (by linarith) (norm_nonneg _)
    have hcr_deriv : (p.conjReverse n).derivative.eval z₀ = 0 := norm_eq_zero.mp hcr_deriv_norm
    have hrel := norm_eval_derivative_conjReverse_of_norm_eq_one hdeg hz₀
    rw [hcr_deriv_norm, eq_comm, norm_eq_zero, sub_eq_zero] at hrel
    have hpz0_norm : ‖p.eval z₀‖ = M := mul_left_cancel₀
      (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)
      (by simpa [hz₀, hmax] using congrArg norm hrel)
    have hcr_norm : ‖(p.conjReverse n).eval z₀‖ = M := by
      rw [norm_eval_conjReverse_of_norm_eq_one hdeg hz₀, hpz0_norm]
    have hcr_ne0 : (p.conjReverse n).eval z₀ ≠ 0 := norm_ne_zero_iff.mp (hcr_norm ▸ hM.ne')
    let lam : ℂ := (M : ℂ) / (p.conjReverse n).eval z₀
    have hlam_norm : ‖lam‖ = 1 := by simp [lam, abs_of_pos hM, hcr_norm, div_self hM.ne']
    let S : ℂ[X] := C lam * p.conjReverse n
    have hS_eq : S = C (M : ℂ) := eq_C_of_boundary_max_and_deriv_eq_zero hz₀
      (fun w hw ↦ (norm_eval_le_circleSupNorm_of_norm_le_one hw).trans_eq
        (by dsimp [S, M]; rw [circleSupNorm_C_mul, hlam_norm, one_mul,
          circleSupNorm_conjReverse hdeg]))
      (by dsimp [S, lam]; rw [eval_mul, eval_C, div_mul_cancel₀ _ hcr_ne0])
      (by simp [S, hcr_deriv])
    have hlam_ne0 : lam ≠ 0 := norm_ne_zero_iff.mp (hlam_norm ▸ one_ne_zero)
    have hcr_eq : p.conjReverse n = C (lam⁻¹ * (M : ℂ)) := by
      have hmul := congrArg (fun Q : ℂ[X] ↦ C lam⁻¹ * Q) hS_eq
      dsimp only [S] at hmul
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlam_ne0, C_1, one_mul, ← C_mul] at hmul
    have hp_eq : p = monomial n (starRingEnd ℂ (lam⁻¹ * (M : ℂ))) := by
      simpa [conjReverse_conjReverse hdeg, conjReverse_C] using congrArg (conjReverse n) hcr_eq
    have hcoeff : p.coeff n = starRingEnd ℂ (lam⁻¹ * (M : ℂ)) := by rw [hp_eq, coeff_monomial_same]
    rwa [← hcoeff] at hp_eq
  · intro hp_eq; obtain _ | m := n; · omega
    conv_lhs => rw [hp_eq]
    conv_rhs => rw [hp_eq]
    rw [derivative_monomial, circleSupNorm_monomial, circleSupNorm_monomial, norm_mul,
      Complex.norm_natCast]; push_cast; ring

/-- Monomial existence form of `Polynomial.circleSupNorm_derivative_eq_iff`. -/
theorem circleSupNorm_derivative_eq_iff_exists {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) :
    p.derivative.circleSupNorm = (n : ℝ) * p.circleSupNorm ↔ ∃ a : ℂ, p = C a * X ^ n := by
  rw [circleSupNorm_derivative_eq_iff hn hdeg]
  exact ⟨fun hp ↦ ⟨p.coeff n, by rwa [C_mul_X_pow_eq_monomial]⟩,
    fun ⟨a, ha⟩ ↦ by subst ha; simp [C_mul_X_pow_eq_monomial]⟩

/-- **Malik's pointwise derivative inequality**: `(1 + k) * ‖p.derivative.eval z‖ ≤ n *
p.circleSupNorm` on `‖z‖ = 1` when coefficients above `n` vanish and `p` is root-free on `{|w| < k}`
(`1 ≤ k`). -/
theorem one_add_mul_norm_eval_derivative_le {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0)
    {k : ℝ} (hk : 1 ≤ k) (hzero : ∀ w : ℂ, ‖w‖ < k → p.eval w ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    (1 + k) * ‖p.derivative.eval z‖ ≤ (n : ℝ) * p.circleSupNorm := by
  linarith [mul_norm_eval_derivative_le_conjReverse hdeg hk hzero hz,
    norm_eval_derivative_add_conjReverse_le hdeg hz]

/-- **Malik's unit-circle derivative inequality**: $\|p'\|_{\mathbb{T}} \le \frac{n}{1 + k}
\|p\|_{\mathbb{T}}$ when coefficients above `n` vanish and `p(w) ≠ 0` on `{|w| < k}` (`1 ≤ k`). -/
theorem circleSupNorm_derivative_le_of_eval_ne_zero_lt {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) {k : ℝ} (hk : 1 ≤ k)
    (hzero : ∀ w : ℂ, ‖w‖ < k → p.eval w ≠ 0) :
    p.derivative.circleSupNorm ≤ (n : ℝ) / (1 + k) * p.circleSupNorm :=
  circleSupNorm_le_iff.mpr fun _ hz ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀' (by linarith)]
    exact one_add_mul_norm_eval_derivative_le hdeg hk hzero hz

/-- **Lax's theorem**: $\|p'\|_{\mathbb{T}} \le \frac{n}{2}\,\|p\|_{\mathbb{T}}$ when coefficients
above `n` vanish and `p` has no roots in `{|w| < 1}`. -/
theorem circleSupNorm_derivative_le_half_of_eval_ne_zero_ball {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) (hzero : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) :
    p.derivative.circleSupNorm ≤ (n : ℝ) / 2 * p.circleSupNorm := by
  simpa [one_add_one_eq_two] using circleSupNorm_derivative_le_of_eval_ne_zero_lt hdeg le_rfl hzero

/-- **Visser–Jain radial sum bound**: if all coefficients of `p : ℂ[X]` above `n` vanish and
`1 ≤ ‖z‖`, then $|p(z)| + |p^{*,n}(z)| \le (|z|^n + 1) \|p\|_{\mathbb{T}}$. -/
theorem norm_eval_add_norm_eval_conjReverse_le {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z‖ + ‖(p.conjReverse n).eval z‖ ≤ (‖z‖ ^ n + 1) * p.circleSupNorm := by
  by_cases hp0 : p = 0; · simp [hp0]
  let M : ℝ := p.circleSupNorm
  have hM : 0 < M := circleSupNorm_pos_iff.mpr hp0
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let B : ℝ := ‖(p.conjReverse n).eval z‖
  have hB_le : B ≤ ‖z‖ ^ n * M := by
    dsimp only [B]; rw [eval_conjReverse_of_ne_zero hdeg hz0, norm_mul, norm_pow, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_eval_le_circleSupNorm_of_norm_le_one
      (by rw [norm_inv, Complex.norm_conj]; exact inv_le_one_of_one_le₀ hz)) (by positivity)
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, div_self (norm_ne_zero_iff.mpr hz0)]
  obtain ⟨ω, hω_norm, hω_eq⟩ := exists_unit_phase
    (w := (p.conjReverse n).eval z) (u := u ^ n) (by simp [hu_norm])
  refine le_of_forall_gt_one_mul_le (mul_pos (by positivity) hM) fun r hr ↦ ?_
  let c₀ : ℂ := (r : ℂ) * starRingEnd ℂ ω * (M : ℂ)
  let G : ℂ[X] := p - C c₀
  have hG_deg : ∀ j > n, G.coeff j = 0 := fun j hj ↦ by
    simp [G, hdeg j hj, coeff_C, show j ≠ 0 by omega]
  have hext := norm_eval_le_norm_eval_conjReverse hG_deg
    (fun _ hw ↦ eval_sub_C_ne_zero_of_norm_lt_one hr hω_norm hp0 hw) hz
  have hc0_norm : ‖c₀‖ = r * M := by
    simp [c₀, hω_norm, abs_of_pos (lt_trans zero_lt_one hr), abs_of_pos hM, mul_assoc]
  have hG_lhs : ‖p.eval z‖ - r * M ≤ ‖G.eval z‖ := by
    have htri := norm_sub_norm_le (p.eval z) c₀
    rwa [hc0_norm, ← eval_C (a := c₀), ← eval_sub] at htri
  have hzn_eq : z ^ n = (‖z‖ : ℂ) ^ n * u ^ n := by
    dsimp [u]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n (by simp [hz0]))]
  have hG_cr : (G.conjReverse n).eval z = ((B - r * ‖z‖ ^ n * M : ℝ) : ℂ) * ω * u ^ n := by
    have hcr_sub : G.conjReverse n = p.conjReverse n - monomial n ((r : ℂ) * ω * (M : ℂ)) := by
      dsimp only [G, c₀]; rw [conjReverse_sub, conjReverse_C]; congr 2; simp [mul_assoc]
    rw [hcr_sub, eval_sub, eval_monomial, hω_eq, hzn_eq]; dsimp only [B]; push_cast; ring
  have hG_rhs : ‖(G.conjReverse n).eval z‖ = r * ‖z‖ ^ n * M - B := by
    rw [hG_cr, norm_mul, norm_mul, hω_norm, mul_one, norm_pow, hu_norm, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have : 1 * (‖z‖ ^ n * M) ≤ r * (‖z‖ ^ n * M) :=
      mul_le_mul_of_nonneg_right hr.le (by positivity)
    rw [abs_of_nonpos (by linarith)]; ring
  linarith

/-- **Ankeny–Rivlin radial growth inequality**: $|p(z)| \le \frac{|z|^n + 1}{2}\,\|p\|_{\mathbb{T}}$
for `1 ≤ ‖z‖` when coefficients above `n` vanish and `p` has no roots in `{|w| < 1}`. -/
theorem norm_eval_le_ankeny_rivlin {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0)
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z‖ ≤ (‖z‖ ^ n + 1) / 2 * p.circleSupNorm := by
  linarith [norm_eval_le_norm_eval_conjReverse hdeg hzero hz,
    norm_eval_add_norm_eval_conjReverse_le hdeg hz]

/-! ### Exact Sharpness and Non-Vacuity Witnesses -/

/-- **Sharpness of Lax's derivative bound**: for $n \ge 1$, $X^n + 1 \in \mathbb{C}[X]$ has no
roots in `{|w| < 1}`, satisfies $\|X^n + 1\|_{\mathbb{T}} = 2$, and attains
$\|(X^n + 1)'\|_{\mathbb{T}} = n = \frac{n}{2} \|X^n + 1\|_{\mathbb{T}}$. -/
theorem circleSupNorm_derivative_X_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    ((X ^ n + 1 : ℂ[X]).derivative.circleSupNorm = (n : ℝ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → (X ^ n + 1 : ℂ[X]).eval w ≠ 0) ∧
      (X ^ n + 1 : ℂ[X]).derivative.circleSupNorm =
        (n : ℝ) / 2 * (X ^ n + 1 : ℂ[X]).circleSupNorm) := by
  have hn0 : n ≠ 0 := by omega
  have hderiv : (X ^ n + 1 : ℂ[X]).derivative.circleSupNorm = (n : ℝ) := by
    rw [derivative_add, derivative_X_pow, derivative_one, add_zero, circleSupNorm_C_mul,
      circleSupNorm_X_pow, mul_one, Complex.norm_natCast]
  refine ⟨hderiv, ?_, by rw [hderiv, circleSupNorm_X_pow_add_one hn]; ring⟩
  intro w hw h0
  have hwn : w ^ n = -1 := eq_neg_of_add_eq_zero_left (by simpa using h0)
  have hlt : ‖w ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw hn0
  rw [hwn, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- **Sharpness of the Ankeny–Rivlin inequality**: for $n \ge 1$ and every real $R \ge 1$,
$P(X) = X^n + 1$ satisfies $|P(R)| = R^n + 1 = \frac{R^n + 1}{2} \|P\|_{\mathbb{T}}$. -/
theorem ankeny_rivlin_eq_X_pow_add_one {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    ‖(X ^ n + 1 : ℂ[X]).eval (R : ℂ)‖ =
      (‖(R : ℂ)‖ ^ n + 1) / 2 * (X ^ n + 1 : ℂ[X]).circleSupNorm := by
  have hR0 : 0 ≤ R := by linarith
  rw [circleSupNorm_X_pow_add_one hn, eval_add, eval_pow, eval_X, eval_one,
    Complex.norm_of_nonneg hR0, show ((R : ℂ) ^ n + 1) = ((R ^ n + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  ring

end BernsteinLaxMalik

end Polynomial

end
