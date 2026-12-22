module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable

import Mathlib.Topology.Algebra.Polynomial

/-!
# Kurtz's Real-Root Criterion

Formalizes David C. Kurtz's $4$-log-concavity criterion for real polynomials: if every
coefficient of $P(X) = \sum_{i=0}^{n} b_i X^i \in \mathbb{R}[X]$ is strictly positive and
$4 b_{i-1} b_{i+1} < b_i^2$ holds for all $1 \le i \le n - 1$, then $P$ has exact degree $n$,
splits completely over $\mathbb{R}$, is separable, has $n$ distinct strictly negative real roots,
and admits the positive reciprocal-root factorization $P(X) = b_0 \prod_i (1 + c_i X)$ together
with all Vieta elementary symmetric identities. Also proves sharpness of the constant $4$ at
degree $n = 2$.

## Main declarations

- `Polynomial.coeff_sum_range_C_mul_X_pow`, `Polynomial.coeff_prod_one_add_C_mul_X`,
  `Polynomial.natDegree_sum_C_mul_X_pow_of_ne_zero`: coefficient, degree, and elementary symmetric
  expansion formulas for finite polynomial sums and linear products over general semirings.
- `Polynomial.exists_kurtz_reciprocal_roots`, `Polynomial.kurtz_splits`,
  `Polynomial.kurtz_separable`, `Polynomial.kurtz_nodup_roots`, `Polynomial.kurtz_card_roots`,
  `Polynomial.kurtz_root_lt_zero`, `Polynomial.kurtz_sum_range`: Kurtz's real-root criterion.
- `Polynomial.kurtz_sharp_eq_four`, `Polynomial.kurtz_sharp_lt_four`: sharpness of the
  constant $4$ at equality and for any strictly smaller constant $4 / (1 + \varepsilon)$.

## References

* Asaf Shapira, Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*,
  arXiv:2101.08173 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### Alternating tail bounds -/

section AlternatingTail

private lemma sum_neg_one_pow_mul_nonneg {L : ℕ} {v : ℕ → ℝ}
    (hanti : ∀ i, i + 1 < L → v (i + 1) ≤ v i) (hnonneg : ∀ i < L, 0 ≤ v i) :
    0 ≤ ∑ s ∈ Finset.range L, (-1 : ℝ) ^ s * v s := by
  induction L using Nat.strong_induction_on generalizing v with
  | ind L ih =>
    rcases L with _ | _ | M
    · simp
    · simpa using hnonneg 0 Nat.zero_lt_one
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : 0 ≤ ∑ s ∈ Finset.range M, (-1 : ℝ) ^ (s + 1 + 1) * v (s + 1 + 1) := by
        have heq : (∑ s ∈ Finset.range M, (-1 : ℝ) ^ (s + 1 + 1) * v (s + 1 + 1)) =
            ∑ s ∈ Finset.range M, (-1 : ℝ) ^ s * v (s + 2) := Finset.sum_congr rfl fun s _ ↦ by
          have hpow : (-1 : ℝ) ^ (s + 1 + 1) = (-1 : ℝ) ^ s := by
            rw [show s + 1 + 1 = s + 2 by omega, pow_add]; norm_num
          rw [hpow, show s + 1 + 1 = s + 2 by omega]
        rw [heq]
        exact ih M (by omega) (fun i hi ↦ hanti (i + 2) (by omega))
          (fun i hi ↦ hnonneg (i + 2) (by omega))
      have h01 := hanti 0 (by omega)
      norm_num at *
      linarith

private lemma neg_le_sum_neg_one_pow_succ_mul {L : ℕ} {v : ℕ → ℝ} (hL : 1 ≤ L)
    (hanti : ∀ i, i + 1 < L → v (i + 1) ≤ v i) (hnonneg : ∀ i < L, 0 ≤ v i) :
    -v 0 ≤ ∑ s ∈ Finset.range L, (-1 : ℝ) ^ (s + 1) * v s := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Finset.sum_range_succ']
  have heq : (∑ k ∈ Finset.range M, (-1 : ℝ) ^ (k + 1 + 1) * v (k + 1)) =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * v (k + 1) := Finset.sum_congr rfl fun k _ ↦ by
    have hpow : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
    rw [hpow]
  have htail := sum_neg_one_pow_mul_nonneg (L := M) (v := fun k ↦ v (k + 1))
    (fun i hi ↦ hanti (i + 1) (by omega)) (fun i hi ↦ hnonneg (i + 1) (by omega))
  rw [heq]; norm_num; linarith

end AlternatingTail

/-! ### Coefficient and degree formulas -/

section CoeffFormulas

/-- Degree-`j` coefficient of the truncated polynomial sum `∑ i ∈ Finset.range (n + 1), C (b i) *
X ^ i` over any semiring. -/
theorem coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] {n : ℕ} (b : ℕ → R) (j : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i).coeff j = if j ≤ n then b j else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : j ≠ i := by have := Finset.mem_range.mp hi; omega
    simp [hne]

/-- Expanding `∏ i : Fin n, (1 + C (c i) * X)` expresses its degree-`j` coefficient as the `j`-th
elementary symmetric sum over `j`-element subsets of `Fin n`. -/
theorem coeff_prod_one_add_C_mul_X {R : Type*} [CommSemiring R] {n : ℕ} (c : Fin n → R) (j : ℕ) :
    (∏ i : Fin n, (1 + C (c i) * X)).coeff j =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ A, c i := by
  classical
  rw [Finset.prod_one_add, finsetSum_coeff]
  have hterm : ∀ A : Finset (Fin n),
      ∏ i ∈ A, (C (c i) * X) = C (∏ i ∈ A, c i) * X ^ A.card := fun A ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]
  simp_rw [hterm, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm (a := j)]
  rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]

/-- A sum `∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i` with `b n ≠ 0` has exact `natDegree` equal
to `n`. -/
theorem natDegree_sum_C_mul_X_pow_of_ne_zero {R : Type*} [Semiring R] {n : ℕ} {b : ℕ → R}
    (hb : b n ≠ 0) :
    (∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · have hj_not : ¬ (j ≤ n) := by omega
    rw [coeff_sum_range_C_mul_X_pow]; simp [hj_not]
  · rw [coeff_sum_range_C_mul_X_pow]; simpa using hb

end CoeffFormulas

/-! ### Kurtz's real-root criterion -/

section KurtzCriterion

private lemma kurtz_ratio_step {n : ℕ} {b : ℕ → ℝ} (hb_pos : ∀ i ≤ n, 0 < b i)
    (hb_kurtz : ∀ i, 1 ≤ i → i + 1 ≤ n → 4 * b (i - 1) * b (i + 1) < b i ^ 2)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i + 1 ≤ n) :
    4 * (b (i - 1) / b i) < b i / b (i + 1) := by
  rw [mul_div_assoc', div_lt_div_iff₀ (hb_pos i (by omega)) (hb_pos (i + 1) hin)]
  linarith [hb_kurtz i hi1 hin]

private lemma kurtz_ratio_pow_le {n : ℕ} {b : ℕ → ℝ} (hb_pos : ∀ i ≤ n, 0 < b i)
    (hb_kurtz : ∀ i, 1 ≤ i → i + 1 ≤ n → 4 * b (i - 1) * b (i + 1) < b i ^ 2)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q) (hqn : q ≤ n) :
    (4 : ℝ) ^ (q - p) * (b (p - 1) / b p) ≤ b (q - 1) / b q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := kurtz_ratio_step hb_pos hb_kurtz (i := p + d) (by omega) (by omega)
    have hprev := ih (by omega) (by omega)
    rw [show p + (d + 1) - p = (p + d - p) + 1 by omega, show p + (d + 1) - 1 = p + d by omega,
      show p + (d + 1) = p + d + 1 by omega, pow_succ', mul_assoc]
    linarith

private lemma kurtz_sample_eval_pos {n : ℕ} {b : ℕ → ℝ} (hb_pos : ∀ i ≤ n, 0 < b i)
    (hb_kurtz : ∀ i, 1 ≤ i → i + 1 ≤ n → 4 * b (i - 1) * b (i + 1) < b i ^ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 1 ≤ n) :
    0 < (-1 : ℝ) ^ m *
      ∑ j ∈ Finset.range (n + 1), b j * (-2 * (b (m - 1) / b m)) ^ j := by
  set r : ℕ → ℝ := fun i ↦ b (i - 1) / b i
  have hr_pos : ∀ i, 1 ≤ i → i ≤ n → 0 < r i := fun i _ hin ↦
    div_pos (hb_pos (i - 1) (by omega)) (hb_pos i hin)
  have hrm_pos : 0 < r m := hr_pos m hm1 (by omega)
  set u : ℕ → ℝ := fun j ↦ b j * (2 * r m) ^ j
  have hu_pos : ∀ j ≤ n, 0 < u j := fun j hj ↦ mul_pos (hb_pos j hj) (pow_pos (by positivity) j)
  have hu_rel : ∀ k, 1 ≤ k → k ≤ n →
      u (k - 1) = r k * (b k * (2 * r m) ^ (k - 1)) ∧
        u k = (2 * r m) * (b k * (2 * r m) ^ (k - 1)) := fun k hk1 hkn ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [u]
      rw [show b (k - 1) = r k * b k from (div_mul_cancel₀ _ (hb_pos k hkn).ne').symm]; ring
    · dsimp [u]
      rw [show (2 * r m) ^ k = (2 * r m) ^ (k - 1) * (2 * r m) by
        rw [← pow_succ, Nat.sub_add_cancel hk1]]
      ring
  have hum1 : u (m - 1) = (1 / 2) * u m := by
    obtain ⟨h1, h2⟩ := hu_rel m hm1 (by omega); rw [h1, h2]; ring
  have hu_left : ∀ k, 1 ≤ k → k + 1 ≤ m → u (k - 1) ≤ u k := fun k hk1 hkm ↦ by
    obtain ⟨h1, h2⟩ := hu_rel k hk1 (by omega)
    have hpow := kurtz_ratio_pow_le hb_pos hb_kurtz hk1 (q := m) (by omega) (by omega)
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (m - k) := by
      simpa using pow_le_pow_right₀ (a := (4 : ℝ)) (by norm_num) (by omega : 1 ≤ m - k)
    have hrk : r k ≤ 2 * r m := by
      have h4rk := mul_le_mul_of_nonneg_right h4 (hr_pos k hk1 (by omega)).le
      change b (k - 1) / b k ≤ 2 * (b (m - 1) / b m); linarith
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hrk
      (mul_nonneg (hb_pos k (by omega)).le (pow_nonneg (by positivity) _))
  have hum_succ : u (m + 1) < (1 / 2) * u m := by
    obtain ⟨h1, h2⟩ := hu_rel (m + 1) (by omega) hmn
    simp only [Nat.add_sub_cancel] at h1 h2
    have hstep : 4 * r m < r (m + 1) := kurtz_ratio_step hb_pos hb_kurtz hm1 hmn
    have hfac : 0 < b (m + 1) * (2 * r m) ^ m :=
      mul_pos (hb_pos (m + 1) hmn) (pow_pos (by positivity) _)
    rw [h1, h2]; nlinarith
  have hu_right : ∀ k, m + 1 ≤ k → k + 1 ≤ n → u (k + 1) ≤ u k := fun k hmk hkn ↦ by
    obtain ⟨h1, h2⟩ := hu_rel (k + 1) (by omega) hkn
    simp only [Nat.add_sub_cancel] at h1 h2
    have hpow := kurtz_ratio_pow_le hb_pos hb_kurtz hm1 (q := k + 1) (by omega) hkn
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1 - m) := by
      simpa using pow_le_pow_right₀ (a := (4 : ℝ)) (by norm_num) (by omega : 1 ≤ k + 1 - m)
    have hrk : 2 * r m ≤ r (k + 1) := by
      have h4rm := mul_le_mul_of_nonneg_right h4 hrm_pos.le
      rw [show k + 1 - 1 = k by omega] at hpow
      change 2 * (b (m - 1) / b m) ≤ b k / b (k + 1); linarith
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hrk
      (mul_nonneg (hb_pos (k + 1) hkn).le (pow_nonneg (by positivity) _))
  have hsum_eq : (-1 : ℝ) ^ m * (∑ j ∈ Finset.range (n + 1), b j * (-2 * r m) ^ j) =
      (∑ j ∈ Finset.range m, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ j * u j)) + u m +
        ∑ s ∈ Finset.range (n - m), (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m + 1 + s) * u (m + 1 + s)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j, (-1 : ℝ) ^ m * (b j * (-2 * r m) ^ j) =
        (-1 : ℝ) ^ m * ((-1 : ℝ) ^ j * u j) := fun j ↦ by
      dsimp [u]; rw [show (-2 * r m : ℝ) = (-1 : ℝ) * (2 * r m) by ring, mul_pow]; ring
    simp_rw [hterm]
    rw [show n + 1 = (m + 1) + (n - m) by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hmid : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * u m) = u m := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hmid]
  rw [hsum_eq]
  have hleft_ge : -(1 / 2) * u m ≤
      ∑ j ∈ Finset.range m, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ j * u j) := by
    rw [← Finset.sum_range_reflect]
    have hrew : (∑ s ∈ Finset.range m,
          (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m - 1 - s) * u (m - 1 - s))) =
        ∑ s ∈ Finset.range m, (-1 : ℝ) ^ (s + 1) * u (m - 1 - s) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hsm : s < m := Finset.mem_range.mp hs
        set t := m - 1 - s
        have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ t = (-1 : ℝ) ^ (s + 1) := by
          rw [show m = t + (s + 1) by omega, pow_add, mul_right_comm, ← pow_add, ← two_mul,
            pow_mul]
          norm_num
        rw [← mul_assoc, hpow]
    rw [hrew]
    have hbound := neg_le_sum_neg_one_pow_succ_mul hm1 (v := fun s ↦ u (m - 1 - s))
      (fun s hs ↦ by
        rw [show m - 1 - (s + 1) = (m - 1 - s) - 1 by omega]
        exact hu_left (m - 1 - s) (by omega) (by omega))
      (fun s hs ↦ (hu_pos (m - 1 - s) (by omega)).le)
    simp only [Nat.sub_zero] at hbound; linarith [hum1]
  have hright_gt : -(1 / 2) * u m <
      ∑ s ∈ Finset.range (n - m),
        (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m + 1 + s) * u (m + 1 + s)) := by
    have hrew : (∑ s ∈ Finset.range (n - m),
          (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m + 1 + s) * u (m + 1 + s))) =
        ∑ s ∈ Finset.range (n - m), (-1 : ℝ) ^ (s + 1) * u (m + 1 + s) :=
      Finset.sum_congr rfl fun s _ ↦ by
        have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 + s) = (-1 : ℝ) ^ (s + 1) := by
          rw [show m + 1 + s = m + (s + 1) by omega, pow_add, ← mul_assoc, ← pow_add, ← two_mul,
            pow_mul]
          norm_num
        rw [← mul_assoc, hpow]
    rw [hrew]
    have hbound := neg_le_sum_neg_one_pow_succ_mul (L := n - m) (by omega)
      (v := fun s ↦ u (m + 1 + s))
      (fun s hs ↦ by
        rw [show m + 1 + (s + 1) = (m + 1 + s) + 1 by omega]
        exact hu_right (m + 1 + s) (by omega) (by omega))
      (fun s hs ↦ (hu_pos (m + 1 + s) (by omega)).le)
    simp only [Nat.add_zero] at hbound; linarith [hum_succ]
  linarith

private lemma exists_lt_neg_one_pow_mul_eval_pos {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hn : 1 ≤ n) (hlead : 0 < P.coeff n) (B : ℝ) :
    ∃ y : ℝ, y < B ∧ 0 < (-1 : ℝ) ^ n * P.eval y := by
  set S : ℝ := ∑ j ∈ Finset.range n, |P.coeff j|
  set R : ℝ := max (max 1 (1 - B)) ((S + 1) / P.coeff n)
  have hR1 : 1 ≤ R := (le_max_left 1 (1 - B)).trans (le_max_left _ _)
  have hRB : 1 - B ≤ R := (le_max_right 1 (1 - B)).trans (le_max_left _ _)
  have hRS : (S + 1) / P.coeff n ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨-R, by linarith, ?_⟩
  rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, mul_add]
  have htop : (-1 : ℝ) ^ n * (P.coeff n * (-R) ^ n) = P.coeff n * R ^ n := by
    rw [show (-R : ℝ) = (-1 : ℝ) * R by ring, mul_pow,
      show (-1 : ℝ) ^ n * (P.coeff n * ((-1 : ℝ) ^ n * R ^ n)) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (P.coeff n * R ^ n) by ring,
      ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hrem_abs : |(-1 : ℝ) ^ n * ∑ j ∈ Finset.range n, P.coeff j * (-R) ^ j| ≤
      S * R ^ (n - 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∑ j ∈ Finset.range n, P.coeff j * (-R) ^ j|
        ≤ ∑ j ∈ Finset.range n, |P.coeff j * (-R) ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |P.coeff j| * R ^ j := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos hR_pos]
      _ ≤ ∑ j ∈ Finset.range n, |P.coeff j| * R ^ (n - 1) := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hR1 (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
      _ = S * R ^ (n - 1) := by rw [← Finset.sum_mul]
  have hrem_ge := (abs_le.mp hrem_abs).1
  have hRn_pos : 1 ≤ R ^ (n - 1) := one_le_pow₀ hR1
  have hSn : S + 1 ≤ P.coeff n * R := by rwa [div_le_iff₀ hlead, mul_comm] at hRS
  have hRn_eq : R ^ n = R * R ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have htop_ge : (S + 1) * R ^ (n - 1) ≤ P.coeff n * R ^ n := by
    rw [hRn_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hSn (by linarith)
  rw [htop]; linarith

private lemma prod_X_sub_C_splits {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∏ i ∈ s, (X - C (a i))).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Splits.one]
  | insert x t hx ih => rw [Finset.prod_insert hx]; exact (Splits.X_sub_C (a x)).mul ih

private lemma prod_X_sub_C_separable {n : ℕ} {a : Fin n → ℝ} (hinj : Function.Injective a) :
    (∏ i : Fin n, (X - C (a i))).Separable := by
  have haux : ∀ s : Finset (Fin n), (∏ i ∈ s, (X - C (a i))).Separable := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [separable_one]
    | insert x t hx ih =>
      rw [Finset.prod_insert hx]
      have hcop : IsCoprime (X - C (a x)) (∏ i ∈ t, (X - C (a i))) :=
        IsCoprime.prod_right fun y hy ↦ isCoprime_X_sub_C_of_isUnit_sub <|
          Ne.isUnit (sub_ne_zero.mpr fun heq ↦ hx (hinj heq ▸ hy))
      exact separable_X_sub_C.mul ih hcop
  exact haux Finset.univ

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {n : ℕ} {P : ℝ[X]} {a : Fin n → ℝ}
    (hinj : Function.Injective a) (hroot : ∀ i : Fin n, P.eval (a i) = 0) :
    (∏ i : Fin n, (X - C (a i))) ∣ P := by
  have haux : ∀ s : Finset (Fin n), (∏ i ∈ s, (X - C (a i))) ∣ P := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx]
      have hcop : IsCoprime (X - C (a x)) (∏ i ∈ t, (X - C (a i))) :=
        IsCoprime.prod_right fun y hy ↦ isCoprime_X_sub_C_of_isUnit_sub <|
          Ne.isUnit (sub_ne_zero.mpr fun heq ↦ hx (hinj heq ▸ hy))
      exact hcop.mul_dvd (dvd_iff_isRoot.mpr (hroot x)) ih
  exact haux Finset.univ

private lemma roots_prod_X_sub_C_fin {n : ℕ} {a : Fin n → ℝ} :
    (∏ i : Fin n, (X - C (a i))).roots = Finset.univ.val.map a := by
  have haux : ∀ s : Finset (Fin n), (∏ i ∈ s, (X - C (a i))).roots = s.val.map a := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      have hne_t : (∏ i ∈ t, (X - C (a i))) ≠ 0 :=
        (monic_prod_of_monic t (fun i ↦ X - C (a i)) fun i _ ↦ monic_X_sub_C (a i)).ne_zero
      rw [Finset.prod_insert hx, roots_mul (mul_ne_zero (X_sub_C_ne_zero (a x)) hne_t),
        roots_X_sub_C, ih, Finset.insert_val_of_notMem hx, Multiset.map_cons,
        Multiset.singleton_add]
  exact haux Finset.univ

private lemma exists_neg_roots_of_sign_alternating_samples {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree = n) (hlead_pos : 0 < P.leadingCoeff) {x : ℕ → ℝ} (hx0 : x 0 = 0)
    (hx_step : ∀ m < n, x (m + 1) < x m)
    (hx_sign : ∀ m ≤ n, 0 < (-1 : ℝ) ^ m * P.eval (x m)) :
    ∃ a : Fin n → ℝ, StrictAnti a ∧ (∀ i : Fin n, a i < 0) ∧
      P = C P.leadingCoeff * ∏ i : Fin n, (X - C (a i)) := by
  have hP_ne : P ≠ 0 := leadingCoeff_ne_zero.mp hlead_pos.ne'
  have hx_anti : ∀ {i j : ℕ}, i < j → j ≤ n → x j < x i := by
    intro i j hij hjn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simpa [Nat.succ_eq_add_one] using hx_step i (by omega)
    | succ d ih => exact (hx_step (i + 1 + d) (by omega)).trans (ih (by omega) (by omega))
  have hex_root : ∀ m : Fin n, ∃ r : ℝ, x (m.val + 1) < r ∧ r < x m.val ∧ P.eval r = 0 :=
    fun m ↦ by
      let f : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ m.val * P.eval t
      have hcont : ContinuousOn f (Set.Icc (x (m.val + 1)) (x m.val)) :=
        (continuous_const.mul P.continuous).continuousOn
      have hleft : f (x (m.val + 1)) < 0 := by
        have hs := hx_sign (m.val + 1) (by omega)
        dsimp [f]; rw [pow_succ', neg_one_mul] at hs; linarith
      have hmem : (0 : ℝ) ∈ f '' Set.Ioo (x (m.val + 1)) (x m.val) :=
        intermediate_value_Ioo (hx_step m.val m.isLt).le hcont ⟨hleft, hx_sign m.val (by omega)⟩
      rcases hmem with ⟨r, ⟨hr1, hr2⟩, hfr⟩
      exact ⟨r, hr1, hr2, (mul_eq_zero.mp hfr).resolve_left (pow_ne_zero _ (by norm_num))⟩
  let a : Fin n → ℝ := fun m ↦ Classical.choose (hex_root m)
  have ha_spec : ∀ m : Fin n, x (m.val + 1) < a m ∧ a m < x m.val ∧ P.eval (a m) = 0 :=
    fun m ↦ Classical.choose_spec (hex_root m)
  have ha_neg : ∀ i : Fin n, a i < 0 := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hlt := (ha_spec i).2.1; rwa [hi0, hx0] at hlt
    · exact (ha_spec i).2.1.trans ((hx_anti hipos (by omega)).trans_eq hx0)
  have ha_anti : StrictAnti a := fun i j hij ↦ by
    have hij_val : i.val + 1 ≤ j.val := hij
    rcases eq_or_lt_of_le hij_val with heq | hlt
    · have h1 := (ha_spec j).2.1; rw [← heq] at h1; exact h1.trans (ha_spec i).1
    · exact (ha_spec j).2.1.trans ((hx_anti hlt (by omega)).trans (ha_spec i).1)
  have hdvd := prod_X_sub_C_dvd_of_eval_eq_zero ha_anti.injective fun i ↦ (ha_spec i).2.2
  set Q : ℝ[X] := ∏ i : Fin n, (X - C (a i))
  have hQ_monic : Q.Monic :=
    monic_prod_of_monic Finset.univ (fun i ↦ X - C (a i)) fun i _ ↦ monic_X_sub_C (a i)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_prod_of_monic Finset.univ (fun i ↦ X - C (a i)) fun i _ ↦ monic_X_sub_C (a i)]
    simp
  rcases hdvd with ⟨R, hPQR⟩
  have hR_ne : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hPQR, h0, mul_zero])
  have hR_deg : R.natDegree = 0 := by
    have hd := congrArg natDegree hPQR
    rw [natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg, hdeg] at hd; omega
  set lead : ℝ := P.leadingCoeff
  have hlead_eq : R.coeff 0 = lead := by
    have h1 : R.leadingCoeff = R.coeff 0 := by rw [leadingCoeff, hR_deg]
    have h2 : lead = R.leadingCoeff := by
      dsimp [lead]; rw [hPQR, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul]
    linarith
  have hR_eq : R = C lead := by rw [← hlead_eq]; exact eq_C_of_natDegree_eq_zero hR_deg
  exact ⟨a, ha_anti, ha_neg, by rw [hPQR, hR_eq, mul_comm]⟩

/-- **Kurtz's Real-Root Criterion** (reciprocal-root and Vieta factorization form): if `P : ℝ[X]`
has exact degree `n`, strictly positive coefficients `P.coeff i > 0` for all `i ≤ n`, and satisfies
`4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2` for all `1 ≤ i` with `i + 1 ≤ n`, then
there exist strictly decreasing positive reciprocal roots `c : Fin n → ℝ` (with strictly
decreasing negative roots `a i = -(1 / c i)`) giving both product factorizations of `P` and all
elementary symmetric identities. -/
theorem exists_kurtz_reciprocal_roots {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hpos : ∀ i ≤ n, 0 < P.coeff i)
    (hkurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2) :
    ∃ c : Fin n → ℝ,
      StrictAnti c ∧
      (∀ i : Fin n, 0 < c i) ∧
      StrictAnti (fun i : Fin n ↦ -(1 / c i)) ∧
      (∀ i : Fin n, -(1 / c i) < 0) ∧
      (∀ x : ℝ, P.eval x = 0 ↔ ∃ i : Fin n, x = -(1 / c i)) ∧
      P = C (P.coeff 0) * ∏ i : Fin n, (1 + C (c i) * X) ∧
      P = C P.leadingCoeff * ∏ i : Fin n, (X - C (-(1 / c i))) ∧
      ∀ j ≤ n,
        (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ A, c i) =
          P.coeff j / P.coeff 0 := by
  set lead : ℝ := P.leadingCoeff
  have hlead_pos : 0 < lead := by dsimp [lead]; rw [leadingCoeff, hdeg]; exact hpos n le_rfl
  have hex_xn : ∃ xn : ℝ, (1 ≤ n →
      xn < (if n - 1 = 0 then (0 : ℝ) else -2 * (P.coeff (n - 2) / P.coeff (n - 1))) ∧
        0 < (-1 : ℝ) ^ n * P.eval xn) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, fun h ↦ absurd h (by omega)⟩
    · obtain ⟨y, hy_lt, hy_pos⟩ := exists_lt_neg_one_pow_mul_eval_pos hdeg hn_pos (hpos n le_rfl)
        (if n - 1 = 0 then (0 : ℝ) else -2 * (P.coeff (n - 2) / P.coeff (n - 1)))
      exact ⟨y, fun _ ↦ ⟨hy_lt, hy_pos⟩⟩
  obtain ⟨xn, hxn⟩ := hex_xn
  let x : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else if m < n then -2 * (P.coeff (m - 1) / P.coeff m) else xn
  have hx_step : ∀ m < n, x (m + 1) < x m := fun m hm ↦ by
    by_cases hm1 : m + 1 < n
    · rcases m with _ | k
      · have hr1 : 0 < P.coeff 0 / P.coeff 1 := div_pos (hpos 0 (by omega)) (hpos 1 (by omega))
        simp only [x, Nat.zero_add, Nat.one_ne_zero, hm1, ↓reduceIte, Nat.sub_self]; linarith
      · have hstep := kurtz_ratio_step hpos hkurtz (i := k + 1) (by omega) (by omega)
        have hrpos : 0 < P.coeff k / P.coeff (k + 1) :=
          div_pos (hpos k (by omega)) (hpos (k + 1) (by omega))
        simp only [Nat.add_sub_cancel] at hstep
        simp only [x, Nat.succ_ne_zero, hm, hm1, ↓reduceIte, Nat.add_sub_cancel]; linarith
    · have hmn : m + 1 = n := by omega
      obtain ⟨h1, _⟩ := hxn (by omega)
      rcases m with _ | k
      · subst hmn; simpa [x] using h1
      · have hm_lt : k + 1 < n := by omega
        simp only [show n - 2 = k by omega, show n - 1 = k + 1 by omega, Nat.succ_ne_zero,
          ↓reduceIte] at h1
        simpa [x, hm_lt, show ¬ (k + 1 + 1 < n) by omega] using h1
  have hx_sign : ∀ m ≤ n, 0 < (-1 : ℝ) ^ m * P.eval (x m) := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hmlt
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [x, ↓reduceIte, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
        exact hpos 0 le_rfl
      · simpa [x, hm_pos.ne'] using (hxn hm_pos).2
    · rcases m with _ | k
      · simp only [x, ↓reduceIte, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
        exact hpos 0 (Nat.zero_le n)
      · have heval : P.eval (x (k + 1)) =
            ∑ j ∈ Finset.range (n + 1),
              P.coeff j * (-2 * (P.coeff k / P.coeff (k + 1))) ^ j := by
          simp only [x, Nat.succ_ne_zero, hmlt, ↓reduceIte, Nat.add_sub_cancel]
          rw [eval_eq_sum_range, hdeg]
        rw [heval]
        exact kurtz_sample_eval_pos hpos hkurtz (m := k + 1) (by omega) (by omega)
  obtain ⟨a, ha_anti, ha_neg, hP_fac_a⟩ :=
    exists_neg_roots_of_sign_alternating_samples hdeg hlead_pos (by simp [x]) hx_step hx_sign
  set Q : ℝ[X] := ∏ i : Fin n, (X - C (a i))
  have hP_lead_Q : P = C lead * Q := hP_fac_a
  let c : Fin n → ℝ := fun i ↦ -(1 / a i)
  have hc_pos : ∀ i : Fin n, 0 < c i := fun i ↦ by
    dsimp [c]; linarith [div_neg_of_pos_of_neg zero_lt_one (ha_neg i)]
  have ha_eq_c : ∀ i : Fin n, -(1 / c i) = a i := fun i ↦ by
    have hai : a i ≠ 0 := (ha_neg i).ne; dsimp [c]; field_simp
  have hc_anti : StrictAnti c := fun i j hij ↦ by
    have hai_pos : 0 < -a i := neg_pos.mpr (ha_neg i)
    have hinv := one_div_lt_one_div_of_lt hai_pos (neg_lt_neg (ha_anti hij))
    dsimp [c]; simpa [div_neg] using hinv
  have hfac_lin : ∀ i : Fin n, 1 + C (c i) * X = C (c i) * (X - C (a i)) := fun i ↦ by
    have hai : a i ≠ 0 := (ha_neg i).ne
    have hmul : c i * a i = -1 := by dsimp [c]; field_simp
    rw [mul_sub, ← map_mul, hmul]; simp only [map_neg, map_one]; ring
  have hprod_rel : ∏ i : Fin n, (1 + C (c i) * X) = C (∏ i : Fin n, c i) * Q := by
    simp_rw [hfac_lin]; rw [Finset.prod_mul_distrib]; congr 1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, ih]
  have hP_fac_c : P = C (P.coeff 0) * ∏ i : Fin n, (1 + C (c i) * X) := by
    have heval0 : P.coeff 0 * ∏ i : Fin n, c i = lead := by
      have hp0 : P.coeff 0 = lead * ∏ i : Fin n, (-a i) := by
        calc P.coeff 0 = P.eval 0 := coeff_zero_eq_eval_zero P
          _ = (C lead * Q).eval 0 := by rw [hP_lead_Q]
          _ = lead * ∏ i : Fin n, (-a i) := by simp [Q, eval_prod]
      rw [hp0, mul_assoc, ← Finset.prod_mul_distrib]
      have hunit : ∀ i : Fin n, -a i * c i = 1 := fun i ↦ by
        have hai : a i ≠ 0 := (ha_neg i).ne; dsimp [c]; field_simp
      simp [hunit]
    calc P = C lead * Q := hP_lead_Q
      _ = C (P.coeff 0 * ∏ i : Fin n, c i) * Q := by rw [heval0]
      _ = C (P.coeff 0) * (C (∏ i : Fin n, c i) * Q) := by rw [map_mul, mul_assoc]
      _ = C (P.coeff 0) * ∏ i : Fin n, (1 + C (c i) * X) := by rw [hprod_rel]
  have hP_sum : P = ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ i := by
    ext k; rw [coeff_sum_range_C_mul_X_pow]
    by_cases hk : k ≤ n
    · simp [hk]
    · simp [hk, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
  refine ⟨c, hc_anti, hc_pos, ?_, ?_, ?_, hP_fac_c, ?_, ?_⟩
  · simp_rw [ha_eq_c]; exact ha_anti
  · intro i; rw [ha_eq_c]; exact ha_neg i
  · intro y; simp_rw [ha_eq_c]; rw [hP_lead_Q]
    simp only [Q, eval_mul, eval_C, eval_prod, eval_sub, eval_X, mul_eq_zero, hlead_pos.ne',
      false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  · simp_rw [ha_eq_c]; exact hP_fac_a
  · intro j hj
    have hc0_ne : P.coeff 0 ≠ 0 := (hpos 0 (Nat.zero_le n)).ne'
    have hcj := congrArg (fun q : ℝ[X] ↦ q.coeff j) (hP_fac_c.symm.trans hP_sum)
    rw [coeff_C_mul, coeff_prod_one_add_C_mul_X, coeff_sum_range_C_mul_X_pow] at hcj
    simp only [hj, ↓reduceIte] at hcj
    rw [← hcj, mul_div_cancel_left₀ _ hc0_ne]

/-- Under Kurtz's positive-coefficient $4$-log-concavity hypotheses, `P` splits completely over
`ℝ`. -/
theorem kurtz_splits {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hpos : ∀ i ≤ n, 0 < P.coeff i)
    (hkurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2) :
    P.Splits := by
  obtain ⟨c, _, _, _, _, _, _, hfac, _⟩ := exists_kurtz_reciprocal_roots hdeg hpos hkurtz
  rw [hfac]
  exact (Splits.C P.leadingCoeff).mul (prod_X_sub_C_splits Finset.univ fun i ↦ -(1 / c i))

/-- Under Kurtz's positive-coefficient $4$-log-concavity hypotheses, `P` is separable. -/
theorem kurtz_separable {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hpos : ∀ i ≤ n, 0 < P.coeff i)
    (hkurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2) :
    P.Separable := by
  obtain ⟨c, _, _, ha_anti, _, _, _, hfac, _⟩ := exists_kurtz_reciprocal_roots hdeg hpos hkurtz
  have hlead_ne : P.leadingCoeff ≠ 0 := by rw [leadingCoeff, hdeg]; exact (hpos n le_rfl).ne'
  rw [hfac]
  exact Separable.unit_mul (isUnit_C.mpr hlead_ne.isUnit)
    (prod_X_sub_C_separable ha_anti.injective)

/-- Under Kurtz's positive-coefficient $4$-log-concavity hypotheses, `P.roots` has no repeated
elements. -/
theorem kurtz_nodup_roots {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hpos : ∀ i ≤ n, 0 < P.coeff i)
    (hkurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2) :
    P.roots.Nodup := by
  obtain ⟨c, _, _, ha_anti, _, _, _, hfac, _⟩ := exists_kurtz_reciprocal_roots hdeg hpos hkurtz
  have hlead_ne : P.leadingCoeff ≠ 0 := by rw [leadingCoeff, hdeg]; exact (hpos n le_rfl).ne'
  rw [hfac, roots_C_mul _ hlead_ne, roots_prod_X_sub_C_fin]
  exact Finset.univ.nodup.map ha_anti.injective

/-- Under Kurtz's positive-coefficient $4$-log-concavity hypotheses, `P` has `n` real roots. -/
theorem kurtz_card_roots {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hpos : ∀ i ≤ n, 0 < P.coeff i)
    (hkurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2) :
    P.roots.card = n := by
  rw [← (kurtz_splits hdeg hpos hkurtz).natDegree_eq_card_roots, hdeg]

/-- Under Kurtz's positive-coefficient $4$-log-concavity hypotheses, every root of `P` is
strictly negative. -/
theorem kurtz_root_lt_zero {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n)
    (hpos : ∀ i ≤ n, 0 < P.coeff i)
    (hkurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2) :
    ∀ r ∈ P.roots, r < 0 := by
  obtain ⟨c, _, _, _, ha_neg, _, _, hfac, _⟩ := exists_kurtz_reciprocal_roots hdeg hpos hkurtz
  have hlead_ne : P.leadingCoeff ≠ 0 := by rw [leadingCoeff, hdeg]; exact (hpos n le_rfl).ne'
  intro r hr
  rw [hfac, roots_C_mul _ hlead_ne, roots_prod_X_sub_C_fin, Multiset.mem_map] at hr
  rcases hr with ⟨i, _, rfl⟩
  exact ha_neg i

/-- **Kurtz's Real-Root Criterion** (coefficient-sum interface): for any `b : ℕ → ℝ` with
`0 < b i` for `i ≤ n` and `4 * b (i - 1) * b (i + 1) < b i ^ 2` for `1 ≤ i` and `i + 1 ≤ n`, the
polynomial `P = ∑_{i=0}^n b_i X^i` has exact degree `n`, splits into `n` simple strictly negative
real roots, and admits the positive reciprocal-root factorization and Vieta identities. -/
theorem kurtz_sum_range {n : ℕ} {b : ℕ → ℝ} (hb_pos : ∀ i ≤ n, 0 < b i)
    (hb_kurtz : ∀ i, 1 ≤ i → i + 1 ≤ n → 4 * b (i - 1) * b (i + 1) < b i ^ 2) :
    let P : ℝ[X] := ∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i
    P.natDegree = n ∧ P.Splits ∧ P.Separable ∧ P.roots.Nodup ∧ P.roots.card = n ∧
      (∀ r ∈ P.roots, r < 0) ∧
      ∃ c : Fin n → ℝ,
        StrictAnti c ∧
        (∀ i : Fin n, 0 < c i) ∧
        StrictAnti (fun i : Fin n ↦ -(1 / c i)) ∧
        (∀ i : Fin n, -(1 / c i) < 0) ∧
        (∀ x : ℝ, P.eval x = 0 ↔ ∃ i : Fin n, x = -(1 / c i)) ∧
        P = C (b 0) * ∏ i : Fin n, (1 + C (c i) * X) ∧
        P = C (b n) * ∏ i : Fin n, (X - C (-(1 / c i))) ∧
        ∀ j ≤ n,
          (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ A, c i) = b j / b 0 := by
  intro P
  have hcoeff : ∀ j ≤ n, P.coeff j = b j := fun j hj ↦ by
    dsimp [P]; rw [coeff_sum_range_C_mul_X_pow]; simp [hj]
  have hdeg : P.natDegree = n := natDegree_sum_C_mul_X_pow_of_ne_zero (hb_pos n le_rfl).ne'
  have hP_pos : ∀ i ≤ n, 0 < P.coeff i := fun i hi ↦ by rw [hcoeff i hi]; exact hb_pos i hi
  have hP_kurtz : ∀ i, 1 ≤ i → i + 1 ≤ n →
      4 * P.coeff (i - 1) * P.coeff (i + 1) < P.coeff i ^ 2 := fun i hi1 hin ↦ by
    rw [hcoeff (i - 1) (by omega), hcoeff (i + 1) hin, hcoeff i (by omega)]
    exact hb_kurtz i hi1 hin
  obtain ⟨c, hc_anti, hc_pos, ha_anti, ha_neg, heval, hfac_c, hfac_a, hsymm⟩ :=
    exists_kurtz_reciprocal_roots hdeg hP_pos hP_kurtz
  have hlead : P.leadingCoeff = b n := by rw [leadingCoeff, hdeg, hcoeff n le_rfl]
  refine ⟨hdeg, kurtz_splits hdeg hP_pos hP_kurtz, kurtz_separable hdeg hP_pos hP_kurtz,
    kurtz_nodup_roots hdeg hP_pos hP_kurtz, kurtz_card_roots hdeg hP_pos hP_kurtz,
    kurtz_root_lt_zero hdeg hP_pos hP_kurtz, c, hc_anti, hc_pos, ha_anti, ha_neg, heval, ?_, ?_, ?_⟩
  · rwa [hcoeff 0 (Nat.zero_le n)] at hfac_c
  · rwa [hlead] at hfac_a
  · intro j hj; rw [hsymm j hj, hcoeff j hj, hcoeff 0 (Nat.zero_le n)]

end KurtzCriterion

/-! ### Sharpness of the constant `4` -/

section Sharpness

/-- **Sharpness of constant `4` (equality case)**: `P(X) = 1 + 2 X + X^2 = (1 + X)^2` has
strictly positive coefficients for `i ≤ 2` and satisfies `b₁² = 4 b₀ b₂`, yet `-1` is a root of
multiplicity `2`, so `P.roots` is not duplicate-free and `P` is not separable. -/
theorem kurtz_sharp_eq_four :
    let P : ℝ[X] := 1 + 2 * X + X ^ 2
    (∀ i ≤ 2, 0 < P.coeff i) ∧
      P.coeff 1 ^ 2 = 4 * P.coeff 0 * P.coeff 2 ∧
      P.rootMultiplicity (-1) = 2 ∧
      ¬ P.roots.Nodup ∧
      ¬ P.Separable := by
  intro P
  have hsq : P = (X - C (-1 : ℝ)) ^ 2 := by dsimp [P]; simp only [map_neg, map_one]; ring
  have hc0 : P.coeff 0 = 1 := by dsimp [P]; simp [coeff_X]
  have hc1 : P.coeff 1 = 2 := by dsimp [P]; simp [coeff_one, coeff_X]
  have hc2 : P.coeff 2 = 1 := by dsimp [P]; simp [coeff_one, coeff_X]
  have hpos : ∀ i ≤ 2, 0 < P.coeff i := fun i hi ↦ by
    rcases i with _ | _ | _ | i <;> [rw [hc0]; rw [hc1]; rw [hc2]; omega] <;> norm_num
  have hroots : P.roots = (-1 : ℝ) ::ₘ {(-1 : ℝ)} := by
    rw [hsq, sq, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C]
    rfl
  refine ⟨hpos, by rw [hc0, hc1, hc2]; norm_num, by rw [hsq, rootMultiplicity_X_sub_C_pow], ?_, ?_⟩
  · rw [hroots, Multiset.nodup_cons]; simp
  · intro hsep
    have hu : IsUnit (X - C (-1 : ℝ)) := hsep.squarefree (X - C (-1 : ℝ)) (by rw [hsq, sq])
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at hdeg; exact one_ne_zero hdeg

/-- **Sharpness of constant `4` (strictly smaller constant)**: for every `ε > 0`, the quadratic
`P(X) = 1 + 2 X + (1 + ε) X^2` has strictly positive coefficients for `i ≤ 2` and satisfies
`b₁² = (4 / (1 + ε)) b₀ b₂`, yet `P` is strictly positive everywhere on `ℝ` and does not split
over `ℝ`. -/
theorem kurtz_sharp_lt_four {ε : ℝ} (hε : 0 < ε) :
    let P : ℝ[X] := 1 + 2 * X + C (1 + ε) * X ^ 2
    (∀ i ≤ 2, 0 < P.coeff i) ∧
      P.coeff 1 ^ 2 = 4 / (1 + ε) * P.coeff 0 * P.coeff 2 ∧
      (∀ x : ℝ, 0 < P.eval x) ∧
      ¬ P.Splits := by
  intro P
  have hcoeff_gen : ∀ j, P.coeff j =
      (if j = 0 then 1 else 0) + 2 * (if j = 1 then 1 else 0) +
        (1 + ε) * (if j = 2 then 1 else 0) := fun j ↦ by
    rw [show P = 1 + 2 * X + C (1 + ε) * X ^ 2 from rfl, coeff_add, coeff_add, coeff_one,
      coeff_ofNat_mul, coeff_X, coeff_C_mul, coeff_X_pow]
  have hc0 : P.coeff 0 = 1 := by rw [hcoeff_gen]; norm_num
  have hc1 : P.coeff 1 = 2 := by rw [hcoeff_gen]; norm_num
  have hc2 : P.coeff 2 = 1 + ε := by rw [hcoeff_gen]; norm_num
  have hpos : ∀ i ≤ 2, 0 < P.coeff i := fun i hi ↦ by
    rcases i with _ | _ | _ | i
    · rw [hc0]; norm_num
    · rw [hc1]; norm_num
    · rw [hc2]; linarith
    · omega
  have heval_pos : ∀ x : ℝ, 0 < P.eval x := fun x ↦ by
    have hev : P.eval x = 1 + 2 * x + (1 + ε) * x ^ 2 := by dsimp [P]; simp
    have hsq : (1 + ε) * (1 + 2 * x + (1 + ε) * x ^ 2) = ((1 + ε) * x + 1) ^ 2 + ε := by ring
    rw [hev]; nlinarith [sq_nonneg ((1 + ε) * x + 1)]
  have hdeg : P.natDegree = 2 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
      (le_natDegree_of_ne_zero (n := 2) (by rw [hc2]; linarith))
    rw [hcoeff_gen]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  refine ⟨hpos, ?_, heval_pos, fun hsp ↦ ?_⟩
  · rw [hc0, hc1, hc2]; have : (1 + ε : ℝ) ≠ 0 := by linarith
    field_simp; ring
  · have hne : P ≠ 0 := fun h0 ↦ by have := heval_pos 0; rw [h0, eval_zero] at this; linarith
    have hcard : P.roots.card = 2 := by rw [← hsp.natDegree_eq_card_roots, hdeg]
    rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.roots.card) with ⟨r, hr⟩
    have hroot : P.eval r = 0 := (mem_roots hne).mp hr
    linarith [heval_pos r]

end Sharpness

end Polynomial
