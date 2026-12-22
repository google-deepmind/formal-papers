module

public import PaperLib.RingTheory.HabiroRing.QBinomialInt
public import Mathlib.Data.Rat.Floor

/-!
# Integer-Indexed $q$-Pochhammer Symbols, Bressoud Polynomials, and Positivity Conjecture

This module develops negative-index finite $q$-Pochhammer symbols
$(a; q)_{-n} = (a/q; q^{-1})_n^{-1}$ over fields, Bressoud's alternating $q$-binomial polynomial
family $G(N, M, \alpha, \beta, K, q)$, the geometric sum
$\sum_{i = 0}^{n - 1} 4^i = (4^n - 1)/3$, and the canonical statement of Bressoud's generalized
Borwein positivity conjecture (`QAnalogue.BressoudPositivityConjecture`, stated as a `Prop`
predicate under standard Lean axioms following the `RiemannHypothesis` pattern), together with
positive witnesses and boundary-sharpness disproofs at $K = 2$.

## Main declarations

- `QAnalogue.qPochhammerZ`: integer-indexed finite $q$-Pochhammer symbol over any field `K`,
  extending `QAnalogue.qPochhammer` to negative indices via $(a; q)_{-n} = (a/q; q^{-1})_n^{-1}$.
- `QAnalogue.bressoudExpRat`, `QAnalogue.bressoudExp`: rational and integer Bressoud quadratic
  exponent $K j \bigl((\alpha + \beta) j + (\alpha - \beta)\bigr) / 2$.
- `QAnalogue.bressoudG`, `QAnalogue.polyBressoudG`: Bressoud's generalized Borwein alternating sum
  $G(N, M, \alpha, \beta, K, q)$ over any commutative ring and its universal polynomial lift in
  $R[X]$.
- `QAnalogue.fourPowSum`: the exact geometric sum $\sum_{i = 0}^{n - 1} 4^i = (4^n - 1) / 3$ in
  $\mathbb{N}$.
- `QAnalogue.IsBressoudAdmissible`, `QAnalogue.BressoudPositivityConjecture`: canonical
  admissibility predicate (with strict inequalities at $K = 2$) and Bressoud's generalized Borwein
  positivity conjecture predicate.
- `QAnalogue.polyBressoudG_two_two_one_one_two_eq`,
  `QAnalogue.hasNonnegCoeffs_polyBressoudG_two_two_one_one_two`,
  `QAnalogue.hasNonnegCoeffs_polyBressoudG_three_two_one_two_three`,
  `QAnalogue.not_hasNonnegCoeffs_polyBressoudG_two_two_half_half_two`,
  `QAnalogue.not_hasNonnegCoeffs_polyBressoudG_two_two_three_halves_two`: unconditional positive
  admissible witnesses and $K = 2$ boundary-sharpness disproofs.

## References

* Alexander Berkovich, *Bressoud's identities for even moduli. New companions and related
  positivity results*, arXiv:2111.13994 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

section QPochhammerZ

variable {K : Type*} [Field K]

/-- Integer-indexed finite $q$-Pochhammer symbol over a field `K`: $(a; q)_n$ for $n \ge 0$, and
$(a / q; q^{-1})_{|n|}^{-1}$ for $n < 0$. -/
def qPochhammerZ (a q : K) (n : ℤ) : K :=
  if 0 ≤ n then qPochhammer a q n.natAbs
  else (qPochhammer (a / q) q⁻¹ n.natAbs)⁻¹

/-- Explicit unfolding of `QAnalogue.qPochhammerZ`. -/
lemma qPochhammerZ_def (a q : K) (n : ℤ) :
    qPochhammerZ a q n =
      if 0 ≤ n then qPochhammer a q n.natAbs
      else (qPochhammer (a / q) q⁻¹ n.natAbs)⁻¹ := rfl

/-- On natural numbers $n \in \mathbb{N}$, `QAnalogue.qPochhammerZ` agrees unconditionally with
`QAnalogue.qPochhammer`. -/
@[simp, grind =] lemma qPochhammerZ_natCast (a q : K) (n : ℕ) :
    qPochhammerZ a q (n : ℤ) = qPochhammer a q n := by
  simp [qPochhammerZ_def]

/-- Base evaluation $(a; q)_0 = 1$. -/
@[simp, grind =] lemma qPochhammerZ_zero (a q : K) : qPochhammerZ a q 0 = 1 := by
  simpa using qPochhammerZ_natCast a q 0

/-- Negative-natural evaluation $(a; q)_{-n} = (a / q; q^{-1})_n^{-1}$ for every $n \in \mathbb{N}$
over a field `K`. -/
lemma qPochhammerZ_neg_natCast (a q : K) (n : ℕ) :
    qPochhammerZ a q (-(n : ℤ)) = (qPochhammer (a / q) q⁻¹ n)⁻¹ := by
  cases n with
  | zero => simp
  | succ n =>
    rw [qPochhammerZ_def]
    split_ifs with h
    · omega
    · rw [Int.natAbs_neg, Int.natAbs_natCast]

/-- Negative-one evaluation $(a; q)_{-1} = (1 - a / q)^{-1}$. -/
@[simp, grind =] lemma qPochhammerZ_neg_one (a q : K) :
    qPochhammerZ a q (-1) = (1 - a / q)⁻¹ := by
  simpa using qPochhammerZ_neg_natCast a q 1

/-- Negative-successor evaluation $(a; q)_{-(n + 1)} = (a / q; q^{-1})_{n + 1}^{-1}$. -/
lemma qPochhammerZ_neg_succ (a q : K) (n : ℕ) :
    qPochhammerZ a q (-((n + 1 : ℕ) : ℤ)) = (qPochhammer (a / q) q⁻¹ (n + 1))⁻¹ :=
  qPochhammerZ_neg_natCast a q (n + 1)

/-- Successor identity $(a; q)_{n + 1} = (a; q)_n (1 - a q^n)$ for all $n \in \mathbb{Z}$ over a
field `K`, provided $q \ne 0$ and $1 - a q^n \ne 0$ when $n < 0$. -/
theorem qPochhammerZ_succ (a q : K) (hq : q ≠ 0) (n : ℤ)
    (hne : n < 0 → 1 - a * q ^ n ≠ 0) :
    qPochhammerZ a q (n + 1) = qPochhammerZ a q n * (1 - a * q ^ n) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
      qPochhammerZ_natCast, qPochhammerZ_natCast, qPochhammer_succ_right, zpow_natCast]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).natAbs, by omega⟩
    subst hm
    have hfac : 1 - a * q ^ (-((m + 1 : ℕ) : ℤ)) ≠ 0 := hne hn
    have hpow : (a / q) * q⁻¹ ^ m = a * q ^ (-((m + 1 : ℕ) : ℤ)) := by
      have hm1 : (-((m + 1 : ℕ) : ℤ)) = -1 + -(m : ℤ) := by omega
      rw [hm1, zpow_add₀ hq, zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]
      ring
    rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega,
      qPochhammerZ_neg_natCast, qPochhammerZ_neg_natCast, qPochhammer_succ_right, hpow,
      mul_inv, mul_assoc, inv_mul_cancel₀ hfac, mul_one]

end QPochhammerZ

section FourPowSum

/-- Exact geometric sum $4^0 + 4^1 + \cdots + 4^{n - 1} = (4^n - 1) / 3$ in $\mathbb{N}$. -/
def fourPowSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, 4 ^ i

/-- Explicit unfolding of `QAnalogue.fourPowSum`. -/
lemma fourPowSum_def (n : ℕ) : fourPowSum n = ∑ i ∈ Finset.range n, 4 ^ i := rfl

/-- Base case `QAnalogue.fourPowSum 0 = 0`. -/
@[simp, grind =] lemma fourPowSum_zero : fourPowSum 0 = 0 := rfl

/-- Unit evaluation `QAnalogue.fourPowSum 1 = 1`. -/
@[grind =] lemma fourPowSum_one : fourPowSum 1 = 1 := by
  simp [fourPowSum_def]

/-- Step recurrence `QAnalogue.fourPowSum (n + 1) = 4 * QAnalogue.fourPowSum n + 1`. -/
@[simp, grind =] lemma fourPowSum_succ (n : ℕ) : fourPowSum (n + 1) = 4 * fourPowSum n + 1 := by
  have hmul : ∑ i ∈ Finset.range n, 4 ^ (i + 1) = 4 * fourPowSum n := by
    rw [fourPowSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [fourPowSum_def, Finset.sum_range_succ', hmul, pow_zero]

/-- Exact clearing relation $3 \cdot \mathrm{fourPowSum}(n) + 1 = 4^n$. -/
lemma three_mul_fourPowSum (n : ℕ) : 3 * fourPowSum n + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [fourPowSum_succ, pow_succ']; omega

/-- Closed division formula $\mathrm{fourPowSum}(n) = (4^n - 1) / 3$. -/
lemma fourPowSum_eq_div (n : ℕ) : fourPowSum n = (4 ^ n - 1) / 3 := by
  have h := three_mul_fourPowSum n
  omega

end FourPowSum

section BressoudG

/-- Rational quadratic exponent $K j \bigl((\alpha + \beta) j + (\alpha - \beta)\bigr) / 2$ of
Bressoud's alternating $q$-binomial polynomial. -/
def bressoudExpRat (α β : ℚ) (K : ℕ) (j : ℤ) : ℚ :=
  (K : ℚ) * (j : ℚ) * ((α + β) * (j : ℚ) + (α - β)) / 2

/-- Explicit unfolding of `QAnalogue.bressoudExpRat`. -/
lemma bressoudExpRat_def (α β : ℚ) (K : ℕ) (j : ℤ) :
    bressoudExpRat α β K j = (K : ℚ) * (j : ℚ) * ((α + β) * (j : ℚ) + (α - β)) / 2 := rfl

/-- Integer exponent $|\lfloor K j ((\alpha + \beta) j + (\alpha - \beta)) / 2 \rfloor|$ for
Bressoud's alternating polynomial. When $\alpha K, \beta K \in \mathbb{N}$, the inner rational
quantity is automatically a nonnegative integer for every $j \in \mathbb{Z}$. -/
def bressoudExp (α β : ℚ) (K : ℕ) (j : ℤ) : ℕ :=
  ⌊bressoudExpRat α β K j⌋.natAbs

/-- Explicit unfolding of `QAnalogue.bressoudExp`. -/
lemma bressoudExp_def (α β : ℚ) (K : ℕ) (j : ℤ) :
    bressoudExp α β K j = ⌊bressoudExpRat α β K j⌋.natAbs := rfl

/-- Base evaluation of `QAnalogue.bressoudExpRat` at $j = 0$. -/
@[simp, grind =] lemma bressoudExpRat_zero_j (α β : ℚ) (K : ℕ) : bressoudExpRat α β K 0 = 0 := by
  simp [bressoudExpRat_def]

/-- Base evaluation of `QAnalogue.bressoudExp` at $j = 0$. -/
@[simp, grind =] lemma bressoudExp_zero_j (α β : ℚ) (K : ℕ) : bressoudExp α β K 0 = 0 := by
  simp [bressoudExp_def]

/-- Exact integer identity when $\alpha K = a$ and $\beta K = b$ for integers $a, b \in \mathbb{Z}$:
$\frac{K j ((\alpha + \beta) j + (\alpha - \beta))}{2} = a T(j) + b T(j - 1)$
with $T(j) = j(j + 1) / 2$. -/
lemma bressoudExpRat_eq_cast_of_mul {α β : ℚ} {K : ℕ} {a b : ℕ}
    (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ)) (j : ℤ) :
    bressoudExpRat α β K j =
      (((a : ℤ) * ((j * (j + 1) / 2 : ℤ)) + (b : ℤ) * ((j * (j - 1) / 2 : ℤ))) : ℤ) := by
  have ht1 : j * (j + 1) = 2 * (j * (j + 1) / 2) := by
    rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h : (r + r) * (r + r + 1) = 2 * (r * (2 * r + 1)) := by ring
      rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have h : (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) := by ring
      rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have ht2 : j * (j - 1) = 2 * (j * (j - 1) / 2) := by
    rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h : (r + r) * (r + r - 1) = 2 * (r * (2 * r - 1)) := by ring
      rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have h : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by ring
      rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hQ : 2 * bressoudExpRat α β K j =
      (a : ℚ) * ((j * (j + 1) : ℤ) : ℚ) + (b : ℚ) * ((j * (j - 1) : ℤ) : ℚ) := by
    rw [bressoudExpRat_def]
    push_cast
    calc
      2 * ((K : ℚ) * (j : ℚ) * ((α + β) * (j : ℚ) + (α - β)) / 2)
        = (α * (K : ℚ)) * ((j : ℚ) * ((j : ℚ) + 1)) +
            (β * (K : ℚ)) * ((j : ℚ) * ((j : ℚ) - 1)) := by ring
      _ = (a : ℚ) * ((j : ℚ) * ((j : ℚ) + 1)) +
            (b : ℚ) * ((j : ℚ) * ((j : ℚ) - 1)) := by rw [ha, hb]
  have ht1Q : ((j * (j + 1) : ℤ) : ℚ) = 2 * (((j * (j + 1) / 2 : ℤ) : ℚ)) := by
    exact_mod_cast ht1
  have ht2Q : ((j * (j - 1) : ℤ) : ℚ) = 2 * (((j * (j - 1) / 2 : ℤ) : ℚ)) := by
    exact_mod_cast ht2
  rw [ht1Q, ht2Q] at hQ
  push_cast
  linarith

private lemma int_mul_succ_ediv_two_nonneg (j : ℤ) : 0 ≤ j * (j + 1) / 2 := by
  have h : 0 ≤ j * (j + 1) := by
    rcases le_or_gt 0 j with hj | hj
    · exact mul_nonneg hj (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.ediv_nonneg h (by decide)

private lemma int_mul_pred_ediv_two_nonneg (j : ℤ) : 0 ≤ j * (j - 1) / 2 := by
  have h : 0 ≤ j * (j - 1) := by
    rcases le_or_gt j 0 with hj | hj
    · exact mul_nonneg_of_nonpos_of_nonpos hj (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact Int.ediv_nonneg h (by decide)

/-- Nonnegativity and integer evaluation of `QAnalogue.bressoudExp` when $\alpha K = a$ and
$\beta K = b$ for natural numbers $a, b \in \mathbb{N}$. -/
lemma bressoudExp_eq_of_mul {α β : ℚ} {K a b : ℕ}
    (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ)) (j : ℤ) :
    bressoudExp α β K j =
      a * (j * (j + 1) / 2).natAbs + b * (j * (j - 1) / 2).natAbs := by
  have hcast := bressoudExpRat_eq_cast_of_mul ha hb j
  have h1 := int_mul_succ_ediv_two_nonneg j
  have h2 := int_mul_pred_ediv_two_nonneg j
  have hnn : 0 ≤ (a : ℤ) * (j * (j + 1) / 2) + (b : ℤ) * (j * (j - 1) / 2) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg a) h1) (mul_nonneg (Nat.cast_nonneg b) h2)
  rw [bressoudExp_def, hcast, Int.floor_intCast]
  zify
  rw [abs_of_nonneg hnn, abs_of_nonneg h1, abs_of_nonneg h2]

/-- Rational exponent matching `QAnalogue.bressoudExp` when
$\alpha K = a, \beta K = b \in \mathbb{N}$. -/
lemma bressoudExp_nonneg_of_mul {α β : ℚ} {K a b : ℕ}
    (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ)) (j : ℤ) :
    ((bressoudExp α β K j : ℕ) : ℚ) = bressoudExpRat α β K j := by
  rw [bressoudExp_def, bressoudExpRat_eq_cast_of_mul ha hb j, Int.floor_intCast]
  have h1 := int_mul_succ_ediv_two_nonneg j
  have h2 := int_mul_pred_ediv_two_nonneg j
  have hnn : 0 ≤ (a : ℤ) * (j * (j + 1) / 2) + (b : ℤ) * (j * (j - 1) / 2) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg a) h1) (mul_nonneg (Nat.cast_nonneg b) h2)
  have hnat :
      ((((a : ℤ) * (j * (j + 1) / 2) + (b : ℤ) * (j * (j - 1) / 2)).natAbs : ℕ) : ℤ) =
        (a : ℤ) * (j * (j + 1) / 2) + (b : ℤ) * (j * (j - 1) / 2) :=
    Int.natAbs_of_nonneg hnn
  rw [← Int.cast_natCast, hnat]

section RingBressoudG

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Bressoud's alternating $q$-binomial polynomial $G(N, M, \alpha, \beta, K, q) =
\sum_{j = -\infty}^\infty (-1)^{|j|} q^{K j ((\alpha + \beta) j + (\alpha - \beta)) / 2}
  \binom{N + M}{N - K j}_q$ over any commutative ring `A` (returning `0` when $K = 0$). -/
def bressoudG (q : A) (N M : ℤ) (α β : ℚ) (K : ℕ) : A :=
  if K = 0 then 0
  else
    ∑ j ∈ Finset.Icc (-((N.natAbs + M.natAbs : ℕ) : ℤ)) ((N.natAbs + M.natAbs : ℕ) : ℤ),
      (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j *
        qBinomZ q (N + M) (N - (K : ℤ) * j)

/-- Explicit unfolding of `QAnalogue.bressoudG`. -/
lemma bressoudG_def (q : A) (N M : ℤ) (α β : ℚ) (K : ℕ) :
    bressoudG q N M α β K =
      if K = 0 then 0
      else
        ∑ j ∈ Finset.Icc (-((N.natAbs + M.natAbs : ℕ) : ℤ)) ((N.natAbs + M.natAbs : ℕ) : ℤ),
          (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j *
            qBinomZ q (N + M) (N - (K : ℤ) * j) := rfl

/-- Degenerate modulus vanishing `QAnalogue.bressoudG q N M α β 0 = 0`. -/
@[simp, grind =] lemma bressoudG_zero_right (q : A) (N M : ℤ) (α β : ℚ) :
    bressoudG q N M α β 0 = 0 := by
  simp [bressoudG_def]

/-- Vanishing `QAnalogue.bressoudG q N M α β K = 0` when $N + M < 0$. -/
lemma bressoudG_of_lt (q : A) {N M : ℤ} (hNM : N + M < 0) (α β : ℚ) (K : ℕ) :
    bressoudG q N M α β K = 0 := by
  rw [bressoudG_def]
  split_ifs with hK
  · rfl
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [qBinomZ_of_neg_left q hNM, mul_zero]

/-- Rewriting `QAnalogue.bressoudG` over any interval `Finset.Icc (-B') B'` with
$|N| + |M| \le B'$ whenever $0 < K$. -/
theorem bressoudG_eq_sum_Icc (q : A) (N M : ℤ) (α β : ℚ) {K : ℕ} (hK : 0 < K)
    (B' : ℕ) (hB : N.natAbs + M.natAbs ≤ B') :
    bressoudG q N M α β K =
      ∑ j ∈ Finset.Icc (-(B' : ℤ)) (B' : ℤ),
        (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j *
          qBinomZ q (N + M) (N - (K : ℤ) * j) := by
  rw [bressoudG_def]
  split_ifs with h0
  · exact False.elim (hK.ne' h0)
  · have hsub :
        Finset.Icc (-((N.natAbs + M.natAbs : ℕ) : ℤ)) ((N.natAbs + M.natAbs : ℕ) : ℤ) ⊆
          Finset.Icc (-(B' : ℤ)) (B' : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
    rw [Finset.mem_Icc] at hj hnot
    by_cases hNM : N + M < 0
    · rw [qBinomZ_of_neg_left q hNM, mul_zero]
    · have hNMnn : 0 ≤ N + M := by omega
      rcases lt_or_ge j (-((N.natAbs + M.natAbs : ℕ) : ℤ)) with hjl | hjr
      · have hmul : (K : ℤ) * j ≤ j := by nlinarith
        have hgt : N + M < N - (K : ℤ) * j := by omega
        rw [qBinomZ_of_lt q hgt, mul_zero]
      · have hjg : ((N.natAbs + M.natAbs : ℕ) : ℤ) < j := by omega
        have hmul : j ≤ (K : ℤ) * j := by nlinarith
        have hneg : N - (K : ℤ) * j < 0 := by omega
        rw [qBinomZ_of_neg_right q _ hneg, mul_zero]

/-- Rewriting `QAnalogue.bressoudG` over any larger `Finset.Icc (-B') B'` using an explicit integer
exponent function `e : ℤ → ℕ` matching `(K * j * ((α + β) * j + (α - β))) / 2` when $\alpha K,
\beta K \in \mathbb{N}$. -/
theorem bressoudG_eq_sum_Icc_of_mul_eq (q : A) (N M : ℤ) {α β : ℚ} {K a b : ℕ} (hK : 0 < K)
    (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ))
    (B' : ℕ) (hB : N.natAbs + M.natAbs ≤ B')
    (e : ℤ → ℕ) (he : ∀ j : ℤ, ((e j : ℕ) : ℚ) = bressoudExpRat α β K j) :
    bressoudG q N M α β K =
      ∑ j ∈ Finset.Icc (-(B' : ℤ)) (B' : ℤ),
        (-1 : A) ^ j.natAbs * q ^ e j * qBinomZ q (N + M) (N - (K : ℤ) * j) := by
  rw [bressoudG_eq_sum_Icc q N M α β hK B' hB]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : bressoudExp α β K j = e j := by
    have hq : ((bressoudExp α β K j : ℕ) : ℚ) = (e j : ℚ) := by
      rw [bressoudExp_nonneg_of_mul ha hb j, he j]
    exact_mod_cast hq
  rw [heq]

/-- Every ring homomorphism preserves `QAnalogue.bressoudG`. -/
lemma map_bressoudG (f : A →+* B) (q : A) (N M : ℤ) (α β : ℚ) (K : ℕ) :
    f (bressoudG q N M α β K) = bressoudG (f q) N M α β K := by
  rw [bressoudG_def, bressoudG_def]
  split_ifs
  · exact map_zero f
  · simp [map_qBinomZ]

end RingBressoudG

section PolyBressoudG
open scoped Polynomial

/-- Universal polynomial version of Bressoud's alternating sum $G(N, M, \alpha, \beta, K, X) \in
R[X]$ over any commutative ring `R`. -/
noncomputable def polyBressoudG (R : Type*) [CommRing R] (N M : ℤ) (α β : ℚ) (K : ℕ) : R[X] :=
  bressoudG (Polynomial.X : R[X]) N M α β K

/-- Explicit unfolding of `QAnalogue.polyBressoudG`. -/
lemma polyBressoudG_def (R : Type*) [CommRing R] (N M : ℤ) (α β : ℚ) (K : ℕ) :
    polyBressoudG R N M α β K = bressoudG (Polynomial.X : R[X]) N M α β K := rfl

/-- Evaluating `QAnalogue.polyBressoudG` at $q \in R$ recovers `QAnalogue.bressoudG`. -/
@[simp, grind =] lemma eval_polyBressoudG {R : Type*} [CommRing R] (q : R) (N M : ℤ)
    (α β : ℚ) (K : ℕ) :
    (polyBressoudG R N M α β K).eval q = bressoudG q N M α β K := by
  simpa [polyBressoudG_def] using
    map_bressoudG (Polynomial.evalRingHom q) (Polynomial.X : R[X]) N M α β K

/-- Algebra evaluation of `QAnalogue.polyBressoudG` at $q \in A$ recovers `QAnalogue.bressoudG`. -/
@[simp, grind =] lemma aeval_polyBressoudG {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : A) (N M : ℤ) (α β : ℚ) (K : ℕ) :
    Polynomial.aeval q (polyBressoudG R N M α β K) = bressoudG q N M α β K := by
  simpa [polyBressoudG_def] using
    map_bressoudG (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) N M α β K

/-- Mapping `QAnalogue.polyBressoudG` along a ring homomorphism $f : R \to+* S$. -/
@[simp, grind =] lemma map_polyBressoudG {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N M : ℤ) (α β : ℚ) (K : ℕ) :
    (polyBressoudG R N M α β K).map f = polyBressoudG S N M α β K := by
  simpa [polyBressoudG_def] using
    map_bressoudG (Polynomial.mapRingHom f) (Polynomial.X : R[X]) N M α β K

end PolyBressoudG

end BressoudG

section BressoudConjecture

/-- Canonical admissibility predicate for Bressoud's generalized Borwein positivity conjecture
(`N, M, α K, β K ∈ ℕ`, `K > 0`, `1 ≤ α + β ≤ 2K - 1`, `β - K ≤ N - M ≤ K - α`, with strict
inequalities when $K = 2$). -/
def IsBressoudAdmissible (N M : ℤ) (α β : ℚ) (K : ℕ) : Prop :=
  0 < K ∧ 0 ≤ N ∧ 0 ≤ M ∧ (∃ a b : ℕ, α * (K : ℚ) = a ∧ β * (K : ℚ) = b) ∧
    (if K = 2 then
      1 < α + β ∧ α + β < 2 * (K : ℚ) - 1 ∧
      β - (K : ℚ) < (N : ℚ) - M ∧ (N : ℚ) - M < (K : ℚ) - α
    else
      1 ≤ α + β ∧ α + β ≤ 2 * (K : ℚ) - 1 ∧
      β - (K : ℚ) ≤ (N : ℚ) - M ∧ (N : ℚ) - M ≤ (K : ℚ) - α)

/-- Explicit unfolding of `QAnalogue.IsBressoudAdmissible`. -/
lemma isBressoudAdmissible_def (N M : ℤ) (α β : ℚ) (K : ℕ) :
    IsBressoudAdmissible N M α β K ↔
      0 < K ∧ 0 ≤ N ∧ 0 ≤ M ∧ (∃ a b : ℕ, α * (K : ℚ) = a ∧ β * (K : ℚ) = b) ∧
        (if K = 2 then
          1 < α + β ∧ α + β < 2 * (K : ℚ) - 1 ∧
          β - (K : ℚ) < (N : ℚ) - M ∧ (N : ℚ) - M < (K : ℚ) - α
        else
          1 ≤ α + β ∧ α + β ≤ 2 * (K : ℚ) - 1 ∧
          β - (K : ℚ) ≤ (N : ℚ) - M ∧ (N : ℚ) - M ≤ (K : ℚ) - α) := Iff.rfl

/-- Characterization of `QAnalogue.IsBressoudAdmissible` for $K \ne 2$. -/
lemma isBressoudAdmissible_of_ne_two {N M : ℤ} {α β : ℚ} {K : ℕ} (hK2 : K ≠ 2) :
    IsBressoudAdmissible N M α β K ↔
      0 < K ∧ 0 ≤ N ∧ 0 ≤ M ∧ (∃ a b : ℕ, α * (K : ℚ) = a ∧ β * (K : ℚ) = b) ∧
        1 ≤ α + β ∧ α + β ≤ 2 * (K : ℚ) - 1 ∧
        β - (K : ℚ) ≤ (N : ℚ) - M ∧ (N : ℚ) - M ≤ (K : ℚ) - α := by
  simp [isBressoudAdmissible_def, hK2]

/-- Characterization of `QAnalogue.IsBressoudAdmissible` for $K = 2$. -/
lemma isBressoudAdmissible_of_two (N M : ℤ) (α β : ℚ) :
    IsBressoudAdmissible N M α β 2 ↔
      0 ≤ N ∧ 0 ≤ M ∧ (∃ a b : ℕ, α * 2 = a ∧ β * 2 = b) ∧
        1 < α + β ∧ α + β < 3 ∧
        β - 2 < (N : ℚ) - M ∧ (N : ℚ) - M < 2 - α := by
  rw [isBressoudAdmissible_def]
  simp only [reduceIte]
  have htwo : 2 * ((2 : ℕ) : ℚ) - 1 = 3 := by norm_num
  rw [htwo]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by decide, h⟩⟩

/-- Extraction of modulus positivity from `QAnalogue.IsBressoudAdmissible`. -/
lemma isBressoudAdmissible_pos {N M : ℤ} {α β : ℚ} {K : ℕ}
    (h : IsBressoudAdmissible N M α β K) : 0 < K := by
  rw [isBressoudAdmissible_def] at h
  exact h.1

/-- Canonical open conjecture predicate (`Prop` under standard Lean axioms): Bressoud's generalized
Borwein positivity conjecture asserting that for every admissible tuple $(N, M, \alpha, \beta, K)$,
the polynomial $G(N, M, \alpha, \beta, K, X) \in \mathbb{Z}[X]$ has nonnegative coefficients. -/
def BressoudPositivityConjecture : Prop :=
  ∀ (N M : ℤ) (α β : ℚ) (K : ℕ), IsBressoudAdmissible N M α β K →
    (polyBressoudG ℤ N M α β K).HasNonnegCoeffs

/-- Explicit unfolding of `QAnalogue.BressoudPositivityConjecture`. -/
lemma bressoudPositivityConjecture_def :
    BressoudPositivityConjecture ↔
      ∀ (N M : ℤ) (α β : ℚ) (K : ℕ), IsBressoudAdmissible N M α β K →
        (polyBressoudG ℤ N M α β K).HasNonnegCoeffs := Iff.rfl

end BressoudConjecture

section ConcreteWitnesses
open scoped Polynomial

private lemma qBinom_four_zero : qBinomZ (Polynomial.X : ℤ[X]) 4 0 = 1 :=
  qBinomZ_zero_right _ (by omega)

private lemma qBinom_four_four : qBinomZ (Polynomial.X : ℤ[X]) 4 4 = 1 :=
  qBinomZ_self _ (by omega)

private lemma qBinom_four_one :
    qBinomZ (Polynomial.X : ℤ[X]) 4 1 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [qBinomZ_one_right _ (by omega)]
  simp [qInt_succ]

private lemma qBinom_four_three :
    qBinomZ (Polynomial.X : ℤ[X]) 4 3 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [← qBinomZ_sub_self _ 4 3, show (4 : ℤ) - 3 = 1 by rfl, qBinom_four_one]

private lemma qBinom_four_two :
    qBinomZ (Polynomial.X : ℤ[X]) 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simpa [polyQBinomZ_def] using polyQBinomZ_four_two_eq

private lemma bressoudG_eq_sum_neg_one_to_one {q : ℤ[X]} {N M : ℤ} {α β : ℚ} {K a b : ℕ}
    (hK : 0 < K) (hNK : N < 2 * (K : ℤ))
    (hMK : M < 2 * (K : ℤ)) (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ))
    (e : ℤ → ℕ) (he : ∀ j : ℤ, ((e j : ℕ) : ℚ) = bressoudExpRat α β K j) :
    bressoudG q N M α β K =
      (-1 : ℤ[X]) * q ^ e (-1) * qBinomZ q (N + M) (N + (K : ℤ)) +
        q ^ e 0 * qBinomZ q (N + M) N +
        (-1 : ℤ[X]) * q ^ e 1 * qBinomZ q (N + M) (N - (K : ℤ)) := by
  let B' : ℕ := max 1 (N.natAbs + M.natAbs)
  rw [bressoudG_eq_sum_Icc_of_mul_eq q N M hK ha hb B' (le_max_right _ _) e he]
  have hsub : Finset.Icc (-1 : ℤ) 1 ⊆ Finset.Icc (-(B' : ℤ)) (B' : ℤ) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, pow_one, pow_zero, one_mul,
      neg_one_mul]
    rw [show (N - (K : ℤ) * (-1 : ℤ)) = N + (K : ℤ) by ring, mul_zero, sub_zero, mul_one]
    ring
  · intro j _ hj
    rw [Finset.mem_Icc] at hj
    have hj2 : j ≤ -2 ∨ 2 ≤ j := by omega
    rcases hj2 with hle | hge
    · have hgt : N + M < N - (K : ℤ) * j := by nlinarith
      rw [qBinomZ_of_lt q hgt, mul_zero]
    · have hneg : N - (K : ℤ) * j < 0 := by nlinarith
      rw [qBinomZ_of_neg_right q _ hneg, mul_zero]

/-- Positive admissible evaluation: $G(2, 2, 1, 1, 2, X) = 1 + X + X^3 + X^4$ in
$\mathbb{Z}[X]$. -/
theorem polyBressoudG_two_two_one_one_two_eq :
    polyBressoudG ℤ 2 2 1 1 2 =
      1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have he : ∀ j : ℤ, ((2 * (j * j).natAbs : ℕ) : ℚ) = bressoudExpRat 1 1 2 j := by
    intro j
    rw [bressoudExpRat_def]
    have hnn : 0 ≤ j * j := mul_self_nonneg j
    have hj : ((j * j).natAbs : ℤ) = j * j := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast]
    push_cast [hj]
    ring
  rw [polyBressoudG_def, bressoudG_eq_sum_neg_one_to_one (K := 2) (a := 2) (b := 2)
    (by decide) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j ↦ 2 * (j * j).natAbs) he]
  rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + ((2 : ℕ) : ℤ) = 4 by rfl,
    show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by rfl,
    show 2 * ((-1 : ℤ) * (-1)).natAbs = 2 by decide,
    show 2 * ((0 : ℤ) * 0).natAbs = 0 by decide,
    show 2 * ((1 : ℤ) * 1).natAbs = 2 by decide,
    qBinom_four_four, qBinom_four_zero, qBinom_four_two]
  ring

/-- Positive non-vacuity witness at $K = 2$: $(2, 2, 1, 1, 2)$ satisfies
`QAnalogue.IsBressoudAdmissible` and has nonnegative polynomial coefficients. -/
theorem hasNonnegCoeffs_polyBressoudG_two_two_one_one_two :
    IsBressoudAdmissible 2 2 1 1 2 ∧ (polyBressoudG ℤ 2 2 1 1 2).HasNonnegCoeffs := by
  refine ⟨?_, ?_⟩
  · rw [isBressoudAdmissible_of_two]
    exact ⟨by omega, by omega, ⟨2, 2, by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [polyBressoudG_two_two_one_one_two_eq]
    exact ((Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)).add (Polynomial.hasNonnegCoeffs_X_pow 4)

/-- Positive non-vacuity witness at $K = 3$: $(3, 2, 1, 2, 3)$ satisfies
`QAnalogue.IsBressoudAdmissible` and has nonnegative polynomial coefficients. -/
theorem hasNonnegCoeffs_polyBressoudG_three_two_one_two_three :
    IsBressoudAdmissible 3 2 1 2 3 ∧ (polyBressoudG ℤ 3 2 1 2 3).HasNonnegCoeffs := by
  refine ⟨?_, ?_⟩
  · rw [isBressoudAdmissible_of_ne_two (by decide)]
    exact ⟨by decide, by omega, by omega, ⟨3, 6, by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have he : ∀ j : ℤ, ((3 * ((3 * j * j - j) / 2).natAbs : ℕ) : ℚ) = bressoudExpRat 1 2 3 j := by
      intro j
      rw [bressoudExpRat_def]
      have hdiv : 3 * j * j - j = 2 * ((3 * j * j - j) / 2) := by
        rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have h : 3 * (r + r) * (r + r) - (r + r) = 2 * (6 * r * r - r) := by ring
          rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
        · have h : 3 * (2 * r + 1) * (2 * r + 1) - (2 * r + 1) =
            2 * (6 * r * r + 5 * r + 1) := by ring
          rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hnn : 0 ≤ (3 * j * j - j) / 2 := by
        have hpos : 0 ≤ 3 * j * j - j := by
          rcases le_or_gt j 0 with hj | hj
          · nlinarith
          · have : 1 ≤ j := hj; nlinarith
        omega
      have hq : (((3 * j * j - j) / 2).natAbs : ℤ) = (3 * j * j - j) / 2 :=
        Int.natAbs_of_nonneg hnn
      have hq2 : ((((3 * ((3 * j * j - j) / 2).natAbs : ℕ) : ℤ) : ℚ)) =
          ((3 * ((3 * j * j - j) : ℤ) : ℤ) : ℚ) / 2 := by
        push_cast [hq]
        have hcast : ((2 * ((3 * j * j - j) / 2) : ℤ) : ℚ) = ((3 * j * j - j : ℤ) : ℚ) := by
          rw [← hdiv]
        push_cast at hcast
        linarith
      rw [← Int.cast_natCast, hq2]
      push_cast
      ring
    have hpoly : polyBressoudG ℤ 3 2 1 2 3 =
        1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
      rw [polyBressoudG_def, bressoudG_eq_sum_neg_one_to_one (K := 3) (a := 3) (b := 6)
        (by decide) (by omega) (by omega)
        (by norm_num) (by norm_num) (fun j ↦ 3 * ((3 * j * j - j) / 2).natAbs) he]
      have h53 : qBinomZ (Polynomial.X : ℤ[X]) 5 3 =
          1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
            2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
          qBinomZ_natCast, qBinom_succ_succ,
          ← qBinomZ_natCast _ 4 3, ← qBinomZ_natCast _ 4 2]
        simp only [Nat.cast_ofNat]
        rw [qBinom_four_three, qBinom_four_two]
        ring
      have h50 : qBinomZ (Polynomial.X : ℤ[X]) 5 0 = 1 := qBinomZ_zero_right _ (by omega)
      have h56 : qBinomZ (Polynomial.X : ℤ[X]) 5 6 = 0 := qBinomZ_of_lt _ (by omega)
      rw [show (3 : ℤ) + 2 = 5 by rfl, show (3 : ℤ) + ((3 : ℕ) : ℤ) = 6 by rfl,
        show (3 : ℤ) - ((3 : ℕ) : ℤ) = 0 by rfl,
        show 3 * ((3 * (-1 : ℤ) * (-1) - (-1)) / 2).natAbs = 6 by decide,
        show 3 * ((3 * (0 : ℤ) * 0 - 0) / 2).natAbs = 0 by decide,
        show 3 * ((3 * (1 : ℤ) * 1 - 1) / 2).natAbs = 3 by decide,
        h53, h50, h56]
      ring
    rw [hpoly]
    exact ((((((Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X).add
      ((Polynomial.hasNonnegCoeffs_C (by norm_num : (0 : ℤ) ≤ 2)).mul
        (Polynomial.hasNonnegCoeffs_X_pow 2))).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)).add
      ((Polynomial.hasNonnegCoeffs_C (by norm_num : (0 : ℤ) ≤ 2)).mul
        (Polynomial.hasNonnegCoeffs_X_pow 4))).add
      (Polynomial.hasNonnegCoeffs_X_pow 5)).add
      (Polynomial.hasNonnegCoeffs_X_pow 6))

/-- Sharpness witness for strictness of $1 < \alpha + \beta$ at $K = 2$: even though
$(2, 2, 1/2, 1/2, 2)$ satisfies $1 \le \alpha + \beta \le 3$ and the strict interval
$\beta - 2 < N - M < 2 - \alpha$, we have
$G(2, 2, 1/2, 1/2, 2, X) = 1 - X + 2 X^2 + X^3 + X^4$ with $X$-coefficient $-1$. -/
theorem not_hasNonnegCoeffs_polyBressoudG_two_two_half_half_two :
    ¬ (polyBressoudG ℤ 2 2 (1 / 2) (1 / 2) 2).HasNonnegCoeffs := by
  have hrat : ∀ j : ℤ, (((j * j).natAbs : ℕ) : ℚ) = bressoudExpRat (1 / 2) (1 / 2) 2 j := by
    intro j
    rw [bressoudExpRat_def]
    have hnn : 0 ≤ j * j := mul_self_nonneg j
    have hj : ((j * j).natAbs : ℤ) = j * j := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast, hj]
    push_cast
    ring
  have hpoly : polyBressoudG ℤ 2 2 (1 / 2) (1 / 2) 2 =
      1 - Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [polyBressoudG_def, bressoudG_eq_sum_neg_one_to_one (K := 2) (a := 1) (b := 1)
      (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) (fun j ↦ (j * j).natAbs) hrat]
    rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + ((2 : ℕ) : ℤ) = 4 by rfl,
      show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by rfl,
      show ((-1 : ℤ) * (-1)).natAbs = 1 by decide,
      show ((0 : ℤ) * 0).natAbs = 0 by decide,
      show ((1 : ℤ) * 1).natAbs = 1 by decide,
      qBinom_four_four, qBinom_four_zero, qBinom_four_two]
    ring
  intro h
  have hc := h 1
  rw [hpoly] at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
  norm_num at hc

/-- Sharpness witness for strictness of $\alpha + \beta < 2K - 1$ at $K = 2$: even though
$(2, 2, 3/2, 3/2, 2)$ satisfies $1 \le \alpha + \beta \le 3$ and the strict interval
$\beta - 2 < N - M < 2 - \alpha$, we have
$G(2, 2, 3/2, 3/2, 2, X) = 1 + X + 2 X^2 - X^3 + X^4$ with $X^3$-coefficient $-1$. -/
theorem not_hasNonnegCoeffs_polyBressoudG_two_two_three_halves_two :
    ¬ (polyBressoudG ℤ 2 2 (3 / 2) (3 / 2) 2).HasNonnegCoeffs := by
  have hrat : ∀ j : ℤ, ((3 * (j * j).natAbs : ℕ) : ℚ) = bressoudExpRat (3 / 2) (3 / 2) 2 j := by
    intro j
    rw [bressoudExpRat_def]
    have hnn : 0 ≤ j * j := mul_self_nonneg j
    have hj : ((j * j).natAbs : ℤ) = j * j := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast]
    push_cast [hj]
    ring
  have hpoly : polyBressoudG ℤ 2 2 (3 / 2) (3 / 2) 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [polyBressoudG_def, bressoudG_eq_sum_neg_one_to_one (K := 2) (a := 3) (b := 3)
      (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) (fun j ↦ 3 * (j * j).natAbs) hrat]
    rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + ((2 : ℕ) : ℤ) = 4 by rfl,
      show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by rfl,
      show 3 * ((-1 : ℤ) * (-1)).natAbs = 3 by decide,
      show 3 * ((0 : ℤ) * 0).natAbs = 0 by decide,
      show 3 * ((1 : ℤ) * 1).natAbs = 3 by decide,
      qBinom_four_four, qBinom_four_zero, qBinom_four_two]
    ring
  intro h
  have hc := h 3
  rw [hpoly] at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
  norm_num at hc

end ConcreteWitnesses

end QAnalogue
