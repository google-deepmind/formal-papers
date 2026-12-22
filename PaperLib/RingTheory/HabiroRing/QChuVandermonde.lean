module

public import PaperLib.RingTheory.HabiroRing.QBinomialInt

/-!
# Triangular Integers, $q$-Chu–Vandermonde, and Burge's Lemma

This module builds the integer-indexed Gaussian $q$-binomial algebra underlying Burge's binary
transform: triangular integers $T(j) = j(j + 1) / 2$, unconditional $q$-binomial regrouping
identities over any semiring, the finite $q$-Chu–Vandermonde identity over any commutative semiring,
and Burge's quadratic summation lemma in universal shifted polynomial, bilateral field, and
one-sided semiring forms, together with positive and sharpness concrete witnesses.

## Main declarations

- `QAnalogue.triInt`, `QAnalogue.two_mul_triInt`, `QAnalogue.triInt_nonneg`: triangular integers
  $T(j) = j(j + 1) / 2 \ge 0$ for $j \in \mathbb{Z}$.
- `QAnalogue.qBinomZ_mul_qBinomZ_add`, `QAnalogue.qBinomZ_mul_qBinomZ_eq`,
  `QAnalogue.qBinomZ_mul_qBinomZ_sub`: unconditional $q$-binomial regrouping identities over any
  semiring.
- `QAnalogue.sum_qBinomZ_cauchy`, `QAnalogue.sum_qBinomZ_cauchy_eq_Icc`,
  `QAnalogue.sum_qBinomZ_cauchy_dual`: the finite $q$-Chu–Vandermonde identity over any
  commutative semiring.
- `QAnalogue.burge_poly_shifted`, `QAnalogue.burge_sum_bilateral`, `QAnalogue.burge_sum_range`,
  `QAnalogue.burge_sum_zero`: Burge's summation identity in universal shifted polynomial,
  unrestricted bilateral field, and one-sided semiring forms.
- `QAnalogue.burge_sum_range_pos_witness`, `QAnalogue.not_burge_sum_range_neg_exp_witness`:
  positive evaluation of `QAnalogue.burge_sum_range` and sharpness witness for its one-sided
  range constraint $j + \alpha \le 0 \lor \beta \le j$.

## References

* Alexander Berkovich, *Bressoud's identities for even moduli. New companions and related
  positivity results*, arXiv:2111.13994 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

section TriangularNumbers

/-- The triangular integer $T(j) = j(j + 1) / 2$ for $j \in \mathbb{Z}$. -/
def triInt (j : ℤ) : ℤ := j * (j + 1) / 2

/-- Explicit unfolding of `QAnalogue.triInt`. -/
lemma triInt_def (j : ℤ) : triInt j = j * (j + 1) / 2 := rfl

/-- Doubling identity $2 T(j) = j(j + 1)$ for every integer $j \in \mathbb{Z}$. -/
lemma two_mul_triInt (j : ℤ) : 2 * triInt j = j * (j + 1) := by
  rw [triInt_def]
  rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h : (r + r) * (r + r + 1) = 2 * (r * (2 * r + 1)) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  · have h : (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Every triangular integer satisfies $0 \le T(j)$ for $j \in \mathbb{Z}$. -/
lemma triInt_nonneg (j : ℤ) : 0 ≤ triInt j := by
  have h1 := two_mul_triInt j
  have h2 : 0 ≤ j * (j + 1) := by
    rcases le_or_gt 0 j with hj | hj
    · exact mul_nonneg hj (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  linarith

/-- Base evaluation $T(0) = 0$. -/
@[simp, grind =] lemma triInt_zero : triInt 0 = 0 := rfl

/-- Unit evaluation $T(1) = 1$. -/
@[simp, grind =] lemma triInt_one : triInt 1 = 1 := rfl

/-- Negative-one evaluation $T(-1) = 0$. -/
@[simp, grind =] lemma triInt_neg_one : triInt (-1) = 0 := rfl

/-- On natural numbers $n \in \mathbb{N}$, $T(n) = \binom{n + 1}{2}$. -/
@[simp, grind =] lemma triInt_natCast (n : ℕ) :
    triInt (n : ℤ) = (((n + 1).choose 2 : ℕ) : ℤ) := by
  have h1 := two_mul_triInt (n : ℤ)
  have h2 : 2 * (n + 1).choose 2 = n * (n + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h2z : (2 : ℤ) * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast h2
  linarith

/-- Step recurrence $T(j + 1) = T(j) + (j + 1)$ for $j \in \mathbb{Z}$. -/
lemma triInt_succ (j : ℤ) : triInt (j + 1) = triInt j + (j + 1) := by
  have h1 := two_mul_triInt j
  have h2 := two_mul_triInt (j + 1)
  linarith

/-- Reflection symmetry $T(-j - 1) = T(j)$ for $j \in \mathbb{Z}$. -/
lemma triInt_neg_sub_one (j : ℤ) : triInt (-j - 1) = triInt j := by
  have h1 := two_mul_triInt (-j - 1)
  have h2 := two_mul_triInt j
  linarith

/-- Negation identity $T(-j) = T(j - 1)$ for $j \in \mathbb{Z}$. -/
lemma triInt_neg (j : ℤ) : triInt (-j) = triInt (j - 1) := by
  have h1 := two_mul_triInt (-j)
  have h2 := two_mul_triInt (j - 1)
  linarith

end TriangularNumbers

section BinomialRegrouping

variable {A : Type*} [Semiring A]

/-- Unconditional $q$-binomial regrouping identity over any semiring `A`:
$\binom{n}{r + k}_q \binom{r + k}{r}_q = \binom{n}{r}_q \binom{n - r}{k}_q$
for all $n, r, k \in \mathbb{Z}$. -/
theorem qBinomZ_mul_qBinomZ_add (q : A) (n r k : ℤ) :
    qBinomZ q n (r + k) * qBinomZ q (r + k) r = qBinomZ q n r * qBinomZ q (n - r) k := by
  by_cases hrk : 0 ≤ r ∧ 0 ≤ k ∧ r + k ≤ n
  · rcases hrk with ⟨hr, hk, hrkn⟩
    obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨n₀, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    have hle : r₀ + k₀ ≤ n₀ := by omega
    have hrk_cast : (r₀ : ℤ) + (k₀ : ℤ) = ((r₀ + k₀ : ℕ) : ℤ) := by push_cast; rfl
    have hsub_cast : (n₀ : ℤ) - (r₀ : ℤ) = ((n₀ - r₀ : ℕ) : ℤ) := by omega
    rw [hrk_cast, qBinomZ_natCast, qBinomZ_natCast, qBinomZ_natCast, hsub_cast, qBinomZ_natCast]
    have h1 : qMultinom q [n₀ - r₀ - k₀, r₀, k₀] =
        qBinom q n₀ (r₀ + k₀) * qBinom q (r₀ + k₀) r₀ := by
      rw [qMultinom_cons, qMultinom_pair]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [show n₀ - r₀ - k₀ + (r₀ + k₀) = n₀ by omega,
        ← qBinom_sub_self q (by omega : n₀ - r₀ - k₀ ≤ n₀),
        show n₀ - (n₀ - r₀ - k₀) = r₀ + k₀ by omega]
    have h2 : qMultinom q [r₀, k₀, n₀ - r₀ - k₀] =
        qBinom q n₀ r₀ * qBinom q (n₀ - r₀) k₀ := by
      rw [qMultinom_cons, qMultinom_pair]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [show r₀ + (k₀ + (n₀ - r₀ - k₀)) = n₀ by omega,
        show k₀ + (n₀ - r₀ - k₀) = n₀ - r₀ by omega]
    have hperm : ([n₀ - r₀ - k₀, r₀, k₀] : List ℕ).Perm [r₀, k₀, n₀ - r₀ - k₀] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    rw [← h1, ← h2]
    exact qMultinom_perm q hperm
  · push Not at hrk
    rcases lt_or_ge r 0 with hr_neg | hr_nn
    · rw [qBinomZ_of_neg_right q _ hr_neg, qBinomZ_of_neg_right q _ hr_neg, mul_zero, zero_mul]
    · rcases lt_or_ge k 0 with hk_neg | hk_nn
      · rw [qBinomZ_of_lt q (by omega : r + k < r), qBinomZ_of_neg_right q _ hk_neg,
          mul_zero, mul_zero]
      · have hgt : n < r + k := hrk hr_nn hk_nn
        rw [qBinomZ_of_lt q hgt, qBinomZ_of_lt q (by omega : n - r < k), zero_mul, mul_zero]

/-- Unconditional product-chain identity over any semiring `A`:
$\binom{n}{a}_q \binom{a}{b}_q = \binom{n}{b}_q \binom{n - b}{a - b}_q$
for all $n, a, b \in \mathbb{Z}$. -/
theorem qBinomZ_mul_qBinomZ_eq (q : A) (n a b : ℤ) :
    qBinomZ q n a * qBinomZ q a b = qBinomZ q n b * qBinomZ q (n - b) (a - b) := by
  simpa [add_sub_cancel] using qBinomZ_mul_qBinomZ_add q n b (a - b)

/-- Unconditional symmetric absorption identity over any semiring `A`:
$\binom{n}{a}_q \binom{n - a}{b}_q = \binom{n}{b}_q \binom{n - b}{a}_q$
for all $n, a, b \in \mathbb{Z}$. -/
theorem qBinomZ_mul_qBinomZ_sub (q : A) (n a b : ℤ) :
    qBinomZ q n a * qBinomZ q (n - a) b = qBinomZ q n b * qBinomZ q (n - b) a := by
  rw [← qBinomZ_mul_qBinomZ_add q n a b, ← qBinomZ_mul_qBinomZ_add q n b a,
    add_comm b a, ← qBinomZ_sub_self q (a + b) a, show a + b - a = b by omega]

end BinomialRegrouping

section QChuVandermonde

variable {A : Type*} [CommSemiring A]

/-- Finite $q$-Chu–Vandermonde identity over any commutative semiring `A`: for $n_1, n_2 \in
\mathbb{N}$ and $s \in \mathbb{Z}$,
$\sum_{k = 0}^{n_1} q^{|k (n_2 - s + k)|} \binom{n_1}{k}_q \binom{n_2}{s - k}_q =
\binom{n_1 + n_2}{s}_q$. -/
theorem sum_qBinomZ_cauchy (q : A) (n₁ n₂ : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (n₁ : ℤ),
      q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
        qBinomZ q (n₁ : ℤ) k * qBinomZ q (n₂ : ℤ) (s - k) =
      qBinomZ q ((n₁ + n₂ : ℕ) : ℤ) s := by
  induction n₁ generalizing s with
  | zero => simp
  | succ n₁ ih =>
    have hsplit : ∀ k ∈ Finset.Icc (0 : ℤ) ((n₁ + 1 : ℕ) : ℤ),
        q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
          qBinomZ q ((n₁ + 1 : ℕ) : ℤ) k * qBinomZ q (n₂ : ℤ) (s - k) =
        q ^ (k * ((n₂ : ℤ) - s + k)).natAbs * qBinomZ q (n₁ : ℤ) k * qBinomZ q (n₂ : ℤ) (s - k) +
        q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
          (q ^ (((n₁ + 1 : ℕ) : ℤ) - k).natAbs * qBinomZ q (n₁ : ℤ) (k - 1)) *
          qBinomZ q (n₂ : ℤ) (s - k) := by
      intro k _
      rw [qBinomZ_recurrence_dual_of_pos q (by omega : 0 < ((n₁ + 1 : ℕ) : ℤ)) k,
        show ((n₁ + 1 : ℕ) : ℤ) - 1 = (n₁ : ℤ) by omega]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hfirst :
        ∑ k ∈ Finset.Icc (0 : ℤ) ((n₁ + 1 : ℕ) : ℤ),
          q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
            qBinomZ q (n₁ : ℤ) k * qBinomZ q (n₂ : ℤ) (s - k) =
          qBinomZ q ((n₁ + n₂ : ℕ) : ℤ) s := by
      have hsub : Finset.Icc (0 : ℤ) (n₁ : ℤ) ⊆ Finset.Icc (0 : ℤ) ((n₁ + 1 : ℕ) : ℤ) :=
        Finset.Icc_subset_Icc le_rfl (by omega)
      rw [← Finset.sum_subset hsub]
      · exact ih s
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        rw [qBinomZ_of_lt q (by omega : (n₁ : ℤ) < k), mul_zero, zero_mul]
    have hsecond :
        ∑ k ∈ Finset.Icc (0 : ℤ) ((n₁ + 1 : ℕ) : ℤ),
          q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
            (q ^ (((n₁ + 1 : ℕ) : ℤ) - k).natAbs * qBinomZ q (n₁ : ℤ) (k - 1)) *
            qBinomZ q (n₂ : ℤ) (s - k) =
          q ^ (((n₁ + n₂ + 1 : ℕ) : ℤ) - s).natAbs *
            qBinomZ q ((n₁ + n₂ : ℕ) : ℤ) (s - 1) := by
      have hshift :
          ∑ k ∈ Finset.Icc (0 : ℤ) ((n₁ + 1 : ℕ) : ℤ),
            q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
              (q ^ (((n₁ + 1 : ℕ) : ℤ) - k).natAbs * qBinomZ q (n₁ : ℤ) (k - 1)) *
              qBinomZ q (n₂ : ℤ) (s - k) =
          ∑ j ∈ Finset.Icc (-1 : ℤ) (n₁ : ℤ),
            q ^ ((j + 1) * ((n₂ : ℤ) - s + (j + 1))).natAbs *
              (q ^ (((n₁ + 1 : ℕ) : ℤ) - (j + 1)).natAbs * qBinomZ q (n₁ : ℤ) j) *
              qBinomZ q (n₂ : ℤ) (s - 1 - j) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
            by ring⟩)
          (fun k _ ↦ by rw [show k - 1 + 1 = k by ring, show s - 1 - (k - 1) = s - k by ring])
      rw [hshift]
      have hsub : Finset.Icc (0 : ℤ) (n₁ : ℤ) ⊆ Finset.Icc (-1 : ℤ) (n₁ : ℤ) :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      rw [← Finset.sum_subset hsub]
      · have hterm : ∀ j ∈ Finset.Icc (0 : ℤ) (n₁ : ℤ),
            q ^ ((j + 1) * ((n₂ : ℤ) - s + (j + 1))).natAbs *
              (q ^ (((n₁ + 1 : ℕ) : ℤ) - (j + 1)).natAbs * qBinomZ q (n₁ : ℤ) j) *
              qBinomZ q (n₂ : ℤ) (s - 1 - j) =
            q ^ (((n₁ + n₂ + 1 : ℕ) : ℤ) - s).natAbs *
              (q ^ (j * ((n₂ : ℤ) - (s - 1) + j)).natAbs *
                qBinomZ q (n₁ : ℤ) j * qBinomZ q (n₂ : ℤ) (s - 1 - j)) := by
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          by_cases hcond : 0 ≤ s - 1 - j ∧ s - 1 - j ≤ n₂
          · have ha1 : 0 ≤ (j + 1) * ((n₂ : ℤ) - s + (j + 1)) := by
              have hc : 0 ≤ (n₂ : ℤ) - s + (j + 1) := by omega
              exact mul_nonneg (by omega) hc
            have ha2 : 0 ≤ ((n₁ + 1 : ℕ) : ℤ) - (j + 1) := by omega
            have ha3 : 0 ≤ ((n₁ + n₂ + 1 : ℕ) : ℤ) - s := by omega
            have ha4 : 0 ≤ j * ((n₂ : ℤ) - (s - 1) + j) := by
              have hc : 0 ≤ (n₂ : ℤ) - (s - 1) + j := by omega
              exact mul_nonneg hj'.1 hc
            have hexp :
                ((j + 1) * ((n₂ : ℤ) - s + (j + 1))).natAbs +
                  (((n₁ + 1 : ℕ) : ℤ) - (j + 1)).natAbs =
                (((n₁ + n₂ + 1 : ℕ) : ℤ) - s).natAbs +
                  (j * ((n₂ : ℤ) - (s - 1) + j)).natAbs := by
              have hZ :
                  (j + 1) * ((n₂ : ℤ) - s + (j + 1)) + (((n₁ + 1 : ℕ) : ℤ) - (j + 1)) =
                    (((n₁ + n₂ + 1 : ℕ) : ℤ) - s) + j * ((n₂ : ℤ) - (s - 1) + j) := by
                push_cast; ring
              omega
            calc
              q ^ ((j + 1) * ((n₂ : ℤ) - s + (j + 1))).natAbs *
                  (q ^ (((n₁ + 1 : ℕ) : ℤ) - (j + 1)).natAbs * qBinomZ q (n₁ : ℤ) j) *
                  qBinomZ q (n₂ : ℤ) (s - 1 - j)
                = (q ^ ((j + 1) * ((n₂ : ℤ) - s + (j + 1))).natAbs *
                    q ^ (((n₁ + 1 : ℕ) : ℤ) - (j + 1)).natAbs) *
                    qBinomZ q (n₁ : ℤ) j * qBinomZ q (n₂ : ℤ) (s - 1 - j) := by ring
              _ = q ^ (((n₁ + n₂ + 1 : ℕ) : ℤ) - s).natAbs *
                    (q ^ (j * ((n₂ : ℤ) - (s - 1) + j)).natAbs *
                      qBinomZ q (n₁ : ℤ) j * qBinomZ q (n₂ : ℤ) (s - 1 - j)) := by
                  rw [← pow_add, hexp, pow_add]; ring
          · push Not at hcond
            rcases lt_or_ge (s - 1 - j) 0 with hneg | hpos
            · rw [qBinomZ_of_neg_right q _ hneg, mul_zero, mul_zero, mul_zero]
            · rw [qBinomZ_of_lt q (hcond hpos), mul_zero, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih (s - 1)]
      · intro j hj hnot
        rw [Finset.mem_Icc] at hj hnot
        rw [qBinomZ_of_neg_right q _ (by omega : j < 0), mul_zero, mul_zero, zero_mul]
    have hrec := qBinomZ_recurrence_dual_of_pos q (by omega : 0 < ((n₁ + 1 + n₂ : ℕ) : ℤ)) s
    have hsub1 : ((n₁ + 1 + n₂ : ℕ) : ℤ) - 1 = ((n₁ + n₂ : ℕ) : ℤ) := by push_cast; omega
    have hsub2 : ((n₁ + 1 + n₂ : ℕ) : ℤ) = ((n₁ + n₂ + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hsub1, hsub2] at hrec
    rw [hfirst, hsecond, hsub2, hrec]

/-- Zero-padded version of `QAnalogue.sum_qBinomZ_cauchy` over any interval `[a, b]` containing
`[0, n₁]`. -/
theorem sum_qBinomZ_cauchy_eq_Icc (q : A) (n₁ n₂ : ℕ) {a b : ℤ} (ha : a ≤ 0) (hb : (n₁ : ℤ) ≤ b)
    (s : ℤ) :
    ∑ k ∈ Finset.Icc a b,
      q ^ (k * ((n₂ : ℤ) - s + k)).natAbs *
        qBinomZ q (n₁ : ℤ) k * qBinomZ q (n₂ : ℤ) (s - k) =
      qBinomZ q ((n₁ + n₂ : ℕ) : ℤ) s := by
  have hsub : Finset.Icc (0 : ℤ) (n₁ : ℤ) ⊆ Finset.Icc a b := Finset.Icc_subset_Icc ha hb
  rw [← Finset.sum_subset hsub]
  · exact sum_qBinomZ_cauchy q n₁ n₂ s
  · intro k hk hnot
    rw [Finset.mem_Icc] at hk hnot
    rcases lt_or_ge k 0 with hk_neg | hk_nn
    · rw [qBinomZ_of_neg_right q _ hk_neg, mul_zero, zero_mul]
    · rw [qBinomZ_of_lt q (by omega : (n₁ : ℤ) < k), mul_zero, zero_mul]

/-- Dual $q$-Chu–Vandermonde identity over any commutative semiring `A`:
$\sum_{k = 0}^{n_1} q^{|(n_1 - k) (s - k)|} \binom{n_1}{k}_q \binom{n_2}{s - k}_q =
\binom{n_1 + n_2}{s}_q$. -/
theorem sum_qBinomZ_cauchy_dual (q : A) (n₁ n₂ : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (n₁ : ℤ),
      q ^ (((n₁ : ℤ) - k) * (s - k)).natAbs *
        qBinomZ q (n₁ : ℤ) k * qBinomZ q (n₂ : ℤ) (s - k) =
      qBinomZ q ((n₁ + n₂ : ℕ) : ℤ) s := by
  have h := sum_qBinomZ_cauchy q n₁ n₂ ((n₁ + n₂ : ℕ) - s)
  rw [qBinomZ_sub_self q ((n₁ + n₂ : ℕ) : ℤ) s] at h
  rw [← h]
  refine Finset.sum_bij (fun k _ ↦ (n₁ : ℤ) - k)
    (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ _ _ _ heq ↦ by omega)
    (fun r hr ↦ ⟨(n₁ : ℤ) - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by ring⟩)
    (fun k _ ↦ ?_)
  have h1 : qBinomZ q (n₁ : ℤ) ((n₁ : ℤ) - k) = qBinomZ q (n₁ : ℤ) k :=
    qBinomZ_sub_self q (n₁ : ℤ) k
  have h2 : qBinomZ q (n₂ : ℤ) (((n₁ + n₂ : ℕ) : ℤ) - s - ((n₁ : ℤ) - k)) =
      qBinomZ q (n₂ : ℤ) (s - k) := by
    rw [show ((n₁ + n₂ : ℕ) : ℤ) - s - ((n₁ : ℤ) - k) = (n₂ : ℤ) - (s - k) by push_cast; ring,
      qBinomZ_sub_self q (n₂ : ℤ) (s - k)]
  have hexp :
      ((n₁ : ℤ) - k) * ((n₂ : ℤ) - (((n₁ + n₂ : ℕ) : ℤ) - s) + ((n₁ : ℤ) - k)) =
        ((n₁ : ℤ) - k) * (s - k) := by
    push_cast; ring
  rw [h1, h2, hexp]

end QChuVandermonde

section BurgeLemma
open scoped Polynomial

private lemma burge_shift_nonneg_lhs (i α β : ℤ) :
    0 ≤ (α + β) * (α + β) + i * i + (α + β) * i := by
  have h : 4 * ((α + β) * (α + β) + i * i + (α + β) * i) =
      (2 * i + (α + β)) ^ 2 + 3 * (α + β) ^ 2 := by ring
  nlinarith

private lemma burge_shift_nonneg_rhs (j α β : ℤ) :
    0 ≤ (α + β) * (α + β) + (j + α) * (j - β) := by
  have h : 4 * ((α + β) * (α + β) + (j + α) * (j - β)) =
      (2 * j + α - β) ^ 2 + 3 * (α + β) ^ 2 := by ring
  nlinarith

/-- Shifted polynomial form of Burge's quadratic summation lemma in $\mathbb{Z}[X]$: for all
$m_1, m_2, M \in \mathbb{N}$ and $\alpha, \beta, j, a \in \mathbb{Z}$ with
$a \le -(j + \alpha)$ and $a \le j - \beta$, letting $S = (\alpha + \beta)^2$,
$\sum_{i = a}^M X^{S + i^2 + (\alpha + \beta) i} \binom{m_1 + m_2 + M - i}{M - i}_X
  \binom{m_1}{i + j + \alpha}_X \binom{m_2}{i - j + \beta}_X =
X^{S + (j + \alpha)(j - \beta)} \binom{m_1 + M - j + \beta}{M + j + \alpha}_X
  \binom{m_2 + M + j + \alpha}{M - j + \beta}_X$. -/
theorem burge_poly_shifted (m₁ m₂ M : ℕ) (α β j a : ℤ)
    (ha1 : a ≤ -(j + α)) (ha2 : a ≤ j - β) :
    let S : ℤ := (α + β) * (α + β)
    ∑ i ∈ Finset.Icc a (M : ℤ),
      (Polynomial.X : ℤ[X]) ^ (S + i * i + (α + β) * i).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
        qBinomZ (Polynomial.X : ℤ[X]) (m₁ : ℤ) (i + j + α) *
        qBinomZ (Polynomial.X : ℤ[X]) (m₂ : ℤ) (i - j + β) =
      (Polynomial.X : ℤ[X]) ^ (S + (j + α) * (j - β)).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
        qBinomZ (Polynomial.X : ℤ[X]) ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) := by
  intro S
  set q : ℤ[X] := Polynomial.X
  by_cases hneg : (M : ℤ) + j + α < 0 ∨ (M : ℤ) - j + β < 0
  · have hrhs :
        q ^ (S + (j + α) * (j - β)).natAbs *
          qBinomZ q ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
          qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) = 0 := by
      rcases hneg with h1 | h2
      · rw [qBinomZ_of_neg_right q _ h1, mul_zero, zero_mul]
      · rw [qBinomZ_of_neg_right q _ h2, mul_zero]
    rw [hrhs]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiM := (Finset.mem_Icc.mp hi).2
    rcases hneg with h1 | h2
    · rw [qBinomZ_of_neg_right q _ (by omega : i + j + α < 0), mul_zero, zero_mul]
    · rw [qBinomZ_of_neg_right q _ (by omega : i - j + β < 0), mul_zero]
  · push Not at hneg
    rcases hneg with ⟨hMja, hMjb⟩
    have hM2nn : 0 ≤ (m₂ : ℤ) + (M : ℤ) + j + α := by omega
    obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le hM2nn
    have hstep1 : ∀ i ∈ Finset.Icc a (M : ℤ),
        q ^ (S + i * i + (α + β) * i).natAbs *
          qBinomZ q ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
          qBinomZ q (m₁ : ℤ) (i + j + α) *
          qBinomZ q (m₂ : ℤ) (i - j + β) =
        ∑ r ∈ Finset.Icc a (M : ℤ),
          q ^ (S + (j + α) * (j - β)).natAbs *
            q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
            qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) *
            qBinomZ q (m₁ : ℤ) (r + j + α) *
            (q ^ ((i + j + α) * (i - j + β)).natAbs *
              qBinomZ q (r + j + α) (i + j + α) *
              qBinomZ q (m₂ : ℤ) (i - j + β)) := by
      intro i hi
      have hi_mem := Finset.mem_Icc.mp hi
      by_cases hi1 : 0 ≤ i + j + α ∧ i + j + α ≤ (m₁ : ℤ)
      · obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m₁ : ℤ) - (i + j + α))
        have htop : ((m₁ + m₂ + M : ℕ) : ℤ) - i = ((n₂ + n₁ : ℕ) : ℤ) := by push_cast; omega
        have hc := sum_qBinomZ_cauchy_eq_Icc q n₂ n₁
          (a := 0) (b := max (n₂ : ℤ) ((M : ℤ) - a)) le_rfl (le_max_left _ _) ((M : ℤ) - i)
        have hshrink :
            ∑ k ∈ Finset.Icc (0 : ℤ) (max (n₂ : ℤ) ((M : ℤ) - a)),
              q ^ (k * ((n₁ : ℤ) - ((M : ℤ) - i) + k)).natAbs *
                qBinomZ q (n₂ : ℤ) k * qBinomZ q (n₁ : ℤ) ((M : ℤ) - i - k) =
            ∑ k ∈ Finset.Icc (0 : ℤ) ((M : ℤ) - a),
              q ^ (k * ((n₁ : ℤ) - ((M : ℤ) - i) + k)).natAbs *
                qBinomZ q (n₂ : ℤ) k * qBinomZ q (n₁ : ℤ) ((M : ℤ) - i - k) := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_right _ _)) ?_
          intro k hk hnot
          rw [Finset.mem_Icc] at hk hnot
          have hk_gt : (M : ℤ) - a < k := by omega
          rw [qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - i - k < 0), mul_zero]
        rw [hshrink, ← htop] at hc
        rw [← hc]
        have hbij :
            ∑ k ∈ Finset.Icc (0 : ℤ) ((M : ℤ) - a),
              q ^ (k * ((n₁ : ℤ) - ((M : ℤ) - i) + k)).natAbs *
                qBinomZ q (n₂ : ℤ) k * qBinomZ q (n₁ : ℤ) ((M : ℤ) - i - k) =
            ∑ r ∈ Finset.Icc a (M : ℤ),
              q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
                qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) * qBinomZ q (n₁ : ℤ) (r - i) := by
          refine Finset.sum_bij (fun k _ ↦ (M : ℤ) - k)
            (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
            (fun _ _ _ _ h ↦ by omega)
            (fun r hr ↦ ⟨(M : ℤ) - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega),
              by ring⟩)
            (fun k _ ↦ ?_)
          rw [show ((M : ℤ) - ((M : ℤ) - k)) = k by ring,
            show (M : ℤ) - i - k = ((M : ℤ) - k) - i by ring,
            show ((n₁ : ℤ) - ((M : ℤ) - i) + k) = (m₁ : ℤ) - j - α - ((M : ℤ) - k) by omega]
        rw [hbij, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hbinom : qBinomZ q (m₁ : ℤ) (i + j + α) * qBinomZ q (n₁ : ℤ) (r - i) =
            qBinomZ q (m₁ : ℤ) (r + j + α) * qBinomZ q (r + j + α) (i + j + α) := by
          rw [← hn₁]
          have hadd := qBinomZ_mul_qBinomZ_add q (m₁ : ℤ) (i + j + α) (r - i)
          rw [show (i + j + α) + (r - i) = r + j + α by ring] at hadd
          exact hadd.symm
        by_cases hi2 : 0 ≤ i - j + β
        · have hs1 := burge_shift_nonneg_lhs i α β
          have hs2 := burge_shift_nonneg_rhs j α β
          have hi_prod : 0 ≤ (i + j + α) * (i - j + β) := mul_nonneg hi1.1 hi2
          have hexp :
              (S + i * i + (α + β) * i).natAbs =
                (S + (j + α) * (j - β)).natAbs + ((i + j + α) * (i - j + β)).natAbs := by
            have hZ : S + i * i + (α + β) * i =
                S + (j + α) * (j - β) + (i + j + α) * (i - j + β) := by
              dsimp only [S]; ring
            omega
          rw [hexp, pow_add]
          calc
            q ^ (S + (j + α) * (j - β)).natAbs * q ^ ((i + j + α) * (i - j + β)).natAbs *
                (q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
                  qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) * qBinomZ q (n₁ : ℤ) (r - i)) *
                qBinomZ q (m₁ : ℤ) (i + j + α) * qBinomZ q (m₂ : ℤ) (i - j + β)
              = q ^ (S + (j + α) * (j - β)).natAbs *
                  q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
                  qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) *
                  (qBinomZ q (m₁ : ℤ) (i + j + α) * qBinomZ q (n₁ : ℤ) (r - i)) *
                  (q ^ ((i + j + α) * (i - j + β)).natAbs * qBinomZ q (m₂ : ℤ) (i - j + β)) := by
                ring
            _ = q ^ (S + (j + α) * (j - β)).natAbs *
                  q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
                  qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) * qBinomZ q (m₁ : ℤ) (r + j + α) *
                  (q ^ ((i + j + α) * (i - j + β)).natAbs *
                    qBinomZ q (r + j + α) (i + j + α) *
                    qBinomZ q (m₂ : ℤ) (i - j + β)) := by
                rw [hbinom]; ring
        · have hi2_neg : i - j + β < 0 := by omega
          rw [qBinomZ_of_neg_right q _ hi2_neg]
          ring
      · push Not at hi1
        have hzero : qBinomZ q (m₁ : ℤ) (i + j + α) = 0 := by
          rcases lt_or_ge (i + j + α) 0 with hneg1 | hpos1
          · exact qBinomZ_of_neg_right q _ hneg1
          · exact qBinomZ_of_lt q (hi1 hpos1)
        rw [hzero, mul_zero, zero_mul]
        refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
        by_cases hcond : 0 ≤ i + j + α ∧ i + j + α ≤ r + j + α ∧ r + j + α ≤ (m₁ : ℤ)
        · exact absurd (by omega : i + j + α ≤ (m₁ : ℤ)) (not_le_of_gt (hi1 hcond.1))
        · push Not at hcond
          rcases lt_or_ge (i + j + α) 0 with hneg1 | hpos1
          · rw [qBinomZ_of_neg_right q _ hneg1, mul_zero, zero_mul, mul_zero]
          · by_cases hr1 : r + j + α < i + j + α
            · rw [qBinomZ_of_lt q hr1, mul_zero, zero_mul, mul_zero]
            · rw [qBinomZ_of_lt q (hcond hpos1 (by omega)), mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    have hstep2 : ∀ r ∈ Finset.Icc a (M : ℤ),
        ∑ i ∈ Finset.Icc a (M : ℤ),
          q ^ (S + (j + α) * (j - β)).natAbs *
            q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
            qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) *
            qBinomZ q (m₁ : ℤ) (r + j + α) *
            (q ^ ((i + j + α) * (i - j + β)).natAbs *
              qBinomZ q (r + j + α) (i + j + α) *
              qBinomZ q (m₂ : ℤ) (i - j + β)) =
        q ^ (S + (j + α) * (j - β)).natAbs *
          q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
          qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) *
          qBinomZ q (m₁ : ℤ) (r + j + α) *
          qBinomZ q ((m₂ : ℤ) + r + j + α) (r - j + β) := by
      intro r hr
      by_cases hrnn : 0 ≤ r + j + α
      · rw [← Finset.mul_sum]
        congr 1
        obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hrnn
        have hc := sum_qBinomZ_cauchy_eq_Icc q u m₂
          (a := a + j + α) (b := (M : ℤ) + j + α)
          (by omega : a + j + α ≤ 0) (by have := (Finset.mem_Icc.mp hr).2; omega)
          ((m₂ : ℤ) + 2 * j + α - β)
        have hbij :
            ∑ k ∈ Finset.Icc (a + j + α) ((M : ℤ) + j + α),
              q ^ (k * ((m₂ : ℤ) - ((m₂ : ℤ) + 2 * j + α - β) + k)).natAbs *
                qBinomZ q (u : ℤ) k * qBinomZ q (m₂ : ℤ) (((m₂ : ℤ) + 2 * j + α - β) - k) =
            ∑ i ∈ Finset.Icc a (M : ℤ),
              q ^ ((i + j + α) * (i - j + β)).natAbs *
                qBinomZ q (r + j + α) (i + j + α) *
                qBinomZ q (m₂ : ℤ) (i - j + β) := by
          refine Finset.sum_bij (fun k _ ↦ k - j - α)
            (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
            (fun _ _ _ _ h ↦ by omega)
            (fun i hi ↦ ⟨i + j + α, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega),
              by ring⟩)
            (fun k _ ↦ ?_)
          have hsub1 : (m₂ : ℤ) - ((m₂ : ℤ) + 2 * j + α - β) + k = (k - j - α) - j + β := by ring
          have hsub2 : ((m₂ : ℤ) + 2 * j + α - β) - k = (m₂ : ℤ) - ((k - j - α) - j + β) := by
            ring
          rw [show (k - j - α) + j + α = k by ring, hsub1, ← hu, hsub2,
            qBinomZ_sub_self q (m₂ : ℤ) ((k - j - α) - j + β)]
        rw [← hbij, hc]
        have htop2 : ((u + m₂ : ℕ) : ℤ) = (m₂ : ℤ) + r + j + α := by omega
        rw [htop2, ← qBinomZ_sub_self q ((m₂ : ℤ) + r + j + α) ((m₂ : ℤ) + 2 * j + α - β),
          show (m₂ : ℤ) + r + j + α - ((m₂ : ℤ) + 2 * j + α - β) = r - j + β by ring]
      · have hr_neg : r + j + α < 0 := by omega
        rw [qBinomZ_of_neg_right q _ hr_neg, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun i _ ↦ zero_mul _
    rw [Finset.sum_congr rfl hstep2]
    have hstep3 : ∀ r ∈ Finset.Icc a (M : ℤ),
        q ^ (S + (j + α) * (j - β)).natAbs *
          q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - j - α - r)).natAbs *
          qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) *
          qBinomZ q (m₁ : ℤ) (r + j + α) *
          qBinomZ q ((m₂ : ℤ) + r + j + α) (r - j + β) =
        q ^ (S + (j + α) * (j - β)).natAbs *
          qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) *
          (q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r))).natAbs *
            qBinomZ q ((M : ℤ) - j + β) ((M : ℤ) - r) *
            qBinomZ q (m₁ : ℤ) (((M : ℤ) + j + α) - ((M : ℤ) - r))) := by
      intro r _
      have hsub1 : ((m₁ : ℤ) - j - α - r) = (m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r) := by
        ring
      have hsub2 : ((M : ℤ) + j + α) - ((M : ℤ) - r) = r + j + α := by ring
      have hreg :
          qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) * qBinomZ q ((m₂ : ℤ) + r + j + α) (r - j + β) =
          qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) *
            qBinomZ q ((M : ℤ) - j + β) ((M : ℤ) - r) := by
        rw [← hn₂, ← qBinomZ_sub_self q ((m₂ : ℤ) + (M : ℤ) + j + α) ((M : ℤ) - r)]
        have hs1 : (m₂ : ℤ) + (M : ℤ) + j + α - ((M : ℤ) - r) = (m₂ : ℤ) + r + j + α := by ring
        rw [hs1, ← qBinomZ_sub_self q ((m₂ : ℤ) + r + j + α) (r - j + β)]
        have hs3 : (m₂ : ℤ) + r + j + α - (r - j + β) = (m₂ : ℤ) + 2 * j + α - β := by ring
        rw [hs3,
          qBinomZ_mul_qBinomZ_eq q ((m₂ : ℤ) + (M : ℤ) + j + α)
            ((m₂ : ℤ) + r + j + α) ((m₂ : ℤ) + 2 * j + α - β),
          ← qBinomZ_sub_self q ((m₂ : ℤ) + (M : ℤ) + j + α) ((m₂ : ℤ) + 2 * j + α - β)]
        have hs2 : (m₂ : ℤ) + (M : ℤ) + j + α - ((m₂ : ℤ) + 2 * j + α - β) =
            (M : ℤ) - j + β := by ring
        have hs4 : (m₂ : ℤ) + r + j + α - ((m₂ : ℤ) + 2 * j + α - β) = r - j + β := by ring
        have hs5 : ((M : ℤ) - j + β) - (r - j + β) = (M : ℤ) - r := by ring
        rw [hs2, hs4, ← qBinomZ_sub_self q ((M : ℤ) - j + β) (r - j + β), hs5,
          show ((m₂ : ℤ) + (M : ℤ) + j + α) = ((m₂ + M : ℕ) : ℤ) + j + α by push_cast; ring]
      rw [hsub1, hsub2]
      calc
        q ^ (S + (j + α) * (j - β)).natAbs *
            q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r))).natAbs *
            qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) * qBinomZ q (m₁ : ℤ) (r + j + α) *
            qBinomZ q ((m₂ : ℤ) + r + j + α) (r - j + β)
          = q ^ (S + (j + α) * (j - β)).natAbs *
              q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r))).natAbs *
              (qBinomZ q (n₂ : ℤ) ((M : ℤ) - r) * qBinomZ q ((m₂ : ℤ) + r + j + α) (r - j + β)) *
              qBinomZ q (m₁ : ℤ) (r + j + α) := by ring
        _ = q ^ (S + (j + α) * (j - β)).natAbs *
              q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r))).natAbs *
              (qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) *
                qBinomZ q ((M : ℤ) - j + β) ((M : ℤ) - r)) *
              qBinomZ q (m₁ : ℤ) (r + j + α) := by rw [hreg]
        _ = q ^ (S + (j + α) * (j - β)).natAbs *
              qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) *
              (q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r))).natAbs *
                qBinomZ q ((M : ℤ) - j + β) ((M : ℤ) - r) *
                qBinomZ q (m₁ : ℤ) (r + j + α)) := by ring
    rw [Finset.sum_congr rfl hstep3, ← Finset.mul_sum]
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le hMjb
    have hbij_last :
        ∑ r ∈ Finset.Icc a (M : ℤ),
          q ^ (((M : ℤ) - r) * ((m₁ : ℤ) - ((M : ℤ) + j + α) + ((M : ℤ) - r))).natAbs *
            qBinomZ q ((M : ℤ) - j + β) ((M : ℤ) - r) *
            qBinomZ q (m₁ : ℤ) (((M : ℤ) + j + α) - ((M : ℤ) - r)) =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((M : ℤ) - a),
          q ^ (k * ((m₁ : ℤ) - ((M : ℤ) + j + α) + k)).natAbs *
            qBinomZ q (w : ℤ) k * qBinomZ q (m₁ : ℤ) (((M : ℤ) + j + α) - k) := by
      refine Finset.sum_bij (fun r _ ↦ (M : ℤ) - r)
        (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨(M : ℤ) - k, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by ring⟩)
        (fun r _ ↦ by rw [hw])
    rw [hbij_last,
      sum_qBinomZ_cauchy_eq_Icc q w m₁ (a := 0) (b := (M : ℤ) - a) le_rfl
        (by omega : (w : ℤ) ≤ (M : ℤ) - a) ((M : ℤ) + j + α),
      show ((w + m₁ : ℕ) : ℤ) = ((m₁ + M : ℕ) : ℤ) - j + β by push_cast; omega]
    ring

/-- Bilateral field form of Burge's lemma (correcting the exponent $(j + \alpha)(j - \beta)$ and
bilateral lower bound $a \le \min(-(j + \alpha), j - \beta)$): for every field `K`, nonzero
$q \in K$, $m_1, m_2, M \in \mathbb{N}$, and $\alpha, \beta, j, a \in \mathbb{Z}$ with
$a \le -(j + \alpha)$ and $a \le j - \beta$,
$\sum_{i = a}^M q^{i^2 + (\alpha + \beta) i} \binom{m_1 + m_2 + M - i}{M - i}_q
  \binom{m_1}{i + j + \alpha}_q \binom{m_2}{i - j + \beta}_q =
q^{(j + \alpha)(j - \beta)} \binom{m_1 + M - j + \beta}{M + j + \alpha}_q
  \binom{m_2 + M + j + \alpha}{M - j + \beta}_q$. -/
theorem burge_sum_bilateral {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (m₁ m₂ M : ℕ) (α β j a : ℤ) (ha1 : a ≤ -(j + α)) (ha2 : a ≤ j - β) :
    ∑ i ∈ Finset.Icc a (M : ℤ),
      q ^ (i * i + (α + β) * i) *
        qBinomZ q ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
        qBinomZ q (m₁ : ℤ) (i + j + α) *
        qBinomZ q (m₂ : ℤ) (i - j + β) =
      q ^ ((j + α) * (j - β)) *
        qBinomZ q ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
        qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) := by
  let S : ℤ := (α + β) * (α + β)
  have hS : 0 ≤ S := mul_self_nonneg (α + β)
  have hpoly := congrArg (Polynomial.aeval q).toRingHom (burge_poly_shifted m₁ m₂ M α β j a ha1 ha2)
  have heval_lhs : ∀ i : ℤ,
      q ^ (S + i * i + (α + β) * i).natAbs = q ^ S * q ^ (i * i + (α + β) * i) := by
    intro i
    have hnn := burge_shift_nonneg_lhs i α β
    rw [← zpow_natCast q, Int.natAbs_of_nonneg hnn, ← zpow_add₀ hq]
    congr 1; ring
  have heval_rhs :
      q ^ (S + (j + α) * (j - β)).natAbs = q ^ S * q ^ ((j + α) * (j - β)) := by
    have hnn := burge_shift_nonneg_rhs j α β
    rw [← zpow_natCast q, Int.natAbs_of_nonneg hnn, ← zpow_add₀ hq]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow,
    Polynomial.aeval_X, map_qBinomZ] at hpoly
  have hmul :
      q ^ S * ∑ i ∈ Finset.Icc a (M : ℤ),
        q ^ (i * i + (α + β) * i) *
          qBinomZ q ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
          qBinomZ q (m₁ : ℤ) (i + j + α) *
          qBinomZ q (m₂ : ℤ) (i - j + β) =
      q ^ S * (q ^ ((j + α) * (j - β)) *
        qBinomZ q ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
        qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β)) := by
    calc
      q ^ S * ∑ i ∈ Finset.Icc a (M : ℤ),
          q ^ (i * i + (α + β) * i) *
            qBinomZ q ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
            qBinomZ q (m₁ : ℤ) (i + j + α) *
            qBinomZ q (m₂ : ℤ) (i - j + β)
        = ∑ i ∈ Finset.Icc a (M : ℤ),
            (q ^ S * q ^ (i * i + (α + β) * i)) *
              qBinomZ q ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
              qBinomZ q (m₁ : ℤ) (i + j + α) *
              qBinomZ q (m₂ : ℤ) (i - j + β) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = q ^ (S + (j + α) * (j - β)).natAbs *
            qBinomZ q ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
            qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) := by
            have heval_lhs' : ∀ i : ℤ,
                q ^ ((α + β) * (α + β) + i * i + (α + β) * i).natAbs =
                  q ^ ((α + β) * (α + β)) * q ^ (i * i + (α + β) * i) := heval_lhs
            dsimp only [S]
            simpa only [← heval_lhs'] using hpoly
      _ = q ^ S * (q ^ ((j + α) * (j - β)) *
            qBinomZ q ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
            qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β)) := by
            rw [heval_rhs]; ring
  exact mul_left_cancel₀ (zpow_ne_zero S hq) hmul

/-- One-sided commutative-semiring form of Burge's lemma over `Finset.range (M + 1)`: when
$0 \le \alpha$, $0 \le \beta$, and $j + \alpha \le 0 \lor \beta \le j$, all $i < 0$ summands
vanish and $(j + \alpha)(j - \beta) \ge 0$, so
$\sum_{i = 0}^M q^{i^2 + |\alpha + \beta| i} \binom{m_1 + m_2 + M - i}{M - i}_q
  \binom{m_1}{i + j + \alpha}_q \binom{m_2}{i - j + \beta}_q =
q^{|(j + \alpha)(j - \beta)|} \binom{m_1 + M - j + \beta}{M + j + \alpha}_q
  \binom{m_2 + M + j + \alpha}{M - j + \beta}_q$. -/
theorem burge_sum_range {A : Type*} [CommSemiring A] (q : A) (m₁ m₂ M : ℕ)
    {α β : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {j : ℤ} (hj : j + α ≤ 0 ∨ β ≤ j) :
    ∑ i ∈ Finset.range (M + 1),
      q ^ (i * i + (α + β).natAbs * i) *
        qBinomZ q ((m₁ + m₂ + M : ℕ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        qBinomZ q (m₁ : ℤ) ((i : ℤ) + j + α) *
        qBinomZ q (m₂ : ℤ) ((i : ℤ) - j + β) =
      q ^ ((j + α) * (j - β)).natAbs *
        qBinomZ q ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
        qBinomZ q ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) := by
  let a : ℤ := min 0 (min (-(j + α)) (j - β))
  let S : ℕ := ((α + β) * (α + β)).natAbs
  have ha1 : a ≤ -(j + α) := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha2 : a ≤ j - β := le_trans (min_le_right _ _) (min_le_right _ _)
  have ha0 : a ≤ 0 := min_le_left _ _
  have hS : (S : ℤ) = (α + β) * (α + β) := Int.natAbs_of_nonneg (mul_self_nonneg _)
  have hpolyZ := burge_poly_shifted m₁ m₂ M α β j a ha1 ha2
  dsimp only at hpolyZ
  have hsub : Finset.Icc (0 : ℤ) (M : ℤ) ⊆ Finset.Icc a (M : ℤ) :=
    Finset.Icc_subset_Icc ha0 le_rfl
  rw [← Finset.sum_subset hsub] at hpolyZ
  · have hlhsZ :
        ∑ i ∈ Finset.Icc (0 : ℤ) (M : ℤ),
          (Polynomial.X : ℤ[X]) ^ ((α + β) * (α + β) + i * i + (α + β) * i).natAbs *
            qBinomZ (Polynomial.X : ℤ[X]) ((m₁ + m₂ + M : ℕ) - i) ((M : ℤ) - i) *
            qBinomZ (Polynomial.X : ℤ[X]) (m₁ : ℤ) (i + j + α) *
            qBinomZ (Polynomial.X : ℤ[X]) (m₂ : ℤ) (i - j + β) =
        (Polynomial.X : ℤ[X]) ^ S *
          ∑ i ∈ Finset.range (M + 1),
            (Polynomial.X : ℤ[X]) ^ (i * i + (α + β).natAbs * i) *
              qBinomZ (Polynomial.X : ℤ[X]) ((m₁ + m₂ + M : ℕ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
              qBinomZ (Polynomial.X : ℤ[X]) (m₁ : ℤ) ((i : ℤ) + j + α) *
              qBinomZ (Polynomial.X : ℤ[X]) (m₂ : ℤ) ((i : ℤ) - j + β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i.natAbs)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun _ h1 _ h2 heq ↦ by
          have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
        (fun i hi ↦ ⟨(i : ℤ), Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega),
          Int.natAbs_natCast i⟩)
        (fun i hi ↦ ?_)
      have hi' := Finset.mem_Icc.mp hi
      obtain ⟨i₀, rfl⟩ := Int.eq_ofNat_of_zero_le hi'.1
      have hexp :
          ((α + β) * (α + β) + (i₀ : ℤ) * (i₀ : ℤ) + (α + β) * (i₀ : ℤ)).natAbs =
            S + (i₀ * i₀ + (α + β).natAbs * i₀) := by
        have hnn := burge_shift_nonneg_lhs (i₀ : ℤ) α β
        zify
        rw [abs_of_nonneg hnn, abs_of_nonneg (by omega : 0 ≤ α + β), hS]
        ring
      rw [Int.natAbs_natCast, hexp, pow_add]
      ring
    have hrhsZ :
        ((α + β) * (α + β) + (j + α) * (j - β)).natAbs =
          S + ((j + α) * (j - β)).natAbs := by
      have hjb : 0 ≤ (j + α) * (j - β) := by
        rcases hj with h1 | h2
        · exact mul_nonneg_of_nonpos_of_nonpos h1 (by omega)
        · exact mul_nonneg (by omega) (sub_nonneg.mpr h2)
      have hnn := burge_shift_nonneg_rhs j α β
      zify
      rw [abs_of_nonneg hnn, abs_of_nonneg hjb, hS]
    rw [hlhsZ, hrhsZ, pow_add, mul_assoc ((Polynomial.X : ℤ[X]) ^ S),
      mul_assoc ((Polynomial.X : ℤ[X]) ^ S)] at hpolyZ
    have hZ := (Polynomial.monic_X_pow S).isRegular.left hpolyZ
    have hN :
        ∑ i ∈ Finset.range (M + 1),
          (Polynomial.X : ℕ[X]) ^ (i * i + (α + β).natAbs * i) *
            qBinomZ (Polynomial.X : ℕ[X]) ((m₁ + m₂ + M : ℕ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
            qBinomZ (Polynomial.X : ℕ[X]) (m₁ : ℤ) ((i : ℤ) + j + α) *
            qBinomZ (Polynomial.X : ℕ[X]) (m₂ : ℤ) ((i : ℤ) - j + β) =
        (Polynomial.X : ℕ[X]) ^ ((j + α) * (j - β)).natAbs *
          qBinomZ (Polynomial.X : ℕ[X]) ((m₁ + M : ℕ) - j + β) ((M : ℤ) + j + α) *
          qBinomZ (Polynomial.X : ℕ[X]) ((m₂ + M : ℕ) + j + α) ((M : ℤ) - j + β) := by
      have hmap_qb (u v : ℤ) :
          Polynomial.map (Nat.castRingHom ℤ) (qBinomZ (Polynomial.X : ℕ[X]) u v) =
            qBinomZ (Polynomial.X : ℤ[X]) u v := by
        simpa [Polynomial.map_X] using
          map_qBinomZ (Polynomial.mapRingHom (Nat.castRingHom ℤ)) (Polynomial.X : ℕ[X]) u v
      apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, hmap_qb]
      exact hZ
    have hA := congrArg (Polynomial.aeval q).toRingHom hN
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow,
      Polynomial.aeval_X, map_qBinomZ] using hA
  · intro i hi hnot
    rw [Finset.mem_Icc] at hi hnot
    have hi_neg : i < 0 := by omega
    rcases hj with h1 | h2
    · rw [qBinomZ_of_neg_right _ _ (by omega : i + j + α < 0), mul_zero, zero_mul]
    · rw [qBinomZ_of_neg_right _ _ (by omega : i - j + β < 0), mul_zero]

/-- Unconditional $\alpha = \beta = 0$ specialization of Burge's lemma over any commutative
semiring `A`:
$\sum_{i = 0}^M q^{i^2} \binom{m_1 + m_2 + M - i}{M - i}_q \binom{m_1}{i + j}_q
  \binom{m_2}{i - j}_q =
q^{j^2} \binom{m_1 + M - j}{M + j}_q \binom{m_2 + M + j}{M - j}_q$
for all $m_1, m_2, M \in \mathbb{N}$ and $j \in \mathbb{Z}$. -/
theorem burge_sum_zero {A : Type*} [CommSemiring A] (q : A) (m₁ m₂ M : ℕ) (j : ℤ) :
    ∑ i ∈ Finset.range (M + 1),
      q ^ (i * i) *
        qBinomZ q ((m₁ + m₂ + M : ℕ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        qBinomZ q (m₁ : ℤ) ((i : ℤ) + j) *
        qBinomZ q (m₂ : ℤ) ((i : ℤ) - j) =
      q ^ (j * j).natAbs *
        qBinomZ q ((m₁ + M : ℕ) - j) ((M : ℤ) + j) *
        qBinomZ q ((m₂ + M : ℕ) + j) ((M : ℤ) - j) := by
  have hj : j + 0 ≤ 0 ∨ (0 : ℤ) ≤ j := by simpa using le_total j 0
  simpa using burge_sum_range q m₁ m₂ M le_rfl le_rfl hj

end BurgeLemma

section ConcreteWitnesses
open scoped Polynomial

/-- Positive evaluation witness for `QAnalogue.burge_sum_range` in $\mathbb{Z}[X]$ at
$(m_1, m_2, M, \alpha, \beta, j) = (1, 1, 1, 0, 1, 1)$, verifying agreement with $1 + X + X^2$. -/
theorem burge_sum_range_pos_witness :
    ∑ i ∈ Finset.range 2,
      (Polynomial.X : ℤ[X]) ^ (i * i + ((0 : ℤ) + 1).natAbs * i) *
        qBinomZ (Polynomial.X : ℤ[X]) ((1 + 1 + 1 : ℕ) - (i : ℤ)) ((1 : ℤ) - (i : ℤ)) *
        qBinomZ (Polynomial.X : ℤ[X]) (1 : ℤ) ((i : ℤ) + 1 + 0) *
        qBinomZ (Polynomial.X : ℤ[X]) (1 : ℤ) ((i : ℤ) - 1 + 1) =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
  have h := burge_sum_range (Polynomial.X : ℤ[X]) 1 1 1 (α := 0) (β := 1) (j := 1)
    le_rfl (by decide) (Or.inr le_rfl)
  rw [show (1 + 1 : ℕ) = 2 by rfl] at h
  simp only [Nat.cast_one] at h
  rw [h]
  simp only [add_zero, sub_self, zero_add, mul_zero, Int.natAbs_zero, pow_zero, one_mul,
    show ((1 + 1 : ℕ) : ℤ) - 1 + 1 = 2 by rfl,
    show (1 : ℤ) + 1 + 0 = 2 by rfl,
    show ((1 + 1 : ℕ) : ℤ) + 1 + 0 = 3 by rfl,
    qBinomZ_self _ (by omega : (0 : ℤ) ≤ 2), mul_one,
    qBinomZ_one_right _ (by omega : (0 : ℤ) ≤ 3)]
  simp [qInt_succ, add_assoc]

/-- Sharpness witness for the range condition $j + \alpha \le 0 \lor \beta \le j$ in
`QAnalogue.burge_sum_range`: when $(m_1, m_2, M, \alpha, \beta, j) = (0, 0, 1, 1, 1, 0)$ over
$\mathbb{Q}$ at $q = 2$, the bilateral $i = -1$ contribution is $1 / 2$, whereas the
$\mathrm{Finset.range}\,(M + 1)$ sum equals $0$ and disagrees with the bilateral right-hand side. -/
theorem not_burge_sum_range_neg_exp_witness :
    let q : ℚ := 2
    (∑ i ∈ Finset.range 2,
      q ^ (i * i + ((1 : ℤ) + 1).natAbs * i) *
        qBinomZ q ((0 + 0 + 1 : ℕ) - (i : ℤ)) ((1 : ℤ) - (i : ℤ)) *
        qBinomZ q (0 : ℤ) ((i : ℤ) + 0 + 1) *
        qBinomZ q (0 : ℤ) ((i : ℤ) - 0 + 1)) ≠
      q ^ (((0 : ℤ) + 1) * ((0 : ℤ) - 1)) *
        qBinomZ q ((0 + 1 : ℕ) - (0 : ℤ) + 1) ((1 : ℤ) + 0 + 1) *
        qBinomZ q ((0 + 1 : ℕ) + (0 : ℤ) + 1) ((1 : ℤ) - 0 + 1) := by
  intro q
  have hlhs :
      (∑ i ∈ Finset.range 2,
        q ^ (i * i + ((1 : ℤ) + 1).natAbs * i) *
          qBinomZ q ((0 + 0 + 1 : ℕ) - (i : ℤ)) ((1 : ℤ) - (i : ℤ)) *
          qBinomZ q (0 : ℤ) ((i : ℤ) + 0 + 1) *
          qBinomZ q (0 : ℤ) ((i : ℤ) - 0 + 1)) = 0 := by
    rw [show Finset.range 2 = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [qBinomZ_of_lt]
  have hrhs :
      q ^ (((0 : ℤ) + 1) * ((0 : ℤ) - 1)) *
        qBinomZ q ((0 + 1 : ℕ) - (0 : ℤ) + 1) ((1 : ℤ) + 0 + 1) *
        qBinomZ q ((0 + 1 : ℕ) + (0 : ℤ) + 1) ((1 : ℤ) - 0 + 1) = 1 / 2 := by
    norm_num [q, qBinomZ_self]
  rw [hlhs, hrhs]
  norm_num

end ConcreteWitnesses

end QAnalogue
