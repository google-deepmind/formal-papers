module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

/-!
# $k$-Generalized Fibonacci and Lucas Sequences

This module develops the two-sided integer-indexed theory of $k$-generalized Fibonacci sequences
`PaperLib.Int.kGenFib k n` ($F_n^{(k)}$) and $k$-generalized Lucas sequences
`PaperLib.Int.kGenLucas k n` ($L_n^{(k)}$) for $k \ge 2$ and $n \in \mathbb{Z}$, built on a general
two-sided order-$k$ sequence constructor `PaperLib.Int.kGenSeq` and connected to
`PaperLib.LinearRecurrence.kGenFibRecurrence`.

We prove the universal integer-indexed $k$-term recurrence $u_n = \sum_{i=1}^k u_{n-i}$ across
all $n \in \mathbb{Z}$ together with uniqueness from initial values on $[2 - k, 1]$, identify
$F^{(2)}$ with `Int.fib`, establish the companion relation $L_n^{(k)} = 2F_{n+1}^{(k)} - F_n^{(k)}$
and shifted difference identities $u_n = 2u_{n-1} - u_{n-(k+1)}$, deduce nonnegativity,
positivity, exact power evaluations for $2 \le n \le k + 1$, and exponential upper bounds
$L_n^{(k)} < 3 \cdot 2^{n-2}$ ($n \ge k + 1$), and prove global periodicity modulo $2$ with period
$k + 1$ together with the exact parity characterization on $\mathbb{Z}$.

## Main declarations

- `PaperLib.LinearRecurrence.kGenFibRecurrence`: the order-$k$ homogeneous linear recurrence with
  all coefficients equal to $1$, together with
  `PaperLib.LinearRecurrence.charPoly_kGenFibRecurrence`.
- `PaperLib.Int.kGenSeq`, `PaperLib.Int.kGenFib`, `PaperLib.Int.kGenLucas`: two-sided
  integer-indexed $k$-generalized recurrence sequences with boundary value `0` for `k < 2`.
- `PaperLib.Int.kGenSeq_eq_sum`, `PaperLib.Int.kGenFib_eq_sum`, `PaperLib.Int.kGenLucas_eq_sum`,
  `PaperLib.Int.eq_of_kGenRec_eq_on_init`: universal integer-indexed $k$-term recurrence on
  $\mathbb{Z}$ and uniqueness from initial values on $[2 - k, 1]$.
- `PaperLib.Int.kGenLucas_eq_two_mul_kGenFib_succ_sub`,
  `PaperLib.Int.kGenFib_eq_two_mul_pred_sub`, `PaperLib.Int.kGenLucas_eq_two_mul_pred_sub`:
  linear Fibonacci--Lucas bridge and four-term difference recurrences on $\mathbb{Z}$.
- `PaperLib.Int.kGenFib_nonneg`, `PaperLib.Int.kGenFib_pos`, `PaperLib.Int.kGenLucas_nonneg`,
  `PaperLib.Int.kGenLucas_pos`: nonnegativity on $[2 - k, \infty)$ and strict positivity on
  $[1, \infty)$ / $[0, \infty)$.
- `PaperLib.Int.kGenFib_eq_two_pow`, `PaperLib.Int.kGenFib_succ_self`,
  `PaperLib.Int.kGenFib_lt_two_pow`, `PaperLib.Int.kGenFib_le_two_pow`,
  `PaperLib.Int.kGenLucas_eq_three_mul_two_pow`, `PaperLib.Int.kGenLucas_succ_self`,
  `PaperLib.Int.kGenLucas_lt_three_mul_two_pow`, `PaperLib.Int.kGenLucas_le_three_mul_two_pow`:
  exact small-index formulas and exponential upper bounds.
- `PaperLib.Int.kGenLucas_modEq_two_add`, `PaperLib.Int.kGenLucas_modEq_two_add_mul`,
  `PaperLib.Int.even_kGenLucas_iff_mod`, `PaperLib.Int.odd_kGenLucas_iff_mod`:
  periodicity modulo $2$ with period $k + 1$ on $\mathbb{Z}$ and exact residue
  characterization of parity, together with concrete witnesses for $k = 2, 3$.

## References

* Herbert Batte, Florian Luca, *The Discriminant of the Characteristic Polynomial of the $k$th
  Fibonacci sequence is not a member of the $k$th Lucas sequence*, arXiv:2504.02514 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LinearRecurrence

/-- The homogeneous order-$k$ linear recurrence over $\mathbb{Z}$ with all $k$ coefficients equal
to $1$: $u_{n+k} = \sum_{i=0}^{k-1} u_{n+i}$. -/
@[expose]
def kGenFibRecurrence (k : ℕ) : _root_.LinearRecurrence ℤ where
  order := k
  coeffs _ := 1

/-- Definitional unfolding of `PaperLib.LinearRecurrence.kGenFibRecurrence`. -/
theorem kGenFibRecurrence_def (k : ℕ) :
    kGenFibRecurrence k = ⟨k, fun _ ↦ 1⟩ := rfl

/-- The order of `PaperLib.LinearRecurrence.kGenFibRecurrence k` is `k`. -/
@[simp, grind =]
theorem kGenFibRecurrence_order (k : ℕ) : (kGenFibRecurrence k).order = k := rfl

/-- Every coefficient of `PaperLib.LinearRecurrence.kGenFibRecurrence k` equals `1`. -/
@[simp, grind =]
theorem kGenFibRecurrence_coeffs (k : ℕ) (i : Fin (kGenFibRecurrence k).order) :
    (kGenFibRecurrence k).coeffs i = 1 := rfl

/-- Characterization of solutions to `PaperLib.LinearRecurrence.kGenFibRecurrence k`. -/
theorem isSolution_kGenFibRecurrence_iff (k : ℕ) (u : ℕ → ℤ) :
    (kGenFibRecurrence k).IsSolution u ↔
      ∀ n : ℕ, u (n + k) = ∑ i : Fin k, u (n + i) := by
  rw [_root_.LinearRecurrence.IsSolution]
  dsimp [kGenFibRecurrence]
  simp_rw [one_mul]
  rfl

/-- The characteristic polynomial of `PaperLib.LinearRecurrence.kGenFibRecurrence k` equals
$X^k - \sum_{i=0}^{k-1} X^i$. -/
theorem charPoly_kGenFibRecurrence (k : ℕ) :
    (kGenFibRecurrence k).charPoly =
      Polynomial.X ^ k - ∑ i ∈ Finset.range k, Polynomial.X ^ i := by
  rw [_root_.LinearRecurrence.charPoly]
  dsimp [kGenFibRecurrence]
  rw [Polynomial.monomial_one_right_eq_X_pow]
  congr 1
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ i) k

end PaperLib.LinearRecurrence

namespace PaperLib.Int

/-! ### Shifted two-sided sequence construction -/

private def kGenSeqPos (k : ℕ) (init : Fin k → ℤ) (m : ℕ) : ℤ :=
  if hm : m < k then init ⟨m, hm⟩
  else
    ∑ i ∈ (Finset.range k).attach,
      have : m - 1 - i.val < m := by
        have hi := Finset.mem_range.mp i.property
        omega
      kGenSeqPos k init (m - 1 - i.val)
termination_by m

private lemma kGenSeqPos_of_lt {k : ℕ} (init : Fin k → ℤ) {m : ℕ} (hm : m < k) :
    kGenSeqPos k init m = init ⟨m, hm⟩ := by
  rw [kGenSeqPos]
  simp [hm]

private lemma kGenSeqPos_of_le {k : ℕ} (init : Fin k → ℤ) {m : ℕ} (hm : k ≤ m) :
    kGenSeqPos k init m = ∑ i ∈ Finset.range k, kGenSeqPos k init (m - 1 - i) := by
  conv_lhs => rw [kGenSeqPos]
  split_ifs with hlt
  · omega
  · exact Finset.sum_attach (Finset.range k) (fun i ↦ kGenSeqPos k init (m - 1 - i))

private def kGenSeqNeg (k : ℕ) (init : Fin k → ℤ) (t : ℕ) : ℤ :=
  if hk : k = 0 then 0
  else if ht : t < k then init ⟨k - 1 - t, by omega⟩
  else
    have : t - k < t := by omega
    kGenSeqNeg k init (t - k) -
      ∑ i ∈ (Finset.Ico 1 k).attach,
        have : t - i.val < t := by
          have hi := Finset.mem_Ico.mp i.property
          omega
        kGenSeqNeg k init (t - i.val)
termination_by t

private lemma kGenSeqNeg_of_lt {k : ℕ} (hk : 1 ≤ k) (init : Fin k → ℤ) {t : ℕ} (ht : t < k) :
    kGenSeqNeg k init t = init ⟨k - 1 - t, by omega⟩ := by
  rw [kGenSeqNeg]
  simp [show k ≠ 0 by omega, ht]

private lemma kGenSeqNeg_of_le {k : ℕ} (hk : 1 ≤ k) (init : Fin k → ℤ) {t : ℕ} (ht : k ≤ t) :
    kGenSeqNeg k init t =
      kGenSeqNeg k init (t - k) - ∑ i ∈ Finset.Ico 1 k, kGenSeqNeg k init (t - i) := by
  conv_lhs => rw [kGenSeqNeg]
  split_ifs with hk0 hlt
  · omega
  · omega
  · congr 1
    exact Finset.sum_attach (Finset.Ico 1 k) (fun i ↦ kGenSeqNeg k init (t - i))

/-- Two-sided integer-indexed order-$k$ Fibonacci-type sequence determined by initial values
`init : Fin k → ℤ` on $[2 - k, 1]$ (with `i : Fin k` corresponding to index $i + 2 - k$), returning
`0` for `k < 2`. -/
def kGenSeq (k : ℕ) (init : Fin k → ℤ) (n : ℤ) : ℤ :=
  if k < 2 then 0
  else if 0 ≤ n + (k : ℤ) - 2 then kGenSeqPos k init (n + (k : ℤ) - 2).toNat
  else kGenSeqNeg k init (1 - n).toNat

/-- For `k < 2`, `PaperLib.Int.kGenSeq k init n` defaults to `0`. -/
@[simp, grind =]
theorem kGenSeq_of_lt_two {k : ℕ} (hk : k < 2) (init : Fin k → ℤ) (n : ℤ) :
    kGenSeq k init n = 0 := by
  simp [kGenSeq, hk]

private lemma kGenSeq_of_nonneg_shift {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) {n : ℤ}
    (hn : 0 ≤ n + (k : ℤ) - 2) :
    kGenSeq k init n = kGenSeqPos k init (n + (k : ℤ) - 2).toNat := by
  rw [kGenSeq]
  split_ifs <;> first | rfl | omega

private lemma kGenSeq_of_le_one {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) {n : ℤ} (hn : n ≤ 1) :
    kGenSeq k init n = kGenSeqNeg k init (1 - n).toNat := by
  rw [kGenSeq]
  split_ifs with hk2 hshift
  · omega
  · have hm : (n + (k : ℤ) - 2).toNat < k := by omega
    have ht : (1 - n).toNat < k := by omega
    rw [kGenSeqPos_of_lt init hm, kGenSeqNeg_of_lt (by omega) init ht]
    congr 1
    ext
    dsimp
    omega
  · rfl

/-- Evaluation of `PaperLib.Int.kGenSeq` on the initial window $[2 - k, 1]$ when `2 ≤ k`. -/
@[simp, grind =]
theorem kGenSeq_init {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (i : Fin k) :
    kGenSeq k init ((i : ℤ) + 2 - (k : ℤ)) = init i := by
  have hshift : 0 ≤ ((i : ℤ) + 2 - (k : ℤ)) + (k : ℤ) - 2 := by omega
  rw [kGenSeq_of_nonneg_shift hk init hshift]
  have hm : (((i : ℤ) + 2 - (k : ℤ)) + (k : ℤ) - 2).toNat < k := by omega
  rw [kGenSeqPos_of_lt init hm]
  congr 1
  ext
  dsimp
  omega

/-- The two-sided $k$-generalized Fibonacci sequence $F_n^{(k)}$ ($n \in \mathbb{Z}$), normalized
by $F_{2-k}^{(k)} = \dots = F_0^{(k)} = 0$ and $F_1^{(k)} = 1$ for $k \ge 2$ (and `0` for `k < 2`).
-/
@[expose]
def kGenFib (k : ℕ) (n : ℤ) : ℤ :=
  kGenSeq k (fun i : Fin k ↦ if (i : ℕ) + 1 = k then 1 else 0) n

/-- Unfolding lemma for `PaperLib.Int.kGenFib` in terms of `PaperLib.Int.kGenSeq`. -/
theorem kGenFib_def (k : ℕ) (n : ℤ) :
    kGenFib k n = kGenSeq k (fun i : Fin k ↦ if (i : ℕ) + 1 = k then 1 else 0) n := rfl

/-- The two-sided $k$-generalized Lucas sequence $L_n^{(k)}$ ($n \in \mathbb{Z}$), normalized by
$L_{2-k}^{(k)} = \dots = L_{-1}^{(k)} = 0$, $L_0^{(k)} = 2$, and $L_1^{(k)} = 1$ for $k \ge 2$
(and `0` for `k < 2`). -/
@[expose]
def kGenLucas (k : ℕ) (n : ℤ) : ℤ :=
  kGenSeq k (fun i : Fin k ↦ if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 2 = k then 2 else 0) n

/-- Unfolding lemma for `PaperLib.Int.kGenLucas` in terms of `PaperLib.Int.kGenSeq`. -/
theorem kGenLucas_def (k : ℕ) (n : ℤ) :
    kGenLucas k n =
      kGenSeq k (fun i : Fin k ↦
        if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 2 = k then 2 else 0) n := rfl

/-- For `k < 2`, `PaperLib.Int.kGenFib k n` defaults to `0`. -/
@[simp, grind =]
theorem kGenFib_of_lt_two {k : ℕ} (hk : k < 2) (n : ℤ) : kGenFib k n = 0 := by
  rw [kGenFib_def, kGenSeq_of_lt_two hk]

/-- For `k < 2`, `PaperLib.Int.kGenLucas k n` defaults to `0`. -/
@[simp, grind =]
theorem kGenLucas_of_lt_two {k : ℕ} (hk : k < 2) (n : ℤ) : kGenLucas k n = 0 := by
  rw [kGenLucas_def, kGenSeq_of_lt_two hk]

/-- Initial value $F_0^{(k)} = 0$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem kGenFib_zero (k : ℕ) : kGenFib k 0 = 0 := by
  by_cases hk : k < 2
  · exact kGenFib_of_lt_two hk 0
  · have hk2 : 2 ≤ k := by omega
    rw [kGenFib_def]
    let i : Fin k := ⟨k - 2, by omega⟩
    have hi : (i : ℤ) + 2 - (k : ℤ) = 0 := by dsimp [i]; omega
    have hval : (i : ℕ) + 1 ≠ k := by dsimp [i]; omega
    simpa [hi, hval] using
      kGenSeq_init hk2 (fun j : Fin k ↦ if (j : ℕ) + 1 = k then 1 else 0) i

/-- Initial value $F_1^{(k)} = 1$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenFib_one {k : ℕ} (hk : 2 ≤ k) : kGenFib k 1 = 1 := by
  rw [kGenFib_def]
  let i : Fin k := ⟨k - 1, by omega⟩
  have hi : (i : ℤ) + 2 - (k : ℤ) = 1 := by dsimp [i]; omega
  have hval : (i : ℕ) + 1 = k := by dsimp [i]; omega
  simpa [hi, hval] using
    kGenSeq_init hk (fun j : Fin k ↦ if (j : ℕ) + 1 = k then 1 else 0) i

/-- Vanishing of $F_n^{(k)} = 0$ on the initial nonpositive window $2 - k \le n \le 0$. -/
@[simp, grind =]
theorem kGenFib_neg_of_lt {k : ℕ} {n : ℤ} (h1 : 2 - (k : ℤ) ≤ n) (h2 : n ≤ 0) :
    kGenFib k n = 0 := by
  by_cases hk : k < 2
  · exact kGenFib_of_lt_two hk n
  · have hk2 : 2 ≤ k := by omega
    rw [kGenFib_def]
    let i : Fin k := ⟨(n + (k : ℤ) - 2).toNat, by omega⟩
    have hi : (i : ℤ) + 2 - (k : ℤ) = n := by dsimp [i]; omega
    have hval : (i : ℕ) + 1 ≠ k := by dsimp [i]; omega
    simpa [hi, hval] using
      kGenSeq_init hk2 (fun j : Fin k ↦ if (j : ℕ) + 1 = k then 1 else 0) i

/-- Initial value $L_0^{(k)} = 2$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenLucas_zero {k : ℕ} (hk : 2 ≤ k) : kGenLucas k 0 = 2 := by
  rw [kGenLucas_def]
  let i : Fin k := ⟨k - 2, by omega⟩
  have hi : (i : ℤ) + 2 - (k : ℤ) = 0 := by dsimp [i]; omega
  have h1 : (i : ℕ) + 1 ≠ k := by dsimp [i]; omega
  have h2 : (i : ℕ) + 2 = k := by dsimp [i]; omega
  simpa [hi, h1, h2] using
    kGenSeq_init hk (fun j : Fin k ↦
      if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 2 = k then 2 else 0) i

/-- Initial value $L_1^{(k)} = 1$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenLucas_one {k : ℕ} (hk : 2 ≤ k) : kGenLucas k 1 = 1 := by
  rw [kGenLucas_def]
  let i : Fin k := ⟨k - 1, by omega⟩
  have hi : (i : ℤ) + 2 - (k : ℤ) = 1 := by dsimp [i]; omega
  have h1 : (i : ℕ) + 1 = k := by dsimp [i]; omega
  simpa [hi, h1] using
    kGenSeq_init hk (fun j : Fin k ↦
      if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 2 = k then 2 else 0) i

/-- Vanishing of $L_n^{(k)} = 0$ on the initial negative window $2 - k \le n < 0$. -/
@[simp, grind =]
theorem kGenLucas_neg_of_lt {k : ℕ} {n : ℤ} (h1 : 2 - (k : ℤ) ≤ n) (h2 : n < 0) :
    kGenLucas k n = 0 := by
  by_cases hk : k < 2
  · exact kGenLucas_of_lt_two hk n
  · have hk2 : 2 ≤ k := by omega
    rw [kGenLucas_def]
    let i : Fin k := ⟨(n + (k : ℤ) - 2).toNat, by omega⟩
    have hi : (i : ℤ) + 2 - (k : ℤ) = n := by dsimp [i]; omega
    have hv1 : (i : ℕ) + 1 ≠ k := by dsimp [i]; omega
    have hv2 : (i : ℕ) + 2 ≠ k := by dsimp [i]; omega
    simpa [hi, hv1, hv2] using
      kGenSeq_init hk2 (fun j : Fin k ↦
        if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 2 = k then 2 else 0) i

/-! ### Universal two-sided recurrence, uniqueness, and fundamental identities -/

private lemma sum_Icc_one_split_bot {k : ℕ} (hk : 1 ≤ k) (f : ℤ → ℤ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), f i =
      f 1 + ∑ i ∈ Finset.Icc (2 : ℤ) (k : ℤ), f i := by
  have hIcc : Finset.Icc (1 : ℤ) (k : ℤ) = insert (1 : ℤ) (Finset.Icc (2 : ℤ) (k : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]

private lemma sum_Icc_one_split_top {k : ℕ} (hk : 1 ≤ k) (f : ℤ → ℤ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), f i =
      (∑ i ∈ Finset.Ico (1 : ℤ) (k : ℤ), f i) + f (k : ℤ) := by
  have hIcc : Finset.Icc (1 : ℤ) (k : ℤ) =
      insert (k : ℤ) (Finset.Ico (1 : ℤ) (k : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Universal integer-indexed $k$-term recurrence: for $k \ge 2$ and every $n \in \mathbb{Z}$,
`kGenSeq k init n = ∑ i ∈ Finset.Icc (1 : ℤ) k, kGenSeq k init (n - i)`. -/
theorem kGenSeq_eq_sum {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (n : ℤ) :
    kGenSeq k init n = ∑ i ∈ Finset.Icc (1 : ℤ) k, kGenSeq k init (n - i) := by
  by_cases hn : 2 ≤ n
  · have hm : k ≤ (n + (k : ℤ) - 2).toNat := by omega
    rw [kGenSeq_of_nonneg_shift hk init (by omega), kGenSeqPos_of_le init hm]
    refine Finset.sum_bij (fun i _ ↦ (i : ℤ) + 1)
      (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨(j - 1).toNat, Finset.mem_range.mpr (by
        simp only [Finset.mem_Icc] at hj; omega), by
        simp only [Finset.mem_Icc] at hj; omega⟩)
      (fun i hi ↦ ?_)
    have hi_lt : i < k := Finset.mem_range.mp hi
    rw [kGenSeq_of_nonneg_shift hk init (by omega)]
    congr 1
    omega
  · have hn1 : n ≤ 1 := by omega
    have : n - (k : ℤ) + (k : ℤ) - 2 < 0 := by omega
    let t : ℕ := (1 - (n - (k : ℤ))).toNat
    have ht : k ≤ t := by dsimp [t]; omega
    have hneg_nk : kGenSeq k init (n - (k : ℤ)) = kGenSeqNeg k init t := by
      rw [kGenSeq]
      split_ifs <;> first | rfl | omega
    rw [kGenSeqNeg_of_le (by omega) init ht] at hneg_nk
    have hfirst : kGenSeqNeg k init (t - k) = kGenSeq k init n := by
      rw [kGenSeq_of_le_one hk init hn1]
      congr 1
      dsimp [t]
      omega
    have hsum_ico :
        ∑ i ∈ Finset.Ico 1 k, kGenSeqNeg k init (t - i) =
          ∑ j ∈ Finset.Ico (1 : ℤ) k, kGenSeq k init (n - j) := by
      refine Finset.sum_bij (fun i _ ↦ (k : ℤ) - (i : ℤ))
        (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨(k - j).toNat, Finset.mem_Ico.mpr (by
          simp only [Finset.mem_Ico] at hj; omega), by
          simp only [Finset.mem_Ico] at hj; omega⟩)
        (fun i hi ↦ ?_)
      have hi_mem := Finset.mem_Ico.mp hi
      rw [kGenSeq_of_le_one hk init (by omega)]
      congr 1
      dsimp [t]
      omega
    rw [hfirst, hsum_ico] at hneg_nk
    rw [sum_Icc_one_split_top (by omega)]
    linarith

/-- Universal integer-indexed $k$-term recurrence for `PaperLib.Int.kGenFib`: for $k \ge 2$ and
all $n \in \mathbb{Z}$, $F_n^{(k)} = \sum_{i=1}^k F_{n-i}^{(k)}$. -/
theorem kGenFib_eq_sum {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenFib k n = ∑ i ∈ Finset.Icc (1 : ℤ) k, kGenFib k (n - i) := by
  rw [kGenFib_def]
  exact kGenSeq_eq_sum hk _ n

/-- Universal integer-indexed $k$-term recurrence for `PaperLib.Int.kGenLucas`: for $k \ge 2$ and
all $n \in \mathbb{Z}$, $L_n^{(k)} = \sum_{i=1}^k L_{n-i}^{(k)}$. -/
theorem kGenLucas_eq_sum {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenLucas k n = ∑ i ∈ Finset.Icc (1 : ℤ) k, kGenLucas k (n - i) := by
  rw [kGenLucas_def]
  exact kGenSeq_eq_sum hk _ n

/-- Evaluation $F_2^{(k)} = 1$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenFib_two {k : ℕ} (hk : 2 ≤ k) : kGenFib k 2 = 1 := by
  rw [kGenFib_eq_sum hk 2, sum_Icc_one_split_bot (by omega), show (2 : ℤ) - 1 = 1 by ring,
    kGenFib_one hk]
  have hzero : ∑ i ∈ Finset.Icc (2 : ℤ) k, kGenFib k (2 - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_mem := Finset.mem_Icc.mp hi
      exact kGenFib_neg_of_lt (by omega) (by omega)
  rw [hzero, add_zero]

/-- Evaluation $L_2^{(k)} = 3$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenLucas_two {k : ℕ} (hk : 2 ≤ k) : kGenLucas k 2 = 3 := by
  rw [kGenLucas_eq_sum hk 2, sum_Icc_one_split_bot (by omega),
    show (2 : ℤ) - 1 = 1 by ring, kGenLucas_one hk]
  have hsplit : ∑ i ∈ Finset.Icc (2 : ℤ) (k : ℤ), kGenLucas k (2 - i) =
      kGenLucas k 0 + ∑ i ∈ Finset.Icc (3 : ℤ) (k : ℤ), kGenLucas k (2 - i) := by
    have hIcc : Finset.Icc (2 : ℤ) (k : ℤ) = insert (2 : ℤ) (Finset.Icc (3 : ℤ) (k : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), sub_self]
  rw [hsplit, kGenLucas_zero hk]
  have hzero : ∑ i ∈ Finset.Icc (3 : ℤ) (k : ℤ), kGenLucas k (2 - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_mem := Finset.mem_Icc.mp hi
      exact kGenLucas_neg_of_lt (by omega) (by omega)
  rw [hzero, add_zero]
  norm_num

/-- Uniqueness for two-sided $k$-term linear recurrences: if two sequences $u, v : \mathbb{Z} \to
\mathbb{Z}$ satisfy $w_n = \sum_{i=1}^k w_{n-i}$ for all $n \in \mathbb{Z}$ and agree on the
initial window $[2 - k, 1]$, then $u = v$ on all of $\mathbb{Z}$. -/
theorem eq_of_kGenRec_eq_on_init {k : ℕ} {u v : ℤ → ℤ}
    (hu : ∀ n : ℤ, u n = ∑ i ∈ Finset.Icc (1 : ℤ) k, u (n - i))
    (hv : ∀ n : ℤ, v n = ∑ i ∈ Finset.Icc (1 : ℤ) k, v (n - i))
    (hinit : ∀ n ∈ Finset.Icc (2 - (k : ℤ)) 1, u n = v n) (n : ℤ) :
    u n = v n := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [hu n, hv n]
    simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  by_cases hn_ge : 2 - (k : ℤ) ≤ n
  · by_cases hn1 : n ≤ 1
    · exact hinit n (Finset.mem_Icc.mpr ⟨hn_ge, hn1⟩)
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
      clear hn_ge hn1 hn2
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rw [hu ((m : ℤ) + 2), hv ((m : ℤ) + 2)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        by_cases hle1 : (m : ℤ) + 2 - i ≤ 1
        · exact hinit _ (Finset.mem_Icc.mpr ⟨by omega, hle1⟩)
        · have hm' : ((m : ℤ) + 2 - i - 2).toNat < m := by omega
          have hEq : ((((m : ℤ) + 2 - i - 2).toNat : ℕ) : ℤ) + 2 = (m : ℤ) + 2 - i := by omega
          rw [← hEq]
          exact ih ((m : ℤ) + 2 - i - 2).toNat hm'
  · obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, 1 - (k : ℤ) - n = (t : ℤ) := ⟨(1 - (k : ℤ) - n).toNat, by omega⟩
    have hn_eq : n = 1 - (k : ℤ) - (t : ℤ) := by omega
    subst hn_eq
    clear hn_ge ht_eq
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have back_eq (w : ℤ → ℤ) (hw : ∀ x : ℤ, w x = ∑ i ∈ Finset.Icc (1 : ℤ) k, w (x - i))
          (x : ℤ) :
          w x = w (x + (k : ℤ)) - ∑ i ∈ Finset.Ico (1 : ℤ) k, w (x + (k : ℤ) - i) := by
        have hstep := hw (x + (k : ℤ))
        rw [sum_Icc_one_split_top hk1, add_sub_cancel_right] at hstep
        linarith
      rw [back_eq u hu, back_eq v hv]
      have hterm : ∀ x : ℤ, x ≤ 1 → (1 - (k : ℤ) - x).toNat < t → u x = v x := by
        intro x hx1 hxt
        by_cases hx_ge : 2 - (k : ℤ) ≤ x
        · exact hinit x (Finset.mem_Icc.mpr ⟨hx_ge, hx1⟩)
        · have hsub : 1 - (k : ℤ) - ((1 - (k : ℤ) - x).toNat : ℤ) = x := by omega
          rw [← hsub]
          exact ih (1 - (k : ℤ) - x).toNat hxt
      have hx0 : u (1 - (k : ℤ) - (t : ℤ) + (k : ℤ)) = v (1 - (k : ℤ) - (t : ℤ) + (k : ℤ)) := by
        by_cases hx_ge : 2 - (k : ℤ) ≤ 1 - (k : ℤ) - (t : ℤ) + (k : ℤ)
        · exact hinit _ (Finset.mem_Icc.mpr ⟨hx_ge, by omega⟩)
        · exact hterm _ (by omega) (by omega)
      have hsum :
          ∑ i ∈ Finset.Ico (1 : ℤ) k, u (1 - (k : ℤ) - (t : ℤ) + (k : ℤ) - i) =
            ∑ i ∈ Finset.Ico (1 : ℤ) k, v (1 - (k : ℤ) - (t : ℤ) + (k : ℤ) - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_mem := Finset.mem_Ico.mp hi
        by_cases hxi : 2 - (k : ℤ) ≤ 1 - (k : ℤ) - (t : ℤ) + (k : ℤ) - i
        · exact hinit _ (Finset.mem_Icc.mpr ⟨hxi, by omega⟩)
        · exact hterm _ (by omega) (by omega)
      rw [hx0, hsum]

/-- Any integer sequence satisfying the $k$-term recurrence (`2 ≤ k`) everywhere agrees with
`PaperLib.Int.kGenSeq` initialized from its values on `[2 - k, 1]`. -/
theorem eq_kGenSeq_of_eq_on_init {k : ℕ} (hk : 2 ≤ k) {u : ℤ → ℤ}
    (hu : ∀ n : ℤ, u n = ∑ i ∈ Finset.Icc (1 : ℤ) k, u (n - i))
    (init : Fin k → ℤ) (hinit : ∀ i : Fin k, u ((i : ℤ) + 2 - (k : ℤ)) = init i) (n : ℤ) :
    u n = kGenSeq k init n := by
  refine eq_of_kGenRec_eq_on_init hu (kGenSeq_eq_sum hk init) (fun m hm ↦ ?_) n
  have hm_mem := Finset.mem_Icc.mp hm
  let i : Fin k := ⟨(m + (k : ℤ) - 2).toNat, by omega⟩
  have hi_eq : (i : ℤ) + 2 - (k : ℤ) = m := by dsimp [i]; omega
  rw [← hi_eq, hinit i, kGenSeq_init hk init i]

/-- Every forward ray $m \mapsto \mathrm{kGenSeq}\,k\,\mathrm{init}\,(c + m)$ ($k \ge 2$) solves
`PaperLib.LinearRecurrence.kGenFibRecurrence k`. -/
theorem isSolution_kGenFibRecurrence_kGenSeq {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (c : ℤ) :
    (PaperLib.LinearRecurrence.kGenFibRecurrence k).IsSolution
      (fun m : ℕ ↦ kGenSeq k init (c + (m : ℤ))) := by
  rw [PaperLib.LinearRecurrence.isSolution_kGenFibRecurrence_iff]
  intro n
  rw [Nat.cast_add, ← add_assoc, kGenSeq_eq_sum hk init (c + (n : ℤ) + (k : ℤ))]
  refine Finset.sum_bij
    (fun i hi ↦ ⟨((k : ℤ) - i).toNat, by have := Finset.mem_Icc.mp hi; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := Finset.mem_Icc.mp hi₁
      have h2 := Finset.mem_Icc.mp hi₂
      have hv := congr_arg Fin.val h
      dsimp at hv
      omega)
    (fun j _ ↦ ⟨(k : ℤ) - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
      ext; dsimp; omega⟩)
    (fun i hi ↦ ?_)
  have hi_mem := Finset.mem_Icc.mp hi
  congr 1
  dsimp
  omega

/-- Every forward ray of `PaperLib.Int.kGenFib k` ($k \ge 2$) solves
`PaperLib.LinearRecurrence.kGenFibRecurrence k`. -/
theorem isSolution_kGenFibRecurrence_kGenFib {k : ℕ} (hk : 2 ≤ k) (c : ℤ) :
    (PaperLib.LinearRecurrence.kGenFibRecurrence k).IsSolution
      (fun m : ℕ ↦ kGenFib k (c + (m : ℤ))) :=
  isSolution_kGenFibRecurrence_kGenSeq hk _ c

/-- Every forward ray of `PaperLib.Int.kGenLucas k` ($k \ge 2$) solves
`PaperLib.LinearRecurrence.kGenFibRecurrence k`. -/
theorem isSolution_kGenFibRecurrence_kGenLucas {k : ℕ} (hk : 2 ≤ k) (c : ℤ) :
    (PaperLib.LinearRecurrence.kGenFibRecurrence k).IsSolution
      (fun m : ℕ ↦ kGenLucas k (c + (m : ℤ))) :=
  isSolution_kGenFibRecurrence_kGenSeq hk _ c

/-- For $k = 2$, `PaperLib.Int.kGenFib 2` coincides with `Int.fib` on all of $\mathbb{Z}$. -/
theorem kGenFib_two_eq_fib (n : ℤ) : kGenFib 2 n = Int.fib n := by
  refine eq_of_kGenRec_eq_on_init (k := 2) (kGenFib_eq_sum (by omega)) (fun m ↦ ?_)
    (fun m hm ↦ ?_) n
  · rw [show Finset.Icc (1 : ℤ) (2 : ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
    have hrec := Int.fib_add_two (m - 2)
    rw [show m - 2 + 2 = m by ring, show m - 2 + 1 = m - 1 by ring] at hrec
    linarith
  · have hm_mem := Finset.mem_Icc.mp hm
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp

/-- Backward boundary value $F_{1-k}^{(k)} = 1$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenFib_one_sub_self {k : ℕ} (hk : 2 ≤ k) : kGenFib k (1 - (k : ℤ)) = 1 := by
  have h1 := kGenFib_eq_sum hk 1
  rw [kGenFib_one hk, sum_Icc_one_split_top (by omega)] at h1
  have hzero : ∑ i ∈ Finset.Ico (1 : ℤ) k, kGenFib k (1 - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_mem := Finset.mem_Ico.mp hi
      exact kGenFib_neg_of_lt (by omega) (by omega)
  rw [hzero, zero_add] at h1
  exact h1.symm

/-- Backward boundary value $L_{1-k}^{(k)} = -1$ for $k \ge 2$. -/
@[simp, grind =]
theorem kGenLucas_one_sub_self {k : ℕ} (hk : 2 ≤ k) : kGenLucas k (1 - (k : ℤ)) = -1 := by
  have h1 := kGenLucas_eq_sum hk 1
  rw [kGenLucas_one hk, sum_Icc_one_split_top (by omega)] at h1
  have hsplit : ∑ i ∈ Finset.Ico (1 : ℤ) (k : ℤ), kGenLucas k (1 - i) =
      kGenLucas k 0 + ∑ i ∈ Finset.Ico (2 : ℤ) (k : ℤ), kGenLucas k (1 - i) := by
    have hIco : Finset.Ico (1 : ℤ) (k : ℤ) = insert (1 : ℤ) (Finset.Ico (2 : ℤ) (k : ℤ)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp), sub_self]
  rw [hsplit, kGenLucas_zero hk] at h1
  have hzero : ∑ i ∈ Finset.Ico (2 : ℤ) (k : ℤ), kGenLucas k (1 - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_mem := Finset.mem_Ico.mp hi
      exact kGenLucas_neg_of_lt (by omega) (by omega)
  rw [hzero, add_zero] at h1
  linarith

/-- Linear bridge expressing the $k$-generalized Lucas sequence in terms of consecutive
$k$-generalized Fibonacci numbers across all $n \in \mathbb{Z}$ ($k \ge 2$):
$L_n^{(k)} = 2F_{n+1}^{(k)} - F_n^{(k)}$. -/
theorem kGenLucas_eq_two_mul_kGenFib_succ_sub {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenLucas k n = 2 * kGenFib k (n + 1) - kGenFib k n := by
  let v : ℤ → ℤ := fun m ↦ 2 * kGenFib k (m + 1) - kGenFib k m
  have hv : ∀ m : ℤ, v m = ∑ i ∈ Finset.Icc (1 : ℤ) k, v (m - i) := by
    intro m
    dsimp [v]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := kGenFib_eq_sum hk (m + 1)
    have h2 := kGenFib_eq_sum hk m
    have h1' : ∑ i ∈ Finset.Icc (1 : ℤ) k, kGenFib k (m - i + 1) = kGenFib k (m + 1) := by
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    rw [h1', ← h2]
  refine eq_of_kGenRec_eq_on_init (kGenLucas_eq_sum hk) hv (fun m hm ↦ ?_) n
  have hm_mem := Finset.mem_Icc.mp hm
  by_cases hm1 : m = 1
  · subst hm1
    simp [v, hk]
  · by_cases hm0 : m = 0
    · subst hm0
      simp [v, hk]
    · have hm_lt : m < 0 := by omega
      rw [kGenLucas_neg_of_lt hm_mem.1 hm_lt]
      dsimp [v]
      rw [kGenFib_neg_of_lt (by omega) (by omega), kGenFib_neg_of_lt hm_mem.1 (by omega)]
      ring

private lemma kGenRec_eq_two_mul_pred_sub {k : ℕ} (hk : 2 ≤ k) {u : ℤ → ℤ}
    (hrec : ∀ n : ℤ, u n = ∑ i ∈ Finset.Icc (1 : ℤ) k, u (n - i)) (n : ℤ) :
    u n = 2 * u (n - 1) - u (n - (k + 1)) := by
  have h1 : u n = u (n - 1) + ∑ i ∈ Finset.Icc (2 : ℤ) (k : ℤ), u (n - i) := by
    rw [hrec n, sum_Icc_one_split_bot (by omega)]
  have h2 : u (n - 1) = (∑ i ∈ Finset.Icc (2 : ℤ) (k : ℤ), u (n - i)) + u (n - (k + 1)) := by
    rw [hrec (n - 1)]
    have hshift : ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), u (n - 1 - i) =
        ∑ j ∈ Finset.Icc (2 : ℤ) ((k : ℤ) + 1), u (n - j) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr (by
          simp only [Finset.mem_Icc] at hj; omega), by omega⟩)
        (fun i _ ↦ by congr 1; omega)
    have hIcc : Finset.Icc (2 : ℤ) ((k : ℤ) + 1) =
        insert ((k : ℤ) + 1) (Finset.Icc (2 : ℤ) (k : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hshift, hIcc, Finset.sum_insert (by simp), add_comm]
  linarith

/-- Shifted four-term recurrence for `PaperLib.Int.kGenSeq` ($k \ge 2$, $n \in \mathbb{Z}$):
$u_n = 2u_{n-1} - u_{n-(k+1)}$. -/
theorem kGenSeq_eq_two_mul_pred_sub {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (n : ℤ) :
    kGenSeq k init n = 2 * kGenSeq k init (n - 1) - kGenSeq k init (n - (k + 1)) :=
  kGenRec_eq_two_mul_pred_sub hk (kGenSeq_eq_sum hk init) n

/-- Shifted four-term recurrence for `PaperLib.Int.kGenFib` ($k \ge 2$, $n \in \mathbb{Z}$):
$F_n^{(k)} = 2F_{n-1}^{(k)} - F_{n-(k+1)}^{(k)}$. -/
theorem kGenFib_eq_two_mul_pred_sub {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenFib k n = 2 * kGenFib k (n - 1) - kGenFib k (n - (k + 1)) :=
  kGenSeq_eq_two_mul_pred_sub hk _ n

/-- Shifted four-term recurrence for `PaperLib.Int.kGenLucas` ($k \ge 2$, $n \in \mathbb{Z}$):
$L_n^{(k)} = 2L_{n-1}^{(k)} - L_{n-(k+1)}^{(k)}$. -/
theorem kGenLucas_eq_two_mul_pred_sub {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenLucas k n = 2 * kGenLucas k (n - 1) - kGenLucas k (n - (k + 1)) :=
  kGenSeq_eq_two_mul_pred_sub hk _ n

/-! ### Positivity, exact formulas, and exponential upper bounds -/

/-- Nonnegativity $0 \le F_n^{(k)}$ for all $k \ge 2$ and $n \ge 2 - k$. -/
theorem kGenFib_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 2 - (k : ℤ) ≤ n) :
    0 ≤ kGenFib k n := by
  by_cases hn0 : n ≤ 0
  · rw [kGenFib_neg_of_lt hn hn0]
  · by_cases hn1 : n = 1
    · subst hn1; simp [hk]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
      clear hn hn0 hn1
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rw [kGenFib_eq_sum hk ((m : ℤ) + 2)]
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        by_cases hle0 : (m : ℤ) + 2 - i ≤ 0
        · rw [kGenFib_neg_of_lt (by omega) hle0]
        · by_cases h1 : (m : ℤ) + 2 - i = 1
          · rw [h1, kGenFib_one hk]; omega
          · have hm' : ((m : ℤ) + 2 - i - 2).toNat < m := by omega
            have hEq : ((((m : ℤ) + 2 - i - 2).toNat : ℕ) : ℤ) + 2 = (m : ℤ) + 2 - i := by omega
            rw [← hEq]
            exact ih ((m : ℤ) + 2 - i - 2).toNat hm'

/-- Strict positivity $0 < F_n^{(k)}$ for all $k \ge 2$ and $n \ge 1$. -/
theorem kGenFib_pos {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) : 0 < kGenFib k n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  clear hn
  induction m with
  | zero => simp [hk]
  | succ m ih =>
    have hidx : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
    rw [hidx, kGenFib_eq_sum hk ((m : ℤ) + 2), sum_Icc_one_split_bot (by omega)]
    have htail : 0 ≤ ∑ i ∈ Finset.Icc (2 : ℤ) k, kGenFib k ((m : ℤ) + 2 - i) :=
      Finset.sum_nonneg fun i hi ↦ kGenFib_nonneg hk (by
        have := (Finset.mem_Icc.mp hi).2; omega)
    rw [show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring]
    linarith

/-- Nonnegativity $0 \le L_n^{(k)}$ for all $k \ge 2$ and $n \ge 2 - k$. -/
theorem kGenLucas_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 2 - (k : ℤ) ≤ n) :
    0 ≤ kGenLucas k n := by
  by_cases hn0 : n < 0
  · rw [kGenLucas_neg_of_lt hn hn0]
  · by_cases h0 : n = 0
    · subst h0; simp [hk]
    · by_cases h1 : n = 1
      · subst h1; simp [hk]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
        clear hn hn0 h0 h1
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          rw [kGenLucas_eq_sum hk ((m : ℤ) + 2)]
          refine Finset.sum_nonneg fun i hi ↦ ?_
          have hi_mem := Finset.mem_Icc.mp hi
          by_cases hlt0 : (m : ℤ) + 2 - i < 0
          · rw [kGenLucas_neg_of_lt (by omega) hlt0]
          · by_cases hz : (m : ℤ) + 2 - i = 0
            · rw [hz, kGenLucas_zero hk]; omega
            · by_cases h1' : (m : ℤ) + 2 - i = 1
              · rw [h1', kGenLucas_one hk]; omega
              · have hm' : ((m : ℤ) + 2 - i - 2).toNat < m := by omega
                have hEq :
                    ((((m : ℤ) + 2 - i - 2).toNat : ℕ) : ℤ) + 2 = (m : ℤ) + 2 - i := by omega
                rw [← hEq]
                exact ih ((m : ℤ) + 2 - i - 2).toNat hm'

/-- Strict positivity $0 < L_n^{(k)}$ for all $k \ge 2$ and $n \ge 0$. -/
theorem kGenLucas_pos {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n) : 0 < kGenLucas k n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
  clear hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp [hk]
    · simp [hk]
    · have hidx : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      rw [hidx, kGenLucas_eq_sum hk ((m : ℤ) + 2), sum_Icc_one_split_bot (by omega)]
      have htail : 0 ≤ ∑ i ∈ Finset.Icc (2 : ℤ) k, kGenLucas k ((m : ℤ) + 2 - i) :=
        Finset.sum_nonneg fun i hi ↦ kGenLucas_nonneg hk (by
          have := (Finset.mem_Icc.mp hi).2; omega)
      have hprev : 0 < kGenLucas k ((m : ℤ) + 2 - 1) := by
        have hEq : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 2 - 1 := by omega
        rw [← hEq]
        exact ih (m + 1) (by omega)
      linarith

/-- Exact power-of-two formula $F_n^{(k)} = 2^{n-2}$ for $k \ge 2$ and $2 \le n \le k$. -/
theorem kGenFib_eq_two_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    kGenFib k n = (2 : ℤ) ^ (n - 2) := by
  induction n, hn2 using Nat.le_induction with
  | base => simp [hk]
  | succ n hn2 ih =>
    have hrec := kGenFib_eq_two_mul_pred_sub hk ((n + 1 : ℕ) : ℤ)
    have hzero : kGenFib k (((n + 1 : ℕ) : ℤ) - ((k : ℤ) + 1)) = 0 :=
      kGenFib_neg_of_lt (by omega) (by omega)
    rw [hzero, sub_zero, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
      ih (by omega)] at hrec
    rw [hrec, show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']

/-- Exact evaluation $F_{k+1}^{(k)} = 2^{k-1}$ for $k \ge 2$. -/
theorem kGenFib_succ_self {k : ℕ} (hk : 2 ≤ k) : kGenFib k (k + 1 : ℕ) = (2 : ℤ) ^ (k - 1) := by
  have hrec := kGenFib_eq_two_mul_pred_sub hk ((k + 1 : ℕ) : ℤ)
  have hzero : ((k + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) = 0 := by push_cast; ring
  rw [hzero, kGenFib_zero, sub_zero, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
    kGenFib_eq_two_pow hk hk le_rfl] at hrec
  rw [hrec, show k - 1 = (k - 2) + 1 by omega, pow_succ']

/-- Strict exponential upper bound $F_n^{(k)} < 2^{n-2}$ for $k \ge 2$ and $n \ge k + 2$. -/
theorem kGenFib_lt_two_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : k + 2 ≤ n) :
    kGenFib k n < (2 : ℤ) ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hrec := kGenFib_eq_two_mul_pred_sub hk ((k + 2 : ℕ) : ℤ)
    have h1 : ((k + 2 : ℕ) : ℤ) - ((k : ℤ) + 1) = 1 := by push_cast; ring
    rw [h1, kGenFib_one hk,
      show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      kGenFib_succ_self hk] at hrec
    rw [show k + 2 - 2 = (k - 1) + 1 by omega, pow_succ']
    omega
  | succ n hn ih =>
    have hrec := kGenFib_eq_two_mul_pred_sub hk ((n + 1 : ℕ) : ℤ)
    have hpos : 0 < kGenFib k (((n + 1 : ℕ) : ℤ) - ((k : ℤ) + 1)) :=
      kGenFib_pos hk (by omega)
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring] at hrec
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
    linarith

/-- Non-strict exponential upper bound $F_n^{(k)} \le 2^{n-2}$ for $k \ge 2$ and $n \ge 2$. -/
theorem kGenFib_le_two_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    kGenFib k n ≤ (2 : ℤ) ^ (n - 2) := by
  by_cases hle : n ≤ k
  · exact (kGenFib_eq_two_pow hk hn hle).le
  · by_cases hsucc : n = k + 1
    · subst hsucc
      rw [kGenFib_succ_self hk, show k + 1 - 2 = k - 1 by omega]
    · exact (kGenFib_lt_two_pow hk (by omega)).le

/-- Exact formula $L_n^{(k)} = 3 \cdot 2^{n-2}$ for $k \ge 2$ and $2 \le n \le k$. -/
theorem kGenLucas_eq_three_mul_two_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    kGenLucas k n = 3 * (2 : ℤ) ^ (n - 2) := by
  induction n, hn2 using Nat.le_induction with
  | base => simp [hk]
  | succ n hn2 ih =>
    have hrec := kGenLucas_eq_two_mul_pred_sub hk ((n + 1 : ℕ) : ℤ)
    have hzero : kGenLucas k (((n + 1 : ℕ) : ℤ) - ((k : ℤ) + 1)) = 0 :=
      kGenLucas_neg_of_lt (by omega) (by omega)
    rw [hzero, sub_zero, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
      ih (by omega)] at hrec
    rw [hrec, show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
    ring

/-- Exact evaluation $L_{k+1}^{(k)} = 3 \cdot 2^{k-1} - 2$ for $k \ge 2$. -/
theorem kGenLucas_succ_self {k : ℕ} (hk : 2 ≤ k) :
    kGenLucas k (k + 1 : ℕ) = 3 * (2 : ℤ) ^ (k - 1) - 2 := by
  have hrec := kGenLucas_eq_two_mul_pred_sub hk ((k + 1 : ℕ) : ℤ)
  have hzero : ((k + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) = 0 := by push_cast; ring
  rw [hzero, kGenLucas_zero hk, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
    kGenLucas_eq_three_mul_two_pow hk hk le_rfl] at hrec
  rw [hrec, show k - 1 = (k - 2) + 1 by omega, pow_succ']
  ring

/-- Strict exponential upper bound $L_n^{(k)} < 3 \cdot 2^{n-2}$ for $k \ge 2$ and $n \ge k + 1$.
-/
theorem kGenLucas_lt_three_mul_two_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : k + 1 ≤ n) :
    kGenLucas k n < 3 * (2 : ℤ) ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [kGenLucas_succ_self hk, show k + 1 - 2 = k - 1 by omega]
    omega
  | succ n hn ih =>
    have hrec := kGenLucas_eq_two_mul_pred_sub hk ((n + 1 : ℕ) : ℤ)
    have hpos : 0 < kGenLucas k (((n + 1 : ℕ) : ℤ) - ((k : ℤ) + 1)) :=
      kGenLucas_pos hk (by omega)
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring] at hrec
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
    linarith

/-- Non-strict exponential upper bound $L_n^{(k)} \le 3 \cdot 2^{n-2}$ for $k \ge 2$ and $n \ge 2$.
-/
theorem kGenLucas_le_three_mul_two_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    kGenLucas k n ≤ 3 * (2 : ℤ) ^ (n - 2) := by
  by_cases hle : n ≤ k
  · exact (kGenLucas_eq_three_mul_two_pow hk hn hle).le
  · exact (kGenLucas_lt_three_mul_two_pow hk (by omega)).le

/-! ### Mod-2 periodicity and parity characterization -/

/-- Step periodicity modulo `2` for `PaperLib.Int.kGenSeq`:
$u_{n + (k + 1)} \equiv u_n \pmod{2}$ for all $n \in \mathbb{Z}$ ($k \ge 2$). -/
theorem kGenSeq_modEq_two_add {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (n : ℤ) :
    kGenSeq k init (n + ((k : ℤ) + 1)) ≡ kGenSeq k init n [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  have hrec := kGenSeq_eq_two_mul_pred_sub hk init (n + ((k : ℤ) + 1))
  rw [add_sub_cancel_right] at hrec
  refine ⟨kGenSeq k init n - kGenSeq k init (n + ((k : ℤ) + 1) - 1), ?_⟩
  linarith

/-- Full-integer periodicity modulo `2` for `PaperLib.Int.kGenSeq`:
$u_{n + m(k + 1)} \equiv u_n \pmod{2}$ for all $n, m \in \mathbb{Z}$ ($k \ge 2$). -/
theorem kGenSeq_modEq_two_add_mul {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (n m : ℤ) :
    kGenSeq k init (n + m * ((k : ℤ) + 1)) ≡ kGenSeq k init n [ZMOD 2] := by
  obtain ⟨a, rfl | rfl⟩ := m.eq_nat_or_neg
  · induction a with
    | zero => simp
    | succ a ih =>
      push_cast
      rw [show n + ((a : ℤ) + 1) * ((k : ℤ) + 1) =
        (n + (a : ℤ) * ((k : ℤ) + 1)) + ((k : ℤ) + 1) by ring]
      exact (kGenSeq_modEq_two_add hk init _).trans ih
  · induction a with
    | zero => simp
    | succ a ih =>
      push_cast
      have hstep := kGenSeq_modEq_two_add hk init (n + -((a : ℤ) + 1) * ((k : ℤ) + 1))
      rw [show n + -((a : ℤ) + 1) * ((k : ℤ) + 1) + ((k : ℤ) + 1) =
        n + -(a : ℤ) * ((k : ℤ) + 1) by ring] at hstep
      exact hstep.symm.trans ih

/-- Step periodicity modulo `2` for `PaperLib.Int.kGenFib`:
$F_{n + (k + 1)}^{(k)} \equiv F_n^{(k)} \pmod{2}$ for all $n \in \mathbb{Z}$ ($k \ge 2$). -/
theorem kGenFib_modEq_two_add {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenFib k (n + ((k : ℤ) + 1)) ≡ kGenFib k n [ZMOD 2] :=
  kGenSeq_modEq_two_add hk _ n

/-- Full-integer periodicity modulo `2` for `PaperLib.Int.kGenFib`:
$F_{n + m(k + 1)}^{(k)} \equiv F_n^{(k)} \pmod{2}$ for all $n, m \in \mathbb{Z}$ ($k \ge 2$). -/
theorem kGenFib_modEq_two_add_mul {k : ℕ} (hk : 2 ≤ k) (n m : ℤ) :
    kGenFib k (n + m * ((k : ℤ) + 1)) ≡ kGenFib k n [ZMOD 2] :=
  kGenSeq_modEq_two_add_mul hk _ n m

/-- Step periodicity modulo `2` for `PaperLib.Int.kGenLucas`:
$L_{n + (k + 1)}^{(k)} \equiv L_n^{(k)} \pmod{2}$ for all $n \in \mathbb{Z}$ ($k \ge 2$). -/
theorem kGenLucas_modEq_two_add {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenLucas k (n + ((k : ℤ) + 1)) ≡ kGenLucas k n [ZMOD 2] :=
  kGenSeq_modEq_two_add hk _ n

/-- Full-integer periodicity modulo `2` for `PaperLib.Int.kGenLucas`:
$L_{n + m(k + 1)}^{(k)} \equiv L_n^{(k)} \pmod{2}$ for all $n, m \in \mathbb{Z}$ ($k \ge 2$). -/
theorem kGenLucas_modEq_two_add_mul {k : ℕ} (hk : 2 ≤ k) (n m : ℤ) :
    kGenLucas k (n + m * ((k : ℤ) + 1)) ≡ kGenLucas k n [ZMOD 2] :=
  kGenSeq_modEq_two_add_mul hk _ n m

/-- Universal parity congruence $L_n^{(k)} \equiv F_n^{(k)} \pmod{2}$ for all $k \ge 2$ and
$n \in \mathbb{Z}$. -/
theorem kGenLucas_modEq_two_kGenFib {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kGenLucas k n ≡ kGenFib k n [ZMOD 2] := by
  rw [kGenLucas_eq_two_mul_kGenFib_succ_sub hk, Int.modEq_iff_dvd]
  exact ⟨kGenFib k n - kGenFib k (n + 1), by ring⟩

private lemma even_iff_modEq_two {a b : ℤ} (h : a ≡ b [ZMOD 2]) : Even a ↔ Even b := by
  simp only [Int.even_iff]
  exact ⟨fun ha ↦ h.symm.eq.trans ha, fun hb ↦ h.eq.trans hb⟩

/-- Shift invariance of parity for `PaperLib.Int.kGenLucas`:
`Even (kGenLucas k (r + m * (k + 1))) ↔ Even (kGenLucas k r)` ($k \ge 2$). -/
theorem even_kGenLucas_iff_add_mul {k : ℕ} (hk : 2 ≤ k) (r m : ℤ) :
    Even (kGenLucas k (r + m * ((k : ℤ) + 1))) ↔ Even (kGenLucas k r) :=
  even_iff_modEq_two (kGenLucas_modEq_two_add_mul hk r m)

/-- Reduction of the parity of $L_n^{(k)}$ to the remainder $n \bmod (k + 1)$ ($k \ge 2$). -/
theorem even_kGenLucas_iff_emod {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Even (kGenLucas k n) ↔ Even (kGenLucas k (n % ((k : ℤ) + 1))) := by
  have hdiv : n = n % ((k : ℤ) + 1) + (n / ((k : ℤ) + 1)) * ((k : ℤ) + 1) := by
    have h := Int.emod_add_mul_ediv n ((k : ℤ) + 1)
    linarith [mul_comm ((k : ℤ) + 1) (n / ((k : ℤ) + 1))]
  conv_lhs => rw [hdiv]
  exact even_kGenLucas_iff_add_mul hk _ _

/-- Exact parity characterization of $L_n^{(k)}$ across all $n \in \mathbb{Z}$ ($k \ge 2$):
$L_n^{(k)}$ is even if and only if $n \bmod (k + 1) \in \{0\} \cup [3, k]$. -/
theorem even_kGenLucas_iff_mod {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Even (kGenLucas k n) ↔ n % ((k : ℤ) + 1) = 0 ∨ 3 ≤ n % ((k : ℤ) + 1) := by
  rw [even_kGenLucas_iff_emod hk n]
  set r : ℤ := n % ((k : ℤ) + 1)
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrk : r < (k : ℤ) + 1 := Int.emod_lt_of_pos n (by omega)
  by_cases h0 : r = 0
  · simp [h0, hk]
  · by_cases h1 : r = 1
    · simp [h1, hk]
    · by_cases h2 : r = 2
      · simp only [h2, hk, kGenLucas_two]
        decide
      · have hr3 : 3 ≤ r := by omega
        have hr_eq : r = ((r.toNat : ℕ) : ℤ) := by omega
        have : 3 ≤ r.toNat := by omega
        have hmk : r.toNat ≤ k := by omega
        rw [hr_eq, kGenLucas_eq_three_mul_two_pow hk (by omega) hmk,
          show r.toNat - 2 = (r.toNat - 3) + 1 by omega, pow_succ']
        simp [hr3]

/-- Exact oddness characterization of $L_n^{(k)}$ across all $n \in \mathbb{Z}$ ($k \ge 2$):
$L_n^{(k)}$ is odd if and only if $n \bmod (k + 1) \in \{1, 2\}$. -/
theorem odd_kGenLucas_iff_mod {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Odd (kGenLucas k n) ↔ n % ((k : ℤ) + 1) = 1 ∨ n % ((k : ℤ) + 1) = 2 := by
  rw [← Int.not_even_iff_odd, even_kGenLucas_iff_mod hk n]
  have hr0 : 0 ≤ n % ((k : ℤ) + 1) := Int.emod_nonneg n (by omega)
  omega

/-- Exact parity characterization of $F_n^{(k)}$ across all $n \in \mathbb{Z}$ ($k \ge 2$):
$F_n^{(k)}$ is even if and only if $n \bmod (k + 1) \in \{0\} \cup [3, k]$. -/
theorem even_kGenFib_iff_mod {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Even (kGenFib k n) ↔ n % ((k : ℤ) + 1) = 0 ∨ 3 ≤ n % ((k : ℤ) + 1) := by
  rw [← even_iff_modEq_two (kGenLucas_modEq_two_kGenFib hk n)]
  exact even_kGenLucas_iff_mod hk n

/-- Exact oddness characterization of $F_n^{(k)}$ across all $n \in \mathbb{Z}$ ($k \ge 2$):
$F_n^{(k)}$ is odd if and only if $n \bmod (k + 1) \in \{1, 2\}$. -/
theorem odd_kGenFib_iff_mod {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Odd (kGenFib k n) ↔ n % ((k : ℤ) + 1) = 1 ∨ n % ((k : ℤ) + 1) = 2 := by
  rw [← Int.not_even_iff_odd, even_kGenFib_iff_mod hk n]
  have hr0 : 0 ≤ n % ((k : ℤ) + 1) := Int.emod_nonneg n (by omega)
  omega

/-! ### Concrete evaluations and sharpness witnesses at `k = 2, 3` -/

/-- Benchmark evaluation $L_0^{(2)} = 2$. -/
theorem kGenLucas_two_zero : kGenLucas 2 0 = 2 := kGenLucas_zero le_rfl

/-- Benchmark evaluation $L_1^{(2)} = 1$. -/
theorem kGenLucas_two_one : kGenLucas 2 1 = 1 := kGenLucas_one le_rfl

/-- Benchmark evaluation $L_2^{(2)} = 3$. -/
theorem kGenLucas_two_two : kGenLucas 2 2 = 3 := kGenLucas_two le_rfl

/-- Benchmark evaluation $L_3^{(2)} = 4$. -/
theorem kGenLucas_two_three : kGenLucas 2 3 = 4 := by
  simpa using kGenLucas_succ_self (k := 2) le_rfl

/-- Negative-index benchmark $L_{-1}^{(2)} = -1$. -/
theorem kGenLucas_two_neg_one : kGenLucas 2 (-1) = -1 := by
  simpa using kGenLucas_one_sub_self (k := 2) le_rfl

/-- Negative-index benchmark $L_{-2}^{(2)} = 3$. -/
theorem kGenLucas_two_neg_two : kGenLucas 2 (-2) = 3 := by
  have h := kGenLucas_eq_two_mul_pred_sub (k := 2) le_rfl 1
  norm_num [kGenLucas_two_one, kGenLucas_two_zero] at h
  linarith

/-- Negative-index benchmark $L_{-3}^{(2)} = -4$. -/
theorem kGenLucas_two_neg_three : kGenLucas 2 (-3) = -4 := by
  have h := kGenLucas_eq_two_mul_pred_sub (k := 2) le_rfl 0
  norm_num [kGenLucas_two_zero, kGenLucas_two_neg_one] at h
  linarith

private lemma kGenLucas_three_step (n : ℤ) :
    kGenLucas 3 n = 2 * kGenLucas 3 (n - 1) - kGenLucas 3 (n - 4) := by
  simpa using kGenLucas_eq_two_mul_pred_sub (k := 3) (by omega) n

/-- Benchmark evaluation $L_3^{(3)} = 6$. -/
theorem kGenLucas_three_three : kGenLucas 3 3 = 6 := by
  simpa using kGenLucas_eq_three_mul_two_pow (k := 3) (n := 3) (by omega) (by omega) le_rfl

/-- Benchmark evaluation $L_4^{(3)} = 10$. -/
theorem kGenLucas_three_four : kGenLucas 3 4 = 10 := by
  simpa using kGenLucas_succ_self (k := 3) (by omega)

/-- Benchmark evaluation $L_5^{(3)} = 19$. -/
theorem kGenLucas_three_five : kGenLucas 3 5 = 19 := by
  have h := kGenLucas_three_step 5
  norm_num [kGenLucas_three_four, kGenLucas_one (k := 3) (by omega)] at h
  exact h

/-- Benchmark evaluation $L_6^{(3)} = 35$. -/
theorem kGenLucas_three_six : kGenLucas 3 6 = 35 := by
  have h := kGenLucas_three_step 6
  norm_num [kGenLucas_three_five, kGenLucas_two (k := 3) (by omega)] at h
  exact h

/-- Benchmark evaluation $L_7^{(3)} = 64$. -/
theorem kGenLucas_three_seven : kGenLucas 3 7 = 64 := by
  have h := kGenLucas_three_step 7
  norm_num [kGenLucas_three_six, kGenLucas_three_three] at h
  exact h

/-- Benchmark evaluation $L_8^{(3)} = 118$. -/
theorem kGenLucas_three_eight : kGenLucas 3 8 = 118 := by
  have h := kGenLucas_three_step 8
  norm_num [kGenLucas_three_seven, kGenLucas_three_four] at h
  exact h

/-- Benchmark evaluation $L_9^{(3)} = 217$. -/
theorem kGenLucas_three_nine : kGenLucas 3 9 = 217 := by
  have h := kGenLucas_three_step 9
  norm_num [kGenLucas_three_eight, kGenLucas_three_five] at h
  exact h

/-- Benchmark evaluation $L_{10}^{(3)} = 399$. -/
theorem kGenLucas_three_ten : kGenLucas 3 10 = 399 := by
  have h := kGenLucas_three_step 10
  norm_num [kGenLucas_three_nine, kGenLucas_three_six] at h
  exact h

/-- Benchmark evaluation $L_{11}^{(3)} = 734$. -/
theorem kGenLucas_three_eleven : kGenLucas 3 11 = 734 := by
  have h := kGenLucas_three_step 11
  norm_num [kGenLucas_three_ten, kGenLucas_three_seven] at h
  exact h

/-- Benchmark evaluation $F_3^{(3)} = 2$. -/
theorem kGenFib_three_three : kGenFib 3 3 = 2 := by
  simpa using kGenFib_eq_two_pow (k := 3) (n := 3) (by omega) (by omega) le_rfl

/-- Benchmark evaluation $F_4^{(3)} = 4$. -/
theorem kGenFib_three_four : kGenFib 3 4 = 4 := by
  simpa using kGenFib_succ_self (k := 3) (by omega)

/-- Parity witness at $k = 3, n = 11$: $L_{11}^{(3)} = 734$ is even. -/
theorem even_kGenLucas_three_eleven : Even (kGenLucas 3 11) := by
  rw [even_kGenLucas_iff_mod (by omega)]
  norm_num

/-- Parity witness at $k = 3, n = 10$: $L_{10}^{(3)} = 399$ is odd. -/
theorem odd_kGenLucas_three_ten : Odd (kGenLucas 3 10) := by
  rw [odd_kGenLucas_iff_mod (by omega)]
  norm_num

/-- Sharpness witness for `PaperLib.Int.kGenLucas_lt_three_mul_two_pow`: at $n = k = 2$,
$L_2^{(2)} = 3$ is not strictly less than $3 \cdot 2^{2-2} = 3$. -/
theorem not_kGenLucas_two_two_lt_three_mul_two_pow :
    ¬ kGenLucas 2 2 < 3 * (2 : ℤ) ^ (2 - 2) := by
  rw [kGenLucas_two_two]
  norm_num

end PaperLib.Int
