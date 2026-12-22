module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Generalized $k$-Pell Sequences, Companion Matrices, and Dominant Real Roots

This module develops the algebraic and real-analytic foundations of $k$-generalized Pell sequences
`P : ℤ → ℤ` (`Int.IsKPellSequence`, `Int.kPellStdSeq`), their `k × k` companion matrix transition
(`Int.kPellCompanionMatrix`, `Int.kPellStateVec`) and homogeneous `LinearRecurrence` representation
(`Int.kPellLinearRecurrence`), the characteristic polynomial
`Ψ_k(X) = X^k - 2 X^{k-1} - ∑_{j=0}^{k-2} X^j` for `k ≥ 1` with `Ψ_0(X) = 1`
(`Int.kPellCharPoly`), its agreement with `LinearRecurrence.charPoly`, the unique positive dominant
real root `α(k) ∈ [1 + √2, φ²)` (`Int.kPellRoot`), and the exponential upper bound
`P_n ≤ α(k)^{n - 1}` (`Int.IsKPellSequence.le_kPellRoot_zpow_sub_one`).

## Main declarations

- `Real.goldenRatio_quad_eq_zero`, `Real.goldenRatio_sq_eq`, `Real.one_lt_goldenRatio_sq`:
  quadratic identity `(φ²)² - 3 φ² + 1 = 0`, explicit radical form `φ² = (3 + √5) / 2`, and lower
  bound `1 < φ²` for the squared golden ratio.
- `Finset.sum_Icc_two_eq_add_shift`: interval-sum splitting identity for `Finset.Icc 2 k`
  (`2 ≤ k`) peeling off the initial `j = 2` term and shifting indices.
- `Int.IsKPellSequence`, `Int.kPellStdAux`, `Int.kPellStdSeq`,
  `Int.isKPellSequence_iff_eq_kPellStdSeq`: predicate for `k`-generalized Pell sequences, strong
  recursive construction of the canonical sequence `P^{(k)}`, and uniqueness characterization.
- `Int.kPellStateVec`, `Int.kPellCompanionMatrix`,
  `Int.IsKPellSequence.kPellCompanionMatrix_mulVec_kPellStateVec`,
  `Int.IsKPellSequence.kPellCompanionMatrix_pow_mulVec_kPellStateVec`: `k`-dimensional state vector,
  companion matrix `M_k`, and single-step and iterated transition formulas.
- `Int.kPellLinearRecurrence`, `Int.kPellCharPoly`, `Int.charPoly_kPellLinearRecurrence`,
  `Int.sub_one_mul_kPellCharPoly`, `Int.derivative_sub_one_mul_kPellCharPoly`,
  `Int.IsKPellSequence.isSolution_kPellLinearRecurrence`: order-`k` linear recurrence, monic
  degree-`k` characteristic polynomial `Ψ_k(X)`, `(X - 1) Ψ_k(X)` factorization and formal
  derivative, and solution bridge.
- `Int.kPellRoot`, `Int.aeval_kPellRoot`, `Int.kPellRoot_unique`,
  `Int.one_add_sqrt_two_le_kPellRoot`, `Int.kPellRoot_lt_goldenRatio_sq`,
  `Int.IsKPellSequence.le_kPellRoot_zpow_sub_one`: unique positive real root `α(k)` of `Ψ_k(X)`,
  its enclosure `[1 + √2, φ²)`, and the exponential growth bound `P_n ≤ α(k)^{n - 1}`.

## References

* Cristina Flaut, Diana Savin, *Some remarks regarding l elements defined in algebras obtained
  by the Cayley-Dickson process*, arXiv:1807.05601 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-- The squared golden ratio $\varphi^2$ satisfies the quadratic equation
$(\varphi^2)^2 - 3\varphi^2 + 1 = 0$. -/
theorem goldenRatio_quad_eq_zero : (goldenRatio ^ 2) ^ 2 - 3 * goldenRatio ^ 2 + 1 = 0 := by
  have h := Real.goldenRatio_sq
  calc
    (goldenRatio ^ 2) ^ 2 - 3 * goldenRatio ^ 2 + 1
      = (goldenRatio + 1) ^ 2 - 3 * (goldenRatio + 1) + 1 := by rw [h]
    _ = goldenRatio ^ 2 - (goldenRatio + 1) := by ring
    _ = 0 := by rw [h, sub_self]

/-- The squared golden ratio $\varphi^2$ equals $\frac{3 + \sqrt{5}}{2}$. -/
theorem goldenRatio_sq_eq : goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [Real.goldenRatio_sq, Real.goldenRatio]
  ring

/-- The squared golden ratio $\varphi^2$ is strictly greater than $1$. -/
theorem one_lt_goldenRatio_sq : 1 < goldenRatio ^ 2 := by
  have h := Real.one_lt_goldenRatio
  nlinarith [Real.goldenRatio_sq]

end Real

namespace Finset

/-- For $2 \le k$ and a map $g : \mathbb{N} \to M$ into an additive commutative monoid, splitting
off the $j = 2$ term and shifting indices rewrites $\sum_{j=2}^k g(j)$ as
$g(2) + \sum_{m=2}^{k-1} g(m + 1)$. -/
theorem sum_Icc_two_eq_add_shift {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 2 ≤ k) (g : ℕ → M) :
    ∑ j ∈ Icc 2 k, g j = g 2 + ∑ m ∈ Icc 2 (k - 1), g (m + 1) := by
  have hIcc : Icc 2 k = insert 2 (Icc 3 k) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp)]
  congr 1
  refine sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [mem_Icc] at hj₁ hj₂; omega)
    (fun m hm ↦ ⟨m + 1, by simp only [mem_Icc] at hm ⊢; omega, by omega⟩)
    (fun j hj ↦ by simp only [mem_Icc] at hj; congr 1; omega)

end Finset

namespace Int

section RecurrenceAndCompanion

open Polynomial Finset
open scoped Matrix

/-- A sequence $P : \mathbb{Z} \to \mathbb{Z}$ is a $k$-generalized Pell sequence if $P_n = 0$ for
all $n \le 0$, $P_1 = 1$, and $P_n = 2P_{n-1} + \sum_{j=2}^{k} P_{n-j}$ for all $n \ge 2$. -/
def IsKPellSequence (k : ℕ) (P : ℤ → ℤ) : Prop :=
  (∀ n : ℤ, n ≤ 0 → P n = 0) ∧
    P 1 = 1 ∧
    ∀ n : ℤ, 2 ≤ n → P n = 2 * P (n - 1) + ∑ j ∈ Icc 2 k, P (n - (j : ℤ))

/-- Definitional equality unfolding `Int.IsKPellSequence`. -/
theorem isKPellSequence_def (k : ℕ) (P : ℤ → ℤ) :
    IsKPellSequence k P =
      ((∀ n : ℤ, n ≤ 0 → P n = 0) ∧
        P 1 = 1 ∧
        ∀ n : ℤ, 2 ≤ n → P n = 2 * P (n - 1) + ∑ j ∈ Icc 2 k, P (n - (j : ℤ))) :=
  rfl

/-- Characterization of `Int.IsKPellSequence` in terms of nonpositive vanishing, unit normalization
at $1$, and the $k$-step recurrence for $n \ge 2$. -/
@[simp, grind =]
theorem isKPellSequence_iff (k : ℕ) (P : ℤ → ℤ) :
    IsKPellSequence k P ↔
      (∀ n : ℤ, n ≤ 0 → P n = 0) ∧
        P 1 = 1 ∧
        ∀ n : ℤ, 2 ≤ n → P n = 2 * P (n - 1) + ∑ j ∈ Icc 2 k, P (n - (j : ℤ)) :=
  Iff.rfl

/-- Every $k$-generalized Pell sequence vanishes on nonpositive integer indices $n \le 0$. -/
theorem IsKPellSequence.eq_zero_of_nonpos {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P)
    {n : ℤ} (hn : n ≤ 0) : P n = 0 :=
  hP.1 n hn

/-- Every $k$-generalized Pell sequence satisfies $P_0 = 0$. -/
theorem IsKPellSequence.apply_zero {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P) : P 0 = 0 :=
  hP.eq_zero_of_nonpos le_rfl

/-- Every $k$-generalized Pell sequence satisfies $P_1 = 1$. -/
theorem IsKPellSequence.apply_one {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P) : P 1 = 1 :=
  hP.2.1

/-- Every $k$-generalized Pell sequence satisfies $P_n = 2P_{n-1} + \sum_{j=2}^k P_{n-j}$ for
$n \ge 2$. -/
theorem IsKPellSequence.apply_of_two_le {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P)
    {n : ℤ} (hn : 2 ≤ n) :
    P n = 2 * P (n - 1) + ∑ j ∈ Icc 2 k, P (n - (j : ℤ)) :=
  hP.2.2 n hn

/-- Every $k$-generalized Pell sequence $P$ satisfies $P_2 = 2$. -/
theorem IsKPellSequence.apply_two {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P) : P 2 = 2 := by
  rw [hP.apply_of_two_le le_rfl, show (2 : ℤ) - 1 = 1 by ring, hP.apply_one]
  have hsum : (∑ j ∈ Icc 2 k, P (2 - (j : ℤ))) = 0 :=
    sum_eq_zero fun j hj ↦ hP.eq_zero_of_nonpos (by have := (mem_Icc.mp hj).1; omega)
  rw [hsum]
  ring

/-- Every $k$-generalized Pell sequence with $k \ge 2$ satisfies the four-term shifted recurrence
$P_{n+1} = 3P_n - P_{n-1} - P_{n-k}$ for all $n \ge 2$. -/
theorem IsKPellSequence.apply_add_one {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P)
    (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    P (n + 1) = 3 * P n - P (n - 1) - P (n - (k : ℤ)) := by
  have h1 := hP.apply_of_two_le (show 2 ≤ n + 1 by omega)
  have h2 := hP.apply_of_two_le hn
  have hsum1 : (∑ j ∈ Icc 2 k, P (n + 1 - (j : ℤ))) =
      P (n - 1) + ∑ m ∈ Icc 2 (k - 1), P (n - (m : ℤ)) := by
    rw [Finset.sum_Icc_two_eq_add_shift hk]
    congr 1
    · congr 1
      omega
    · refine sum_congr rfl fun m _ ↦ ?_
      congr 1
      omega
  have hsum2 : (∑ j ∈ Icc 2 k, P (n - (j : ℤ))) =
      (∑ m ∈ Icc 2 (k - 1), P (n - (m : ℤ))) + P (n - (k : ℤ)) := by
    have hk1 : k - 1 + 1 = k := by omega
    rw [show Icc 2 k = Icc 2 (k - 1 + 1) by rw [hk1], Finset.sum_Icc_succ_top (by omega), hk1]
  rw [show n + 1 - 1 = n by ring, hsum1] at h1
  rw [hsum2] at h2
  linarith

/-- The step sequence $n \mapsto 0$ for $n \le 0$ and $n \mapsto 1$ for $n \ge 1$ satisfies
nonpositive vanishing and unit value at $1$, yet is not a $k$-generalized Pell sequence. -/
theorem not_isKPellSequence_ite (k : ℕ) :
    ¬ IsKPellSequence k (fun n : ℤ ↦ if n ≤ 0 then 0 else 1) := by
  intro h
  have h2 := h.apply_two
  norm_num at h2

/-- For every $k \in \mathbb{N}$, there exists an integer sequence that is not a $k$-generalized
Pell sequence. -/
theorem exists_not_isKPellSequence (k : ℕ) : ∃ P : ℤ → ℤ, ¬ IsKPellSequence k P :=
  ⟨fun n ↦ if n ≤ 0 then 0 else 1, not_isKPellSequence_ite k⟩

/-- Auxiliary nonnegative-index $k$-generalized Pell sequence $A^{(k)} : \mathbb{N} \to \mathbb{Z}$
defined by strong recursion with $A_0^{(k)} = 0$, $A_1^{(k)} = 1$, and
$A_{m+2}^{(k)} = 2A_{m+1}^{(k)} + \sum_{2 \le j \le \min(k, m+2)} A_{m+2-j}^{(k)}$. -/
def kPellStdAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    2 * kPellStdAux k (m + 1) +
      ∑ j ∈ (Icc 2 k).attach,
        if m + 2 < j.val then 0
        else
          have : m + 2 - j.val < m + 2 := by have := (mem_Icc.mp j.property).1; omega
          kPellStdAux k (m + 2 - j.val)
termination_by m => m

/-- Base value $A_0^{(k)} = 0$ of `Int.kPellStdAux`. -/
@[simp, grind =]
theorem kPellStdAux_zero (k : ℕ) : kPellStdAux k 0 = 0 := by rw [kPellStdAux]

/-- Base value $A_1^{(k)} = 1$ of `Int.kPellStdAux`. -/
@[simp, grind =]
theorem kPellStdAux_one (k : ℕ) : kPellStdAux k 1 = 1 := by rw [kPellStdAux]

/-- The canonical $k$-generalized Pell sequence $P^{(k)} : \mathbb{Z} \to \mathbb{Z}$, equal to $0$
for $n \le 0$ and `Int.kPellStdAux k n.toNat` for $n \ge 1$. -/
def kPellStdSeq (k : ℕ) (n : ℤ) : ℤ :=
  if n ≤ 0 then 0 else kPellStdAux k n.toNat

/-- Definitional formula for `Int.kPellStdSeq`. -/
theorem kPellStdSeq_def (k : ℕ) (n : ℤ) :
    kPellStdSeq k n = if n ≤ 0 then 0 else kPellStdAux k n.toNat :=
  rfl

/-- Nonpositive vanishing $P_n^{(k)} = 0$ ($n \le 0$) of `Int.kPellStdSeq`. -/
@[simp, grind =]
theorem kPellStdSeq_of_nonpos (k : ℕ) {n : ℤ} (hn : n ≤ 0) : kPellStdSeq k n = 0 := by
  simp [kPellStdSeq, hn]

/-- Base value $P_0^{(k)} = 0$ of `Int.kPellStdSeq`. -/
@[grind =]
theorem kPellStdSeq_zero (k : ℕ) : kPellStdSeq k 0 = 0 :=
  kPellStdSeq_of_nonpos k le_rfl

/-- Base value $P_1^{(k)} = 1$ of `Int.kPellStdSeq`. -/
@[simp, grind =]
theorem kPellStdSeq_one (k : ℕ) : kPellStdSeq k 1 = 1 := by
  simp [kPellStdSeq, kPellStdAux_one]

/-- For every $k \in \mathbb{N}$, the canonical sequence `Int.kPellStdSeq k` is a $k$-generalized
Pell sequence. -/
theorem isKPellSequence_kPellStdSeq (k : ℕ) : IsKPellSequence k (kPellStdSeq k) := by
  refine ⟨fun n hn ↦ kPellStdSeq_of_nonpos k hn, kPellStdSeq_one k, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
  have hpos : ¬((m : ℤ) + 2 ≤ 0) := by omega
  have hpos1 : ¬((m : ℤ) + 2 - 1 ≤ 0) := by omega
  simp only [kPellStdSeq, hpos, hpos1, ↓reduceIte,
    show ((m : ℤ) + 2).toNat = m + 2 by omega, show ((m : ℤ) + 2 - 1).toNat = m + 1 by omega]
  conv_lhs => rw [kPellStdAux]
  congr 1
  rw [← sum_attach (Icc 2 k)]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj2 : 2 ≤ j.val := (mem_Icc.mp j.property).1
  by_cases hlt : m + 2 < j.val
  · simp [hlt, show (m : ℤ) + 2 - (j.val : ℤ) ≤ 0 by omega]
  · by_cases hle : m + 2 = j.val
    · simp [hle, show (m : ℤ) + 2 - (j.val : ℤ) ≤ 0 by omega, kPellStdAux_zero]
    · simp only [hlt, show ¬((m : ℤ) + 2 - (j.val : ℤ) ≤ 0) by omega, ↓reduceIte]
      congr 1
      omega

/-- Base value $P_2^{(k)} = 2$ of `Int.kPellStdSeq`. -/
@[simp, grind =]
theorem kPellStdSeq_two (k : ℕ) : kPellStdSeq k 2 = 2 :=
  (isKPellSequence_kPellStdSeq k).apply_two

/-- For every $k \in \mathbb{N}$, there exists a $k$-generalized Pell sequence. -/
theorem exists_isKPellSequence (k : ℕ) : ∃ P : ℤ → ℤ, IsKPellSequence k P :=
  ⟨kPellStdSeq k, isKPellSequence_kPellStdSeq k⟩

/-- Every $k$-generalized Pell sequence $P$ agrees pointwise with `Int.kPellStdSeq k`. -/
theorem IsKPellSequence.eq_kPellStdSeq {k : ℕ} {P : ℤ → ℤ} (hP : IsKPellSequence k P) (n : ℤ) :
    P n = kPellStdSeq k n := by
  have hStd := isKPellSequence_kPellStdSeq k
  by_cases hn : n ≤ 0
  · rw [hP.eq_zero_of_nonpos hn, hStd.eq_zero_of_nonpos hn]
  · push Not at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    clear hn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.cast_zero, hP.apply_zero, kPellStdSeq_zero]
      · by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.cast_one, hP.apply_one, kPellStdSeq_one]
        · have hm2 : 2 ≤ (m : ℤ) := by omega
          rw [hP.apply_of_two_le hm2, hStd.apply_of_two_le hm2]
          have hprev : P ((m : ℤ) - 1) = kPellStdSeq k ((m : ℤ) - 1) := by
            simpa only [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] using ih (m - 1) (by omega)
          rw [hprev]
          congr 1
          refine sum_congr rfl fun j hj ↦ ?_
          have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
          by_cases hmj : (m : ℤ) - (j : ℤ) ≤ 0
          · rw [hP.eq_zero_of_nonpos hmj, hStd.eq_zero_of_nonpos hmj]
          · simpa only [show ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by omega] using
              ih (m - j) (by omega)

/-- An integer sequence $P : \mathbb{Z} \to \mathbb{Z}$ is a $k$-generalized Pell sequence if and
only if $P = \mathrm{kPellStdSeq}\,k$. -/
theorem isKPellSequence_iff_eq_kPellStdSeq {k : ℕ} {P : ℤ → ℤ} :
    IsKPellSequence k P ↔ P = kPellStdSeq k :=
  ⟨fun hP ↦ funext hP.eq_kPellStdSeq, fun h ↦ h ▸ isKPellSequence_kPellStdSeq k⟩

/-- Companion state vector $(P_n, P_{n-1}, \dots, P_{n-(k-1)})^\top : \mathrm{Fin}\,k \to
\mathbb{Z}$ associated to $P : \mathbb{Z} \to \mathbb{Z}$ at index $n \in \mathbb{Z}$. -/
def kPellStateVec (k : ℕ) (P : ℤ → ℤ) (n : ℤ) (i : Fin k) : ℤ :=
  P (n - (i : ℤ))

/-- Definitional function-level formula for `Int.kPellStateVec`. -/
theorem kPellStateVec_def (k : ℕ) (P : ℤ → ℤ) (n : ℤ) :
    kPellStateVec k P n = fun i : Fin k ↦ P (n - (i : ℤ)) :=
  rfl

/-- Entry formula for `Int.kPellStateVec`. -/
@[simp, grind =]
theorem kPellStateVec_apply (k : ℕ) (P : ℤ → ℤ) (n : ℤ) (i : Fin k) :
    kPellStateVec k P n i = P (n - (i : ℤ)) :=
  rfl

/-- The $k \times k$ companion matrix $M_k$ of the $k$-generalized Pell recurrence, with top row
$(2, 1, 1, \dots, 1)$ and subdiagonal entries $M_k(i, i - 1) = 1$. -/
def kPellCompanionMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then if j.val = 0 then 2 else 1 else if j.val + 1 = i.val then 1 else 0

/-- Definitional formula for `Int.kPellCompanionMatrix` via `Matrix.of`. -/
theorem kPellCompanionMatrix_def (k : ℕ) :
    kPellCompanionMatrix k =
      Matrix.of fun i j ↦
        if i.val = 0 then if j.val = 0 then 2 else 1 else if j.val + 1 = i.val then 1 else 0 :=
  rfl

/-- Entry formula for the $k \times k$ companion matrix $M_k$ (`Int.kPellCompanionMatrix`). -/
@[simp, grind =]
theorem kPellCompanionMatrix_apply (k : ℕ) (i j : Fin k) :
    kPellCompanionMatrix k i j =
      if i.val = 0 then if j.val = 0 then 2 else 1 else if j.val + 1 = i.val then 1 else 0 :=
  rfl

/-- Coordinatewise companion matrix transition for a $k$-generalized Pell sequence $P$: for every
$n \ge 1$ and $i \in \mathrm{Fin}\,k$, $\sum_{j \in \mathrm{Fin}\,k} M_k(i, j) P_{n - j} =
P_{n + 1 - i}$. -/
theorem IsKPellSequence.sum_kPellCompanionMatrix_mul_kPellStateVec {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) {n : ℤ} (hn : 1 ≤ n) (i : Fin k) :
    (∑ j : Fin k, kPellCompanionMatrix k i j * kPellStateVec k P n j) =
      kPellStateVec k P (n + 1) i := by
  simp only [kPellCompanionMatrix_apply, kPellStateVec_apply]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, Nat.cast_zero, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [hi, ↓reduceIte, Nat.cast_zero, sub_zero]
    rw [hP.apply_of_two_le (by omega : 2 ≤ n + 1), show n + 1 - 1 = n by ring]
    congr 1
    refine sum_bij (fun j _ ↦ j.val + 1) ?_ (fun _ _ _ _ hEq ↦ Fin.ext (by omega)) ?_ ?_
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (h0.trans hi.symm))
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hmIcc := mem_Icc.mp hm
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by dsimp; omega⟩
      intro h0
      have : m - 1 = i.val := congr_arg Fin.val h0
      omega
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (h0.trans hi.symm))
      simp only [hj0, ↓reduceIte, one_mul]
      congr 1
      omega
  · simp only [hi, ↓reduceIte]
    let j₀ : Fin k := ⟨i.val - 1, by omega⟩
    rw [Fintype.sum_eq_single j₀]
    · simp only [show j₀.val + 1 = i.val by dsimp [j₀]; omega, ↓reduceIte, one_mul]
      congr 1
      dsimp [j₀]
      omega
    · intro j hj
      simp [show j.val + 1 ≠ i.val from fun hEq ↦ hj (Fin.ext (by dsimp [j₀]; omega))]

/-- Matrix-vector transition identity for `Int.kPellCompanionMatrix`: for $n \ge 1$,
$M_k *_{\mathrm{v}} v_n^{(k)}(P) = v_{n+1}^{(k)}(P)$. -/
theorem IsKPellSequence.kPellCompanionMatrix_mulVec_kPellStateVec {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) {n : ℤ} (hn : 1 ≤ n) :
    kPellCompanionMatrix k *ᵥ kPellStateVec k P n = kPellStateVec k P (n + 1) :=
  funext (hP.sum_kPellCompanionMatrix_mul_kPellStateVec hn)

/-- Iterated matrix-vector transition identity for `Int.kPellCompanionMatrix`: for $n \ge 1$ and
$m \in \mathbb{N}$, $M_k^m *_{\mathrm{v}} v_n^{(k)}(P) = v_{n+m}^{(k)}(P)$. -/
theorem IsKPellSequence.kPellCompanionMatrix_pow_mulVec_kPellStateVec {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) {n : ℤ} (hn : 1 ≤ n) (m : ℕ) :
    (kPellCompanionMatrix k ^ m) *ᵥ kPellStateVec k P n = kPellStateVec k P (n + (m : ℤ)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
      hP.kPellCompanionMatrix_mulVec_kPellStateVec (by omega)]
    congr 1
    push_cast
    ring

/-- The homogeneous order-$k$ `LinearRecurrence` over $\mathbb{Z}$ associated to the
$k$-generalized Pell recurrence, with coefficients $c_{k-1} = 2$ (when $k \ge 1$) and $c_i = 1$
for $i + 1 \ne k$. -/
@[simps]
def kPellLinearRecurrence (k : ℕ) : LinearRecurrence ℤ where
  order := k
  coeffs i := if (i : ℕ) + 1 = k then 2 else 1

attribute [grind =] kPellLinearRecurrence_order kPellLinearRecurrence_coeffs

/-- The characteristic polynomial $\Psi_k(X) \in \mathbb{Z}[X]$ of the $k$-generalized Pell
sequence, equal to $1$ for $k = 0$ and $X^k - 2X^{k-1} - \sum_{j=0}^{k-2} X^j$ for $k \ge 1$. -/
noncomputable def kPellCharPoly (k : ℕ) : ℤ[X] :=
  if k = 0 then 1 else X ^ k - 2 * X ^ (k - 1) - ∑ j ∈ range (k - 1), X ^ j

/-- Definitional formula for `Int.kPellCharPoly`. -/
theorem kPellCharPoly_def (k : ℕ) :
    kPellCharPoly k =
      if k = 0 then 1 else X ^ k - 2 * X ^ (k - 1) - ∑ j ∈ range (k - 1), X ^ j :=
  rfl

/-- At order $k = 0$, the characteristic polynomial $\Psi_0(X)$ equals $1$. -/
@[simp, grind =]
theorem kPellCharPoly_zero : kPellCharPoly 0 = 1 :=
  rfl

/-- Explicit polynomial formula for $\Psi_k(X)$ (`Int.kPellCharPoly`) when $k \ge 1$. -/
theorem kPellCharPoly_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    kPellCharPoly k = X ^ k - 2 * X ^ (k - 1) - ∑ j ∈ range (k - 1), X ^ j := by
  rw [kPellCharPoly_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- For $k \ge 2$, $(X - 1) \Psi_k(X) = X^{k+1} - 3X^k + X^{k-1} + 1$ in $\mathbb{Z}[X]$. -/
theorem sub_one_mul_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (X - 1) * kPellCharPoly k = X ^ (k + 1) - 3 * X ^ k + X ^ (k - 1) + 1 := by
  rw [kPellCharPoly_of_one_le (by omega), mul_sub,
    mul_comm (X - 1) (∑ j ∈ range (k - 1), X ^ j), geom_sum_mul X (k - 1)]
  have hk2 : (X : ℤ[X]) ^ k = X * X ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hk3 : (X : ℤ[X]) ^ (k + 1) = X ^ 2 * X ^ (k - 1) := by
    rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
  rw [hk2, hk3]
  ring

/-- For $k \ge 2$, the formal derivative of $(X - 1)\Psi_k(X)$ equals
$X^{k-2}((k + 1)X^2 - 3kX + (k - 1))$ in $\mathbb{Z}[X]$. -/
theorem derivative_sub_one_mul_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    derivative ((X - 1) * kPellCharPoly k) =
      X ^ (k - 2) * (((k : ℤ[X]) + 1) * X ^ 2 - 3 * (k : ℤ[X]) * X + ((k : ℤ[X]) - 1)) := by
  rw [sub_one_mul_kPellCharPoly hk]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_one, derivative_ofNat, C_eq_natCast, mul_one, zero_mul, add_zero]
  have hk0 : k + 1 - 1 = k := by omega
  have hk3 : k - 1 - 1 = k - 2 := by omega
  have h1 : (X : ℤ[X]) ^ k = X ^ (k - 2) * X ^ 2 := by
    rw [← pow_add, show k - 2 + 2 = k by omega]
  have h2 : (X : ℤ[X]) ^ (k - 1) = X ^ (k - 2) * X := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  rw [hk0, hk3, h1, h2, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring

/-- For every $k \in \mathbb{N}$, the characteristic polynomial (`LinearRecurrence.charPoly`) of
`Int.kPellLinearRecurrence` at order $k$ equals $\Psi_k(X)$ (`Int.kPellCharPoly`). -/
theorem charPoly_kPellLinearRecurrence (k : ℕ) :
    (kPellLinearRecurrence k).charPoly = kPellCharPoly k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [kPellCharPoly_zero]
    simp [LinearRecurrence.charPoly]
  · rw [LinearRecurrence.charPoly, kPellLinearRecurrence,
      kPellCharPoly_of_one_le (Nat.pos_of_ne_zero hk0), monomial_one_right_eq_X_pow]
    simp only [← C_mul_X_pow_eq_monomial]
    let iLast : Fin k := ⟨k - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast)]
    have hlast : (C (if (iLast : ℕ) + 1 = k then (2 : ℤ) else 1) : ℤ[X]) * X ^ (iLast : ℕ) =
        2 * X ^ (k - 1) := by
      simp [iLast, show k - 1 + 1 = k by omega]
    have hsum : (∑ i ∈ Finset.univ.erase iLast,
        (C (if (i : ℕ) + 1 = k then (2 : ℤ) else 1) : ℤ[X]) * X ^ (i : ℕ)) =
        ∑ j ∈ range (k - 1), X ^ j := by
      refine sum_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
      · intro i hi
        have hne : (i : ℕ) ≠ k - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
        exact mem_range.mpr (by omega)
      · intro j hj
        have hjlt := mem_range.mp hj
        refine ⟨⟨j, by omega⟩, mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, rfl⟩
        have hval := congr_arg Fin.val h
        dsimp [iLast] at hval
        omega
      · intro i hi
        have hne : (i : ℕ) + 1 ≠ k :=
          fun h ↦ (mem_erase.mp hi).1 (Fin.ext (by dsimp [iLast]; omega))
        simp [hne]
    rw [hlast, hsum, sub_sub]

/-- For every $k \in \mathbb{N}$, the $k$-Pell characteristic polynomial $\Psi_k(X)$ has degree
$k$. -/
theorem natDegree_kPellCharPoly (k : ℕ) : (kPellCharPoly k).natDegree = k := by
  rw [← charPoly_kPellLinearRecurrence]
  exact Polynomial.natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)

/-- For every $k \in \mathbb{N}$, the $k$-Pell characteristic polynomial $\Psi_k(X)$ is monic. -/
theorem monic_kPellCharPoly (k : ℕ) : (kPellCharPoly k).Monic := by
  rw [← charPoly_kPellLinearRecurrence]
  exact LinearRecurrence.charPoly_monic _

/-- For $k \ge 2$ and any $k$-generalized Pell sequence $P$, the shifted sequence
$n \mapsto P_{n + 2 - k}$ ($n \in \mathbb{N}$) is a solution (`LinearRecurrence.IsSolution`) of
`Int.kPellLinearRecurrence k`. -/
theorem IsKPellSequence.isSolution_kPellLinearRecurrence {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) :
    (kPellLinearRecurrence k).IsSolution (fun n : ℕ ↦ P ((n : ℤ) + 2 - (k : ℤ))) := by
  rw [LinearRecurrence.IsSolution]
  intro n
  change P (((n + k : ℕ) : ℤ) + 2 - (k : ℤ)) =
    ∑ i : Fin k, (if (i : ℕ) + 1 = k then (2 : ℤ) else 1) *
      P (((n + (i : ℕ) : ℕ) : ℤ) + 2 - (k : ℤ))
  have hstep := hP.apply_of_two_le (show 2 ≤ ((n + k : ℕ) : ℤ) + 2 - (k : ℤ) by omega)
  let iLast : Fin k := ⟨k - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast)]
  have hlast : (if (iLast : ℕ) + 1 = k then (2 : ℤ) else 1) *
      P (((n + (iLast : ℕ) : ℕ) : ℤ) + 2 - (k : ℤ)) =
      2 * P (((n + k : ℕ) : ℤ) + 2 - (k : ℤ) - 1) := by
    simp only [iLast, show k - 1 + 1 = k by omega, ↓reduceIte]
    congr 2
    omega
  have hrest : (∑ i ∈ Finset.univ.erase iLast,
      (if (i : ℕ) + 1 = k then (2 : ℤ) else 1) *
        P (((n + (i : ℕ) : ℕ) : ℤ) + 2 - (k : ℤ))) =
      ∑ j ∈ Icc 2 k, P (((n + k : ℕ) : ℤ) + 2 - (k : ℤ) - (j : ℤ)) := by
    refine sum_bij (fun i _ ↦ k - (i : ℕ)) ?_ (fun _ _ _ _ _ ↦ Fin.ext (by omega)) ?_ ?_
    · intro i hi
      have hne : (i : ℕ) ≠ k - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have hjIcc := mem_Icc.mp hj
      refine ⟨⟨k - j, by omega⟩, mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, by dsimp; omega⟩
      have hval := congr_arg Fin.val h
      dsimp [iLast] at hval
      omega
    · intro i hi
      have hne : (i : ℕ) + 1 ≠ k :=
        fun h ↦ (mem_erase.mp hi).1 (Fin.ext (by dsimp [iLast]; omega))
      simp only [hne, ↓reduceIte, one_mul]
      congr 1
      omega
  rw [hlast, hrest, ← hstep]

end RecurrenceAndCompanion

section DominantRoot

open Polynomial Finset Real

/-- Evaluating $\Psi_k(X)$ at an element $x$ of a commutative ring $R$ for $k \ge 1$ yields
$x^k - 2x^{k-1} - \sum_{j=0}^{k-2} x^j$. -/
theorem aeval_kPellCharPoly_eq {k : ℕ} (hk : 1 ≤ k) {R : Type*} [CommRing R] (x : R) :
    aeval x (kPellCharPoly k) = x ^ k - 2 * x ^ (k - 1) - ∑ j ∈ range (k - 1), x ^ j := by
  rw [kPellCharPoly_of_one_le hk]
  simp [map_sum, map_ofNat]

/-- For $k \ge 2$ and any element $x$ of a commutative ring $R$,
$(x - 1)\Psi_k(x) = x^{k-1}(x^2 - 3x + 1) + 1$. -/
theorem sub_one_mul_aeval_kPellCharPoly_factored {k : ℕ} (hk : 2 ≤ k) {R : Type*} [CommRing R]
    (x : R) :
    (x - 1) * aeval x (kPellCharPoly k) = x ^ (k - 1) * (x ^ 2 - 3 * x + 1) + 1 := by
  have h := congr_arg (aeval x) (sub_one_mul_kPellCharPoly hk)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, map_ofNat] at h
  have h1 : x ^ (k + 1) = x ^ (k - 1) * x ^ 2 := by
    rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
  have h2 : x ^ k = x ^ (k - 1) * x := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  rw [h, h1, h2]
  ring

/-- Any root $x$ of $\Psi_k(X)$ ($k \ge 2$) in a commutative ring $R$ satisfies
$x^{k-1}(x^2 - 3x + 1) = -1$. -/
theorem pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {R : Type*} [CommRing R] {x : R} (hx : aeval x (kPellCharPoly k) = 0) :
    x ^ (k - 1) * (x ^ 2 - 3 * x + 1) = -1 := by
  have h := sub_one_mul_aeval_kPellCharPoly_factored hk x
  rw [hx, mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Every root $z$ of $\Psi_k(X)$ ($k \ge 2$) in a field $F$ is nonzero. -/
theorem ne_zero_of_aeval_kPellCharPoly_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {F : Type*} [Field F] {z : F} (hz : aeval z (kPellCharPoly k) = 0) : z ≠ 0 := by
  intro h0
  have hprod := pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk hz
  rw [h0, zero_pow (by omega), zero_mul] at hprod
  exact one_ne_zero (neg_eq_zero.mp hprod.symm)

private lemma aeval_kPellCharPoly_eq_pow_mul_inv_sum {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    aeval x (kPellCharPoly k) =
      x ^ k * (1 - 2 * x⁻¹ - ∑ j ∈ range (k - 1), (x ^ (k - j))⁻¹) := by
  rw [aeval_kPellCharPoly_eq hk]
  have hxne : x ≠ 0 := hx.ne'
  rw [mul_sub, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  · congr 1
    have hk1 : x ^ k = x ^ (k - 1) * x := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    calc
      2 * x ^ (k - 1) = 2 * x ^ (k - 1) * (x * x⁻¹) := by rw [mul_inv_cancel₀ hxne, mul_one]
      _ = x ^ (k - 1) * x * (2 * x⁻¹) := by ring
      _ = x ^ k * (2 * x⁻¹) := by rw [← hk1]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := by have := mem_range.mp hj; omega
    have hpow : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjle]
    rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (k - j) hxne), mul_one]

private lemma aeval_kPellCharPoly_div_pow_strictMono {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    aeval x (kPellCharPoly k) / x ^ k < aeval y (kPellCharPoly k) / y ^ k := by
  have hy : 0 < y := hx.trans hxy
  rw [aeval_kPellCharPoly_eq_pow_mul_inv_sum hk hx, aeval_kPellCharPoly_eq_pow_mul_inv_sum hk hy,
    mul_div_cancel_left₀ _ (pow_ne_zero k hx.ne'), mul_div_cancel_left₀ _ (pow_ne_zero k hy.ne')]
  have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
  have hsum : ∑ j ∈ range (k - 1), (y ^ (k - j))⁻¹ ≤ ∑ j ∈ range (k - 1), (x ^ (k - j))⁻¹ :=
    sum_le_sum fun j _ ↦ inv_anti₀ (pow_pos hx (k - j)) (pow_le_pow_left₀ hx.le hxy.le (k - j))
  linarith

private lemma aeval_goldenRatio_sq_kPellCharPoly_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < aeval (goldenRatio ^ 2) (kPellCharPoly k) := by
  have h := sub_one_mul_aeval_kPellCharPoly_factored hk (goldenRatio ^ 2)
  rw [goldenRatio_quad_eq_zero, mul_zero, zero_add] at h
  nlinarith [sub_pos.mpr one_lt_goldenRatio_sq]

/-- At $x = 1 \in \mathbb{R}$, the characteristic polynomial $\Psi_k(X)$ ($k \ge 2$) evaluates to
$-k$. -/
theorem aeval_one_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    aeval (1 : ℝ) (kPellCharPoly k) = -(k : ℝ) := by
  rw [aeval_kPellCharPoly_eq (by omega)]
  simp only [one_pow, mul_one, sum_const, card_range, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring

/-- For $k \ge 2$, the characteristic polynomial $\Psi_k(X)$ admits a real root strictly greater
than $1$. -/
theorem exists_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    ∃ α : ℝ, 1 < α ∧ aeval α (kPellCharPoly k) = 0 := by
  have hcont :
      ContinuousOn (fun x : ℝ ↦ aeval x (kPellCharPoly k)) (Set.Icc 1 (goldenRatio ^ 2)) := by
    refine Continuous.continuousOn ?_
    simp_rw [aeval_kPellCharPoly_eq (by omega : 1 ≤ k)]
    fun_prop
  have h1 : aeval (1 : ℝ) (kPellCharPoly k) < 0 := by
    rw [aeval_one_kPellCharPoly hk]
    have : (0 : ℝ) < (k : ℝ) := by positivity
    linarith
  have h2 := aeval_goldenRatio_sq_kPellCharPoly_pos hk
  obtain ⟨α, hαIcc, hα0⟩ := intermediate_value_Icc one_lt_goldenRatio_sq.le hcont ⟨h1.le, h2.le⟩
  exact ⟨α, (eq_or_lt_of_le hαIcc.1).resolve_left (by rintro rfl; linarith), hα0⟩

/-- The dominant positive real root $\alpha(k)$ of the $k$-Pell characteristic polynomial
$\Psi_k(X)$ for $k \ge 2$ (taking value $0$ when $k < 2$). -/
noncomputable def kPellRoot (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then Classical.choose (exists_kPellRoot hk) else 0

/-- Definitional unfolding of `Int.kPellRoot` via `Int.exists_kPellRoot` for $k \ge 2$ and $0$
for $k < 2$. -/
theorem kPellRoot_def (k : ℕ) :
    kPellRoot k = if hk : 2 ≤ k then Classical.choose (exists_kPellRoot hk) else 0 :=
  rfl

/-- When $k < 2$, `Int.kPellRoot k` defaults to $0$. -/
@[simp, grind =]
theorem kPellRoot_of_lt_two {k : ℕ} (hk : k < 2) : kPellRoot k = 0 := by
  rw [kPellRoot_def, dite_eq_right (not_le_of_gt hk)]

/-- For $k \ge 2$, the dominant root $\alpha(k)$ satisfies $1 < \alpha(k)$. -/
theorem one_lt_kPellRoot {k : ℕ} (hk : 2 ≤ k) : 1 < kPellRoot k := by
  rw [kPellRoot_def, dite_eq_left hk]
  exact (Classical.choose_spec (exists_kPellRoot hk)).1

/-- For $k \ge 2$, the dominant root $\alpha(k)$ is strictly positive. -/
theorem kPellRoot_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kPellRoot k :=
  zero_lt_one.trans (one_lt_kPellRoot hk)

/-- For $k \ge 2$, $\alpha(k)$ is a real root of $\Psi_k(X)$. -/
theorem aeval_kPellRoot {k : ℕ} (hk : 2 ≤ k) : aeval (kPellRoot k) (kPellCharPoly k) = 0 := by
  rw [kPellRoot_def, dite_eq_left hk]
  exact (Classical.choose_spec (exists_kPellRoot hk)).2

private lemma le_kPellRoot_of_aeval_le_zero {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (heval : aeval x (kPellCharPoly k) ≤ 0) : x ≤ kPellRoot k := by
  by_contra! hlt
  have hmono := aeval_kPellCharPoly_div_pow_strictMono (by omega : 1 ≤ k) (kPellRoot_pos hk) hlt
  rw [aeval_kPellRoot hk, zero_div] at hmono
  linarith [div_nonpos_of_nonpos_of_nonneg heval (pow_pos hx k).le]

private lemma kPellRoot_lt_of_aeval_pos {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (heval : 0 < aeval x (kPellCharPoly k)) : kPellRoot k < x := by
  by_contra! hle
  have hdiv : 0 < aeval x (kPellCharPoly k) / x ^ k := div_pos heval (pow_pos hx k)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [aeval_kPellRoot hk, zero_div] at hdiv
    exact lt_irrefl 0 hdiv
  · have hmono := aeval_kPellCharPoly_div_pow_strictMono (by omega : 1 ≤ k) hx hlt
    rw [aeval_kPellRoot hk, zero_div] at hmono
    linarith

/-- For $k \ge 2$, $\alpha(k)$ is the unique positive real root of $\Psi_k(X)$. -/
theorem kPellRoot_unique {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (heval : aeval x (kPellCharPoly k) = 0) : x = kPellRoot k :=
  le_antisymm (le_kPellRoot_of_aeval_le_zero hk hx heval.le)
    (by
      by_contra! hlt
      have hmono := aeval_kPellCharPoly_div_pow_strictMono (by omega : 1 ≤ k) hx hlt
      rw [heval, aeval_kPellRoot hk, zero_div, zero_div] at hmono
      exact lt_irrefl (0 : ℝ) hmono)

/-- For $k \ge 2$, the dominant root satisfies $1 + \sqrt{2} \le \alpha(k)$. -/
theorem one_add_sqrt_two_le_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    1 + Real.sqrt 2 ≤ kPellRoot k := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  apply le_kPellRoot_of_aeval_le_zero hk (by linarith)
  have hfact := sub_one_mul_aeval_kPellCharPoly_factored hk (1 + Real.sqrt 2)
  have hquad : (1 + Real.sqrt 2) * ((1 + Real.sqrt 2) ^ 2 - 3 * (1 + Real.sqrt 2) + 1) = -1 := by
    calc
      (1 + Real.sqrt 2) * ((1 + Real.sqrt 2) ^ 2 - 3 * (1 + Real.sqrt 2) + 1)
        = (1 + Real.sqrt 2) * (Real.sqrt 2 ^ 2 - 1 - Real.sqrt 2) := by ring
      _ = (1 + Real.sqrt 2) * (1 - Real.sqrt 2) := by
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        ring
      _ = 1 - Real.sqrt 2 ^ 2 := by ring
      _ = -1 := by
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        ring
  have hpow : (1 + Real.sqrt 2) ^ (k - 1) *
      ((1 + Real.sqrt 2) ^ 2 - 3 * (1 + Real.sqrt 2) + 1) = -(1 + Real.sqrt 2) ^ (k - 2) := by
    rw [show (1 + Real.sqrt 2) ^ (k - 1) = (1 + Real.sqrt 2) ^ (k - 2) * (1 + Real.sqrt 2) by
      rw [← pow_succ, show k - 2 + 1 = k - 1 by omega], mul_assoc, hquad, mul_neg_one]
  rw [hpow] at hfact
  nlinarith [one_le_pow₀ (by linarith : 1 ≤ 1 + Real.sqrt 2) (n := k - 2)]

/-- For $k \ge 2$, the dominant root satisfies $2 < \alpha(k)$. -/
theorem two_lt_kPellRoot {k : ℕ} (hk : 2 ≤ k) : 2 < kPellRoot k := by
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) one_lt_two
  linarith [one_add_sqrt_two_le_kPellRoot hk]

/-- For $k \ge 2$, the dominant root satisfies $\alpha(k) < \varphi^2$. -/
theorem kPellRoot_lt_goldenRatio_sq {k : ℕ} (hk : 2 ≤ k) : kPellRoot k < goldenRatio ^ 2 :=
  kPellRoot_lt_of_aeval_pos hk (by positivity [Real.goldenRatio_pos])
    (aeval_goldenRatio_sq_kPellCharPoly_pos hk)

/-- For $k \ge 2$, the dominant root satisfies $\alpha(k) < 3$. -/
theorem kPellRoot_lt_three {k : ℕ} (hk : 2 ≤ k) : kPellRoot k < 3 := by
  have hlt := kPellRoot_lt_goldenRatio_sq hk
  rw [goldenRatio_sq_eq] at hlt
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

/-- For $k \ge 2$, $\alpha(k)^{k-1}(\alpha(k)^2 - 3\alpha(k) + 1) = -1$. -/
theorem kPellRoot_pow_sub_one_mul_quad {k : ℕ} (hk : 2 ≤ k) :
    kPellRoot k ^ (k - 1) * (kPellRoot k ^ 2 - 3 * kPellRoot k + 1) = -1 :=
  pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk (aeval_kPellRoot hk)

/-- For $k \ge 2$, $\alpha(k)^{1 - k} = -(\alpha(k)^2 - 3\alpha(k) + 1)$. -/
theorem kPellRoot_zpow_one_sub_eq_quad {k : ℕ} (hk : 2 ≤ k) :
    kPellRoot k ^ (1 - (k : ℤ)) = -(kPellRoot k ^ 2 - 3 * kPellRoot k + 1) := by
  set α := kPellRoot k
  have hαne : α ≠ 0 := (kPellRoot_pos hk).ne'
  have hpow : α ^ ((k - 1 : ℕ) : ℤ) * α ^ (1 - (k : ℤ)) = 1 := by
    rw [← zpow_add₀ hαne, show ((k - 1 : ℕ) : ℤ) + (1 - (k : ℤ)) = 0 by omega, zpow_zero]
  rw [zpow_natCast] at hpow
  apply mul_left_cancel₀ (pow_ne_zero (k - 1) hαne)
  linarith [kPellRoot_pow_sub_one_mul_quad hk]

/-- For $k \ge 2$, the quadratic expression $\alpha(k)^2 - 3\alpha(k) + 1$ is strictly negative. -/
theorem kPellRoot_quad_neg {k : ℕ} (hk : 2 ≤ k) :
    kPellRoot k ^ 2 - 3 * kPellRoot k + 1 < 0 := by
  have h := kPellRoot_zpow_one_sub_eq_quad hk
  have hpos : 0 < kPellRoot k ^ (1 - (k : ℤ)) := zpow_pos (kPellRoot_pos hk) _
  linarith

/-- For $k \ge 2$, any root $z$ of $\Psi_k(X)$ in a field $F$, and any integer $m \in \mathbb{Z}$,
$z^m = 2 z^{m-1} + \sum_{j=2}^k z^{m-j}$. -/
theorem zpow_eq_two_mul_add_sum_of_aeval_kPellCharPoly_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {F : Type*} [Field F] {z : F} (hz : aeval z (kPellCharPoly k) = 0) (m : ℤ) :
    z ^ m = 2 * z ^ (m - 1) + ∑ j ∈ Icc 2 k, z ^ (m - (j : ℤ)) := by
  have hzne : z ≠ 0 := ne_zero_of_aeval_kPellCharPoly_eq_zero hk hz
  have hpow : z ^ k = 2 * z ^ (k - 1) + ∑ j ∈ range (k - 1), z ^ j := by
    have h := hz
    rw [aeval_kPellCharPoly_eq (by omega), sub_sub] at h
    exact sub_eq_zero.mp h
  have hm : z ^ m = z ^ k * z ^ (m - (k : ℤ)) := by
    rw [← zpow_natCast z k, ← zpow_add₀ hzne, show (k : ℤ) + (m - (k : ℤ)) = m by ring]
  rw [hm, hpow, add_mul, sum_mul]
  congr 1
  · rw [mul_assoc, ← zpow_natCast z (k - 1), ← zpow_add₀ hzne]
    congr 2
    omega
  · refine sum_bij (fun i _ ↦ k - i)
      (fun i hi ↦ by simp only [mem_range] at hi; simp only [mem_Icc]; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp only [mem_range] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨k - j, mem_range.mpr (by simp only [mem_Icc] at hj; omega),
        by simp only [mem_Icc] at hj; omega⟩)
      (fun i hi ↦ by
        simp only [mem_range] at hi
        rw [← zpow_natCast z i, ← zpow_add₀ hzne]
        congr 1
        omega)

/-- For $k \ge 2$ and any integer $m \in \mathbb{Z}$, integer powers of $\alpha(k)$ satisfy the
$k$-generalized Pell recurrence $\alpha(k)^m = 2\alpha(k)^{m-1} + \sum_{j=2}^k \alpha(k)^{m-j}$. -/
theorem kPellRoot_zpow_eq_two_mul_add_sum {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    kPellRoot k ^ m =
      2 * kPellRoot k ^ (m - 1) + ∑ j ∈ Icc 2 k, kPellRoot k ^ (m - (j : ℤ)) :=
  zpow_eq_two_mul_add_sum_of_aeval_kPellCharPoly_eq_zero hk (aeval_kPellRoot hk) m

/-- For $k \ge 2$, the negative-power geometric sum $\sum_{j=2}^k \alpha(k)^{1 - j}$ equals
$\alpha(k) - 2$. -/
theorem sum_kPellRoot_zpow_neg_eq_sub_two {k : ℕ} (hk : 2 ≤ k) :
    (∑ j ∈ Icc 2 k, kPellRoot k ^ (1 - (j : ℤ))) = kPellRoot k - 2 := by
  have h := kPellRoot_zpow_eq_two_mul_add_sum hk 1
  rw [zpow_one, sub_self, zpow_zero, mul_one] at h
  linarith

/-- For $k \ge 2$, $(k - 1)\alpha(k)^{1 - k} \le \alpha(k) - 2$. -/
theorem mul_kPellRoot_zpow_one_sub_le_sub_two {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) - 1) * kPellRoot k ^ (1 - (k : ℤ)) ≤ kPellRoot k - 2 := by
  rw [← sum_kPellRoot_zpow_neg_eq_sub_two hk]
  have hle : ∑ j ∈ Icc 2 k, kPellRoot k ^ (1 - (k : ℤ)) ≤
      ∑ j ∈ Icc 2 k, kPellRoot k ^ (1 - (j : ℤ)) :=
    sum_le_sum fun j hj ↦ by
      have := (mem_Icc.mp hj).2
      exact zpow_le_zpow_right₀ (one_lt_kPellRoot hk).le (by omega)
  simpa only [sum_const, Nat.card_Icc, show k + 1 - 2 = k - 1 by omega, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using hle

/-- Exponential upper bound for $k$-generalized Pell sequences: for $k \ge 2$, any $k$-generalized
Pell sequence $P$, and every $n \in \mathbb{Z}$, $P_n \le \alpha(k)^{n - 1}$. -/
theorem IsKPellSequence.le_kPellRoot_zpow_sub_one {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) (n : ℤ) :
    (P n : ℝ) ≤ kPellRoot k ^ (n - 1) := by
  have hαpos : 0 < kPellRoot k := kPellRoot_pos hk
  by_cases hn : n ≤ 0
  · rw [hP.eq_zero_of_nonpos hn, Int.cast_zero]
    exact (zpow_pos hαpos _).le
  · push Not at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    clear hn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.cast_zero, hP.apply_zero, Int.cast_zero]
        exact (zpow_pos hαpos _).le
      · by_cases hm1 : m = 1
        · subst hm1
          simp [hP.apply_one]
        · rw [hP.apply_of_two_le (by omega), Int.cast_add, Int.cast_mul, Int.cast_ofNat,
            Int.cast_sum, kPellRoot_zpow_eq_two_mul_add_sum hk ((m : ℤ) - 1)]
          have h1 : (P ((m : ℤ) - 1) : ℝ) ≤ kPellRoot k ^ ((m : ℤ) - 1 - 1) := by
            simpa only [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] using ih (m - 1) (by omega)
          have h2 : (∑ j ∈ Icc 2 k, (P ((m : ℤ) - (j : ℤ)) : ℝ)) ≤
              ∑ j ∈ Icc 2 k, kPellRoot k ^ ((m : ℤ) - 1 - (j : ℤ)) :=
            sum_le_sum fun j hj ↦ by
              have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
              by_cases hmj : (m : ℤ) - (j : ℤ) ≤ 0
              · rw [hP.eq_zero_of_nonpos hmj, Int.cast_zero]
                exact (zpow_pos hαpos _).le
              · simpa only [show ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by omega,
                  show (m : ℤ) - (j : ℤ) - 1 = (m : ℤ) - 1 - (j : ℤ) by ring] using
                  ih (m - j) (by omega)
          linarith

end DominantRoot

end Int
