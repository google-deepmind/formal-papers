/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.AlgorithmicNumberTheory.EuclideanCRT
public import PaperLib.Data.Int.LinearCongruence

/-!
# Zero-Extended Euclidean Sequences and Rational-Sum Linear Congruences

Canonical natural-number Euclidean remainder and quotient sequences built on
`PaperLib.Computability.euclidSteps`
(`PaperLib.Computability.Complexity.AlgorithmicNumberTheory.EuclideanCRT`) and bridged to
`Int.minLinearCongruenceSol` (`PaperLib.Data.Int.LinearCongruence`) under standard Lean axioms:

1. Zero-extended remainder & quotient sequences (`Nat.euclidSeq`, `Nat.euclidQuot`), shift law,
   division identity, strict decrease, common-divisor invariance, and GCD preservation.
2. Direct bridge to `PaperLib.Computability.euclidSteps`, positivity/vanishing equivalences, exact
   termination at `Nat.gcd k a₀`, `Nat.IsEuclidTerminatingAt`, and nontrivial witnesses.
3. Two-step halving (`Nat.two_mul_euclidSeq_add_two_lt`), golden-ratio and base-`2` logarithmic
   step bounds, and `Asymptotics.IsBigO` complexity on `⊤` and `Filter.atTop`.
4. Extended Euclidean rational-sum formula (`Nat.euclidRhsSeq`, `Nat.euclidRatSum`,
   `Nat.euclidLiftSol`, `Nat.euclidStepSol`, `Nat.euclidMinSol`) via well-founded recursion on
   `a₀`, telescoping quotient products, stage-`ℓ` back-substitution product-sum identity,
   integrality, and closed-form equality with `Int.minLinearCongruenceSol`.

## Main definitions

* `Nat.euclidSeq`, `Nat.euclidQuot`: zero-extended Euclidean remainder and quotient sequences.
* `Nat.IsEuclidTerminatingAt`: predicate for positive-index termination at `Nat.gcd k a₀`.
* `Nat.euclidRhsSeq`, `Nat.euclidRatSum`: auxiliary complement sequence and scaled rational
  Euclidean sum in `ℚ`.
* `Nat.euclidLiftSol`, `Nat.euclidStepSol`, `Nat.euclidMinSol`: well-founded lifted integer
  solution, stage-`ℓ` back-substitution values, and minimal nonnegative congruence solution.

## Main results

* `Nat.euclidSeq_shift`, `Nat.euclidSeq_eq_mul_euclidQuot_add`,
  `Nat.euclidSeq_lt_pred_of_two_le`, `Nat.euclidSeq_lt_pred_of_ne_zero`, `Nat.dvd_euclidSeq`,
  `Nat.euclidSeq_dvd_of_succ_eq_zero`, `Nat.gcd_euclidSeq_succ`.
* `Nat.euclidSeq_pos_iff_le_euclidSteps`, `Nat.euclidSeq_eq_zero_iff_euclidSteps_lt`,
  `Nat.one_le_euclidSteps`, `Nat.euclidSeq_euclidSteps`, `Nat.euclidSeq_euclidSteps_add_one`,
  `Nat.isEuclidTerminatingAt_iff`, `Nat.existsUnique_isEuclidTerminatingAt`,
  `Nat.existsUnique_euclidSeq_eq_one`.
* `Nat.two_mul_euclidSeq_add_two_lt`, `Nat.euclidSteps_le_log_goldenRatio_min_of_le`,
  `Nat.euclidSteps_le_log_goldenRatio_min`, `Nat.euclidSteps_le_two_mul_log_min_add_one`,
  `Nat.isBigO_euclidSteps_log_min`, `Nat.isBigO_atTop_euclidSteps_log_min`.
* `Nat.euclidRhsSeq_add_two_eq_succ`, `Nat.mul_euclidLiftSol_modEq`,
  `Nat.mul_euclidLiftSol_eq`, `Nat.prod_div_euclidSeq_Ico`, `Nat.prod_div_euclidSeq_range`,
  `Nat.cast_euclidStepSol_eq_sum_div_mul_prod`, `Nat.cast_euclidLiftSol_eq_euclidRatSum`,
  `Nat.exists_intCast_eq_euclidRatSum`, `Nat.euclidMinSol_eq_minLinearCongruenceSol`,
  `Nat.cast_minLinearCongruenceSol_eq_euclidRatSum_sub_floor`,
  `Nat.minLinearCongruenceSol_eq_floor_euclidRatSum_sub`.

## References

* D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms*,
  Addison-Wesley, Reading, MA (1981).
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, 6th ed., Oxford University Press (2008),
  DOI `10.1093/oso/9780199219858.001.0001`, ISBN `978-0-19-921986-5`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics,
  Springer-Verlag, Berlin (1993), DOI `10.1007/978-3-662-02945-9`.
* Andres M. Salazar, *Exact Formulas for Coprime Representations of Even Integers Avoiding a
  Prime*, arXiv:2604.02386 (2026) (source licensed under CC BY 4.0).

## Tags

Euclidean algorithm, remainder sequence, quotient sequence, Lame theorem, linear congruence
-/

public section

namespace Nat

open PaperLib

section RemainderQuotient

/-! ### Zero-Extended Euclidean Remainder and Quotient Sequences -/

/-- Zero-extended Euclidean remainder sequence: `a^(0) = k`, `a^(1) = a₀`, `a^(n+2) = 0` once
`a^(n+1) = 0`, and `a^(n+2) = a^(n) % a^(n+1)` otherwise. -/
@[expose] def euclidSeq (k a₀ : ℕ) : ℕ → ℕ
  | 0 => k
  | 1 => a₀
  | n + 2 =>
    if euclidSeq k a₀ (n + 1) = 0 then 0
    else euclidSeq k a₀ n % euclidSeq k a₀ (n + 1)

/-- Euclidean quotient sequence `q^(n) = a^(n) / a^(n+1)`, vanishing when `a^(n+1) = 0`. -/
@[expose] def euclidQuot (k a₀ n : ℕ) : ℕ := euclidSeq k a₀ n / euclidSeq k a₀ (n + 1)

@[simp, grind =] theorem euclidSeq_zero (k a₀ : ℕ) : euclidSeq k a₀ 0 = k := rfl

@[simp, grind =] theorem euclidSeq_one (k a₀ : ℕ) : euclidSeq k a₀ 1 = a₀ := rfl

theorem euclidSeq_add_two (k a₀ n : ℕ) :
    euclidSeq k a₀ (n + 2) =
      if euclidSeq k a₀ (n + 1) = 0 then 0
      else euclidSeq k a₀ n % euclidSeq k a₀ (n + 1) := by rw [euclidSeq]

@[simp, grind =]
theorem euclidSeq_add_two_of_eq_zero {k a₀ n : ℕ} (h : euclidSeq k a₀ (n + 1) = 0) :
    euclidSeq k a₀ (n + 2) = 0 := by simp only [euclidSeq_add_two, h, ↓reduceIte]

theorem euclidSeq_add_two_of_ne_zero {k a₀ n : ℕ} (h : euclidSeq k a₀ (n + 1) ≠ 0) :
    euclidSeq k a₀ (n + 2) = euclidSeq k a₀ n % euclidSeq k a₀ (n + 1) := by
  simp only [euclidSeq_add_two, h, ↓reduceIte]

@[simp, grind =]
theorem euclidSeq_zero_right (k n : ℕ) : euclidSeq k 0 (n + 1) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact euclidSeq_add_two_of_eq_zero ih

/-- Once `euclidSeq k a₀` hits `0` at a positive index `m ≥ 1`, all subsequent terms vanish. -/
theorem euclidSeq_eq_zero_of_le {k a₀ m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hm : euclidSeq k a₀ m = 0) : euclidSeq k a₀ n = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    have hprev : euclidSeq k a₀ (m + d) = 0 := ih (by omega)
    rw [show m + (d + 1) = (m + d - 1) + 2 by omega]
    exact euclidSeq_add_two_of_eq_zero (by rwa [show m + d - 1 + 1 = m + d by omega])

/-- Shift invariance: for `0 < a₀`, `euclidSeq k a₀ (n + 1) = euclidSeq a₀ (k % a₀) n`. -/
theorem euclidSeq_shift (k : ℕ) {a₀ : ℕ} (ha₀ : 0 < a₀) (n : ℕ) :
    euclidSeq k a₀ (n + 1) = euclidSeq a₀ (k % a₀) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · exact euclidSeq_add_two_of_ne_zero (n := 0) ha₀.ne'
    · rw [euclidSeq_add_two k a₀ (m + 1), euclidSeq_add_two a₀ (k % a₀) m,
        ih m (by omega), ih (m + 1) (by omega)]

theorem euclidQuot_def (k a₀ n : ℕ) :
    euclidQuot k a₀ n = euclidSeq k a₀ n / euclidSeq k a₀ (n + 1) := rfl

@[simp, grind =] theorem euclidQuot_zero (k a₀ : ℕ) : euclidQuot k a₀ 0 = k / a₀ := rfl

@[simp, grind =]
theorem euclidQuot_of_eq_zero {k a₀ n : ℕ} (h : euclidSeq k a₀ (n + 1) = 0) :
    euclidQuot k a₀ n = 0 := by rw [euclidQuot_def, h, Nat.div_zero]

/-- Shift invariance of `Nat.euclidQuot` for `0 < a₀`. -/
theorem euclidQuot_shift (k : ℕ) {a₀ : ℕ} (ha₀ : 0 < a₀) (n : ℕ) :
    euclidQuot k a₀ (n + 1) = euclidQuot a₀ (k % a₀) n := by
  rw [euclidQuot_def, euclidQuot_def, euclidSeq_shift k ha₀ n, euclidSeq_shift k ha₀ (n + 1)]

/-- Euclidean division identity: whenever `a^(n+1) ≠ 0`, `a^(n) = a^(n+1) * q^(n) + a^(n+2)`. -/
theorem euclidSeq_eq_mul_euclidQuot_add {k a₀ n : ℕ} (h : euclidSeq k a₀ (n + 1) ≠ 0) :
    euclidSeq k a₀ n =
      euclidSeq k a₀ (n + 1) * euclidQuot k a₀ n + euclidSeq k a₀ (n + 2) := by
  rw [euclidQuot_def, euclidSeq_add_two_of_ne_zero h, Nat.div_add_mod]

/-- Strict decrease at positive indices `n ≥ 1` before hitting `0`. -/
theorem euclidSeq_succ_lt_of_ne_zero {k a₀ n : ℕ} (hn : 1 ≤ n)
    (hne : euclidSeq k a₀ n ≠ 0) : euclidSeq k a₀ (n + 1) < euclidSeq k a₀ n := by
  cases n with
  | zero => omega
  | succ m => rw [euclidSeq_add_two_of_ne_zero hne]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hne)

/-- Strict decrease `a^(n) < a^(n-1)` for all `n ≥ 2` with `a^(n-1) ≠ 0`. -/
theorem euclidSeq_lt_pred_of_two_le {k a₀ n : ℕ} (hn : 2 ≤ n)
    (hne : euclidSeq k a₀ (n - 1) ≠ 0) : euclidSeq k a₀ n < euclidSeq k a₀ (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  exact euclidSeq_succ_lt_of_ne_zero (by omega) hne

/-- Strict decrease `a^(n) < a^(n-1)` across all `n ≥ 1` when `a₀ < k` and `a^(n-1) ≠ 0`. -/
theorem euclidSeq_lt_pred_of_ne_zero {k a₀ n : ℕ} (hak : a₀ < k) (hn : 1 ≤ n)
    (hne : euclidSeq k a₀ (n - 1) ≠ 0) : euclidSeq k a₀ n < euclidSeq k a₀ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact hak
  · exact euclidSeq_lt_pred_of_two_le hgt hne

/-- Weak monotonicity `a^(i+1) ≤ a^(i)` for all `i` whenever `a₀ ≤ k`. -/
theorem euclidSeq_succ_le_of_le {k a₀ : ℕ} (hak : a₀ ≤ k) (i : ℕ) :
    euclidSeq k a₀ (i + 1) ≤ euclidSeq k a₀ i := by
  cases i with
  | zero => exact hak
  | succ m =>
    by_cases h : euclidSeq k a₀ (m + 1) = 0
    · rw [euclidSeq_add_two_of_eq_zero h, h]
    · exact le_of_lt (euclidSeq_succ_lt_of_ne_zero (Nat.succ_pos m) h)

/-- Upward common-divisor propagation: any common divisor of `k` and `a₀` divides every term. -/
theorem dvd_euclidSeq {k a₀ d : ℕ} (hdk : d ∣ k) (hda : d ∣ a₀) (m : ℕ) :
    d ∣ euclidSeq k a₀ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | j
    · exact hdk
    · exact hda
    · by_cases h : euclidSeq k a₀ (j + 1) = 0
      · rw [euclidSeq_add_two_of_eq_zero h]; exact dvd_zero d
      · exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (ih (j + 1) (by omega)) _)).mp
          (euclidSeq_eq_mul_euclidQuot_add h ▸ ih j (by omega))

/-- Downward common-divisor propagation: if `a^(r) ≠ 0` and `a^(r+1) = 0`, then `a^(r)` divides
every term `a^(m)` of `Nat.euclidSeq k a₀`. -/
theorem euclidSeq_dvd_of_succ_eq_zero {k a₀ r : ℕ} (hne : euclidSeq k a₀ r ≠ 0)
    (hz : euclidSeq k a₀ (r + 1) = 0) (m : ℕ) :
    euclidSeq k a₀ r ∣ euclidSeq k a₀ m := by
  have hdown : ∀ t ≤ r, euclidSeq k a₀ r ∣ euclidSeq k a₀ (r - t) ∧
      euclidSeq k a₀ r ∣ euclidSeq k a₀ (r - t + 1) := by
    intro t ht
    induction t with
    | zero => exact ⟨by rw [Nat.sub_zero], by rw [Nat.sub_zero, hz]; exact dvd_zero _⟩
    | succ t ih =>
      obtain ⟨hd1, hd2⟩ := ih (by omega)
      have hj_ne : euclidSeq k a₀ (r - t) ≠ 0 :=
        fun h0 ↦ hne (euclidSeq_eq_zero_of_le (by omega) (Nat.sub_le r t) h0)
      have hidx : r - (t + 1) + 1 = r - t := by omega
      have hdiv := euclidSeq_eq_mul_euclidQuot_add (k := k) (a₀ := a₀) (n := r - (t + 1))
        (by rwa [hidx])
      rw [hidx, show r - (t + 1) + 2 = r - t + 1 by omega] at hdiv
      exact ⟨by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd2, by rwa [hidx]⟩
  obtain ⟨h0, h1⟩ := hdown r (le_refl r)
  simp only [Nat.sub_self, zero_add, euclidSeq_zero, euclidSeq_one] at h0 h1
  exact dvd_euclidSeq h0 h1 m

/-- GCD invariance across consecutive active terms `n ≤ Computability.euclidSteps k a₀`. -/
theorem gcd_euclidSeq_succ {k a₀ n : ℕ} (hn : n ≤ Computability.euclidSteps k a₀) :
    Nat.gcd (euclidSeq k a₀ n) (euclidSeq k a₀ (n + 1)) = Nat.gcd k a₀ := by
  induction n generalizing k a₀ with
  | zero => rfl
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · rw [Computability.euclidSteps_zero] at hn; omega
    · rw [Computability.euclidSteps_of_pos k ha₀] at hn
      rw [euclidSeq_shift k ha₀ m, euclidSeq_shift k ha₀ (m + 1), ih (by omega),
        Nat.gcd_comm a₀, ← Nat.gcd_rec, Nat.gcd_comm]

end RemainderQuotient

section TerminationBridge

/-! ### Direct Bridge to `Computability.euclidSteps` and Termination -/

/-- When `0 < a₀`, the Euclidean algorithm takes at least one division step. -/
theorem one_le_euclidSteps {k a₀ : ℕ} (ha₀ : 0 < a₀) :
    1 ≤ Computability.euclidSteps k a₀ := by rw [Computability.euclidSteps_of_pos k ha₀]; omega

/-- When `0 < a₀` and `a₀ ∣ k` (`k % a₀ = 0`), `Computability.euclidSteps k a₀ = 1`. -/
theorem euclidSteps_eq_one_of_mod_eq_zero {k a₀ : ℕ} (ha₀ : 0 < a₀) (hm : k % a₀ = 0) :
    Computability.euclidSteps k a₀ = 1 := by
  rw [Computability.euclidSteps_of_pos k ha₀, hm, Computability.euclidSteps_zero]

/-- Positivity characterization when `0 < k`: `0 < a^(n) ↔ n ≤ Computability.euclidSteps k a₀`. -/
theorem euclidSeq_pos_iff_le_euclidSteps {k a₀ n : ℕ} (hk : 0 < k) :
    0 < euclidSeq k a₀ n ↔ n ≤ Computability.euclidSteps k a₀ := by
  induction a₀ using Nat.strong_induction_on generalizing k n with
  | ind a₀ ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · cases n <;> simp [Computability.euclidSteps_zero, hk]
    · rw [Computability.euclidSteps_of_pos k ha₀]
      cases n with
      | zero => simp [hk]
      | succ m => rw [euclidSeq_shift k ha₀ m, ih (k % a₀) (Nat.mod_lt k ha₀) ha₀]; omega

/-- Unconditional positivity characterization at positive indices `n + 1`. -/
theorem euclidSeq_pos_iff_le_euclidSteps_succ (k a₀ n : ℕ) :
    0 < euclidSeq k a₀ (n + 1) ↔ n + 1 ≤ Computability.euclidSteps k a₀ := by
  rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
  · simp [Computability.euclidSteps_zero]
  · rw [euclidSeq_shift k ha₀ n, Computability.euclidSteps_of_pos k ha₀,
      euclidSeq_pos_iff_le_euclidSteps ha₀]; omega

/-- Vanishing characterization when `0 < k`: `a^(n) = 0 ↔ Computability.euclidSteps k a₀ < n`. -/
theorem euclidSeq_eq_zero_iff_euclidSteps_lt {k a₀ n : ℕ} (hk : 0 < k) :
    euclidSeq k a₀ n = 0 ↔ Computability.euclidSteps k a₀ < n := by
  rw [← Nat.not_le, ← euclidSeq_pos_iff_le_euclidSteps hk]; omega

/-- Unconditional vanishing characterization at positive indices `n + 1`. -/
theorem euclidSeq_eq_zero_iff_euclidSteps_lt_succ (k a₀ n : ℕ) :
    euclidSeq k a₀ (n + 1) = 0 ↔ Computability.euclidSteps k a₀ < n + 1 := by
  rw [← Nat.not_le, ← euclidSeq_pos_iff_le_euclidSteps_succ]; omega

/-- At `r = Computability.euclidSteps k a₀`, `Nat.euclidSeq` equals `Nat.gcd k a₀`. -/
theorem euclidSeq_euclidSteps (k a₀ : ℕ) :
    euclidSeq k a₀ (Computability.euclidSteps k a₀) = Nat.gcd k a₀ := by
  induction a₀ using Nat.strong_induction_on generalizing k with
  | ind a₀ ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · simp [Computability.euclidSteps_zero]
    · rw [Computability.euclidSteps_of_pos k ha₀, Nat.add_comm 1, euclidSeq_shift k ha₀,
        ih (k % a₀) (Nat.mod_lt k ha₀) a₀, Nat.gcd_comm a₀, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Immediately after termination, `Nat.euclidSeq` unconditionally vanishes. -/
theorem euclidSeq_euclidSteps_add_one (k a₀ : ℕ) :
    euclidSeq k a₀ (Computability.euclidSteps k a₀ + 1) = 0 :=
  (euclidSeq_eq_zero_iff_euclidSteps_lt_succ k a₀ _).mpr (Nat.lt_succ_self _)

/-- Under `Nat.Coprime a₀ k`, the terminating remainder `a^(r)` equals `1`. -/
theorem euclidSeq_euclidSteps_of_coprime {k a₀ : ℕ} (hcop : Nat.Coprime a₀ k) :
    euclidSeq k a₀ (Computability.euclidSteps k a₀) = 1 := by
  rw [euclidSeq_euclidSteps, Nat.gcd_comm, hcop.gcd_eq_one]

/-- Iterated shift law for `Nat.euclidSeq` when `m ≤ Computability.euclidSteps k a₀`. -/
theorem euclidSeq_shift_add {k a₀ m : ℕ} (hm : m ≤ Computability.euclidSteps k a₀) (j : ℕ) :
    euclidSeq (euclidSeq k a₀ m) (euclidSeq k a₀ (m + 1)) j = euclidSeq k a₀ (m + j) := by
  induction m generalizing k a₀ with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · rw [Computability.euclidSteps_zero] at hm; omega
    · rw [Computability.euclidSteps_of_pos k ha₀] at hm
      rw [euclidSeq_shift k ha₀ m, euclidSeq_shift k ha₀ (m + 1), ih (by omega),
        ← euclidSeq_shift k ha₀ (m + j)]
      exact congrArg (euclidSeq k a₀) (by omega)

/-- Iterated shift law for `Computability.euclidSteps` when `m ≤ Computability.euclidSteps k a₀`.
-/
theorem euclidSteps_shift {k a₀ m : ℕ} (hm : m ≤ Computability.euclidSteps k a₀) :
    Computability.euclidSteps (euclidSeq k a₀ m) (euclidSeq k a₀ (m + 1)) =
      Computability.euclidSteps k a₀ - m := by
  induction m generalizing k a₀ with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · rw [Computability.euclidSteps_zero] at hm; omega
    · rw [Computability.euclidSteps_of_pos k ha₀] at hm ⊢
      rw [euclidSeq_shift k ha₀ m, euclidSeq_shift k ha₀ (m + 1), ih (by omega)]; omega

/-- Predicate asserting `Nat.euclidSeq k a₀` terminates at positive index `r`:
`1 ≤ r`, `a^(r) = Nat.gcd k a₀`, and `a^(r+1) = 0`. -/
@[expose] def IsEuclidTerminatingAt (k a₀ r : ℕ) : Prop :=
  1 ≤ r ∧ euclidSeq k a₀ r = Nat.gcd k a₀ ∧ euclidSeq k a₀ (r + 1) = 0

theorem isEuclidTerminatingAt_def (k a₀ r : ℕ) :
    IsEuclidTerminatingAt k a₀ r =
      (1 ≤ r ∧ euclidSeq k a₀ r = Nat.gcd k a₀ ∧ euclidSeq k a₀ (r + 1) = 0) := rfl

/-- For `0 < a₀`, `IsEuclidTerminatingAt k a₀ r ↔ r = Computability.euclidSteps k a₀`. -/
@[simp, grind =]
theorem isEuclidTerminatingAt_iff {k a₀ r : ℕ} (ha₀ : 0 < a₀) :
    IsEuclidTerminatingAt k a₀ r ↔ r = Computability.euclidSteps k a₀ := by
  refine ⟨fun ⟨hr1, hgcd, hz⟩ ↦ ?_, ?_⟩
  · cases r with
    | zero => omega
    | succ m =>
      have hle := (euclidSeq_pos_iff_le_euclidSteps_succ k a₀ m).mp
        (hgcd ▸ Nat.gcd_pos_of_pos_right k ha₀)
      have hgt := (euclidSeq_eq_zero_iff_euclidSteps_lt_succ k a₀ (m + 1)).mp hz
      omega
  · rintro rfl
    exact ⟨one_le_euclidSteps ha₀, euclidSeq_euclidSteps k a₀, euclidSeq_euclidSteps_add_one k a₀⟩

/-- Unique positive termination index characterization for `0 < a₀`. -/
theorem existsUnique_isEuclidTerminatingAt {k a₀ : ℕ} (ha₀ : 0 < a₀) :
    ∃! r : ℕ, IsEuclidTerminatingAt k a₀ r :=
  ⟨Computability.euclidSteps k a₀, (isEuclidTerminatingAt_iff ha₀).mpr rfl,
    fun _ hr ↦ (isEuclidTerminatingAt_iff ha₀).mp hr⟩

/-- Unique attainment of `1` in `Nat.euclidSeq k a₀` when `2 ≤ k` and `Nat.Coprime a₀ k`. -/
theorem existsUnique_euclidSeq_eq_one {k a₀ : ℕ} (hk : 2 ≤ k) (hcop : Nat.Coprime a₀ k) :
    ∃! r : ℕ, euclidSeq k a₀ r = 1 := by
  refine ⟨Computability.euclidSteps k a₀, euclidSeq_euclidSteps_of_coprime hcop, fun r hr ↦ ?_⟩
  cases r with
  | zero => rw [euclidSeq_zero] at hr; omega
  | succ m =>
    have hle := (euclidSeq_pos_iff_le_euclidSteps_succ k a₀ m).mp (by omega)
    have hz : euclidSeq k a₀ (m + 2) = 0 := by
      rw [euclidSeq_add_two_of_ne_zero (by omega), hr, Nat.mod_one]
    have hgt := (euclidSeq_eq_zero_iff_euclidSteps_lt_succ k a₀ (m + 1)).mp hz
    omega

end TerminationBridge

section StepBounds

/-! ### Two-Step Halving and Logarithmic Step-Complexity Bounds -/

private lemma two_mul_mod_lt {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) : 2 * (a % b) < a := by
  have hlt := Nat.mod_lt a hb
  by_cases h2 : 2 * b ≤ a
  · omega
  · have hdiv := Nat.div_add_mod a b
    have hge : 1 ≤ a / b := Nat.div_pos hba hb
    have hq : a / b = 1 := by
      by_contra hne
      have : 2 * b ≤ b * (a / b) := by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_right b (by omega)
      omega
    rw [hq, mul_one] at hdiv; omega

/-- Two-step halving bound: whenever `a₀ ≤ k` and `0 < a^(i+1)`, `2 * a^(i+2) < a^(i)`. -/
theorem two_mul_euclidSeq_add_two_lt {k a₀ i : ℕ} (hak : a₀ ≤ k)
    (hpos : 0 < euclidSeq k a₀ (i + 1)) :
    2 * euclidSeq k a₀ (i + 2) < euclidSeq k a₀ i := by
  rw [euclidSeq_add_two_of_ne_zero hpos.ne']
  exact two_mul_mod_lt hpos (euclidSeq_succ_le_of_le hak i)

/-- Real division form of two-step halving: `(a^(i+2) : ℝ) < (a^(i) : ℝ) / 2`. -/
theorem cast_euclidSeq_add_two_lt_div_two {k a₀ i : ℕ} (hak : a₀ ≤ k)
    (hpos : 0 < euclidSeq k a₀ (i + 1)) :
    (euclidSeq k a₀ (i + 2) : ℝ) < (euclidSeq k a₀ i : ℝ) / 2 := by
  have : (2 * euclidSeq k a₀ (i + 2) : ℝ) < (euclidSeq k a₀ i : ℝ) := by
    exact_mod_cast two_mul_euclidSeq_add_two_lt hak hpos
  linarith

/-- Golden-ratio logarithmic bound via `min k a₀` when `0 < a₀ ≤ k`. -/
theorem euclidSteps_le_log_goldenRatio_min_of_le {k a₀ : ℕ} (ha₀ : 0 < a₀) (hak : a₀ ≤ k) :
    (Computability.euclidSteps k a₀ : ℝ) ≤
      Real.log (min k a₀ : ℕ) / Real.log Real.goldenRatio + 1 := by
  rw [min_eq_right hak]; exact Computability.euclidSteps_le_log_goldenRatio ha₀ hak

/-- Golden-ratio logarithmic bound for arbitrary positive inputs `0 < k, 0 < a₀`. -/
theorem euclidSteps_le_log_goldenRatio_min {k a₀ : ℕ} (hk : 0 < k) (ha₀ : 0 < a₀) :
    (Computability.euclidSteps k a₀ : ℝ) ≤
      Real.log (min k a₀ : ℕ) / Real.log Real.goldenRatio + 2 := by
  rcases le_or_gt a₀ k with hak | hka
  · linarith [euclidSteps_le_log_goldenRatio_min_of_le ha₀ hak]
  · rw [min_eq_left hka.le, Computability.euclidSteps_of_pos k ha₀, Nat.mod_eq_of_lt hka]
    have := Computability.euclidSteps_le_log_goldenRatio hk hka.le
    push_cast; linarith

/-- Base-`2` integer logarithm step bound: for any `k` and `0 < a₀`,
`Computability.euclidSteps k a₀ ≤ 2 * Nat.log 2 a₀ + 1`. -/
theorem euclidSteps_le_two_mul_log_add_one (k : ℕ) {a₀ : ℕ} (ha₀ : 0 < a₀) :
    Computability.euclidSteps k a₀ ≤ 2 * Nat.log 2 a₀ + 1 := by
  induction a₀ using Nat.strong_induction_on generalizing k with
  | ind a₀ ih =>
    rw [Computability.euclidSteps_of_pos k ha₀]
    rcases eq_or_ne (k % a₀) 0 with h1 | h1
    · rw [h1, Computability.euclidSteps_zero]; omega
    · have hr₁_pos : 0 < k % a₀ := Nat.pos_of_ne_zero h1
      have hr₁_lt : k % a₀ < a₀ := Nat.mod_lt k ha₀
      rw [Computability.euclidSteps_of_pos a₀ hr₁_pos]
      rcases eq_or_ne (a₀ % (k % a₀)) 0 with h2 | h2
      · rw [h2, Computability.euclidSteps_zero]
        have := Nat.log_pos Nat.one_lt_two (by omega : 2 ≤ a₀); omega
      · have hr₂_pos : 0 < a₀ % (k % a₀) := Nat.pos_of_ne_zero h2
        have hhalf := two_mul_mod_lt hr₁_pos hr₁_lt.le
        have hpow : 2 ^ (Nat.log 2 (a₀ % (k % a₀)) + 1) ≤ a₀ := by
          rw [pow_succ]; have := Nat.pow_log_le_self 2 hr₂_pos.ne'; omega
        have := Nat.le_log_of_pow_le Nat.one_lt_two hpow
        have := ih (a₀ % (k % a₀)) (lt_trans (Nat.mod_lt a₀ hr₁_pos) hr₁_lt) (k % a₀) hr₂_pos
        omega

/-- Base-`2` integer logarithm step bound for `0 < a₀ ≤ k`. -/
theorem euclidSteps_le_two_mul_log_min_add_one {k a₀ : ℕ} (ha₀ : 0 < a₀) (hak : a₀ ≤ k) :
    Computability.euclidSteps k a₀ ≤ 2 * Nat.log 2 (min k a₀) + 1 := by
  rw [min_eq_right hak]; exact euclidSteps_le_two_mul_log_add_one k ha₀

/-- Base-`2` integer logarithm step bound for arbitrary positive inputs `0 < k, 0 < a₀`. -/
theorem euclidSteps_le_two_mul_log_min_add_two {k a₀ : ℕ} (hk : 0 < k) (ha₀ : 0 < a₀) :
    Computability.euclidSteps k a₀ ≤ 2 * Nat.log 2 (min k a₀) + 2 := by
  rcases le_or_gt a₀ k with hak | hka
  · exact (euclidSteps_le_two_mul_log_min_add_one ha₀ hak).trans (by omega)
  · rw [min_eq_left hka.le, Computability.euclidSteps_of_pos k ha₀, Nat.mod_eq_of_lt hka]
    have := euclidSteps_le_two_mul_log_add_one a₀ hk; omega

private lemma cast_le_div_log_two {m n c : ℕ} (hn : 2 ≤ n) (h : m ≤ 2 * Nat.log 2 n + c) :
    (m : ℝ) ≤ (((2 + c : ℕ) : ℝ) / Real.log 2) * Real.log (n : ℕ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have hle := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hle; exact (le_div_iff₀ hlog2).mpr hle
  have h1 : (1 : ℝ) ≤ Real.log (n : ℕ) / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hm : (m : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) + (c : ℝ) := by exact_mod_cast h
  have hc := le_mul_of_one_le_right (Nat.cast_nonneg c) h1
  push_cast
  calc (m : ℝ) ≤ 2 * (Real.log (n : ℕ) / Real.log 2) + (c : ℝ) * (Real.log (n : ℕ) / Real.log 2) :=
        by linarith
    _ = ((2 + (c : ℝ)) / Real.log 2) * Real.log (n : ℕ) := by ring

/-- Explicit real-logarithm step bound for `2 ≤ a₀ ≤ k`. -/
theorem cast_euclidSteps_le_three_div_log_two_mul_log_min {k a₀ : ℕ} (ha₀ : 2 ≤ a₀)
    (hak : a₀ ≤ k) :
    (Computability.euclidSteps k a₀ : ℝ) ≤ (3 / Real.log 2) * Real.log (min k a₀ : ℕ) := by
  simpa [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] using
    cast_le_div_log_two (le_min (by omega) ha₀)
      (euclidSteps_le_two_mul_log_min_add_one (by omega) hak)

/-- Explicit real-logarithm step bound for `2 ≤ k` and `2 ≤ a₀`. -/
theorem cast_euclidSteps_le_four_div_log_two_mul_log_min {k a₀ : ℕ} (hk : 2 ≤ k) (ha₀ : 2 ≤ a₀) :
    (Computability.euclidSteps k a₀ : ℝ) ≤ (4 / Real.log 2) * Real.log (min k a₀ : ℕ) := by
  simpa [show ((2 + 2 : ℕ) : ℝ) = 4 by norm_num] using
    cast_le_div_log_two (le_min hk ha₀)
      (euclidSteps_le_two_mul_log_min_add_two (by omega) (by omega))

/-- Uniform `Asymptotics.IsBigO` step bound on `{(k, a₀) : 2 ≤ a₀ ∧ a₀ ≤ k}` with respect to `⊤`.
-/
theorem isBigO_euclidSteps_log_min :
    (fun p : {p : ℕ × ℕ // 2 ≤ p.2 ∧ p.2 ≤ p.1} ↦
      (Computability.euclidSteps p.val.1 p.val.2 : ℝ)) =O[⊤]
    (fun p : {p : ℕ × ℕ // 2 ≤ p.2 ∧ p.2 ≤ p.1} ↦
      Real.log (min p.val.1 p.val.2 : ℕ)) := by
  rw [Asymptotics.isBigO_top]
  refine ⟨3 / Real.log 2, fun p ↦ ?_⟩
  have ⟨h1, h2⟩ := p.prop
  have hmin1 : (1 : ℝ) ≤ ((min p.val.1 p.val.2 : ℕ) : ℝ) := by
    exact_mod_cast le_min (by omega : 1 ≤ p.val.1) (by omega : 1 ≤ p.val.2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.log_nonneg hmin1)]
  exact cast_euclidSteps_le_three_div_log_two_mul_log_min h1 h2

/-- Asymptotic `Asymptotics.IsBigO` step bound along `Filter.atTop` on `ℕ × ℕ`. -/
theorem isBigO_atTop_euclidSteps_log_min :
    (fun p : ℕ × ℕ ↦ (Computability.euclidSteps p.1 p.2 : ℝ)) =O[Filter.atTop]
    (fun p : ℕ × ℕ ↦ Real.log (min p.1 p.2 : ℕ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / Real.log 2, Filter.eventually_atTop.mpr ⟨(2, 2), fun p hp ↦ ?_⟩⟩
  have h1 : 2 ≤ p.1 := hp.1
  have h2 : 2 ≤ p.2 := hp.2
  have hmin1 : (1 : ℝ) ≤ ((min p.1 p.2 : ℕ) : ℝ) := by
    exact_mod_cast le_min (by omega : 1 ≤ p.1) (by omega : 1 ≤ p.2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.log_nonneg hmin1)]
  exact cast_euclidSteps_le_four_div_log_two_mul_log_min h1 h2

end StepBounds

section RationalSum

/-! ### Extended Euclidean Rational-Sum Formula for Linear Congruences -/

/-- Auxiliary remainder-complement right-hand-side sequence: `b^(0) = 0`, `b^(1) = b₀`, and
`b^(n+2) = a^(n+1) - (b^(n+1) % a^(n+1))`. -/
@[expose] def euclidRhsSeq (k a₀ : ℕ) (b₀ : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => b₀
  | n + 2 =>
    (euclidSeq k a₀ (n + 1) : ℤ) -
      euclidRhsSeq k a₀ b₀ (n + 1) % (euclidSeq k a₀ (n + 1) : ℤ)

@[simp, grind =] theorem euclidRhsSeq_zero (k a₀ : ℕ) (b₀ : ℤ) : euclidRhsSeq k a₀ b₀ 0 = 0 := rfl

@[simp, grind =] theorem euclidRhsSeq_one (k a₀ : ℕ) (b₀ : ℤ) : euclidRhsSeq k a₀ b₀ 1 = b₀ := rfl

@[simp, grind =]
theorem euclidRhsSeq_two (k a₀ : ℕ) (b₀ : ℤ) :
    euclidRhsSeq k a₀ b₀ 2 = (a₀ : ℤ) - b₀ % (a₀ : ℤ) := rfl

theorem euclidRhsSeq_add_two (k a₀ : ℕ) (b₀ : ℤ) (n : ℕ) :
    euclidRhsSeq k a₀ b₀ (n + 2) =
      (euclidSeq k a₀ (n + 1) : ℤ) -
        euclidRhsSeq k a₀ b₀ (n + 1) % (euclidSeq k a₀ (n + 1) : ℤ) := by rw [euclidRhsSeq]

/-- Shift recurrence for `Nat.euclidRhsSeq` when `0 < a₀`. -/
theorem euclidRhsSeq_add_two_eq_succ (k : ℕ) {a₀ : ℕ} (ha₀ : 0 < a₀) (b₀ : ℤ) (n : ℕ) :
    euclidRhsSeq k a₀ b₀ (n + 2) =
      euclidRhsSeq a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [euclidRhsSeq_add_two k a₀ b₀ (m + 1),
      euclidRhsSeq_add_two a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) m,
      euclidSeq_shift k ha₀ (m + 1), ih]

/-- Iterated shift law for `Nat.euclidRhsSeq` when `m < Computability.euclidSteps k a₀`. -/
theorem euclidRhsSeq_shift_add {k a₀ m : ℕ} (hm : m < Computability.euclidSteps k a₀)
    (b₀ : ℤ) (j : ℕ) :
    euclidRhsSeq (euclidSeq k a₀ m) (euclidSeq k a₀ (m + 1))
        (euclidRhsSeq k a₀ b₀ (m + 1)) (j + 1) =
      euclidRhsSeq k a₀ b₀ (m + j + 1) := by
  induction m generalizing k a₀ b₀ with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · rw [Computability.euclidSteps_zero] at hm; omega
    · rw [Computability.euclidSteps_of_pos k ha₀] at hm
      rw [euclidSeq_shift k ha₀ m, euclidSeq_shift k ha₀ (m + 1),
        euclidRhsSeq_add_two_eq_succ k ha₀ b₀ m, ih (by omega),
        ← euclidRhsSeq_add_two_eq_succ k ha₀ b₀ (m + j)]
      exact congrArg (euclidRhsSeq k a₀ b₀) (by omega)

/-- Scaled rational Euclidean sum
`k * ∑ j ∈ Finset.range r, b^(j+1) / (a^(j) * a^(j+1))` in `ℚ`. -/
@[expose] def euclidRatSum (k a₀ : ℕ) (b₀ : ℤ) (r : ℕ) : ℚ :=
  (k : ℚ) * ∑ j ∈ Finset.range r,
    (euclidRhsSeq k a₀ b₀ (j + 1) : ℚ) /
      ((euclidSeq k a₀ j : ℚ) * (euclidSeq k a₀ (j + 1) : ℚ))

theorem euclidRatSum_def (k a₀ : ℕ) (b₀ : ℤ) (r : ℕ) :
    euclidRatSum k a₀ b₀ r =
      (k : ℚ) * ∑ j ∈ Finset.range r,
        (euclidRhsSeq k a₀ b₀ (j + 1) : ℚ) /
          ((euclidSeq k a₀ j : ℚ) * (euclidSeq k a₀ (j + 1) : ℚ)) := rfl

@[simp, grind =]
theorem euclidRatSum_zero (k a₀ : ℕ) (b₀ : ℤ) : euclidRatSum k a₀ b₀ 0 = 0 := by
  simp [euclidRatSum_def]

theorem euclidRatSum_one (k a₀ : ℕ) (b₀ : ℤ) :
    euclidRatSum k a₀ b₀ 1 = (k : ℚ) * ((b₀ : ℚ) / ((k : ℚ) * (a₀ : ℚ))) := by
  simp [euclidRatSum_def]

/-- Lifted integer solution `x₁ ∈ ℤ` computed by well-founded Euclidean back-substitution on `a₀`:
`0` if `a₀ = 0`, `b₀` if `a₀ ∣ k`, and
`(k * euclidLiftSol a₀ (k % a₀) (a₀ - b₀ % a₀) + b₀) / a₀` otherwise. -/
@[expose] def euclidLiftSol (k : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | m + 1, b₀ =>
    let a₀ := m + 1
    if k % a₀ = 0 then b₀
    else ((k : ℤ) * euclidLiftSol a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) + b₀) / (a₀ : ℤ)
termination_by a₀ => a₀
decreasing_by exact Nat.mod_lt k (Nat.succ_pos m)

@[simp, grind =]
theorem euclidLiftSol_zero (k : ℕ) (b₀ : ℤ) : euclidLiftSol k 0 b₀ = 0 := by rw [euclidLiftSol]

theorem euclidLiftSol_of_pos (k : ℕ) {a₀ : ℕ} (ha₀ : 0 < a₀) (b₀ : ℤ) :
    euclidLiftSol k a₀ b₀ =
      if k % a₀ = 0 then b₀
      else
        ((k : ℤ) * euclidLiftSol a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) + b₀) / (a₀ : ℤ) := by
  cases a₀ with
  | zero => omega
  | succ _ => rw [euclidLiftSol]

theorem euclidLiftSol_of_mod_eq_zero {k a₀ : ℕ} (ha₀ : 0 < a₀) (hm : k % a₀ = 0) (b₀ : ℤ) :
    euclidLiftSol k a₀ b₀ = b₀ := by simp only [euclidLiftSol_of_pos k ha₀ b₀, hm, ↓reduceIte]

theorem euclidLiftSol_of_mod_ne_zero {k a₀ : ℕ} (ha₀ : 0 < a₀) (hm : k % a₀ ≠ 0) (b₀ : ℤ) :
    euclidLiftSol k a₀ b₀ =
      ((k : ℤ) * euclidLiftSol a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) + b₀) / (a₀ : ℤ) := by
  simp only [euclidLiftSol_of_pos k ha₀ b₀, hm, ↓reduceIte]

/-- Back-substitution sequence `x_ℓ` (`0` at `ℓ = 0`, and `euclidLiftSol a^(ℓ-1) a^(ℓ) b^(ℓ)`). -/
@[expose] def euclidStepSol (k a₀ : ℕ) (b₀ : ℤ) (ℓ : ℕ) : ℤ :=
  if ℓ = 0 then 0
  else euclidLiftSol (euclidSeq k a₀ (ℓ - 1)) (euclidSeq k a₀ ℓ) (euclidRhsSeq k a₀ b₀ ℓ)

theorem euclidStepSol_def (k a₀ : ℕ) (b₀ : ℤ) (ℓ : ℕ) :
    euclidStepSol k a₀ b₀ ℓ =
      if ℓ = 0 then 0
      else euclidLiftSol (euclidSeq k a₀ (ℓ - 1)) (euclidSeq k a₀ ℓ) (euclidRhsSeq k a₀ b₀ ℓ) := rfl

@[simp, grind =] theorem euclidStepSol_zero (k a₀ : ℕ) (b₀ : ℤ) : euclidStepSol k a₀ b₀ 0 = 0 := rfl

@[simp, grind =]
theorem euclidStepSol_one (k a₀ : ℕ) (b₀ : ℤ) :
    euclidStepSol k a₀ b₀ 1 = euclidLiftSol k a₀ b₀ := rfl

private lemma coprime_mod_left {k a₀ : ℕ} (hcop : Nat.Coprime a₀ k) : Nat.Coprime (k % a₀) a₀ := by
  rw [Nat.Coprime, ← Nat.gcd_rec]; exact hcop.gcd_eq_one

private lemma mul_euclidLiftSol_eq_of_modEq {k a₀ : ℕ} (ha₀ : 0 < a₀) (hm : k % a₀ ≠ 0) (b₀ : ℤ)
    (hrec : ((k % a₀ : ℕ) : ℤ) * euclidLiftSol a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) ≡
      (a₀ : ℤ) - b₀ % (a₀ : ℤ) [ZMOD (a₀ : ℤ)]) :
    (a₀ : ℤ) * euclidLiftSol k a₀ b₀ =
      (k : ℤ) * euclidLiftSol a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) + b₀ := by
  set a₁ := k % a₀; set b₁ := (a₀ : ℤ) - b₀ % (a₀ : ℤ); set x₂ := euclidLiftSol a₀ a₁ b₁
  have hk_mod : (k : ℤ) ≡ (a₁ : ℤ) [ZMOD (a₀ : ℤ)] := by
    rw [show ((a₁ : ℕ) : ℤ) = (k : ℤ) % (a₀ : ℤ) from (Int.natCast_emod k a₀).symm]
    exact (Int.mod_modEq (k : ℤ) (a₀ : ℤ)).symm
  have hb₁_mod : b₁ + b₀ ≡ 0 [ZMOD (a₀ : ℤ)] := by
    rw [Int.ModEq, Int.zero_emod]
    rcases (Int.mod_modEq b₀ (a₀ : ℤ)).dvd with ⟨t, ht⟩
    rw [show b₁ + b₀ = (a₀ : ℤ) + (b₀ - b₀ % (a₀ : ℤ)) by ring, ht,
      show (a₀ : ℤ) + (a₀ : ℤ) * t = (a₀ : ℤ) * (1 + t) by ring, Int.mul_emod_right]
  have hdvd : (a₀ : ℤ) ∣ (k : ℤ) * x₂ + b₀ := by
    simpa [sub_zero] using ((((hk_mod.mul_right x₂).trans hrec).add
      (Int.ModEq.refl b₀)).trans hb₁_mod).symm.dvd
  rw [euclidLiftSol_of_mod_ne_zero ha₀ hm b₀, Int.mul_ediv_cancel' hdvd]

/-- Congruence identity: whenever `Nat.Coprime a₀ k`,
`a₀ * euclidLiftSol k a₀ b₀ ≡ b₀ [ZMOD k]`. -/
theorem mul_euclidLiftSol_modEq {k a₀ : ℕ} (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    (a₀ : ℤ) * euclidLiftSol k a₀ b₀ ≡ b₀ [ZMOD (k : ℤ)] := by
  induction a₀ using Nat.strong_induction_on generalizing k b₀ with
  | ind a₀ ih =>
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · have hk1 : k = 1 := by simpa [Nat.Coprime] using hcop.gcd_eq_one
      subst hk1; simp [Int.modEq_one]
    · rcases eq_or_ne (k % a₀) 0 with hm | hm
      · have hdvd : a₀ ∣ Nat.gcd a₀ k := Nat.dvd_gcd (dvd_refl a₀) (Nat.dvd_of_mod_eq_zero hm)
        obtain rfl : a₀ = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ hdvd)
        rw [euclidLiftSol_of_mod_eq_zero Nat.one_pos hm b₀, Nat.cast_one, one_mul]
      · have hrec := ih (k % a₀) (Nat.mod_lt k ha₀) (coprime_mod_left hcop)
          ((a₀ : ℤ) - b₀ % (a₀ : ℤ))
        rw [mul_euclidLiftSol_eq_of_modEq ha₀ hm b₀ hrec, Int.ModEq, Int.mul_add_emod_self_left]

/-- Exact single-step Diophantine recurrence for `Nat.euclidLiftSol`. -/
theorem mul_euclidLiftSol_eq {k a₀ : ℕ} (ha₀ : 0 < a₀) (hcop : Nat.Coprime a₀ k)
    (hm : k % a₀ ≠ 0) (b₀ : ℤ) :
    (a₀ : ℤ) * euclidLiftSol k a₀ b₀ =
      (k : ℤ) * euclidLiftSol a₀ (k % a₀) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)) + b₀ :=
  mul_euclidLiftSol_eq_of_modEq ha₀ hm b₀
    (mul_euclidLiftSol_modEq (coprime_mod_left hcop) ((a₀ : ℤ) - b₀ % (a₀ : ℤ)))

/-- Base value of back-substitution at `r = Computability.euclidSteps k a₀`. -/
theorem euclidStepSol_euclidSteps {k a₀ : ℕ} (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    euclidStepSol k a₀ b₀ (Computability.euclidSteps k a₀) =
      euclidRhsSeq k a₀ b₀ (Computability.euclidSteps k a₀) := by
  rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
  · simp [Computability.euclidSteps_zero]
  · have hr0 : Computability.euclidSteps k a₀ ≠ 0 := by
      have := one_le_euclidSteps (k := k) ha₀; omega
    simp only [euclidStepSol_def, hr0, ↓reduceIte, euclidSeq_euclidSteps_of_coprime hcop,
      euclidLiftSol_of_mod_eq_zero Nat.one_pos (Nat.mod_one _)]

/-- Stepwise Diophantine recurrence for `Nat.euclidStepSol`: for `Nat.Coprime a₀ k` and
`2 ≤ n ≤ Computability.euclidSteps k a₀`, `a^(n-1) * x_(n-1) = a^(n-2) * x_n + b^(n-1)`. -/
theorem mul_euclidStepSol_pred_eq {k a₀ n : ℕ} (hcop : Nat.Coprime a₀ k)
    (hn2 : 2 ≤ n) (hnr : n ≤ Computability.euclidSteps k a₀) (b₀ : ℤ) :
    (euclidSeq k a₀ (n - 1) : ℤ) * euclidStepSol k a₀ b₀ (n - 1) =
      (euclidSeq k a₀ (n - 2) : ℤ) * euclidStepSol k a₀ b₀ n +
        euclidRhsSeq k a₀ b₀ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
  have ha₁ : 0 < euclidSeq k a₀ (m + 1) :=
    (euclidSeq_pos_iff_le_euclidSteps_succ k a₀ m).mpr (by omega)
  have ha₂ : 0 < euclidSeq k a₀ (m + 2) :=
    (euclidSeq_pos_iff_le_euclidSteps_succ k a₀ (m + 1)).mpr (by omega)
  have hmod : euclidSeq k a₀ m % euclidSeq k a₀ (m + 1) = euclidSeq k a₀ (m + 2) :=
    (euclidSeq_add_two_of_ne_zero ha₁.ne').symm
  have hcop_m : Nat.Coprime (euclidSeq k a₀ (m + 1)) (euclidSeq k a₀ m) := by
    rw [Nat.Coprime, Nat.gcd_comm, gcd_euclidSeq_succ (by omega), Nat.gcd_comm]
    exact hcop.gcd_eq_one
  rw [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, show 2 + m = m + 2 by omega]
  simp only [euclidStepSol_def, Nat.add_one_ne_zero, ↓reduceIte,
    show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
  have hstep := mul_euclidLiftSol_eq ha₁ hcop_m (by rw [hmod]; exact ha₂.ne')
    (euclidRhsSeq k a₀ b₀ (m + 1))
  rwa [hmod, ← euclidRhsSeq_add_two k a₀ b₀ m] at hstep

/-- Telescoping product of consecutive Euclidean remainder ratios over `Finset.Ico m j`. -/
theorem prod_div_euclidSeq_Ico {k a₀ m j : ℕ} (hk : 0 < k) (hmj : m ≤ j)
    (hjr : j ≤ Computability.euclidSteps k a₀) :
    (∏ i ∈ Finset.Ico m j,
      (euclidSeq k a₀ i : ℚ) / (euclidSeq k a₀ (i + 1) : ℚ)) =
      (euclidSeq k a₀ m : ℚ) / (euclidSeq k a₀ j : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  clear hmj
  induction d with
  | zero =>
    have hne : (euclidSeq k a₀ m : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((euclidSeq_pos_iff_le_euclidSteps hk).mpr (by omega)).ne'
    simp [div_self hne]
  | succ d ih =>
    have hne₁ : (euclidSeq k a₀ (m + d) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((euclidSeq_pos_iff_le_euclidSteps hk).mpr (by omega)).ne'
    have hne₂ : (euclidSeq k a₀ (m + d + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((euclidSeq_pos_iff_le_euclidSteps hk).mpr (by omega)).ne'
    rw [show m + (d + 1) = m + d + 1 by omega, Finset.prod_Ico_succ_top (by omega), ih (by omega)]
    field_simp [hne₁, hne₂]

/-- Telescoping product from `0` to `j - 1`: `∏ i ∈ range j, (a^(i) / a^(i+1)) = k / a^(j)`. -/
theorem prod_div_euclidSeq_range {k a₀ j : ℕ} (hk : 0 < k)
    (hjr : j ≤ Computability.euclidSteps k a₀) :
    (∏ i ∈ Finset.range j,
      (euclidSeq k a₀ i : ℚ) / (euclidSeq k a₀ (i + 1) : ℚ)) =
      (k : ℚ) / (euclidSeq k a₀ j : ℚ) := by
  rw [show Finset.range j = Finset.Ico 0 j by ext x; simp,
    prod_div_euclidSeq_Ico hk (Nat.zero_le j) hjr, euclidSeq_zero]

/-- Exact rational-sum identity: for `0 < k` and `Nat.Coprime a₀ k`,
`(euclidLiftSol k a₀ b₀ : ℚ) = euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀)`. -/
theorem cast_euclidLiftSol_eq_euclidRatSum {k a₀ : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    (euclidLiftSol k a₀ b₀ : ℚ) =
      euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀) := by
  induction a₀ using Nat.strong_induction_on generalizing k b₀ with
  | ind a₀ ih =>
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rcases Nat.eq_zero_or_pos a₀ with rfl | ha₀
    · simp [Computability.euclidSteps_zero]
    · have ha₀_ne : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha₀.ne'
      rcases eq_or_ne (k % a₀) 0 with hm | hm
      · have hdvd : a₀ ∣ Nat.gcd a₀ k := Nat.dvd_gcd (dvd_refl a₀) (Nat.dvd_of_mod_eq_zero hm)
        obtain rfl : a₀ = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ hdvd)
        rw [euclidLiftSol_of_mod_eq_zero Nat.one_pos hm b₀,
          euclidSteps_eq_one_of_mod_eq_zero Nat.one_pos hm, euclidRatSum_one]
        push_cast; field_simp [hk_ne]
      · set a₁ := k % a₀; set b₁ := (a₀ : ℤ) - b₀ % (a₀ : ℤ)
        set r₁ := Computability.euclidSteps a₀ a₁
        have hexact : (a₀ : ℚ) * (euclidLiftSol k a₀ b₀ : ℚ) =
            (k : ℚ) * (euclidLiftSol a₀ a₁ b₁ : ℚ) + (b₀ : ℚ) := by
          exact_mod_cast mul_euclidLiftSol_eq ha₀ hcop hm b₀
        have ih_eq := ih a₁ (Nat.mod_lt k ha₀) ha₀ (coprime_mod_left hcop) b₁
        have hr_eq : Computability.euclidSteps k a₀ = r₁ + 1 := by
          rw [Computability.euclidSteps_of_pos k ha₀, Nat.add_comm 1]
        have hsum :
            ∑ j ∈ Finset.range r₁, (euclidRhsSeq k a₀ b₀ (j + 2) : ℚ) /
                ((euclidSeq k a₀ (j + 1) : ℚ) * (euclidSeq k a₀ (j + 2) : ℚ)) =
              ∑ j ∈ Finset.range r₁, (euclidRhsSeq a₀ a₁ b₁ (j + 1) : ℚ) /
                ((euclidSeq a₀ a₁ j : ℚ) * (euclidSeq a₀ a₁ (j + 1) : ℚ)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [euclidRhsSeq_add_two_eq_succ k ha₀ b₀ j, euclidSeq_shift k ha₀ j,
              euclidSeq_shift k ha₀ (j + 1)]
        rw [hr_eq, euclidRatSum_def, Finset.sum_range_succ', hsum]
        simp only [zero_add, euclidRhsSeq_one, euclidSeq_zero, euclidSeq_one]
        have hrat :
            (k : ℚ) * ((∑ j ∈ Finset.range r₁, (euclidRhsSeq a₀ a₁ b₁ (j + 1) : ℚ) /
                ((euclidSeq a₀ a₁ j : ℚ) * (euclidSeq a₀ a₁ (j + 1) : ℚ))) +
                (b₀ : ℚ) / ((k : ℚ) * (a₀ : ℚ))) =
              ((k : ℚ) * euclidRatSum a₀ a₁ b₁ r₁ + (b₀ : ℚ)) / (a₀ : ℚ) := by
          rw [euclidRatSum_def]; field_simp [hk_ne, ha₀_ne]
        rw [hrat, ← ih_eq, ← hexact, mul_div_cancel_left₀ _ ha₀_ne]

/-- Stage-`ℓ` back-substitution product-sum identity for `0 < k`, `Nat.Coprime a₀ k`, and
`1 ≤ ℓ ≤ Computability.euclidSteps k a₀`. -/
theorem cast_euclidStepSol_eq_sum_div_mul_prod {k a₀ ℓ : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime a₀ k) (hℓ1 : 1 ≤ ℓ) (hℓr : ℓ ≤ Computability.euclidSteps k a₀)
    (b₀ : ℤ) :
    (euclidStepSol k a₀ b₀ ℓ : ℚ) =
      ∑ j ∈ Finset.Ico (ℓ - 1) (Computability.euclidSteps k a₀),
        ((euclidRhsSeq k a₀ b₀ (j + 1) : ℚ) / (euclidSeq k a₀ (j + 1) : ℚ)) *
          ∏ i ∈ Finset.Ico (ℓ - 1) j,
            (euclidSeq k a₀ i : ℚ) / (euclidSeq k a₀ (i + 1) : ℚ) := by
  set m := ℓ - 1
  have hm_lt : m < Computability.euclidSteps k a₀ := by omega
  have hk_m : 0 < euclidSeq k a₀ m := (euclidSeq_pos_iff_le_euclidSteps hk).mpr hm_lt.le
  have hcop_m : Nat.Coprime (euclidSeq k a₀ (m + 1)) (euclidSeq k a₀ m) := by
    rw [Nat.Coprime, Nat.gcd_comm, gcd_euclidSeq_succ hm_lt.le, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  rw [show ℓ = m + 1 by omega, euclidStepSol_def]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, show m + 1 - 1 = m by omega]
  rw [cast_euclidLiftSol_eq_euclidRatSum hk_m hcop_m, euclidSteps_shift hm_lt.le,
    euclidRatSum_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ ↦ j - m)
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
    (fun s hs ↦ ⟨m + s, Finset.mem_Ico.mpr
      ⟨by omega, by rw [Finset.mem_range] at hs; omega⟩, by omega⟩)
    (fun j hj ↦ ?_)
  rw [Finset.mem_Ico] at hj
  rw [prod_div_euclidSeq_Ico hk hj.1 hj.2.le, euclidSeq_shift_add hm_lt.le (j - m),
    euclidSeq_shift_add hm_lt.le (j - m + 1), euclidRhsSeq_shift_add hm_lt b₀ (j - m),
    show m + (j - m) = j by omega, show m + (j - m + 1) = j + 1 by omega]
  ring

/-- Integrality of the scaled rational Euclidean sum for `0 < k` and `Nat.Coprime a₀ k`. -/
theorem exists_intCast_eq_euclidRatSum {k a₀ : ℕ} (hk : 0 < k) (hcop : Nat.Coprime a₀ k)
    (b₀ : ℤ) :
    ∃ m : ℤ, (m : ℚ) = euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀) :=
  ⟨euclidLiftSol k a₀ b₀, cast_euclidLiftSol_eq_euclidRatSum hk hcop b₀⟩

/-- Minimal nonnegative solution in `[0, k)` computed by reducing `Nat.euclidLiftSol` modulo `k`. -/
@[expose] def euclidMinSol (k a₀ : ℕ) (b₀ : ℤ) : ℤ := euclidLiftSol k a₀ b₀ % (k : ℤ)

theorem euclidMinSol_def (k a₀ : ℕ) (b₀ : ℤ) :
    euclidMinSol k a₀ b₀ = euclidLiftSol k a₀ b₀ % (k : ℤ) := rfl

theorem euclidMinSol_nonneg {k a₀ : ℕ} (hk : 0 < k) (b₀ : ℤ) : 0 ≤ euclidMinSol k a₀ b₀ :=
  Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hk.ne')

theorem euclidMinSol_lt {k a₀ : ℕ} (hk : 0 < k) (b₀ : ℤ) : euclidMinSol k a₀ b₀ < k :=
  Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hk)

/-- Congruence verification: whenever `Nat.Coprime a₀ k`, `a₀ * euclidMinSol k a₀ b₀ ≡ b₀ [ZMOD k]`.
-/
theorem mul_euclidMinSol_modEq {k a₀ : ℕ} (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    (a₀ : ℤ) * euclidMinSol k a₀ b₀ ≡ b₀ [ZMOD (k : ℤ)] :=
  ((Int.mod_modEq _ (k : ℤ)).mul_left (a₀ : ℤ)).trans (mul_euclidLiftSol_modEq hcop b₀)

/-- Bridge to `Int.minLinearCongruenceSol`: for `0 < k` and `Nat.Coprime a₀ k`,
`euclidMinSol k a₀ b₀ = Int.minLinearCongruenceSol (k : ℤ) (a₀ : ℤ) 0 b₀`. -/
theorem euclidMinSol_eq_minLinearCongruenceSol {k a₀ : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    euclidMinSol k a₀ b₀ = Int.minLinearCongruenceSol (k : ℤ) (a₀ : ℤ) 0 b₀ := by
  have hgcd : Int.gcd (a₀ : ℤ) (k : ℤ) = 1 := by simpa using hcop.gcd_eq_one
  have hmod : ((a₀ : ℤ) * euclidLiftSol k a₀ b₀ + 0) % (k : ℤ) = b₀ % (k : ℤ) := by
    rw [add_zero]; exact mul_euclidLiftSol_modEq hcop b₀
  exact Int.emod_eq_minLinearCongruenceSol_of_gcd_eq_one (Nat.cast_pos.mpr hk) hgcd hmod

/-- Rational closed-form formula: `(Int.minLinearCongruenceSol k a₀ 0 b₀ : ℚ) = S - k * ⌊S / k⌋`.
-/
theorem cast_minLinearCongruenceSol_eq_euclidRatSum_sub_floor {k a₀ : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    (Int.minLinearCongruenceSol (k : ℤ) (a₀ : ℤ) 0 b₀ : ℚ) =
      euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀) -
        (k : ℚ) * (⌊euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀) / (k : ℚ)⌋ : ℚ) := by
  rw [← euclidMinSol_eq_minLinearCongruenceSol hk hcop b₀, euclidMinSol_def,
    ← Int.sub_mul_floor_ratCast_div_eq_emod (Nat.cast_pos.mpr hk),
    ← cast_euclidLiftSol_eq_euclidRatSum hk hcop b₀]
  push_cast; rfl

/-- Integer closed-form formula: `Int.minLinearCongruenceSol k a₀ 0 b₀ = ⌊S⌋ - k * ⌊S / k⌋`. -/
theorem minLinearCongruenceSol_eq_floor_euclidRatSum_sub {k a₀ : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime a₀ k) (b₀ : ℤ) :
    Int.minLinearCongruenceSol (k : ℤ) (a₀ : ℤ) 0 b₀ =
      ⌊euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀)⌋ -
        (k : ℤ) * ⌊euclidRatSum k a₀ b₀ (Computability.euclidSteps k a₀) / (k : ℚ)⌋ := by
  have hcast := cast_minLinearCongruenceSol_eq_euclidRatSum_sub_floor hk hcop b₀
  rw [← cast_euclidLiftSol_eq_euclidRatSum hk hcop b₀] at hcast ⊢
  rw [Int.floor_intCast]; exact_mod_cast hcast

end RationalSum

section Witnesses

/-! ### Concrete Examples, Non-Vacuity, and Sharpness Witnesses -/

/-- Exact remainder values for `(13, 5)`: `[13, 5, 3, 2, 1, 0]`. -/
theorem euclidSeq_thirteen_five_values :
    [0, 1, 2, 3, 4, 5].map (euclidSeq 13 5) = [13, 5, 3, 2, 1, 0] := by decide

/-- Exact quotient values for `(13, 5)`: `[2, 1, 1, 2]`. -/
theorem euclidQuot_thirteen_five_values :
    [0, 1, 2, 3].map (euclidQuot 13 5) = [2, 1, 1, 2] := by decide

/-- Exact step count `Computability.euclidSteps 13 5 = 4`. -/
theorem euclidSteps_thirteen_five : Computability.euclidSteps 13 5 = 4 := by
  rw [Computability.euclidSteps_of_pos 13 (by omega), show 13 % 5 = 3 from rfl,
    Computability.euclidSteps_of_pos 5 (by omega), show 5 % 3 = 2 from rfl,
    Computability.euclidSteps_of_pos 3 (by omega), show 3 % 2 = 1 from rfl,
    Computability.euclidSteps_of_pos 2 (by omega), show 2 % 1 = 0 from rfl,
    Computability.euclidSteps_zero]

/-- Concrete positive witness: `Nat.IsEuclidTerminatingAt 13 5 4`. -/
theorem isEuclidTerminatingAt_thirteen_five_four : IsEuclidTerminatingAt 13 5 4 := by
  rw [isEuclidTerminatingAt_iff (by omega), euclidSteps_thirteen_five]

/-- Concrete negative witness: `¬ Nat.IsEuclidTerminatingAt 13 5 3`. -/
theorem not_isEuclidTerminatingAt_thirteen_five_three : ¬ IsEuclidTerminatingAt 13 5 3 := by
  rw [isEuclidTerminatingAt_iff (by omega), euclidSteps_thirteen_five]; omega

/-- Non-vacuity witness for `Nat.IsEuclidTerminatingAt` on a nontrivial pair `2 ≤ a₀ < k`. -/
theorem exists_isEuclidTerminatingAt :
    ∃ k a₀ r : ℕ, 2 ≤ a₀ ∧ a₀ < k ∧ IsEuclidTerminatingAt k a₀ r :=
  ⟨13, 5, 4, by omega, by omega, isEuclidTerminatingAt_thirteen_five_four⟩

/-- Non-tautology witness for `Nat.IsEuclidTerminatingAt` on a nontrivial pair `2 ≤ a₀ < k`. -/
theorem exists_not_isEuclidTerminatingAt :
    ∃ k a₀ r : ℕ, 2 ≤ a₀ ∧ a₀ < k ∧ 1 ≤ r ∧ ¬ IsEuclidTerminatingAt k a₀ r :=
  ⟨13, 5, 3, by omega, by omega, by omega, not_isEuclidTerminatingAt_thirteen_five_three⟩

/-- Sharpness of `0 < a₀` in `Nat.isEuclidTerminatingAt_iff`: for `0 < k`, `a₀ = 0` has no
positive termination index `r ≥ 1`. -/
theorem not_isEuclidTerminatingAt_zero_right {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ¬ IsEuclidTerminatingAt k 0 r := by
  rintro ⟨hr1, hgcd, _⟩
  cases r with
  | zero => omega
  | succ _ => rw [euclidSeq_zero_right, Nat.gcd_zero_right] at hgcd; omega

/-- Exact right-hand-side values `b^(1), b^(2), b^(3), b^(4)` for `(13, 5, 4)`: `[4, 1, 2, 2]`. -/
theorem euclidRhsSeq_thirteen_five_four_values :
    [1, 2, 3, 4].map (euclidRhsSeq 13 5 4) = [4, 1, 2, 2] := by decide

/-- Exact lifted integer solution `euclidLiftSol 13 5 4 = 19`. -/
theorem euclidLiftSol_thirteen_five_four : euclidLiftSol 13 5 4 = 19 := by
  rw [euclidLiftSol_of_mod_ne_zero (by omega) (by omega), show (13 % 5 : ℕ) = 3 from rfl,
    show ((5 : ℕ) : ℤ) - 4 % ((5 : ℕ) : ℤ) = 1 by norm_num,
    euclidLiftSol_of_mod_ne_zero (by omega) (by omega), show (5 % 3 : ℕ) = 2 from rfl,
    show ((3 : ℕ) : ℤ) - 1 % ((3 : ℕ) : ℤ) = 2 by norm_num,
    euclidLiftSol_of_mod_ne_zero (by omega) (by omega), show (3 % 2 : ℕ) = 1 from rfl,
    show ((2 : ℕ) : ℤ) - 2 % ((2 : ℕ) : ℤ) = 2 by norm_num,
    euclidLiftSol_of_mod_eq_zero (by omega) (by omega)]
  norm_num

/-- Exact rational sum evaluation `euclidRatSum 13 5 4 4 = 19`. -/
theorem euclidRatSum_thirteen_five_four : euclidRatSum 13 5 4 4 = 19 := by
  have h := cast_euclidLiftSol_eq_euclidRatSum (k := 13) (a₀ := 5) (by omega) (by decide) 4
  rw [euclidSteps_thirteen_five, euclidLiftSol_thirteen_five_four] at h
  simpa using h.symm

/-- Exact minimal solution `euclidMinSol 13 5 4 = 6`, solving `5 * 6 ≡ 4 [ZMOD 13]`. -/
theorem euclidMinSol_thirteen_five_four : euclidMinSol 13 5 4 = 6 := by
  rw [euclidMinSol_def, euclidLiftSol_thirteen_five_four]; norm_num

/-- Sharpness of `a₀ ≤ k` in `Nat.two_mul_euclidSeq_add_two_lt`. -/
theorem not_two_mul_euclidSeq_five_thirteen_lt :
    ¬ (2 * euclidSeq 5 13 2 < euclidSeq 5 13 0) := by decide

/-- Sharpness of `0 < k` in `Nat.cast_euclidLiftSol_eq_euclidRatSum`. -/
theorem euclidLiftSol_zero_ne_euclidRatSum :
    (euclidLiftSol 0 1 1 : ℚ) ≠ euclidRatSum 0 1 1 (Computability.euclidSteps 0 1) := by
  rw [euclidLiftSol_of_mod_eq_zero Nat.one_pos (Nat.zero_mod 1), euclidRatSum_def]; norm_num

end Witnesses

end Nat
