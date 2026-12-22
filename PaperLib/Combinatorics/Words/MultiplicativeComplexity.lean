module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Maximal Subword Complexity of Sparse Multiplicative Sign Sequences

Reusable theory of positive-integer multiplicativity, prime and prime-power sign-flip sets,
maximal subword complexity $2^n$ for sparse multiplicative $\pm 1$ sequences via Chinese Remainder
and prime-power sieving, doubled-word even/odd subsequence complexity inheritance, the maximal
square divisor root $m(n)$, Bodart's odd-part square-root sign sequence, and sharpness
counterexamples.

## Main declarations

* `InfiniteWord.IsPosMultiplicative`, `InfiniteWord.negPrimeSet`,
  `InfiniteWord.negPrimePowerSet`, `InfiniteWord.IsPosMultiplicative.map_one_of_sign`,
  `InfiniteWord.IsPosMultiplicative.eq_prod_primeFactors`.
* `InfiniteWord.exists_shift_eq_of_isPosMultiplicative`,
  `InfiniteWord.oneSidedComplexity_shift_eq_two_pow`,
  `InfiniteWord.oneSidedComplexity_shift_eq_two_pow_complex`.
* `InfiniteWord.oneSidedComplexity_odd_eq_two_pow_of_maximal`,
  `InfiniteWord.oneSidedComplexity_odd_zmodTwo_eq_two_pow_of_sign`.
* `Nat.maxSquareDivisorRoot`, `InfiniteWord.oddPartMaxSquareRootSign`,
  `InfiniteWord.oneSidedComplexity_oddPartMaxSquareRootSign`,
  `InfiniteWord.oneSidedComplexity_odd_maxSquareDivisorRoot_modTwo`.
* `InfiniteWord.constOne`, `InfiniteWord.oddPartModFourSign`,
  `InfiniteWord.oneSidedComplexity_constOne_lt_two_pow`,
  `InfiniteWord.oneSidedComplexity_oddPartModFourSign_lt_two_pow`.

## References

* Corentin Bodart, *A virtually nilpotent group whose Green series is not D-finite*,
  arXiv:2409.13395 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Maximal Square Divisor Root on Natural Numbers -/

namespace Nat

/-- Maximal square divisor root `m(n) = ∏ p, p ^ (v_p(n) / 2)` for `n ≥ 1`, with `m(0) = 0`. -/
def maxSquareDivisorRoot (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.factorization.prod fun p e ↦ p ^ (e / 2)

theorem maxSquareDivisorRoot_def (n : ℕ) :
    maxSquareDivisorRoot n = if n = 0 then 0 else n.factorization.prod fun p e ↦ p ^ (e / 2) :=
  rfl

/-- `maxSquareDivisorRoot 0 = 0`. -/
@[simp, grind =] theorem maxSquareDivisorRoot_zero : maxSquareDivisorRoot 0 = 0 := rfl

/-- `maxSquareDivisorRoot 1 = 1`. -/
@[simp, grind =] theorem maxSquareDivisorRoot_one : maxSquareDivisorRoot 1 = 1 := by
  simp [maxSquareDivisorRoot]

/-- `maxSquareDivisorRoot n > 0` whenever `n > 0`. -/
theorem maxSquareDivisorRoot_pos {n : ℕ} (hn : 0 < n) : 0 < maxSquareDivisorRoot n := by
  rw [maxSquareDivisorRoot, ite_eq_right hn.ne', Finsupp.prod]
  exact Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)).pos _

/-- `maxSquareDivisorRoot n ≠ 0` whenever `n ≠ 0`. -/
theorem maxSquareDivisorRoot_ne_zero {n : ℕ} (hn : n ≠ 0) : maxSquareDivisorRoot n ≠ 0 :=
  (maxSquareDivisorRoot_pos (Nat.pos_of_ne_zero hn)).ne'

private lemma factorization_maxSquareDivisorRoot {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    (maxSquareDivisorRoot n).factorization q = n.factorization q / 2 := by
  rw [maxSquareDivisorRoot, ite_eq_right hn, Finsupp.prod]
  have hfnz : ∀ p ∈ n.factorization.support, p ^ (n.factorization p / 2) ≠ 0 := fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)).ne_zero
  rw [Nat.factorization_prod_apply hfnz]
  by_cases hq : q ∈ n.factorization.support
  · rw [Finset.sum_eq_single q]
    · have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hq)
      simp [hqp.factorization_pow]
    · intro p hp hpq
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
      simp [hpp.factorization_pow, hpq]
    · intro hq'; exact absurd hq hq'
  · rw [Finset.sum_eq_zero]
    · simp [Finsupp.notMem_support_iff.mp hq]
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
      have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
      simp [hpp.factorization_pow, hpq]

/-- `(maxSquareDivisorRoot n) ^ 2` divides `n` for every `n : ℕ`. -/
theorem maxSquareDivisorRoot_sq_dvd (n : ℕ) : maxSquareDivisorRoot n ^ 2 ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (maxSquareDivisorRoot_ne_zero hn)) hn]
    intro q
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      factorization_maxSquareDivisorRoot hn q]
    exact Nat.mul_div_le (n.factorization q) 2

/-- For `n > 0`, `d ∣ maxSquareDivisorRoot n` if and only if `d ^ 2 ∣ n`. -/
theorem dvd_maxSquareDivisorRoot_iff_sq_dvd {n d : ℕ} (hn : 0 < n) :
    d ∣ maxSquareDivisorRoot n ↔ d ^ 2 ∣ n := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [(maxSquareDivisorRoot_pos hn).ne', hn.ne']
  · rw [← Nat.factorization_le_iff_dvd hd (maxSquareDivisorRoot_ne_zero hn.ne'),
      ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn.ne']
    refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
    · have hq := h q
      rw [factorization_maxSquareDivisorRoot hn.ne' q] at hq
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      omega
    · have hq := h q
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hq
      rw [factorization_maxSquareDivisorRoot hn.ne' q]
      omega

/-- At a prime power `p ^ e`, `maxSquareDivisorRoot (p ^ e) = p ^ (e / 2)`. -/
theorem maxSquareDivisorRoot_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    maxSquareDivisorRoot (p ^ e) = p ^ (e / 2) := by
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  rw [maxSquareDivisorRoot, ite_eq_right hne, hp.factorization_pow,
    Finsupp.prod_single_index (by simp)]

/-- Multiplicativity of `maxSquareDivisorRoot` on coprime natural numbers. -/
theorem maxSquareDivisorRoot_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    maxSquareDivisorRoot (a * b) = maxSquareDivisorRoot a * maxSquareDivisorRoot b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  apply Nat.eq_of_factorization_eq (maxSquareDivisorRoot_ne_zero (mul_ne_zero ha hb))
    (mul_ne_zero (maxSquareDivisorRoot_ne_zero ha) (maxSquareDivisorRoot_ne_zero hb))
  intro q
  rw [Nat.factorization_mul (maxSquareDivisorRoot_ne_zero ha) (maxSquareDivisorRoot_ne_zero hb),
    add_apply, factorization_maxSquareDivisorRoot (mul_ne_zero ha hb) q,
    factorization_maxSquareDivisorRoot ha q, factorization_maxSquareDivisorRoot hb q,
    Nat.factorization_mul ha hb, add_apply]
  by_cases hqa : a.factorization q = 0
  · simp [hqa]
  · have hqp : q.Prime := by
      by_contra hnp; exact hqa (Nat.factorization_eq_zero_of_not_prime a hnp)
    have hq_dvd_a : q ∣ a := by
      by_contra hnd; exact hqa (Nat.factorization_eq_zero_of_not_dvd hnd)
    have hq_ndvd_b : ¬ q ∣ b := fun hqb ↦
      hqp.not_dvd_one (h ▸ Nat.dvd_gcd hq_dvd_a hqb)
    simp [Nat.factorization_eq_zero_of_not_dvd hq_ndvd_b]

/-- `maxSquareDivisorRoot n` is odd whenever `n` is odd. -/
theorem odd_maxSquareDivisorRoot_of_odd {n : ℕ} (hn : Odd n) : Odd (maxSquareDivisorRoot n) := by
  refine hn.of_dvd_nat (dvd_trans ?_ (maxSquareDivisorRoot_sq_dvd n))
  exact ⟨maxSquareDivisorRoot n, sq (maxSquareDivisorRoot n)⟩

/-- Doubling an odd natural number preserves `maxSquareDivisorRoot`. -/
theorem maxSquareDivisorRoot_two_mul_of_odd {n : ℕ} (hn : Odd n) :
    maxSquareDivisorRoot (2 * n) = maxSquareDivisorRoot n := by
  have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h2 ↦ by rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hn; exact hn h2)
  have hm2 : maxSquareDivisorRoot 2 = 1 := by
    simpa using maxSquareDivisorRoot_prime_pow Nat.prime_two 1
  rw [maxSquareDivisorRoot_mul_of_coprime hcop, hm2, one_mul]

end Nat

namespace InfiniteWord

/-! ### 2. Positive-Integer Multiplicativity and Sign Prime-Power Sets -/

section PosMultiplicative

/-- Positive-integer multiplicativity: `f (m * n) = f m * f n` for coprime `m, n > 0`. -/
def IsPosMultiplicative {M : Type*} [Monoid M] (f : ℕ → M) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n

theorem isPosMultiplicative_def {M : Type*} [Monoid M] (f : ℕ → M) :
    IsPosMultiplicative f =
      ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n := rfl

@[simp, grind =] theorem isPosMultiplicative_iff {M : Type*} [Monoid M] {f : ℕ → M} :
    IsPosMultiplicative f ↔
      ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n := Iff.rfl

/-- For a positive-integer multiplicative `ℤ`-valued function with `f 1 ∈ {1, -1}`, `f 1 = 1`. -/
theorem IsPosMultiplicative.map_one_of_sign {f : ℕ → ℤ} (hf : IsPosMultiplicative f)
    (h1 : f 1 = 1 ∨ f 1 = -1) : f 1 = 1 := by
  have hm := hf 1 1 Nat.zero_lt_one Nat.zero_lt_one (Nat.coprime_one_left 1)
  rcases h1 with h | h <;> rw [mul_one, h] at hm <;> omega

private lemma map_prod_of_pairwise_coprime {M ι : Type*} [CommMonoid M] {f : ℕ → M}
    (hf : IsPosMultiplicative f) (hf1 : f 1 = 1) (s : Finset ι) (g : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < g i)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (g i) (g j)) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hf1
  | @insert a s ha ih =>
    have hpos_a : 0 < g a := hpos a (Finset.mem_insert_self a s)
    have hpos_s : ∀ i ∈ s, 0 < g i := fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi)
    have hcop_s : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (g i) (g j) :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hprod_pos : 0 < ∏ i ∈ s, g i := Finset.prod_pos hpos_s
    have hcop_a : Nat.Coprime (g a) (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      hf (g a) (∏ i ∈ s, g i) hpos_a hprod_pos hcop_a, ih hpos_s hcop_s]

/-- Canonical prime-power product formula for a `ℤ`-valued positive-integer multiplicative function
satisfying `f 1 = 1 ∨ f 1 = -1`. -/
theorem IsPosMultiplicative.eq_prod_primeFactors {f : ℕ → ℤ} (hf : IsPosMultiplicative f)
    (h1 : f 1 = 1 ∨ f 1 = -1) {n : ℕ} (hn : 0 < n) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  have hf1 : f 1 = 1 := hf.map_one_of_sign h1
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  conv_lhs => rw [← hprod]
  refine map_prod_of_pairwise_coprime hf hf1 n.primeFactors (fun p ↦ p ^ n.factorization p)
    (fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) ?_
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).2 hpq).pow _ _

/-- Primes `p` admitting an exponent `m ≥ 1` with `f (p ^ m) = -1`. -/
def negPrimeSet (f : ℕ → ℤ) : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ ∃ m : ℕ, 1 ≤ m ∧ f (p ^ m) = -1}

theorem negPrimeSet_def (f : ℕ → ℤ) :
    negPrimeSet f = {p : ℕ | Nat.Prime p ∧ ∃ m : ℕ, 1 ≤ m ∧ f (p ^ m) = -1} := rfl

@[simp, grind =] theorem mem_negPrimeSet_iff {f : ℕ → ℤ} {p : ℕ} :
    p ∈ negPrimeSet f ↔ Nat.Prime p ∧ ∃ m : ℕ, 1 ≤ m ∧ f (p ^ m) = -1 := Iff.rfl

/-- Prime powers `q` at which `f q = -1`. -/
def negPrimePowerSet (f : ℕ → ℤ) : Set ℕ :=
  {q : ℕ | IsPrimePow q ∧ f q = -1}

theorem negPrimePowerSet_def (f : ℕ → ℤ) :
    negPrimePowerSet f = {q : ℕ | IsPrimePow q ∧ f q = -1} := rfl

@[simp, grind =] theorem mem_negPrimePowerSet_iff {f : ℕ → ℤ} {q : ℕ} :
    q ∈ negPrimePowerSet f ↔ IsPrimePow q ∧ f q = -1 := Iff.rfl

end PosMultiplicative

/-! ### 3. Doubled-Word Even and Odd Subsequence Complexity -/

section DoubledSubsequence

private lemma ofFn_injective {α : Type*} (m : ℕ) :
    Function.Injective (List.ofFn : (Fin m → α) → List α) := fun _ _ h ↦
  funext fun k ↦ by
    have hk := congrArg (·[k.val]?) h
    simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] at hk
    exact hk

private lemma ncard_range_ofFn {α : Type*} [Fintype α] (m : ℕ) :
    (Set.range (List.ofFn : (Fin m → α) → List α)).ncard = Fintype.card α ^ m := by
  rw [← Set.image_univ, (ofFn_injective m).injOn.ncard_image, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

private lemma language_eq_range_ofFn_of_complexity_eq_pow {α : Type*} [Fintype α] {w : ℕ → α}
    {m : ℕ} (hm : oneSidedComplexity w m = Fintype.card α ^ m) :
    oneSidedLanguageOfLength w m = Set.range (List.ofFn : (Fin m → α) → List α) := by
  have hsub : oneSidedLanguageOfLength w m ⊆ Set.range (List.ofFn : (Fin m → α) → List α) :=
    fun _ ⟨i, hi⟩ ↦ ⟨fun k : Fin m ↦ w (i + k), hi⟩
  exact Set.eq_of_subset_of_ncard_le hsub
    (by rw [ncard_range_ofFn, ← oneSidedComplexity_def, hm]) (Set.finite_range _)

private lemma complexity_eq_card_pow_of_forall_exists_slice {α : Type*} [Fintype α] {w : ℕ → α}
    {n : ℕ} (h : ∀ u : Fin n → α, ∃ j : ℕ, ∀ k : Fin n, w (j + k) = u k) :
    oneSidedComplexity w n = Fintype.card α ^ n := by
  apply le_antisymm (oneSidedComplexity_le_card_pow w n)
  have hsub : Set.range (List.ofFn : (Fin n → α) → List α) ⊆ oneSidedLanguageOfLength w n := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨j, hj⟩ := h u
    exact ⟨j, by simp only [infSlice_def, hj]⟩
  calc Fintype.card α ^ n
      = (Set.range (List.ofFn : (Fin n → α) → List α)).ncard := (ncard_range_ofFn n).symm
    _ ≤ oneSidedComplexity w n := Set.ncard_le_ncard hsub (oneSidedLanguageOfLength_finite w n)

/-- If a word `w` over a two-letter alphabet `α` has maximal subword complexity `2 ^ m` for all `m`,
then both its even-indexed subsequence `j ↦ w (2 * j)` and its odd-indexed subsequence
`j ↦ w (2 * j + 1)` have maximal subword complexity `2 ^ n` for all `n`. -/
theorem oneSidedComplexity_odd_eq_two_pow_of_maximal {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 2) {w : ℕ → α}
    (hw : ∀ m : ℕ, oneSidedComplexity w m = 2 ^ m) (n : ℕ) :
    oneSidedComplexity (fun j ↦ w (2 * j)) n = 2 ^ n ∧
      oneSidedComplexity (fun j ↦ w (2 * j + 1)) n = 2 ^ n := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c₀⟩ := hne
  have hlang : ∀ m : ℕ,
      oneSidedLanguageOfLength w m = Set.range (List.ofFn : (Fin m → α) → List α) :=
    fun m ↦ language_eq_range_ofFn_of_complexity_eq_pow (by rw [hcard, hw m])
  constructor
  · rw [show 2 ^ n = Fintype.card α ^ n by rw [hcard]]
    refine complexity_eq_card_pow_of_forall_exists_slice fun u ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun k ↦ Fin.elim0 k⟩
    · let z : Fin (2 * n + 1) → α := fun t ↦
        if _ : t.val = 0 then c₀ else u ⟨(t.val - 1) / 2, by omega⟩
      have hz : List.ofFn z ∈ oneSidedLanguageOfLength w (2 * n + 1) := by
        rw [hlang (2 * n + 1)]; exact ⟨z, rfl⟩
      obtain ⟨i, hi⟩ := hz
      have hget : ∀ t : Fin (2 * n + 1), w (i + t.val) = z t := fun t ↦ by
        have hk := congrArg (·[t.val]?) hi
        simp only [infSlice_def, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
          Option.some.injEq] at hk
        exact hk
      refine ⟨i / 2 + 1, fun k ↦ ?_⟩
      rcases Nat.even_or_odd' i with ⟨b, rfl | rfl⟩
      · have hidx : 2 * ((2 * b) / 2 + 1 + k.val) = 2 * b + (2 * k.val + 2) := by omega
        rw [hidx, hget ⟨2 * k.val + 2, by omega⟩]
        dsimp only [z]
        rw [dite_eq_right (by omega)]
        exact congrArg u (Fin.ext (by dsimp only; omega))
      · have hidx : 2 * ((2 * b + 1) / 2 + 1 + k.val) = (2 * b + 1) + (2 * k.val + 1) := by omega
        rw [hidx, hget ⟨2 * k.val + 1, by omega⟩]
        dsimp only [z]
        rw [dite_eq_right (by omega)]
        exact congrArg u (Fin.ext (by dsimp only; omega))
  · rw [show 2 ^ n = Fintype.card α ^ n by rw [hcard]]
    refine complexity_eq_card_pow_of_forall_exists_slice fun u ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun k ↦ Fin.elim0 k⟩
    · let v : Fin (2 * n) → α := fun r ↦ u ⟨r.val / 2, by omega⟩
      have hv : List.ofFn v ∈ oneSidedLanguageOfLength w (2 * n) := by
        rw [hlang (2 * n)]; exact ⟨v, rfl⟩
      obtain ⟨j, hj⟩ := hv
      have hget : ∀ r : Fin (2 * n), w (j + r.val) = v r := fun r ↦ by
        have hk := congrArg (·[r.val]?) hj
        simp only [infSlice_def, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
          Option.some.injEq] at hk
        exact hk
      refine ⟨j / 2, fun k ↦ ?_⟩
      rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
      · have hidx : 2 * ((2 * a) / 2 + k.val) + 1 = 2 * a + (2 * k.val + 1) := by omega
        rw [hidx, hget ⟨2 * k.val + 1, by omega⟩]
        exact congrArg u (Fin.ext (by dsimp only; omega))
      · have hidx : 2 * ((2 * a + 1) / 2 + k.val) + 1 = (2 * a + 1) + 2 * k.val := by omega
        rw [hidx, hget ⟨2 * k.val, by omega⟩]
        exact congrArg u (Fin.ext (by dsimp only; omega))

private lemma oneSidedComplexity_comp_injOn {α β : Type*} {w : ℕ → α} {s : Set α}
    (hw : ∀ k : ℕ, w k ∈ s) {g : α → β} (hg : s.InjOn g) (n : ℕ) :
    oneSidedComplexity (fun k ↦ g (w k)) n = oneSidedComplexity w n := by
  have himg : List.map g '' oneSidedLanguageOfLength w n =
      oneSidedLanguageOfLength (fun k ↦ g (w k)) n := by
    ext u
    simp only [Set.mem_image, mem_oneSidedLanguageOfLength_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [infSlice_def, infSlice_def, List.map_ofFn]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨infSlice w i n, ⟨i, rfl⟩, by rw [infSlice_def, infSlice_def, List.map_ofFn]; rfl⟩
  have hinj : (oneSidedLanguageOfLength w n).InjOn (List.map g) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hmap
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    rw [length_infSlice] at hk
    have hgk := congrArg (·[k]?) hmap
    simp only [infSlice_def, List.map_ofFn, Function.comp_def, List.getElem?_ofFn, hk,
      ↓reduceDIte, Option.some.injEq] at hgk
    simp only [getElem_infSlice]
    exact hg (hw (i + k)) (hw (j + k)) hgk
  rw [oneSidedComplexity_def, oneSidedComplexity_def, ← himg, hinj.ncard_image]

/-- Projecting a `{1, -1}`-valued sequence of maximal subword complexity `2 ^ m` to `ZMod 2` via
`1 ↦ 0, -1 ↦ 1` yields maximal subword complexity `2 ^ n` along odd positive integers `2 * j + 1`.
-/
theorem oneSidedComplexity_odd_zmodTwo_eq_two_pow_of_sign {f : ℕ → ℤ}
    (hval : ∀ k : ℕ, 0 < k → f k = 1 ∨ f k = -1)
    (hw : ∀ m : ℕ, oneSidedComplexity (fun k ↦ f (k + 1)) m = 2 ^ m) (n : ℕ) :
    oneSidedComplexity (fun j ↦ if f (2 * j + 1) = 1 then (0 : ZMod 2) else 1) n = 2 ^ n := by
  let π : ℤ → ZMod 2 := fun z ↦ if z = 1 then 0 else 1
  have hπ_inj : ({1, -1} : Set ℤ).InjOn π := by
    rintro x (rfl | rfl) y (rfl | rfl) hxy <;> simp [π] at hxy ⊢
  have hwπ : ∀ m : ℕ, oneSidedComplexity (fun k ↦ π (f (k + 1))) m = 2 ^ m := fun m ↦ by
    rw [oneSidedComplexity_comp_injOn (s := {1, -1}) (fun k ↦ hval (k + 1) (by omega)) hπ_inj m,
      hw m]
  have heven := (oneSidedComplexity_odd_eq_two_pow_of_maximal (α := ZMod 2)
    (by simp) hwπ n).1
  simpa only [π] using heven

end DoubledSubsequence

/-! ### 4. Maximal Subword Complexity for Sparse Sign-Multiplicative Functions -/

section SparseMultiplicative

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x ∧ a x ≤ 1) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 - a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hb0 : 0 ≤ a b := (ha b (Finset.mem_insert_self b s)).1
    have hb1 : 0 ≤ 1 - a b := sub_nonneg.mpr (ha b (Finset.mem_insert_self b s)).2
    have hs : ∀ x ∈ s, 0 ≤ a x ∧ a x ≤ 1 := fun x hx ↦ ha x (Finset.mem_insert_of_mem hx)
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, a x := Finset.sum_nonneg fun x hx ↦ (hs x hx).1
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    calc 1 - (a b + ∑ x ∈ s, a x)
        ≤ 1 - (a b + ∑ x ∈ s, a x) + a b * ∑ x ∈ s, a x :=
          le_add_of_nonneg_right (mul_nonneg hb0 hsum_nonneg)
      _ = (1 - a b) * (1 - ∑ x ∈ s, a x) := by ring
      _ ≤ (1 - a b) * ∏ x ∈ s, (1 - a x) := mul_le_mul_of_nonneg_left (ih hs) hb1

private lemma exists_finset_vanishing_of_summable {α : Type*} {g : α → ℝ} (hg : Summable g)
    (hnonneg : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset α, ∀ t : Finset α, Disjoint t s → ∑ x ∈ t, g x < ε := by
  obtain ⟨s, hs⟩ := hg.vanishing (Metric.ball_mem_nhds 0 hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have hmem := hs t hts
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg
    (Finset.sum_nonneg fun x _ ↦ hnonneg x)] at hmem
  exact hmem

private lemma card_filter_range_avoid_mod_eq_prod {F : Finset ℕ} (b : ℕ → ℕ)
    (hb : ∀ q ∈ F, 0 < b q) (hcop : (F : Set ℕ).Pairwise fun q₁ q₂ ↦ Nat.Coprime (b q₁) (b q₂))
    {n M R : ℕ} (hbn : ∀ q ∈ F, n < b q) (hMcop : ∀ q ∈ F, Nat.Coprime M (b q)) :
    ((Finset.range (∏ q ∈ F, b q)).filter
      (fun t ↦ ∀ q ∈ F, ∀ i : Fin n, ¬ (b q ∣ (t + 1) * M + R + (i.val + 1)))).card =
      ∏ q ∈ F, (b q - n) := by
  classical
  let X : ℕ := ∏ q ∈ F, b q
  have : NeZero X := ⟨(Finset.prod_pos hb).ne'⟩
  have : ∀ q : F, NeZero (b q.val) := fun q ↦ ⟨(hb q.val q.property).ne'⟩
  have hpair : Pairwise (Function.onFun Nat.Coprime fun q : F ↦ b q.val) :=
    fun q₁ q₂ hne ↦ hcop q₁.property q₂.property (Subtype.coe_ne_coe.mpr hne)
  let eCRT : ZMod X ≃+* ∀ q : F, ZMod (b q.val) :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort F b).symm).trans
      (ZMod.prodEquivPi (fun q : F ↦ b q.val) hpair)
  have heCRT_apply : ∀ (t : ℕ) (q : F), eCRT (t : ZMod X) q = (t : ZMod (b q.val)) := fun t q ↦ by
    simp only [eCRT, map_natCast]; rfl
  let uM : ∀ q : F, (ZMod (b q.val))ˣ := fun q ↦ ZMod.unitOfCoprime M (hMcop q.val q.property)
  let bad : ∀ q : F, Finset (ZMod (b q.val)) := fun q ↦ Finset.univ.image fun i : Fin n ↦
    (-(R + (i.val + 1) : ZMod (b q.val))) * (((uM q)⁻¹ : (ZMod (b q.val))ˣ) : ZMod (b q.val)) - 1
  have hcard_bad : ∀ q : F, (bad q).card = n := fun q ↦ by
    rw [Finset.card_image_of_injective, Finset.card_fin]; intro i j hij; dsimp only at hij
    have hmul := congrArg (· * (uM q : ZMod (b q.val))) (sub_left_inj.mp hij)
    simp only [mul_assoc, Units.inv_mul, mul_one] at hmul
    have h3 : ((i.val : ℕ) : ZMod (b q.val)) = ((j.val : ℕ) : ZMod (b q.val)) :=
      add_right_cancel (add_left_cancel (neg_inj.mp hmul))
    have hmod : i.val % b q.val = j.val % b q.val := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h3
    rw [Nat.mod_eq_of_lt (i.isLt.trans (hbn q.val q.property)),
      Nat.mod_eq_of_lt (j.isLt.trans (hbn q.val q.property))] at hmod
    exact Fin.ext hmod
  let good : ∀ q : F, Finset (ZMod (b q.val)) := fun q ↦ Finset.univ \ bad q
  have hdvd_iff : ∀ (t : ℕ) (q : F) (i : Fin n),
      b q.val ∣ (t + 1) * M + R + (i.val + 1) ↔ (t : ZMod (b q.val)) =
        (-(R + (i.val +
            1) : ZMod (b q.val))) * (((uM q)⁻¹ : (ZMod (b q.val))ˣ) : ZMod (b q.val)) - 1 := by
    intro t q i; rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [(ZMod.coe_unitOfCoprime M (hMcop q.val q.property)).symm]
    constructor
    · intro h0
      have h1 : ((t : ZMod (b q.val)) + 1) * (uM q : ZMod (b q.val)) =
          -(R + ((i.val : ZMod (b q.val)) + 1)) := by
        calc ((t : ZMod (b q.val)) + 1) * (uM q : ZMod (b q.val))
            = (((t : ZMod (b q.val)) + 1) * (uM q : ZMod (b q.val)) + R + (i.val + 1)) -
                (R + (i.val + 1)) := by ring
          _ = 0 - (R + (i.val + 1)) := by rw [h0]
          _ = -(R + (i.val + 1)) := by ring
      have h2 := congrArg (· * (((uM q)⁻¹ : (ZMod (b q.val))ˣ) : ZMod (b q.val))) h1
      simp only [mul_assoc, Units.mul_inv, mul_one] at h2
      calc (t : ZMod (b q.val)) = ((t : ZMod (b q.val)) + 1) - 1 := by ring
        _ = (-(R + (i.val + 1) : ZMod (b q.val))) *
              (((uM q)⁻¹ : (ZMod (b q.val))ˣ) : ZMod (b q.val)) - 1 := by rw [h2]
    · intro ht
      have ht1 : (t : ZMod (b q.val)) + 1 =
          (-(R + (i.val +
              1) : ZMod (b q.val))) * (((uM q)⁻¹ : (ZMod (b q.val))ˣ) : ZMod (b q.val)) := by
        rw [ht]; ring
      rw [ht1, mul_assoc, Units.inv_mul, mul_one]; ring
  have hbij : ((Finset.range X).filter
      fun t ↦ ∀ q ∈ F, ∀ i : Fin n, ¬ (b q ∣ (t + 1) * M + R + (i.val + 1))).card =
      (Fintype.piFinset good).card := by
    refine Finset.card_bij (fun t _ ↦ eCRT (t : ZMod X)) ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter] at ht; rw [Fintype.mem_piFinset]; intro q
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; rw [heCRT_apply] at hi
      exact ht.2 q.val q.property i ((hdvd_iff t q i).mpr hi.symm)
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      have hv := congrArg ZMod.val (eCRT.injective heq)
      rwa [ZMod.val_natCast_of_lt ht₁.1, ZMod.val_natCast_of_lt ht₂.1] at hv
    · intro g hg; let z : ZMod X := eCRT.symm g
      refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.val_lt, fun q hq i hdvd ↦ ?_⟩,
        by rw [ZMod.natCast_zmod_val z, RingEquiv.apply_symm_apply]⟩
      have hmem := Finset.mem_sdiff.mp ((Fintype.mem_piFinset.mp hg) ⟨q, hq⟩)
      refine hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      have hgq : g ⟨q, hq⟩ = (z.val : ZMod (b q)) := by
        calc g ⟨q, hq⟩ = eCRT z ⟨q, hq⟩ := by simp [z]
          _ = eCRT (z.val : ZMod X) ⟨q, hq⟩ := by rw [ZMod.natCast_zmod_val z]
          _ = (z.val : ZMod (b q)) := heCRT_apply z.val ⟨q, hq⟩
      rw [hgq]; exact ((hdvd_iff z.val ⟨q, hq⟩ i).mp hdvd).symm
  rw [hbij, Fintype.card_piFinset]
  refine (Finset.prod_congr rfl fun q _ ↦ ?_).trans (Finset.prod_coe_sort F fun q ↦ b q - n)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hcard_bad q]

private lemma card_filter_range_dvd_affine_le {X M c B d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hbound : ∀ t < X, (t + 1) * M + c ≤ B) :
    ((Finset.range X).filter (fun t ↦ d ∣ (t + 1) * M + c)).card ≤ B / d := by
  have hle : ((Finset.range X).filter (fun t ↦ d ∣ (t + 1) * M + c)).card ≤
      (Finset.Icc 1 (B / d)).card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ ((t + 1) * M + c) / d) ?_ ?_
    · intro t ht; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨htX, k, hk⟩ := ht
      have : 0 < (t + 1) * M := Nat.mul_pos (Nat.succ_pos t) hM
      have hkpos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp at hk; omega
        · exact hk0
      have hkd : k ≤ B / d :=
        (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm, ← hk]; exact hbound t htX)
      rw [Finset.mem_coe]; dsimp only; rw [hk, Nat.mul_div_right k hd]
      exact Finset.mem_Icc.mpr ⟨hkpos, hkd⟩
    · intro t₁ ht₁ t₂ ht₂ heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have hmul : (t₁ + 1) * M + c = (t₂ + 1) * M + c := by
        rw [← Nat.div_mul_cancel ht₁.2, heq, Nat.div_mul_cancel ht₂.2]
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel hmul))
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle

/-- Step 1 of Bodart's theorem: construct `M > 0`, `R < M`, and large primes `p : I → ℕ` via CRT
so that `x + i + 1` has controlled prime-power divisor `d` with `f (x + i + 1) = u i * f y`. -/
private lemma exists_crt_prefix_of_isPosMultiplicative
    {f : ℕ → ℤ} (hval : ∀ n : ℕ, 0 < n → f n = 1 ∨ f n = -1)
    (hmult : IsPosMultiplicative f) (hinf : (negPrimeSet f).Infinite)
    {n : ℕ} (u : Fin n → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∃ (M R : ℕ) (S_excl : Finset ℕ), 0 < M ∧ R < M ∧
      (∀ q : ℕ, q.Prime → q ∣ M → q ≤ n ∨ q ∈ S_excl) ∧
      (∀ k : ℕ, ∀ i : Fin n, ∃ y : ℕ, 0 < y ∧ y ∣ k * M + R + (i.val + 1) ∧
        (∀ q : ℕ, q.Prime → q ∣ y → n < q ∧ q ∉ S_excl) ∧
        f (k * M + R + (i.val + 1)) = u i * f y) := by
  classical
  have hf1 : f 1 = 1 := hmult.map_one_of_sign (hval 1 Nat.zero_lt_one)
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f (i.val + 1) ≠ u i
  have hinf_gt : ({p ∈ negPrimeSet f | n < p} : Set ℕ).Infinite :=
    (hinf.sdiff (Finset.finite_toSet (Finset.range (n + 1)))).mono fun p hp ↦ by
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_range, not_lt] at hp
      exact ⟨hp.1, by omega⟩
  obtain ⟨P_I, hPI_sub, hPI_card⟩ := hinf_gt.exists_subset_card_eq I.card
  let ev : I ≃ P_I := Fintype.equivOfCardEq (by simp [hPI_card])
  let p : I → ℕ := fun i ↦ (ev i).val
  have hp_inj : Function.Injective p := fun i j h ↦ ev.injective (Subtype.ext h)
  have hp_mem : ∀ i : I, p i ∈ negPrimeSet f ∧ n < p i := fun i ↦ hPI_sub (ev i).property
  have hp_prime : ∀ i : I, (p i).Prime := fun i ↦ (hp_mem i).1.1
  let e_I : I → ℕ := fun i ↦ Classical.choose (hp_mem i).1.2
  have he_I : ∀ i : I, 1 ≤ e_I i ∧ f (p i ^ e_I i) = -1 :=
    fun i ↦ Classical.choose_spec (hp_mem i).1.2
  let P_le : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime
  let modIdx := P_le ⊕ I
  let mMod : modIdx → ℕ
    | Sum.inl q => q.val ^ (Nat.log q.val n + 1)
    | Sum.inr i => p i ^ (e_I i + 1)
  let aRes : modIdx → ℕ
    | Sum.inl _ => 0
    | Sum.inr i => p i ^ e_I i + p i ^ (e_I i + 1) - (i.val.val + 1) % (p i ^ (e_I i + 1))
  have hmMod_pos : ∀ idx : modIdx, 0 < mMod idx := by
    rintro (q | i)
    · exact pow_pos (Finset.mem_filter.mp q.property).2.pos _
    · exact pow_pos (hp_prime i).pos _
  have hmMod_cop :
      ((Finset.univ : Finset modIdx) : Set modIdx).Pairwise (Function.onFun Nat.Coprime mMod) := by
    rintro (q₁ | i₁) _ (q₂ | i₂) _ hne
    · exact ((Nat.coprime_primes (Finset.mem_filter.mp q₁.property).2
        (Finset.mem_filter.mp q₂.property).2).2
        fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))).pow _ _
    · have hq₁ := Finset.mem_filter.mp q₁.property
      have hne' : q₁.val ≠ p i₂ := by
        have := Finset.mem_range.mp hq₁.1; have := (hp_mem i₂).2; omega
      exact ((Nat.coprime_primes hq₁.2 (hp_prime i₂)).2 hne').pow _ _
    · have hq₂ := Finset.mem_filter.mp q₂.property
      have hne' : p i₁ ≠ q₂.val := by
        have := Finset.mem_range.mp hq₂.1; have := (hp_mem i₁).2; omega
      exact ((Nat.coprime_primes (hp_prime i₁) hq₂.2).2 hne').pow _ _
    · exact ((Nat.coprime_primes (hp_prime i₁) (hp_prime i₂)).2
        fun h ↦ hne (congrArg Sum.inr (hp_inj h))).pow _ _
  let crt := Nat.chineseRemainderOfFinset aRes mMod Finset.univ
    (fun idx _ ↦ (hmMod_pos idx).ne') hmMod_cop
  let R : ℕ := crt.val
  let M : ℕ := ∏ idx : modIdx, mMod idx
  have hR_lt_M : R < M := Nat.chineseRemainderOfFinset_lt_prod aRes mMod
    (fun idx _ ↦ (hmMod_pos idx).ne') hmMod_cop
  have hM_pos : 0 < M := Finset.prod_pos fun idx _ ↦ hmMod_pos idx
  have hR_mod : ∀ idx : modIdx, R ≡ aRes idx [MOD mMod idx] :=
    fun idx ↦ crt.property idx (Finset.mem_univ idx)
  have hmMod_dvd_M : ∀ idx : modIdx, mMod idx ∣ M :=
    fun idx ↦ Finset.dvd_prod_of_mem mMod (Finset.mem_univ idx)
  refine ⟨M, R, P_I, hM_pos, hR_lt_M, ?_, ?_⟩
  · intro q hqp hqM
    have hdvd_s : ∀ s : Finset modIdx, q ∣ ∏ idx ∈ s, mMod idx → ∃ idx ∈ s, q ∣ mMod idx := by
      intro s; induction s using Finset.induction_on with
      | empty => intro h1; exact absurd h1 hqp.not_dvd_one
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]; intro hmul
        rcases hqp.dvd_mul.mp hmul with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · obtain ⟨b, hbs, hqb⟩ := ih hqs; exact ⟨b, Finset.mem_insert_of_mem hbs, hqb⟩
    obtain ⟨idx, _, hq_idx⟩ := hdvd_s Finset.univ hqM
    cases idx with
    | inl r =>
      have hr := Finset.mem_filter.mp r.property
      have hqr : q = r.val :=
        ((Nat.Prime.dvd_iff_eq hr.2 hqp.ne_one).mp (hqp.dvd_of_dvd_pow hq_idx)).symm
      have := Finset.mem_range.mp hr.1; left; omega
    | inr j =>
      have hqpj : q = p j :=
        ((Nat.Prime.dvd_iff_eq (hp_prime j) hqp.ne_one).mp (hqp.dvd_of_dvd_pow hq_idx)).symm
      right; rw [hqpj]; exact (ev j).property
  · intro k i
    let x := k * M + R
    let rFactor : ℕ := if h : i ∈ I then p ⟨i, h⟩ ^ e_I ⟨i, h⟩ else 1
    let d := (i.val + 1) * rFactor
    have hxpos : 0 < x + (i.val + 1) := by omega
    have hipos : 0 < i.val + 1 := by omega
    have hval_small : ∀ q : ℕ, q.Prime → q ≤ n →
        (x + (i.val + 1)).factorization q = (i.val + 1).factorization q := by
      intro q hqp hqn
      let idx : modIdx := Sum.inl ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩⟩
      have hdvd_R : q ^ (Nat.log q n + 1) ∣ R := Nat.modEq_zero_iff_dvd.mp (hR_mod idx)
      have hdvd_x : q ^ (Nat.log q n + 1) ∣ x :=
        dvd_add (dvd_mul_of_dvd_right (hmMod_dvd_M idx) k) hdvd_R
      have hlt_pow : i.val + 1 < q ^ (Nat.log q n + 1) :=
        lt_of_le_of_lt i.isLt (Nat.lt_pow_succ_log_self hqp.one_lt n)
      have hv_lt : (i.val + 1).factorization q < Nat.log q n + 1 := by
        by_contra! hge
        exact absurd (Nat.le_of_dvd hipos ((hqp.pow_dvd_iff_le_factorization hipos.ne').mpr hge))
          (not_le.mpr hlt_pow)
      let v := (i.val + 1).factorization q
      have hqv1_dvd_x : q ^ (v + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow q (by omega)) hdvd_x
      have hqv_dvd_sum : q ^ v ∣ x + (i.val + 1) :=
        dvd_add (dvd_trans (Nat.pow_dvd_pow q (Nat.le_succ v)) hqv1_dvd_x)
          (Nat.ordProj_dvd (i.val + 1) q)
      have hqv1_ndvd_sum : ¬ (q ^ (v + 1) ∣ x + (i.val + 1)) := fun h ↦
        Nat.pow_succ_factorization_not_dvd hipos.ne' hqp ((Nat.dvd_add_right hqv1_dvd_x).mp h)
      have hle1 := (hqp.pow_dvd_iff_le_factorization hxpos.ne').mp hqv_dvd_sum
      have hle2 : ¬ (v + 1 ≤ (x + (i.val + 1)).factorization q) := fun h ↦
        hqv1_ndvd_sum ((hqp.pow_dvd_iff_le_factorization hxpos.ne').mpr h)
      omega
    have hval_I : ∀ j : I,
        (x + (i.val + 1)).factorization (p j) = if i = j.val then e_I j else 0 := by
      intro j
      let idx : modIdx := Sum.inr j
      let modJ := p j ^ (e_I j + 1)
      have hpj : (p j).Prime := hp_prime j
      have hpj_gt : n < p j := (hp_mem j).2
      have hej : 1 ≤ e_I j := (he_I j).1
      have hj_lt : j.val.val + 1 < modJ :=
        calc j.val.val + 1 ≤ n := j.val.isLt
          _ < p j := hpj_gt
          _ = p j ^ 1 := (pow_one (p j)).symm
          _ ≤ modJ := Nat.pow_le_pow_right hpj.pos (by omega)
      have haRes_add : (aRes idx + (j.val.val + 1)) % modJ = p j ^ e_I j % modJ := by
        dsimp only [aRes, idx]
        rw [Nat.mod_eq_of_lt hj_lt, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
      have hx_mod : (x + (j.val.val + 1)) % modJ = p j ^ e_I j := by
        obtain ⟨c, hc⟩ := hmMod_dvd_M idx
        have hpe_lt : p j ^ e_I j < modJ := Nat.pow_lt_pow_right hpj.one_lt (Nat.lt_succ_self _)
        calc (k * M + R + (j.val.val + 1)) % modJ
            = (R + (j.val.val + 1)) % modJ := by
                rw [hc, show k * (modJ * c) + R + (j.val.val + 1) =
                  R + (j.val.val + 1) + modJ * (k * c) by ring, Nat.add_mul_mod_self_left]
          _ = (aRes idx + (j.val.val + 1)) % modJ := by
                rw [Nat.add_mod, hR_mod idx, ← Nat.add_mod]
          _ = p j ^ e_I j := haRes_add.trans (Nat.mod_eq_of_lt hpe_lt)
      by_cases hij : i = j.val
      · rw [ite_eq_left hij]
        have hij_val : i.val = j.val.val := congrArg Fin.val hij
        have hdiv := Nat.div_add_mod (x + (i.val + 1)) modJ
        rw [hij_val, hx_mod] at hdiv
        have hpe_dvd : p j ^ e_I j ∣ x + (i.val + 1) := by
          rw [hij_val, ← hdiv]
          exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow (p j) (Nat.le_succ _)) _) (dvd_refl _)
        have hpe1_ndvd : ¬ (modJ ∣ x + (i.val + 1)) := by
          rw [hij_val, Nat.dvd_iff_mod_eq_zero, hx_mod]; exact (pow_pos hpj.pos _).ne'
        have hle1 := (hpj.pow_dvd_iff_le_factorization hxpos.ne').mp hpe_dvd
        have hle2 : ¬ (e_I j + 1 ≤ (x + (i.val + 1)).factorization (p j)) := fun h ↦
          hpe1_ndvd ((hpj.pow_dvd_iff_le_factorization hxpos.ne').mpr h)
        omega
      · rw [ite_eq_right hij]
        apply Nat.factorization_eq_zero_of_not_dvd; intro hpj_dvd_xi
        have hpj_dvd_xj : p j ∣ x + (j.val.val + 1) := by
          have hdiv := Nat.div_add_mod (x + (j.val.val + 1)) modJ
          rw [hx_mod] at hdiv; rw [← hdiv]
          exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self (p j) (by omega)) _)
            (dvd_pow_self (p j) (by omega))
        rcases lt_or_gt_of_ne (fun h : i.val = j.val.val ↦ hij (Fin.ext h)) with hlt | hgt
        · have hdiff : x + (j.val.val + 1) = (x + (i.val + 1)) + (j.val.val - i.val) := by omega
          rw [hdiff] at hpj_dvd_xj
          have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hpj_dvd_xi).mp hpj_dvd_xj)
          have := j.val.isLt; omega
        · have hdiff : x + (i.val + 1) = (x + (j.val.val + 1)) + (i.val - j.val.val) := by omega
          rw [hdiff] at hpj_dvd_xi
          have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hpj_dvd_xj).mp hpj_dvd_xi)
          have := i.isLt; omega
    have hrFactor_pos : 0 < rFactor := by
      dsimp only [rFactor]; split_ifs with h
      · exact pow_pos (hp_prime ⟨i, h⟩).pos _
      · exact Nat.zero_lt_one
    have hd_pos : 0 < d := Nat.mul_pos hipos hrFactor_pos
    have hcop_ir : Nat.Coprime (i.val + 1) rFactor := by
      dsimp only [rFactor]; split_ifs with h
      · refine (((hp_prime ⟨i, h⟩).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm).pow_right _
        have := Nat.le_of_dvd hipos hdvd; have := (hp_mem ⟨i, h⟩).2; omega
      · exact Nat.coprime_one_right _
    have hd_fact : ∀ q : ℕ, d.factorization q =
        (i.val + 1).factorization q + rFactor.factorization q := fun q ↦ by
      rw [Nat.factorization_mul hipos.ne' hrFactor_pos.ne', add_apply]
    have hd_dvd : d ∣ x + (i.val + 1) := by
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hxpos.ne']
      intro q; rw [hd_fact q]
      by_cases hqp : q.Prime
      · by_cases hqn : q ≤ n
        · have hr0 : rFactor.factorization q = 0 := by
            dsimp only [rFactor]; split_ifs with h
            · have hne : p ⟨i, h⟩ ≠ q := by have := (hp_mem ⟨i, h⟩).2; omega
              simp [(hp_prime ⟨i, h⟩).factorization_pow, hne]
            · simp
          rw [hr0, add_zero, hval_small q hqp hqn]
        · have hi0 : (i.val + 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
            fun hdvd ↦ by have := Nat.le_of_dvd hipos hdvd; omega
          rw [hi0, zero_add]; dsimp only [rFactor]; split_ifs with h
          · by_cases hqp_i : q = p ⟨i, h⟩
            · subst hqp_i
              rw [hval_I ⟨i, h⟩, ite_eq_left rfl, (hp_prime ⟨i, h⟩).factorization_pow,
                Finsupp.single_eq_same]
            · simp [(hp_prime ⟨i, h⟩).factorization_pow, Ne.symm hqp_i]
          · simp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
    let y := (x + (i.val + 1)) / d
    have hy_pos : 0 < y := Nat.div_pos (Nat.le_of_dvd hxpos hd_dvd) hd_pos
    have hy_primes_I : ∀ q : ℕ, q.Prime → q ∣ y → n < q ∧ ∀ j : I, q ≠ p j := by
      intro q hqp hqy
      have hqy_pos := hqp.factorization_pos_of_dvd hy_pos.ne' hqy
      rw [Nat.factorization_div hd_dvd, Finsupp.tsub_apply, hd_fact q] at hqy_pos
      refine ⟨by by_contra! hle; rw [hval_small q hqp hle] at hqy_pos; omega, fun j hqj ↦ ?_⟩
      subst hqj; rw [hval_I j] at hqy_pos
      by_cases hij : i = j.val
      · rw [ite_eq_left hij] at hqy_pos
        have hmem : i ∈ I := hij ▸ j.property
        have hr_eq : rFactor.factorization (p j) = e_I j := by
          dsimp only [rFactor]
          rw [dite_eq_left hmem, show (⟨i, hmem⟩ : I) = j from Subtype.ext hij,
            (hp_prime j).factorization_pow, Finsupp.single_eq_same]
        omega
      · rw [ite_eq_right hij] at hqy_pos; omega
    have hy_primes : ∀ q : ℕ, q.Prime → q ∣ y → n < q ∧ q ∉ P_I := fun q hqp hqy ↦ by
      obtain ⟨hgt_n, hne_I⟩ := hy_primes_I q hqp hqy
      exact ⟨hgt_n, fun hqPI ↦ hne_I (ev.symm ⟨q, hqPI⟩) (by simp [p])⟩
    have hcop_dy : Nat.Coprime d y := Nat.coprime_of_dvd fun q hqp hqd hqy ↦ by
      obtain ⟨hgt_n, hne_p⟩ := hy_primes_I q hqp hqy
      rcases hqp.dvd_mul.mp hqd with hqi | hqr
      · have := Nat.le_of_dvd hipos hqi; omega
      · dsimp only [rFactor] at hqr; split_ifs at hqr with h
        · exact hne_p ⟨i, h⟩ (((Nat.Prime.dvd_iff_eq (hp_prime ⟨i, h⟩) hqp.ne_one).mp
            (hqp.dvd_of_dvd_pow hqr)).symm)
        · exact hqp.not_dvd_one hqr
    have hfd : f d = u i := by
      rw [hmult (i.val + 1) rFactor hipos hrFactor_pos hcop_ir]; dsimp only [rFactor]
      split_ifs with h
      · have hne_u : f (i.val + 1) ≠ u i := (Finset.mem_filter.mp h).2
        rw [(he_I ⟨i, h⟩).2]
        rcases hval (i.val + 1) hipos with hf_eq | hf_eq <;> rcases hu i with hu_eq | hu_eq <;>
          rw [hf_eq, hu_eq] at hne_u ⊢ <;> omega
      · have hnot : ¬ (f (i.val + 1) ≠ u i) := fun hne ↦
          h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        push Not at hnot; rw [hnot, hf1, mul_one]
    have hmul_eq : d * y = x + (i.val + 1) := Nat.mul_div_cancel' hd_dvd
    exact ⟨y, hy_pos, ⟨d, hmul_eq.symm.trans (mul_comm d y)⟩, hy_primes,
      by rw [← hmul_eq, hmult d y hd_pos hy_pos hcop_dy, hfd]⟩

private lemma exists_multiplier_avoiding_prime_powers
    {P : Set ℕ} {b : ℕ → ℕ} {n M R : ℕ} (hn : 0 < n) (hM : 0 < M) (hRM : R < M)
    (hP_prime : ∀ q ∈ P, q.Prime) (hb_pow : ∀ q ∈ P, ∃ e : ℕ, 1 ≤ e ∧ b q = q ^ e)
    (hb_gt_n : ∀ q ∈ P, n < b q) (hM_cop : ∀ q ∈ P, Nat.Coprime M (b q))
    (hsum : Summable (fun q : P ↦ (1 : ℝ) / (b q.val : ℝ))) :
    ∃ t : ℕ, ∀ q ∈ P, ∀ i : Fin n, ¬ (b q ∣ (t + 1) * M + R + (i.val + 1)) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_vanishing_of_summable hsum
    (fun _ ↦ by positivity) (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)
  let N₀ : ℕ := S₀.sup fun q ↦ q.val
  let F_le : ℕ → Finset ℕ := fun K ↦ (Finset.range (K + 1)).filter (· ∈ P)
  have hS₀_sub : ∀ q : P, q ∈ S₀ → q.val ≤ N₀ := fun _ hq ↦ Finset.le_sup (f := Subtype.val) hq
  let c₀ : ℝ := ∏ q ∈ F_le N₀, (1 - (n : ℝ) / (b q : ℝ))
  have hc₀_pos : 0 < c₀ := Finset.prod_pos fun q hq ↦ by
    have hlt_nat : n < b q := hb_gt_n q (Finset.mem_filter.mp hq).2
    have hbpos : (0 : ℝ) < (b q : ℝ) := by exact_mod_cast lt_trans hn hlt_nat
    rw [sub_pos, div_lt_one hbpos]; exact_mod_cast hlt_nat
  have hprod_ge : ∀ N ≥ N₀, c₀ / 2 ≤ ∏ q ∈ F_le N, (1 - (n : ℝ) / (b q : ℝ)) := by
    intro N hNN₀
    have hsub_F : F_le N₀ ⊆ F_le N := fun q hq ↦ by
      simp only [F_le, Finset.mem_filter, Finset.mem_range] at hq ⊢; exact ⟨by omega, hq.2⟩
    rw [← Finset.prod_sdiff hsub_F, mul_comm]
    let D := F_le N \ F_le N₀
    have hD_bounds : ∀ q ∈ D, 0 ≤ (n : ℝ) / (b q : ℝ) ∧ (n : ℝ) / (b q : ℝ) ≤ 1 := fun q hq ↦ by
      have hlt_nat : n < b q := hb_gt_n q (Finset.mem_filter.mp (Finset.sdiff_subset hq)).2
      have hbpos : (0 : ℝ) < (b q : ℝ) := by exact_mod_cast lt_trans hn hlt_nat
      exact ⟨by positivity, (div_le_one hbpos).mpr (by exact_mod_cast hlt_nat.le)⟩
    have hbern := one_sub_sum_le_prod_one_sub D (fun q ↦ (n : ℝ) / (b q : ℝ)) hD_bounds
    let D_sub : Finset P := D.subtype (· ∈ P)
    have hD_disj : Disjoint D_sub S₀ := Finset.disjoint_left.mpr fun q hqD hqS₀ ↦ by
      have hle : q.val ≤ N₀ := hS₀_sub q hqS₀
      have hmemD : q.val ∈ D := Finset.mem_subtype.mp hqD
      rw [Finset.mem_sdiff] at hmemD
      exact hmemD.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), q.property⟩)
    have hsum_D : ∑ q ∈ D, (n : ℝ) / (b q : ℝ) ≤ 1 / 2 := by
      have heq_sum : ∑ q ∈ D, (n : ℝ) / (b q : ℝ) =
          (n : ℝ) * ∑ q ∈ D_sub, (1 : ℝ) / (b q.val : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp (Finset.sdiff_subset hq)).2⟩)
          (fun _ hq ↦ Finset.mem_subtype.mpr hq) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun q hq ↦ ⟨q.val, Finset.mem_subtype.mp hq, rfl⟩) fun _ _ ↦ by ring
      have hmul := mul_lt_mul_of_pos_left (hS₀ D_sub hD_disj) (show (0 : ℝ) < n by positivity)
      have hrhs : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp
      linarith
    calc c₀ / 2 = c₀ * (1 - 1 / 2) := by ring
      _ ≤ c₀ * (1 - ∑ q ∈ D, (n : ℝ) / (b q : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le
      _ ≤ c₀ * ∏ q ∈ D, (1 - (n : ℝ) / (b q : ℝ)) :=
          mul_le_mul_of_nonneg_left hbern hc₀_pos.le
  let K_factor : ℝ := (n : ℝ) * ((2 * M + n : ℕ) : ℝ)
  have hK_pos : 0 < K_factor := by positivity
  obtain ⟨S₁, hS₁⟩ := exists_finset_vanishing_of_summable hsum
    (fun _ ↦ by positivity) (show (0 : ℝ) < (c₀ / 2) / K_factor by positivity)
  let N : ℕ := max N₀ (S₁.sup fun q ↦ q.val)
  let F := F_le N
  let X : ℕ := ∏ q ∈ F, b q
  have hb_F_pos : ∀ q ∈ F, 0 < b q := fun q hq ↦
    lt_trans hn (hb_gt_n q (Finset.mem_filter.mp hq).2)
  have hX_pos : 0 < X := Finset.prod_pos hb_F_pos
  have hb_F_cop : (F : Set ℕ).Pairwise fun q₁ q₂ ↦ Nat.Coprime (b q₁) (b q₂) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hP₁ := (Finset.mem_filter.mp hq₁).2; have hP₂ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨e₁, _, hb₁⟩ := hb_pow q₁ hP₁; obtain ⟨e₂, _, hb₂⟩ := hb_pow q₂ hP₂
    rw [hb₁, hb₂]; exact ((Nat.coprime_primes (hP_prime q₁ hP₁) (hP_prime q₂ hP₂)).2 hne).pow _ _
  let S_good_small := (Finset.range X).filter
    fun t ↦ ∀ q ∈ F, ∀ i : Fin n, ¬ (b q ∣ (t + 1) * M + R + (i.val + 1))
  have hcard_small_real : (X : ℝ) * (c₀ / 2) ≤ (S_good_small.card : ℝ) := by
    rw [card_filter_range_avoid_mod_eq_prod b hb_F_pos hb_F_cop
      (fun q hq ↦ hb_gt_n q (Finset.mem_filter.mp hq).2)
      (fun q hq ↦ hM_cop q (Finset.mem_filter.mp hq).2)]
    have hprod_eq : ((∏ q ∈ F, (b q - n) : ℕ) : ℝ) =
        (X : ℝ) * ∏ q ∈ F, (1 - (n : ℝ) / (b q : ℝ)) := by
      dsimp only [X]; rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hlt := hb_gt_n q (Finset.mem_filter.mp hq).2
      have hb_nz : (b q : ℝ) ≠ 0 := by exact_mod_cast (hb_F_pos q hq).ne'
      rw [Nat.cast_sub hlt.le]; field_simp
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left (hprod_ge N (le_max_left _ _)) (by positivity)
  let B_max : ℕ := (2 * M + n) * X
  have hbound_val : ∀ t < X, ∀ i : Fin n, (t + 1) * M + R + (i.val + 1) ≤ B_max := fun t htX i ↦ by
    have : (t + 1) * M ≤ X * M := Nat.mul_le_mul_right M htX
    have : i.val + 1 ≤ n := i.isLt
    have : M ≤ X * M := Nat.le_mul_of_pos_left M hX_pos
    have : n ≤ X * n := Nat.le_mul_of_pos_left n hX_pos
    calc (t + 1) * M + R + (i.val + 1) ≤ X * M + X * M + X * n := by omega
      _ = (2 * M + n) * X := by ring
  let T_tail : Finset ℕ := (Finset.range (B_max + 1)).filter fun q ↦ q ∈ P ∧ N < q
  let S_bad_large := (Finset.range X).filter
    fun t ↦ ∃ q ∈ T_tail, ∃ i : Fin n, b q ∣ (t + 1) * M + R + (i.val + 1)
  have hcard_bad_nat : S_bad_large.card ≤ ∑ q ∈ T_tail, ∑ _i : Fin n, (B_max / b q) := by
    have hbad_sub : S_bad_large ⊆
        T_tail.biUnion fun q ↦ Finset.univ.biUnion fun i : Fin n ↦
          (Finset.range X).filter (fun t ↦ b q ∣ (t + 1) * M + (R + (i.val + 1))) := fun t ht ↦ by
      rw [Finset.mem_filter] at ht; obtain ⟨htX, q, hqT, i, hdvd⟩ := ht
      exact Finset.mem_biUnion.mpr ⟨q, hqT, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨htX, by simpa only [Nat.add_assoc] using hdvd⟩⟩⟩
    refine (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum fun q hqT ↦ Finset.sum_le_sum fun i _ ↦ ?_
    have hb_pos := lt_trans hn (hb_gt_n q (Finset.mem_filter.mp hqT).2.1)
    exact card_filter_range_dvd_affine_le hM hb_pos fun t htX ↦ by
      simpa only [Nat.add_assoc] using hbound_val t htX i
  have hcard_bad_real : (S_bad_large.card : ℝ) < (X : ℝ) * (c₀ / 2) := by
    have hle1 : (S_bad_large.card : ℝ) ≤
        ∑ q ∈ T_tail, (n : ℝ) * ((B_max : ℝ) / (b q : ℝ)) := by
      have hcast : (S_bad_large.card : ℝ) ≤
          ∑ q ∈ T_tail, ∑ _i : Fin n, ((B_max / b q : ℕ) : ℝ) := by exact_mod_cast hcard_bad_nat
      refine hcast.trans (Finset.sum_le_sum fun q hqT ↦ ?_)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb_pos : (0 : ℝ) < (b q : ℝ) := by
        exact_mod_cast lt_trans hn (hb_gt_n q (Finset.mem_filter.mp hqT).2.1)
      exact (le_div_iff₀ hb_pos).mpr (by exact_mod_cast Nat.div_mul_le_self B_max (b q))
    let T_sub : Finset P := T_tail.subtype (· ∈ P)
    have hT_disj : Disjoint T_sub S₁ := Finset.disjoint_left.mpr fun q hqT hqS₁ ↦ by
      have hle_N : q.val ≤ N := (Finset.le_sup (f := Subtype.val) hqS₁).trans (le_max_right _ _)
      have hgt_N : N < q.val := (Finset.mem_filter.mp (Finset.mem_subtype.mp hqT)).2.2
      omega
    have hsum_eq : ∑ q ∈ T_tail, (n : ℝ) * ((B_max : ℝ) / (b q : ℝ)) =
        (X : ℝ) * (K_factor * ∑ q ∈ T_sub, (1 : ℝ) / (b q.val : ℝ)) := by
      dsimp only [B_max, K_factor]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2.1⟩)
        (fun _ hq ↦ Finset.mem_subtype.mpr hq) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun q hq ↦ ⟨q.val, Finset.mem_subtype.mp hq, rfl⟩) fun _ _ ↦ by push_cast; ring
    have hmul := mul_lt_mul_of_pos_left (hS₁ T_sub hT_disj) hK_pos
    have hrhs : K_factor * ((c₀ / 2) / K_factor) = c₀ / 2 := mul_div_cancel₀ _ hK_pos.ne'
    calc (S_bad_large.card : ℝ) ≤ _ := hle1
      _ = (X : ℝ) * (K_factor * ∑ q ∈ T_sub, (1 : ℝ) / (b q.val : ℝ)) := hsum_eq
      _ < (X : ℝ) * (c₀ / 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  obtain ⟨t, ht_good, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by exact_mod_cast hcard_bad_real.trans_le hcard_small_real : S_bad_large.card < _)
  rw [Finset.mem_filter, Finset.mem_range] at ht_good
  refine ⟨t, fun q hqP i hdvd ↦ ?_⟩
  by_cases hqN : q ≤ N
  · exact ht_good.2 q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqP⟩) i hdvd
  · push Not at hqN
    have hb_le : b q ≤ B_max := (Nat.le_of_dvd (by omega) hdvd).trans (hbound_val t ht_good.1 i)
    obtain ⟨e, he1, hbeq⟩ := hb_pow q hqP
    have hq_le_b : q ≤ b q := by
      rw [hbeq]; exact (pow_one q).symm.le.trans (Nat.pow_le_pow_right (hP_prime q hqP).pos he1)
    exact ht_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_good.1, q,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqP, hqN⟩, i, hdvd⟩)

/-- Every finite pattern `u : Fin n → ℤ` over `{1, -1}` occurs as a contiguous block in a
positive-integer multiplicative `{1, -1}`-valued function `f` whose negative prime set is infinite
and whose negative prime-power reciprocals are summable. -/
theorem exists_shift_eq_of_isPosMultiplicative
    {f : ℕ → ℤ}
    (hval : ∀ n : ℕ, 0 < n → f n = 1 ∨ f n = -1)
    (hmult : IsPosMultiplicative f)
    (hinf : (negPrimeSet f).Infinite)
    (hsparse : Summable (fun q : negPrimePowerSet f ↦ (1 : ℝ) / (q.val : ℝ)))
    {n : ℕ} (u : Fin n → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∃ x : ℕ, ∀ i : Fin n, f (x + (i : ℕ) + 1) = u i := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  obtain ⟨M, R, S_excl, hM_pos, hR_lt_M, hM_primes, hlocal⟩ :=
    exists_crt_prefix_of_isPosMultiplicative hval hmult hinf u hu
  let P_tilde : Set ℕ := {q : ℕ | q ∈ negPrimeSet f ∧ n < q ∧ q ∉ S_excl}
  let mExp : P_tilde → ℕ := fun q ↦ Nat.find q.property.1.2
  have hmExp_spec : ∀ q : P_tilde, 1 ≤ mExp q ∧ f (q.val ^ mExp q) = -1 :=
    fun q ↦ Nat.find_spec q.property.1.2
  have hmExp_min : ∀ (q : P_tilde) (e : ℕ), 1 ≤ e → f (q.val ^ e) = -1 → mExp q ≤ e :=
    fun q e he hfe ↦ Nat.find_min' q.property.1.2 ⟨he, hfe⟩
  let bExp : ℕ → ℕ := fun q ↦ if hq : q ∈ P_tilde then q ^ mExp ⟨q, hq⟩ else 1
  have hbExp_eq : ∀ (q : ℕ) (hq : q ∈ P_tilde), bExp q = q ^ mExp ⟨q, hq⟩ :=
    fun _ hq ↦ dite_eq_left hq
  let toNegPP : P_tilde → negPrimePowerSet f := fun q ↦
    ⟨q.val ^ mExp q,
      ⟨q.property.1.1.isPrimePow.pow (by have := (hmExp_spec q).1; omega), (hmExp_spec q).2⟩⟩
  have htoNegPP_inj : Function.Injective toNegPP := fun q₁ q₂ heq ↦ by
    have hpow : q₁.val ^ mExp q₁ = q₂.val ^ mExp q₂ := congrArg Subtype.val heq
    have hdvd : q₁.val ∣ q₂.val ^ mExp q₂ := by
      rw [← hpow]; exact dvd_pow_self q₁.val (by have := (hmExp_spec q₁).1; omega)
    exact Subtype.ext (((Nat.Prime.dvd_iff_eq q₂.property.1.1 q₁.property.1.1.ne_one).mp
      (q₁.property.1.1.dvd_of_dvd_pow hdvd)).symm)
  have hsum_P : Summable (fun q : P_tilde ↦ (1 : ℝ) / (bExp q.val : ℝ)) :=
    (hsparse.comp_injective htoNegPP_inj).congr fun q ↦ by
      dsimp only [Function.comp_def, toNegPP]; rw [hbExp_eq q.val q.property]
  have hb_gt_n : ∀ q ∈ P_tilde, n < bExp q := fun q hq ↦ by
    rw [hbExp_eq q hq]
    exact lt_of_lt_of_le hq.2.1
      ((pow_one q).symm.le.trans (Nat.pow_le_pow_right hq.1.1.pos (hmExp_spec ⟨q, hq⟩).1))
  have hM_cop : ∀ q ∈ P_tilde, Nat.Coprime M (bExp q) := fun q hq ↦ by
    rw [hbExp_eq q hq]
    refine ((hq.1.1.coprime_iff_not_dvd.mpr fun hqM ↦ ?_).symm).pow_right _
    rcases hM_primes q hq.1.1 hqM with hle | hmem
    · have := hq.2.1; omega
    · exact hq.2.2 hmem
  obtain ⟨t, ht_avoid⟩ := exists_multiplier_avoiding_prime_powers (P := P_tilde) hn hM_pos hR_lt_M
    (fun _ hq ↦ hq.1.1) (fun q hq ↦ ⟨mExp ⟨q, hq⟩, (hmExp_spec ⟨q, hq⟩).1, hbExp_eq q hq⟩)
    hb_gt_n hM_cop hsum_P
  refine ⟨(t + 1) * M + R, fun i ↦ ?_⟩
  obtain ⟨y, hy_pos, hy_dvd, hy_primes, hfx⟩ := hlocal (t + 1) i
  have hfy : f y = 1 := by
    rw [hmult.eq_prod_primeFactors (hval 1 Nat.zero_lt_one) hy_pos]
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqy : q ∣ y := Nat.dvd_of_mem_primeFactors hq
    have he_pos : 1 ≤ y.factorization q := hqp.factorization_pos_of_dvd hy_pos.ne' hqy
    rcases hval (q ^ y.factorization q) (pow_pos hqp.pos _) with h1 | hm1
    · exact h1
    · exfalso
      have hq_tilde : q ∈ P_tilde :=
        ⟨⟨hqp, y.factorization q, he_pos, hm1⟩, hy_primes q hqp hqy⟩
      have hpow_dvd_y : bExp q ∣ y := by
        rw [hbExp_eq q hq_tilde]
        exact dvd_trans (Nat.pow_dvd_pow q (hmExp_min ⟨q, hq_tilde⟩ _ he_pos hm1))
          (Nat.ordProj_dvd y q)
      exact ht_avoid q hq_tilde i (dvd_trans hpow_dvd_y hy_dvd)
  rw [show (t + 1) * M + R + (i : ℕ) + 1 = (t + 1) * M + R + (i.val + 1) by omega,
    hfx, hfy, mul_one]

/-- Maximal subword complexity `2 ^ n` for a sparse positive-integer multiplicative `{1, -1}`-valued
sequence `f : ℕ → ℤ`. -/
theorem oneSidedComplexity_shift_eq_two_pow
    {f : ℕ → ℤ}
    (hval : ∀ n : ℕ, 0 < n → f n = 1 ∨ f n = -1)
    (hmult : IsPosMultiplicative f)
    (hinf : (negPrimeSet f).Infinite)
    (hsparse : Summable (fun q : negPrimePowerSet f ↦ (1 : ℝ) / (q.val : ℝ)))
    (n : ℕ) :
    oneSidedComplexity (fun k ↦ f (k + 1)) n = 2 ^ n := by
  let π : ℤ → ZMod 2 := fun z ↦ if z = 1 then 0 else 1
  have hπ_inj : ({1, -1} : Set ℤ).InjOn π := by
    rintro x (rfl | rfl) y (rfl | rfl) hxy <;> simp [π] at hxy ⊢
  rw [← oneSidedComplexity_comp_injOn (s := {1, -1})
    (fun k ↦ hval (k + 1) (by omega)) hπ_inj n,
    show 2 ^ n = Fintype.card (ZMod 2) ^ n by simp]
  refine complexity_eq_card_pow_of_forall_exists_slice fun u ↦ ?_
  let uZ : Fin n → ℤ := fun i ↦ if u i = 0 then 1 else -1
  have huZ : ∀ i, uZ i = 1 ∨ uZ i = -1 := fun i ↦ by dsimp only [uZ]; split_ifs <;> simp
  obtain ⟨x, hx⟩ := exists_shift_eq_of_isPosMultiplicative hval hmult hinf hsparse uZ huZ
  refine ⟨x, fun i ↦ ?_⟩
  have hxi : f ((x + i.val) + 1) = uZ i := by simpa only [Nat.add_assoc] using hx i
  dsimp only [π, uZ] at hxi ⊢; rw [hxi]
  by_cases h0 : u i = 0
  · simp [h0]
  · have hnz : (u i).val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero (u i)).mp h)
    have hv1 : (u i).val = 1 := by have := (u i).val_lt; omega
    have h1 : u i = 1 := ZMod.val_injective 2 (hv1.trans (rfl : (1 : ZMod 2).val = 1).symm)
    simp [h1]

/-- Complex-valued counterpart of `oneSidedComplexity_shift_eq_two_pow` for multiplicative
`f : ℕ → ℂ` taking values in `{1, -1}` on positive integers. -/
theorem oneSidedComplexity_shift_eq_two_pow_complex
    {f : ℕ → ℂ}
    (hval : ∀ n : ℕ, 0 < n → f n = 1 ∨ f n = -1)
    (hmult : IsPosMultiplicative f)
    (hinf : {p : ℕ | Nat.Prime p ∧ ∃ m : ℕ, 1 ≤ m ∧ f (p ^ m) = -1}.Infinite)
    (hsparse : Summable (fun q : {q : ℕ | IsPrimePow q ∧ f q = -1} ↦ (1 : ℝ) / (q.val : ℝ)))
    (n : ℕ) :
    oneSidedComplexity (fun k ↦ f (k + 1)) n = 2 ^ n := by
  classical
  let g : ℕ → ℤ := fun k ↦ if k = 0 then 1 else if f k = 1 then 1 else -1
  have hg_val : ∀ k : ℕ, 0 < k → g k = 1 ∨ g k = -1 := fun k hk ↦ by
    dsimp only [g]; rw [ite_eq_right hk.ne']; split_ifs <;> simp
  have hfg : ∀ k : ℕ, 0 < k → (g k : ℂ) = f k := fun k hk ↦ by
    dsimp only [g]; rw [ite_eq_right hk.ne']
    rcases hval k hk with h1 | hm1
    · simp [h1]
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [hm1, hne]
  have hg_mult : IsPosMultiplicative g := fun a b ha hb hcop ↦ by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, hfg (a * b) (Nat.mul_pos ha hb), hfg a ha, hfg b hb, hmult a b ha hb hcop]
  have hg_prime : negPrimeSet g = {p : ℕ | Nat.Prime p ∧ ∃ m : ℕ, 1 ≤ m ∧ f (p ^ m) = -1} := by
    ext p; simp only [mem_negPrimeSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hp ↦ exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
    rw [← hfg (p ^ m) (pow_pos hp.pos m)]; exact_mod_cast Iff.rfl
  have hg_pp : negPrimePowerSet g = {q : ℕ | IsPrimePow q ∧ f q = -1} := by
    ext q; simp only [mem_negPrimePowerSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hq ↦ ?_
    rw [← hfg q hq.pos]; exact_mod_cast Iff.rfl
  have hw_eq : (fun k ↦ f (k + 1)) = (fun k ↦ ((g (k + 1) : ℤ) : ℂ)) :=
    funext fun k ↦ (hfg (k + 1) (by omega)).symm
  rw [hw_eq, oneSidedComplexity_comp_injOn (s := {1, -1})
    (fun k ↦ hg_val (k + 1) (by omega)) (Int.cast_injective (α := ℂ)).injOn n]
  exact oneSidedComplexity_shift_eq_two_pow hg_val hg_mult (hg_prime ▸ hinf) (hg_pp ▸ hsparse) n

end SparseMultiplicative

/-! ### 5. Bodart's Odd-Part Square-Root Sign Sequence -/

section OddPartSquareRoot

private lemma exists_prime_gt_mod_four_eq_three (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % 4 = 3 := by
  let S : Finset ℕ := (Finset.Icc 3 B).filter Odd
  let K : ℕ := ∏ r ∈ S, r
  have hK_pos : 0 < K := Finset.prod_pos fun r hr ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1; omega
  let N : ℕ := 4 * K - 1
  have hex_p : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      obtain ⟨p, hp, q, hmq⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        have hp2 : p ≠ 2 := fun h2 ↦ by subst h2; omega
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
      rcases hp_mod with hp1 | hp3
      · have hq_mod : q % 4 = 3 := by
          have hmul : (p * q) % 4 = 3 := hmq ▸ hm
          rw [Nat.mul_mod, hp1] at hmul; omega
        have hq_lt : q < m := by
          have hp_gt1 : 1 < p := hp.one_lt
          have hq_pos : 0 < q := by omega
          calc q = 1 * q := (one_mul q).symm
            _ < p * q := Nat.mul_lt_mul_of_pos_right hp_gt1 hq_pos
            _ = m := hmq.symm
        obtain ⟨r, hrp, hrq, hr3⟩ := ih q hq_lt hq_mod
        exact ⟨r, hrp, dvd_trans hrq ⟨p, by rw [hmq, mul_comm]⟩, hr3⟩
      · exact ⟨p, hp, ⟨q, hmq⟩, hp3⟩
  obtain ⟨p, hp, hpN, hp3⟩ := hex_p N (by omega)
  refine ⟨p, ?_, hp, hp3⟩
  by_contra! hle
  have hpS : p ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ⟨p / 2, by omega⟩⟩
  have hp4K : p ∣ 4 * K := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) 4
  have hadd : N + 1 = 4 * K := by omega
  exact hp.not_dvd_one ((Nat.dvd_add_right hpN).mp (hadd ▸ hp4K))

private lemma infinite_primes_mod_four_eq_three :
    {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro B
  obtain ⟨p, hBp, hp, hp3⟩ := exists_prime_gt_mod_four_eq_three B
  exact ⟨p, ⟨hp, hp3⟩, hBp⟩

private lemma oddPart_odd {n : ℕ} (hn : 0 < n) : Odd (n / 2 ^ n.factorization 2) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne'

private lemma oddPart_of_odd {n : ℕ} (hn : Odd n) : n / 2 ^ n.factorization 2 = n := by
  have hndvd : ¬ 2 ∣ n := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero, Nat.div_one]

private lemma oddPart_mul (a b : ℕ) :
    (a * b) / 2 ^ (a * b).factorization 2 =
      (a / 2 ^ a.factorization 2) * (b / 2 ^ b.factorization 2) :=
  Nat.ordCompl_mul a b 2

private lemma oddPart_coprime_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime (a / 2 ^ a.factorization 2) (b / 2 ^ b.factorization 2) :=
  h.coprime_dvd_left (Nat.ordProj_dvd a 2 |> Nat.div_dvd_of_dvd) |>.coprime_dvd_right
    (Nat.ordProj_dvd b 2 |> Nat.div_dvd_of_dvd)

private lemma modFourSign_mul_of_odd {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    (if (u * v) % 4 = 1 then (1 : ℤ) else -1) =
      (if u % 4 = 1 then 1 else -1) * (if v % 4 = 1 then 1 else -1) := by
  obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
  have hu4 : (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 := by omega
  have hv4 : (2 * b + 1) % 4 = 1 ∨ (2 * b + 1) % 4 = 3 := by omega
  have hmul : ((2 * a + 1) * (2 * b + 1)) % 4 =
      (((2 * a + 1) % 4) * ((2 * b + 1) % 4)) % 4 := Nat.mul_mod _ _ 4
  rcases hu4 with ha1 | ha3 <;> rcases hv4 with hb1 | hb3
  · rw [hmul, ha1, hb1]; norm_num
  · rw [hmul, ha1, hb3]; norm_num
  · rw [hmul, ha3, hb1]; norm_num
  · rw [hmul, ha3, hb3]; norm_num

/-- Bodart's multiplicative sign sequence on `ℕ`: `1` at `0`, and for `n ≥ 1`, `+1` if
`m(n / 2 ^ v_2(n)) ≡ 1 (mod 4)` and `-1` otherwise, where `m = Nat.maxSquareDivisorRoot`. -/
def oddPartMaxSquareRootSign (n : ℕ) : ℤ :=
  if n = 0 then 1
  else if Nat.maxSquareDivisorRoot (n / 2 ^ n.factorization 2) % 4 = 1 then 1 else -1

theorem oddPartMaxSquareRootSign_def (n : ℕ) :
    oddPartMaxSquareRootSign n =
      if n = 0 then 1
      else if Nat.maxSquareDivisorRoot (n / 2 ^ n.factorization 2) % 4 = 1 then 1 else -1 := rfl

/-- `oddPartMaxSquareRootSign` takes values exclusively in `{1, -1}`. -/
theorem oddPartMaxSquareRootSign_mem (n : ℕ) :
    oddPartMaxSquareRootSign n = 1 ∨ oddPartMaxSquareRootSign n = -1 := by
  rw [oddPartMaxSquareRootSign_def]; split_ifs <;> simp

/-- `oddPartMaxSquareRootSign` is positive-integer multiplicative. -/
theorem isPosMultiplicative_oddPartMaxSquareRootSign :
    IsPosMultiplicative oddPartMaxSquareRootSign := by
  intro a b ha hb hcop
  have hab : 0 < a * b := Nat.mul_pos ha hb
  rw [oddPartMaxSquareRootSign_def, oddPartMaxSquareRootSign_def, oddPartMaxSquareRootSign_def,
    ite_eq_right hab.ne', ite_eq_right ha.ne', ite_eq_right hb.ne', oddPart_mul a b,
    Nat.maxSquareDivisorRoot_mul_of_coprime (oddPart_coprime_of_coprime hcop)]
  exact modFourSign_mul_of_odd
    (Nat.odd_maxSquareDivisorRoot_of_odd (oddPart_odd ha))
    (Nat.odd_maxSquareDivisorRoot_of_odd (oddPart_odd hb))

/-- `negPrimeSet oddPartMaxSquareRootSign` is infinite (it contains all primes `p ≡ 3 (mod 4)`). -/
theorem infinite_negPrimeSet_oddPartMaxSquareRootSign :
    (negPrimeSet oddPartMaxSquareRootSign).Infinite := by
  refine infinite_primes_mod_four_eq_three.mono fun p hp_mem ↦ ?_
  obtain ⟨hp, hp3⟩ := hp_mem
  rw [mem_negPrimeSet_iff]
  refine ⟨hp, 2, by omega, ?_⟩
  have hp_odd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  rw [oddPartMaxSquareRootSign_def, ite_eq_right (pow_ne_zero 2 hp.ne_zero),
    oddPart_of_odd hp_odd, Nat.maxSquareDivisorRoot_prime_pow hp 2]
  simp [hp3]

private lemma summable_prime_higher_powers_aux :
    Summable (fun pk : ℕ × ℕ ↦ (1 : ℝ) / (((pk.1 + 2) ^ (pk.2 + 2) : ℕ) : ℝ)) := by
  have hg_nonneg : 0 ≤ fun pk : ℕ × ℕ ↦ (1 : ℝ) / (((pk.1 + 2) ^ (pk.2 + 2) : ℕ) : ℝ) :=
    fun pk ↦ by dsimp only; positivity
  rw [summable_prod_of_nonneg hg_nonneg]
  have hrow : ∀ a : ℕ,
      HasSum (fun k : ℕ ↦ (1 : ℝ) / (((a + 2) ^ (k + 2) : ℕ) : ℝ))
        ((1 : ℝ) / (((a : ℝ) + 2) * ((a : ℝ) + 1))) := by
    intro a
    let r : ℝ := 1 / ((a : ℝ) + 2)
    have hr0 : 0 ≤ r := by dsimp only [r]; positivity
    have hr1 : r < 1 := by dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)
    have hrhs : r ^ 2 * (1 - r)⁻¹ = (1 : ℝ) / (((a : ℝ) + 2) * ((a : ℝ) + 1)) := by
      dsimp only [r]
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
      have h1r : 1 - 1 / ((a : ℝ) + 2) = ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
        field_simp; ring
      rw [h1r, inv_div]
      field_simp
    rw [hrhs] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    dsimp only [r]
    rw [← pow_add, add_comm 2 k, one_div_pow]
    push_cast; ring
  refine ⟨fun a ↦ (hrow a).summable, ?_⟩
  have htsum : (fun a : ℕ ↦ ∑' k : ℕ, (1 : ℝ) / (((a + 2) ^ (k + 2) : ℕ) : ℝ)) =
      fun a : ℕ ↦ (1 : ℝ) / (((a : ℝ) + 2) * ((a : ℝ) + 1)) :=
    funext fun a ↦ (hrow a).tsum_eq
  rw [htsum]
  refine summable_of_sum_range_le (c := 1) (fun a ↦ by positivity) fun M_top ↦ ?_
  have htele : ∑ a ∈ Finset.range M_top, (1 : ℝ) / (((a : ℝ) + 2) * ((a : ℝ) + 1)) =
      1 - 1 / ((M_top : ℝ) + 1) := by
    induction M_top with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hm3 : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hm3]; field_simp; ring
  rw [htele]
  have : (0 : ℝ) ≤ 1 / ((M_top : ℝ) + 1) := by positivity
  linarith

/-- The reciprocals of `negPrimePowerSet oddPartMaxSquareRootSign` are summable. -/
theorem summable_negPrimePowerSet_oddPartMaxSquareRootSign :
    Summable (fun q : negPrimePowerSet oddPartMaxSquareRootSign ↦ (1 : ℝ) / (q.val : ℝ)) := by
  have hq_exp : ∀ q : negPrimePowerSet oddPartMaxSquareRootSign,
      q.val.minFac.Prime ∧ 2 ≤ q.val.factorization q.val.minFac ∧
      q.val.minFac ^ q.val.factorization q.val.minFac = q.val := by
    intro q; obtain ⟨hq_pp, hfq⟩ := q.property
    have hp : q.val.minFac.Prime := Nat.minFac_prime hq_pp.ne_one
    have hpow : q.val.minFac ^ q.val.factorization q.val.minFac = q.val :=
      hq_pp.minFac_pow_factorization_eq
    have he_pos : 1 ≤ q.val.factorization q.val.minFac :=
      Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hq_pp.one_lt)
    refine ⟨hp, ?_, hpow⟩
    by_contra! hlt
    have he1 : q.val.factorization q.val.minFac = 1 := by omega
    have hq_eq_p : q.val = q.val.minFac := hpow.symm.trans (by rw [he1, pow_one])
    have hfp : oddPartMaxSquareRootSign q.val.minFac = -1 := hq_eq_p ▸ hfq
    by_cases hp2 : q.val.minFac = 2
    · rw [hp2, oddPartMaxSquareRootSign_def, ite_eq_right (by omega : 2 ≠ 0),
        Nat.Prime.factorization_self Nat.prime_two] at hfp
      norm_num at hfp
    · rw [oddPartMaxSquareRootSign_def, ite_eq_right hp.ne_zero,
        oddPart_of_odd (hp.odd_of_ne_two hp2),
        show q.val.minFac = q.val.minFac ^ 1 from (pow_one _).symm,
        Nat.maxSquareDivisorRoot_prime_pow hp 1] at hfp
      norm_num at hfp
  let emb : negPrimePowerSet oddPartMaxSquareRootSign → ℕ × ℕ := fun q ↦
    (q.val.minFac - 2, q.val.factorization q.val.minFac - 2)
  have hemb_val : ∀ q : negPrimePowerSet oddPartMaxSquareRootSign,
      ((emb q).1 + 2) ^ ((emb q).2 + 2) = q.val := fun q ↦ by
    dsimp only [emb]
    rw [Nat.sub_add_cancel (hq_exp q).1.two_le, Nat.sub_add_cancel (hq_exp q).2.1, (hq_exp q).2.2]
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦
    Subtype.ext (by rw [← hemb_val q₁, ← hemb_val q₂, h])
  exact (summable_prime_higher_powers_aux.comp_injective hemb_inj).congr fun q ↦ by
    dsimp only [Function.comp_def]; rw [hemb_val q]

/-- Bodart's sign sequence `k ↦ oddPartMaxSquareRootSign (k + 1)` has maximal subword complexity
`2 ^ n` for every `n : ℕ`. -/
theorem oneSidedComplexity_oddPartMaxSquareRootSign (n : ℕ) :
    oneSidedComplexity (fun k ↦ oddPartMaxSquareRootSign (k + 1)) n = 2 ^ n :=
  oneSidedComplexity_shift_eq_two_pow
    (fun k _ ↦ oddPartMaxSquareRootSign_mem k)
    isPosMultiplicative_oddPartMaxSquareRootSign
    infinite_negPrimeSet_oddPartMaxSquareRootSign
    summable_negPrimePowerSet_oddPartMaxSquareRootSign n

/-- Along odd positive integers `2 * j + 1`, the `ZMod 2` sequence
`j ↦ ((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ZMod 2)` has maximal subword complexity
`2 ^ n` for every `n : ℕ`. -/
theorem oneSidedComplexity_odd_maxSquareDivisorRoot_modTwo (n : ℕ) :
    oneSidedComplexity
      (fun j ↦ (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ZMod 2)) n = 2 ^ n := by
  have hproj := oneSidedComplexity_odd_zmodTwo_eq_two_pow_of_sign
    (fun k _ ↦ oddPartMaxSquareRootSign_mem k)
    oneSidedComplexity_oddPartMaxSquareRootSign n
  have heq : (fun j ↦ (((Nat.maxSquareDivisorRoot (2 * j + 1) - 1) / 2 : ℕ) : ZMod 2)) =
      (fun j ↦ if oddPartMaxSquareRootSign (2 * j + 1) = 1 then (0 : ZMod 2) else 1) := by
    funext j
    have hj_odd : Odd (2 * j + 1) := ⟨j, rfl⟩
    obtain ⟨t, ht⟩ := Nat.odd_maxSquareDivisorRoot_of_odd hj_odd
    rw [oddPartMaxSquareRootSign_def, ite_eq_right (by omega : 2 * j + 1 ≠ 0),
      oddPart_of_odd hj_odd, ht, show (2 * t + 1 - 1) / 2 = t by omega]
    rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
    · rw [ite_eq_left (by omega : (2 * (2 * r) + 1) % 4 = 1), ite_eq_left rfl]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [Nat.cast_mul, h20, zero_mul]
    · rw [ite_eq_right (by omega : (2 * (2 * r + 1) + 1) % 4 ≠ 1),
        ite_eq_right (by omega : (-1 : ℤ) ≠ 1)]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [Nat.cast_add, Nat.cast_mul, h20, Nat.cast_one, zero_mul, zero_add]
  rwa [heq]

end OddPartSquareRoot

/-! ### 6. Sharpness Counterexamples -/

section Sharpness

/-- Constant `+1` sequence on `ℕ`, witnessing failure of maximal subword complexity when
`negPrimeSet` is finite. -/
def constOne : ℕ → ℤ := fun _ ↦ 1

theorem constOne_def (n : ℕ) : constOne n = 1 := rfl

@[simp, grind =] theorem constOne_apply (n : ℕ) : constOne n = 1 := rfl

/-- `constOne` is positive-integer multiplicative. -/
theorem isPosMultiplicative_constOne : IsPosMultiplicative constOne :=
  fun _ _ _ _ _ ↦ by simp

/-- `negPrimeSet constOne` is empty. -/
@[simp] theorem negPrimeSet_constOne_eq_empty : negPrimeSet constOne = ∅ := by
  ext p; simp

/-- `constOne` has subword complexity `1 < 2 ^ 1` at length `1`. -/
theorem oneSidedComplexity_constOne_lt_two_pow :
    oneSidedComplexity (fun k ↦ constOne (k + 1)) 1 = 1 ∧ 1 < 2 ^ 1 := by
  refine ⟨?_, by omega⟩
  have hlang : oneSidedLanguageOfLength (fun k ↦ constOne (k + 1)) 1 = {[1]} := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, infSlice_one, constOne_apply, exists_const,
      Set.mem_singleton_iff, eq_comm]
  rw [oneSidedComplexity_def, hlang, Set.ncard_singleton]

/-- Odd-part modulo-`4` sign sequence (`+1` if `n / 2 ^ v_2(n) ≡ 1 (mod 4)`, `-1` otherwise),
witnessing failure of maximal subword complexity when `negPrimePowerSet` is not sparse. -/
def oddPartModFourSign (n : ℕ) : ℤ :=
  if n = 0 then 1 else if (n / 2 ^ n.factorization 2) % 4 = 1 then 1 else -1

theorem oddPartModFourSign_def (n : ℕ) :
    oddPartModFourSign n =
      if n = 0 then 1 else if (n / 2 ^ n.factorization 2) % 4 = 1 then 1 else -1 := rfl

/-- `oddPartModFourSign` takes values in `{1, -1}`. -/
theorem oddPartModFourSign_mem (n : ℕ) :
    oddPartModFourSign n = 1 ∨ oddPartModFourSign n = -1 := by
  rw [oddPartModFourSign_def]; split_ifs <;> simp

/-- `oddPartModFourSign` is positive-integer multiplicative. -/
theorem isPosMultiplicative_oddPartModFourSign : IsPosMultiplicative oddPartModFourSign := by
  intro a b ha hb _
  have hab : 0 < a * b := Nat.mul_pos ha hb
  rw [oddPartModFourSign_def, oddPartModFourSign_def, oddPartModFourSign_def,
    ite_eq_right hab.ne', ite_eq_right ha.ne', ite_eq_right hb.ne', oddPart_mul a b]
  exact modFourSign_mul_of_odd (oddPart_odd ha) (oddPart_odd hb)

/-- `negPrimeSet oddPartModFourSign` is infinite (it contains all primes `p ≡ 3 (mod 4)`). -/
theorem infinite_negPrimeSet_oddPartModFourSign :
    (negPrimeSet oddPartModFourSign).Infinite := by
  refine infinite_primes_mod_four_eq_three.mono fun p hp_mem ↦ ?_
  obtain ⟨hp, hp3⟩ := hp_mem
  rw [mem_negPrimeSet_iff]
  refine ⟨hp, 1, le_rfl, ?_⟩
  rw [pow_one, oddPartModFourSign_def, ite_eq_right hp.ne_zero,
    oddPart_of_odd (hp.odd_of_ne_two (by omega))]
  simp [hp3]

/-- No four consecutive positive integers all have `oddPartModFourSign = 1`. -/
theorem not_forall_oddPartModFourSign_eq_one (x : ℕ) :
    ¬ (∀ i : Fin 4, oddPartModFourSign (x + i.val + 1) = 1) := by
  intro hall
  let r : ℕ := (6 - x % 4) % 4
  have hr_lt : r < 4 := Nat.mod_lt _ (by omega)
  have hmod3 : (x + r + 1) % 4 = 3 := by dsimp only [r]; omega
  have hodd : Odd (x + r + 1) := ⟨(x + r + 1) / 2, by omega⟩
  have hval : oddPartModFourSign (x + r + 1) = -1 := by
    rw [oddPartModFourSign_def, ite_eq_right (by omega : x + r + 1 ≠ 0),
      oddPart_of_odd hodd, hmod3]
    norm_num
  have h1 := hall ⟨r, hr_lt⟩
  dsimp only at h1; omega

/-- `oddPartModFourSign` has subword complexity strictly smaller than `2 ^ 4` at length `4`. -/
theorem oneSidedComplexity_oddPartModFourSign_lt_two_pow :
    oneSidedComplexity (fun k ↦ oddPartModFourSign (k + 1)) 4 < 2 ^ 4 := by
  let π : ℤ → ZMod 2 := fun z ↦ if z = 1 then 0 else 1
  have hπ_inj : ({1, -1} : Set ℤ).InjOn π := by
    rintro x (rfl | rfl) y (rfl | rfl) hxy <;> simp [π] at hxy ⊢
  rw [← oneSidedComplexity_comp_injOn (s := {1, -1})
    (fun k ↦ oddPartModFourSign_mem (k + 1)) hπ_inj 4]
  let w₂ : ℕ → ZMod 2 := fun k ↦ π (oddPartModFourSign (k + 1))
  let allZero : List (ZMod 2) := List.ofFn fun _ : Fin 4 ↦ (0 : ZMod 2)
  have hsub : oneSidedLanguageOfLength w₂ 4 ⊆
      Set.range (List.ofFn : (Fin 4 → ZMod 2) → List (ZMod 2)) :=
    fun _ ⟨i, hi⟩ ↦ ⟨fun k : Fin 4 ↦ w₂ (i + k), hi⟩
  have hnot_mem : allZero ∉ oneSidedLanguageOfLength w₂ 4 := by
    rintro ⟨x, hx⟩
    apply not_forall_oddPartModFourSign_eq_one x; intro i
    have hget := congrArg (·[i.val]?) hx
    simp only [infSlice_def, allZero, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
      Option.some.injEq] at hget
    dsimp only [w₂, π] at hget
    rw [show x + i.val + 1 = (x + i.val) + 1 by omega]
    by_contra hne1
    rw [ite_eq_right hne1] at hget
    exact one_ne_zero hget
  have hssub : oneSidedLanguageOfLength w₂ 4 ⊂
      Set.range (List.ofFn : (Fin 4 → ZMod 2) → List (ZMod 2)) :=
    ⟨hsub, fun hsup ↦ hnot_mem (hsup ⟨fun _ : Fin 4 ↦ 0, rfl⟩)⟩
  calc oneSidedComplexity w₂ 4
      = (oneSidedLanguageOfLength w₂ 4).ncard := rfl
    _ < (Set.range (List.ofFn : (Fin 4 → ZMod 2) → List (ZMod 2))).ncard :=
        Set.ncard_lt_ncard hssub (Set.finite_range _)
    _ = Fintype.card (ZMod 2) ^ 4 := ncard_range_ofFn 4
    _ = 2 ^ 4 := by simp

end Sharpness

end InfiniteWord
