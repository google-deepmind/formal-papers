module

public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
public import Mathlib.NumberTheory.ArithmeticFunction.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Data.ZMod.Basic

/-!
# Jordan's Totients, Dedekind's $\psi_k$ Functions, Liouville Squares, and Pillai's Function

This module develops four classical families of arithmetic functions (building on
`ArithmeticFunction.jordanTotient` from `TauCeti` and `ArithmeticFunction.totient` from `Mathlib`)
together with their Dirichlet convolutions, Möbius inversions, prime-power closed forms, and
pointwise identities:

1. **Squarefree and square indicators**: defines `ArithmeticFunction.moebiusSq`
   ($\mu_{\mathrm{sf}}$, the indicator of squarefree positive integers) and
   `ArithmeticFunction.isSquareIndicator` ($\mathbf{1}_{\square}$, the indicator of positive
   squares), proves their multiplicativity, identifies $\mu_{\mathrm{sf}} = \mu \cdot_{\mathrm{pt}}
   \mu$ in `ArithmeticFunction ℤ`, evaluates $(\mu_{\mathrm{sf}} * \zeta)(n) = 2^{\omega(n)}$ for
   $n \neq 0$, and establishes Liouville's convolution $\lambda * \zeta = \mathbf{1}_{\square}$ and
   $\mathbf{1}_{\square} * \mu = \lambda$.
2. **Jordan's totient functions**: defines `ArithmeticFunction.jordanTupleGcd` and
   `ArithmeticFunction.jordanTotientFinset` (coprime $k$-tuples in $(\mathbb{Z}/n\mathbb{Z})^k$
   whose canonical representatives together with $n$ have greatest common divisor $1$), proves that
   their cardinality equals `ArithmeticFunction.jordanTotient k n` via fiberwise divisor-sum
   partition, recovers $J_0 = \delta_1$ and $J_1 = \varphi$ (`ArithmeticFunction.totient`), proves
   the prime-power formula $J_k(p^r) = p^{k(r-1)}(p^k - 1)$, the ring-valued Möbius formula
   $J_k = \mathrm{pow}_k * \mu$, and the divisibility $\varphi(n) \mid J_k(n)$ for $k \neq 0$.
3. **Dedekind's $\psi_k$ functions and the Jordan–Dedekind identity**: defines
   `ArithmeticFunction.dedekindPsiPow` ($\psi_k = \mathrm{pow}_k * \mu_{\mathrm{sf}}$), proves
   multiplicativity and prime-power formulas $\psi_k(p^r) = p^{k(r-1)}(p^k + 1)$, establishes
   $\mu_{\mathrm{sf}} * \mathbf{1}_{\square} = \zeta$ and
   $\psi_k * \mathbf{1}_{\square} = \sigma_k$, and proves the pointwise difference-of-squares
   identity $J_k \cdot_{\mathrm{pt}} \psi_k = J_{2k}$.
4. **Pillai's gcd-sum function**: defines `ArithmeticFunction.pillai`
   ($P(n) = \sum_{m=1}^n \gcd(m, n)$ for $n \ge 1$), proves Pillai's convolution identity
   $P = \mathrm{id} * \varphi$, deduces multiplicativity and
   $P * \zeta = \mathrm{id} \cdot_{\mathrm{pt}} \sigma_0$, and derives the prime and prime-power
   evaluations $P(p) = 2p - 1$ and $P(p^r) = p^{r-1}((r + 1)p - r)$.

## Main declarations

- `ArithmeticFunction.moebiusSq`, `ArithmeticFunction.isSquareIndicator`: squarefree and positive
  square indicator arithmetic functions.
- `ArithmeticFunction.jordanTupleGcd`, `ArithmeticFunction.jordanTotientFinset`: tuple greatest
  common divisor modulo $n$ and finite set of coprime $k$-tuples in `ZMod n`.
- `ArithmeticFunction.dedekindPsiPow`: Dedekind's $k$-th $\psi$-function
  $\psi_k = \mathrm{pow}_k * \mu_{\mathrm{sf}}$.
- `ArithmeticFunction.pillai`: Pillai's gcd-sum function $P(n) = \sum_{m=1}^n \gcd(m, n)$.
- `ArithmeticFunction.liouville_mul_zeta`, `ArithmeticFunction.isSquareIndicator_mul_moebius`:
  Liouville square-indicator convolutions.
- `ArithmeticFunction.jordanTotient_apply_neZero`,
  `ArithmeticFunction.coe_jordanTotient_eq_pow_mul_moebius`,
  `ArithmeticFunction.jordanTotient_apply_prime_pow`,
  `ArithmeticFunction.totient_dvd_jordanTotient`: combinatorial tuple count, ring-valued Möbius
  formula, prime-power closed form, and Euler-totient divisibility for Jordan's totients.
- `ArithmeticFunction.moebiusSq_mul_isSquareIndicator`,
  `ArithmeticFunction.dedekindPsiPow_mul_isSquareIndicator`,
  `ArithmeticFunction.jordanTotient_pmul_dedekindPsiPow`: square-squarefree decomposition and the
  Jordan–Dedekind identity.
- `ArithmeticFunction.pillai_eq_id_mul_totient`, `ArithmeticFunction.pillai_mul_zeta`,
  `ArithmeticFunction.pillai_apply_prime_pow`: Pillai's theorem and prime-power formula.

## References

* Arya Chandran, K Vishnu Namboothiri, *Some asymptotic formulae involving Cohen-Ramanujan
  expansions*, arXiv:2303.09363 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.omega
  ArithmeticFunction.sigma

/-! ### Definitions: indicators, Jordan's totients, Dedekind's $\psi_k$, and Pillai's function -/

section Defs

/-- The squarefree indicator $\mu_{\mathrm{sf}} \in \mathcal{A}(\mathbb{N})$, taking value $1$ on
squarefree integers (in particular $0$ at $0$, since `¬ Squarefree 0`) and $0$ otherwise. -/
def moebiusSq : ArithmeticFunction ℕ where
  toFun n := if Squarefree n then 1 else 0
  map_zero' := ite_eq_right not_squarefree_zero

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.moebiusSq`. -/
theorem moebiusSq_def :
    moebiusSq = ⟨fun n ↦ if Squarefree n then 1 else 0, ite_eq_right not_squarefree_zero⟩ := by
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.moebiusSq` at `n : ℕ`. -/
@[simp, grind =]
theorem moebiusSq_apply (n : ℕ) : moebiusSq n = if Squarefree n then 1 else 0 := by rfl

/-- On a squarefree integer $n$, `moebiusSq n = 1`. -/
theorem moebiusSq_apply_of_squarefree {n : ℕ} (h : Squarefree n) : moebiusSq n = 1 :=
  ite_eq_left h

/-- On a non-squarefree integer $n$, `moebiusSq n = 0`. -/
theorem moebiusSq_apply_of_not_squarefree {n : ℕ} (h : ¬ Squarefree n) : moebiusSq n = 0 :=
  ite_eq_right h

/-- The positive square indicator $\mathbf{1}_{\square} \in \mathcal{A}(\mathbb{N})$, vanishing at
$0$ and taking value $1$ on positive squares $n = m^2$ and $0$ otherwise. -/
def isSquareIndicator : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else if IsSquare n then 1 else 0
  map_zero' := rfl

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.isSquareIndicator`. -/
theorem isSquareIndicator_def :
    isSquareIndicator = ⟨fun n ↦ if n = 0 then 0 else if IsSquare n then 1 else 0, rfl⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.isSquareIndicator` at `n : ℕ`. -/
@[simp, grind =]
theorem isSquareIndicator_apply (n : ℕ) :
    isSquareIndicator n = if n = 0 then 0 else if IsSquare n then 1 else 0 := by rfl

/-- For any nonzero $n \in \mathbb{N}$, `isSquareIndicator n` equals $1$ if `IsSquare n` and $0$
otherwise. -/
theorem isSquareIndicator_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    isSquareIndicator n = if IsSquare n then 1 else 0 :=
  ite_eq_right hn

/-- For a $k$-tuple $x : \mathrm{Fin}\,k \to \mathbb{Z}/n\mathbb{Z}$, the greatest common divisor of
the canonical representatives `(x i).val` ($1 \le i \le k$, with empty gcd $0$) together with the
modulus $n$. -/
def jordanTupleGcd {k n : ℕ} (x : Fin k → ZMod n) : ℕ :=
  (Finset.univ.fold Nat.gcd 0 fun i ↦ (x i).val).gcd n

/-- Unfolded `Finset.fold` definition of `ArithmeticFunction.jordanTupleGcd`. -/
theorem jordanTupleGcd_def {k n : ℕ} (x : Fin k → ZMod n) :
    jordanTupleGcd x = (Finset.univ.fold Nat.gcd 0 fun i ↦ (x i).val).gcd n := by rfl

/-- `jordanTupleGcd x` expressed via `Finset.gcd` over `Finset.univ`. -/
@[simp, grind =]
theorem jordanTupleGcd_eq_finset_gcd {k n : ℕ} (x : Fin k → ZMod n) :
    jordanTupleGcd x = (Finset.univ.gcd fun i ↦ (x i).val).gcd n := by rfl

/-- For $n \ge 1$ (`[NeZero n]`), the finite set of $k$-tuples in $(\mathbb{Z}/n\mathbb{Z})^k$ whose
canonical representatives together with $n$ have greatest common divisor $1$. -/
def jordanTotientFinset (k n : ℕ) [NeZero n] : Finset (Fin k → ZMod n) :=
  Finset.univ.filter fun x ↦ jordanTupleGcd x = 1

/-- Unfolded `Finset.filter` definition of `ArithmeticFunction.jordanTotientFinset`. -/
theorem jordanTotientFinset_def (k n : ℕ) [NeZero n] :
    jordanTotientFinset k n = Finset.univ.filter fun x ↦ jordanTupleGcd x = 1 := by rfl

/-- Membership in `jordanTotientFinset k n` is equivalent to `jordanTupleGcd x = 1`. -/
@[simp, grind =]
theorem mem_jordanTotientFinset_iff {k n : ℕ} [NeZero n] {x : Fin k → ZMod n} :
    x ∈ jordanTotientFinset k n ↔ jordanTupleGcd x = 1 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

/-- At modulus $1$, every $k$-tuple is coprime to $1$, so `jordanTotientFinset k 1` has cardinality
$1$. -/
@[simp]
theorem card_jordanTotientFinset_one (k : ℕ) : (jordanTotientFinset k 1).card = 1 := by
  have heq : jordanTotientFinset k 1 = Finset.univ :=
    Finset.ext fun x ↦ iff_of_true (mem_jordanTotientFinset_iff.mpr (Nat.gcd_one_right _))
      (Finset.mem_univ x)
  rw [heq, Finset.card_univ, Fintype.card_pi]
  simp

/-- Dedekind's $k$-th $\psi$-function $\psi_k := \mathrm{pow}_k * \mu_{\mathrm{sf}} \in
\mathcal{A}(\mathbb{N})$. -/
def dedekindPsiPow (k : ℕ) : ArithmeticFunction ℕ :=
  ArithmeticFunction.pow k * moebiusSq

/-- Unfolded convolution definition of `ArithmeticFunction.dedekindPsiPow`. -/
theorem dedekindPsiPow_def (k : ℕ) :
    dedekindPsiPow k = ArithmeticFunction.pow k * moebiusSq := by rfl

/-- Pointwise divisor-antidiagonal evaluation of `ArithmeticFunction.dedekindPsiPow`. -/
@[simp, grind =]
theorem dedekindPsiPow_apply (k n : ℕ) :
    dedekindPsiPow k n =
      ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.pow k x.1 * moebiusSq x.2 := by rfl

/-- Pillai's gcd-sum arithmetic function $P \in \mathcal{A}(\mathbb{N})$, defined by $P(0) = 0$ and
$P(n) = \sum_{m=1}^n \gcd(m, n)$ for $n \ge 1$. -/
def pillai : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else ∑ m ∈ Finset.Icc 1 n, m.gcd n
  map_zero' := rfl

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.pillai`. -/
theorem pillai_def :
    pillai = ⟨fun n ↦ if n = 0 then 0 else ∑ m ∈ Finset.Icc 1 n, m.gcd n, rfl⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.pillai` at `n : ℕ`. -/
@[simp, grind =]
theorem pillai_apply (n : ℕ) :
    pillai n = if n = 0 then 0 else ∑ m ∈ Finset.Icc 1 n, m.gcd n := by rfl

end Defs

/-! ### Private helpers for prime-power convolutions and divisor scaling -/

section Helpers

private theorem mul_apply_prime_pow {R : Type*} [Semiring R] (f g : ArithmeticFunction R)
    {p r : ℕ} (hp : p.Prime) :
    (f * g) (p ^ r) = ∑ j ∈ Finset.range (r + 1), f (p ^ j) * g (p ^ (r - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b ↦ f a * g b,
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  rw [Nat.pow_div hj hp.pos]

private theorem isSquare_prime_pow_iff {p r : ℕ} (hp : p.Prime) :
    IsSquare (p ^ r) ↔ Even r := by
  rw [Nat.isSquare_iff_even_factorization]
  refine ⟨fun h ↦ by simpa [hp] using h p hp, fun hr q _ ↦ ?_⟩
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  exact hr.mul_right _

private theorem dvd_jordanTupleGcd_iff {k n d : ℕ} {x : Fin k → ZMod n} :
    d ∣ jordanTupleGcd x ↔ (∀ i, d ∣ (x i).val) ∧ d ∣ n := by
  rw [jordanTupleGcd_eq_finset_gcd, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  simp

private theorem div_lt_div_of_dvd {a n g : ℕ} (hg_pos : 0 < g) (hg_dvd : g ∣ n)
    (hdiv : g ∣ a) (hlt : a < n) : a / g < n / g := by
  obtain ⟨q, rfl⟩ := hdiv
  rw [Nat.mul_div_right _ hg_pos]
  have hlt' : g * q < g * (n / g) := by
    rwa [Nat.mul_div_cancel' hg_dvd]
  exact (Nat.mul_lt_mul_left hg_pos).mp hlt'

end Helpers

/-! ### Squarefree and Liouville square-indicator convolutions -/

section SquarefreeLiouville

/-- The squarefree indicator `moebiusSq` is a multiplicative arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_moebiusSq : moebiusSq.IsMultiplicative := by
  refine ⟨moebiusSq_apply_of_squarefree squarefree_one, fun {m n} hmn ↦ ?_⟩
  simp only [moebiusSq_apply, Nat.squarefree_mul hmn]
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;> simp [hm, hn]

/-- The positive square indicator `isSquareIndicator` is a multiplicative arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_isSquareIndicator : isSquareIndicator.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [isSquareIndicator_apply_of_ne_zero one_ne_zero, ite_eq_left IsSquare.one],
    fun {m n} hm hn hmn ↦ ?_⟩
  have hsq : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
    refine ⟨fun h ↦ ?_, fun ⟨hm', hn'⟩ ↦ hm'.mul hn'⟩
    rw [Nat.isSquare_iff_even_factorization] at h
    rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization]
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · by_cases hpm : p ∣ m
      · have hpn : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
        have hv := h p hp
        rw [Nat.factorization_mul hm hn, add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hv
        exact hv
      · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
    · by_cases hpn : p ∣ n
      · have hpm : ¬ p ∣ m := fun hpm ↦ hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
        have hv := h p hp
        rw [Nat.factorization_mul hm hn, add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpm, zero_add] at hv
        exact hv
      · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  rw [isSquareIndicator_apply_of_ne_zero (mul_ne_zero hm hn),
    isSquareIndicator_apply_of_ne_zero hm, isSquareIndicator_apply_of_ne_zero hn]
  simp only [hsq]
  by_cases h₁ : IsSquare m <;> by_cases h₂ : IsSquare n <;> simp [h₁, h₂]

/-- In `ArithmeticFunction ℤ`, the cast of `moebiusSq` equals the pointwise square $\mu
\cdot_{\mathrm{pt}} \mu$ of the Möbius function. -/
theorem coe_moebiusSq_int_eq_moebius_pmul_moebius :
    (moebiusSq : ArithmeticFunction ℤ) = (μ).pmul μ := by
  ext n
  rw [natCoe_apply, pmul_apply, ← sq, moebius_sq, moebiusSq_apply]
  split_ifs <;> rfl

/-- For every nonzero $n \in \mathbb{N}$, the number of squarefree divisors
$(\mu_{\mathrm{sf}} * \zeta)(n)$ equals $2^{\omega(n)}$. -/
theorem moebiusSq_mul_zeta_apply {n : ℕ} (hn : n ≠ 0) :
    (moebiusSq * ζ) n = 2 ^ ω n := by
  let f : ArithmeticFunction ℕ := ⟨fun m ↦ if m = 0 then 0 else 2 ^ ω m, rfl⟩
  have hf : f.IsMultiplicative := by
    rw [IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [f], fun {a b} ha hb hab ↦ ?_⟩
    simp only [f, coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte, cardDistinctFactors_mul hab,
      pow_add]
  have hfg : moebiusSq * ζ = f := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
      (isMultiplicative_moebiusSq.mul isMultiplicative_zeta) _ hf]
    intro p r hp
    rcases eq_or_ne r 0 with rfl | hr
    · simp [f, isMultiplicative_moebiusSq.mul isMultiplicative_zeta]
    · rw [mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
      have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
      have hfr : f (p ^ r) = 2 := by
        simp only [f, coe_mk, ite_eq_right hpr0, cardDistinctFactors_apply_prime_pow hp hr, pow_one]
      rw [hfr]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      rw [Finset.sum_range_succ']
      rcases m with _ | m
      · rw [Finset.sum_range_one, pow_zero, pow_one,
          moebiusSq_apply_of_squarefree hp.squarefree,
          moebiusSq_apply_of_squarefree squarefree_one]
      · rw [Finset.sum_range_succ', pow_zero, pow_one,
          moebiusSq_apply_of_squarefree hp.squarefree,
          moebiusSq_apply_of_squarefree squarefree_one]
        have hzero : ∑ k ∈ Finset.range (m + 1), moebiusSq (p ^ (k + 1 + 1)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          refine moebiusSq_apply_of_not_squarefree fun hsq ↦ ?_
          have := (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsq
          omega
        rw [hzero]
  simpa [f, hn] using congrFun (congrArg DFunLike.coe hfg) n

/-- In `ArithmeticFunction ℤ`, the Dirichlet convolution $\lambda * \zeta$ of Liouville's function
with $\zeta$ equals the positive square indicator $\mathbf{1}_{\square}$. -/
theorem liouville_mul_zeta :
    (liouville : ArithmeticFunction ℤ) * ζ = (isSquareIndicator : ArithmeticFunction ℤ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) _
    isMultiplicative_isSquareIndicator.natCast]
  intro p r hp
  rcases eq_or_ne r 0 with rfl | hr
  · simp [isMultiplicative_liouville.mul isMultiplicative_zeta.natCast,
      isMultiplicative_isSquareIndicator.natCast]
  · rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, natCoe_apply,
      isSquareIndicator_apply_of_ne_zero (pow_ne_zero r hp.ne_zero)]
    simp only [isSquare_prime_pow_iff hp]
    have hsum : ∑ k ∈ Finset.range (r + 1), liouville (p ^ k) =
        ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [liouville_apply (pow_ne_zero k hp.ne_zero), cardFactors_apply_prime_pow hp]
    rw [hsum]
    clear hr hsum
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd m with hm | hm
      · have hodd : Odd (m + 1) := hm.add_one
        have hnot : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
        rw [ite_eq_left hm, ite_eq_right hnot, hodd.neg_one_pow]
        norm_num
      · have hev : Even (m + 1) := hm.add_one
        have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
        rw [ite_eq_right hnot, ite_eq_left hev, hev.neg_one_pow]
        norm_num

/-- Möbius inversion of `liouville_mul_zeta` in `ArithmeticFunction ℤ`:
$\mathbf{1}_{\square} * \mu = \lambda$. -/
theorem isSquareIndicator_mul_moebius :
    (isSquareIndicator : ArithmeticFunction ℤ) * μ = liouville := by
  rw [← liouville_mul_zeta, mul_assoc, coe_zeta_mul_moebius, mul_one]

end SquarefreeLiouville

/-! ### Structure, Möbius formula, and divisibility of Jordan's totients -/

section JordanTotient

private theorem jordanTotientFinset_fiber_card {k n g : ℕ} [NeZero n] (hg : g ∈ n.divisors) :
    ({x : Fin k → ZMod n | jordanTupleGcd x = g} : Finset (Fin k → ZMod n)).card =
      (@jordanTotientFinset k (n / g)
        ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors hg))
          (Nat.pos_of_mem_divisors hg)).ne'⟩).card := by
  have hg_dvd : g ∣ n := Nat.dvd_of_mem_divisors hg
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
  have hng_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg_dvd) hg_pos
  let _ : NeZero (n / g) := ⟨hng_pos.ne'⟩
  have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' hg_dvd
  refine Finset.card_bij (fun (x : Fin k → ZMod n) _ i ↦ (((x i).val / g : ℕ) : ZMod (n / g)))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_jordanTotientFinset_iff]
    have hdiv_i : ∀ i, g ∣ (x i).val := fun i ↦ hx ▸ (dvd_jordanTupleGcd_iff.mp dvd_rfl).1 i
    have hlt : ∀ i, (x i).val / g < n / g :=
      fun i ↦ div_lt_div_of_dvd hg_pos hg_dvd (hdiv_i i) (ZMod.val_lt (x i))
    have hval_eq : ∀ i, (((x i).val / g : ℕ) : ZMod (n / g)).val = (x i).val / g :=
      fun i ↦ ZMod.val_natCast_of_lt (hlt i)
    have hmul : g * jordanTupleGcd (fun i ↦ (((x i).val / g : ℕ) : ZMod (n / g))) = g := by
      calc
        g * jordanTupleGcd (fun i ↦ (((x i).val / g : ℕ) : ZMod (n / g)))
          = (g * Finset.univ.gcd fun i ↦ (((x i).val / g : ℕ) : ZMod (n / g)).val).gcd
              (g * (n / g)) := (Nat.gcd_mul_left g _ _).symm
        _ = (Finset.univ.gcd fun i ↦ g * ((x i).val / g)).gcd n := by
            have hfgcd : g * (Finset.univ.gcd fun i ↦ (((x i).val / g : ℕ) : ZMod (n / g)).val) =
                Finset.univ.gcd fun i ↦ g * ((x i).val / g) := by
              calc
                g * (Finset.univ.gcd fun i ↦ (((x i).val / g : ℕ) : ZMod (n / g)).val)
                  = normalize g * Finset.univ.gcd fun i ↦ (x i).val / g := by
                    rw [normalize_eq]
                    congr 1
                    exact Finset.gcd_congr rfl fun i _ ↦ hval_eq i
                _ = Finset.univ.gcd fun i ↦ g * ((x i).val / g) := Finset.gcd_mul_left.symm
            rw [hfgcd, hn_eq]
        _ = jordanTupleGcd x := by
            rw [jordanTupleGcd_eq_finset_gcd]
            congr 1
            exact Finset.gcd_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hdiv_i i)
        _ = g := hx
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    funext i
    have hi := congrFun h i
    have hd₁ : g ∣ (x₁ i).val := hx₁ ▸ (dvd_jordanTupleGcd_iff.mp dvd_rfl).1 i
    have hd₂ : g ∣ (x₂ i).val := hx₂ ▸ (dvd_jordanTupleGcd_iff.mp dvd_rfl).1 i
    have hlt₁ := div_lt_div_of_dvd hg_pos hg_dvd hd₁ (ZMod.val_lt (x₁ i))
    have hlt₂ := div_lt_div_of_dvd hg_pos hg_dvd hd₂ (ZMod.val_lt (x₂ i))
    have hdiv_eq : (x₁ i).val / g = (x₂ i).val / g := by
      have hval := congrArg ZMod.val hi
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    have hv : (x₁ i).val = (x₂ i).val := by
      calc (x₁ i).val = g * ((x₁ i).val / g) := (Nat.mul_div_cancel' hd₁).symm
      _ = g * ((x₂ i).val / g) := by rw [hdiv_eq]
      _ = (x₂ i).val := Nat.mul_div_cancel' hd₂
    rw [← ZMod.natCast_zmod_val (x₁ i), ← ZMod.natCast_zmod_val (x₂ i), hv]
  · intro y hy
    rw [mem_jordanTotientFinset_iff] at hy
    refine ⟨fun i ↦ ((g * (y i).val : ℕ) : ZMod n), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : ∀ i, g * (y i).val < n := fun i ↦ by
        calc g * (y i).val < g * (n / g) := (Nat.mul_lt_mul_left hg_pos).mpr (ZMod.val_lt (y i))
        _ = n := hn_eq
      have hval : ∀ i, ((g * (y i).val : ℕ) : ZMod n).val = g * (y i).val :=
        fun i ↦ ZMod.val_natCast_of_lt (hlt i)
      calc
        jordanTupleGcd (fun i ↦ ((g * (y i).val : ℕ) : ZMod n))
          = (Finset.univ.gcd fun i ↦ g * (y i).val).gcd (g * (n / g)) := by
            rw [jordanTupleGcd_eq_finset_gcd, hn_eq]
            congr 1
            exact Finset.gcd_congr rfl fun i _ ↦ hval i
        _ = g * (Finset.univ.gcd fun i ↦ (y i).val).gcd (n / g) := by
            have hfgcd : (Finset.univ.gcd fun i ↦ g * (y i).val) =
                g * Finset.univ.gcd fun i ↦ (y i).val := by
              rw [Finset.gcd_mul_left, normalize_eq]
            rw [hfgcd, Nat.gcd_mul_left]
        _ = g * 1 := by rw [← jordanTupleGcd_eq_finset_gcd, hy]
        _ = g := mul_one g
    · funext i
      have hlt : g * (y i).val < n := by
        calc g * (y i).val < g * (n / g) := (Nat.mul_lt_mul_left hg_pos).mpr (ZMod.val_lt (y i))
        _ = n := hn_eq
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hg_pos, ZMod.natCast_zmod_val]

/-- For $n \neq 0$, `jordanTotient k n` is the cardinality of `jordanTotientFinset k n`. -/
theorem jordanTotient_apply_of_ne_zero {k n : ℕ} (hn : n ≠ 0) :
    jordanTotient k n = ((@jordanTotientFinset k n ⟨hn⟩).card : ℤ) := by
  let f : ArithmeticFunction ℕ :=
    ⟨fun m ↦ if h : m = 0 then 0 else (@jordanTotientFinset k m ⟨h⟩).card, rfl⟩
  have hfz : f * ζ = ArithmeticFunction.pow k := by
    ext m
    rw [mul_zeta_apply]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · let _ : NeZero m := ⟨hm⟩
      rw [← Nat.sum_div_divisors m f, pow_apply, ite_eq_right (fun h ↦ hm h.2)]
      have hcard : m ^ k = (Finset.univ : Finset (Fin k → ZMod m)).card := by
        rw [Finset.card_univ, Fintype.card_pi]
        simp
      rw [hcard]
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin k → ZMod m)))
        (t := m.divisors) (f := jordanTupleGcd)
        (fun x _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm⟩)
      rw [hpart]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hmg : m / g ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.dvd_of_mem_divisors hg))
          (Nat.pos_of_mem_divisors hg)).ne'
      have hfg : f (m / g) = (@jordanTotientFinset k (m / g) ⟨hmg⟩).card :=
        dite_eq_right hmg
      rw [hfg]
      simpa only [Finset.mem_univ, true_and] using (jordanTotientFinset_fiber_card hg).symm
  have hf_eq : jordanTotient k = (f : ArithmeticFunction ℤ) := by
    calc
      jordanTotient k = μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) :=
        jordanTotient_def k
      _ = (ArithmeticFunction.pow k : ArithmeticFunction ℤ) * μ := mul_comm _ _
      _ = (↑(f * ζ) : ArithmeticFunction ℤ) * μ := by rw [hfz]
      _ = ((f : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) * μ := by rw [natCoe_mul]
      _ = (f : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) * μ) := mul_assoc _ _ _
      _ = (f : ArithmeticFunction ℤ) * 1 := by rw [coe_zeta_mul_moebius]
      _ = (f : ArithmeticFunction ℤ) := mul_one _
  rw [hf_eq, natCoe_apply]
  exact congrArg Nat.cast (dite_eq_right hn)

/-- Evaluation of `jordanTotient k n` at a positive modulus $n$ (`[NeZero n]`). -/
theorem jordanTotient_apply_neZero (k n : ℕ) [NeZero n] :
    jordanTotient k n = ((jordanTotientFinset k n).card : ℤ) :=
  jordanTotient_apply_of_ne_zero (NeZero.ne n)

/-- Over any commutative ring $R$, the cast of Jordan's totient in `ArithmeticFunction R` equals
$\mathrm{pow}_k * \mu$. -/
theorem coe_jordanTotient_eq_pow_mul_moebius {R : Type*} [CommRing R] (k : ℕ) :
    (jordanTotient k : ArithmeticFunction R) =
      (ArithmeticFunction.pow k : ArithmeticFunction R) * μ := by
  rw [jordanTotient_def, mul_comm, intCoe_mul, coe_coe]

/-- At $k = 0$, Jordan's totient $J_0$ is the Dirichlet multiplicative identity $1 = \delta_1$. -/
@[simp]
theorem jordanTotient_zero_left : jordanTotient 0 = 1 := by
  rw [jordanTotient_def, pow_zero_eq_zeta, moebius_mul_coe_zeta]

/-- At $k = 1$, Jordan's totient $J_1$ coincides with Euler's totient `ArithmeticFunction.totient`.
-/
@[simp]
theorem jordanTotient_one_left : jordanTotient 1 = (totient : ArithmeticFunction ℤ) := by
  ext n
  rw [jordanTotient_one_apply, natCoe_apply, totient_apply]

/-- Closed-form prime-power evaluation of Jordan's totient: for every prime $p$ and $r \neq 0$,
$J_k(p^r) = p^{k(r - 1)}(p^k - 1)$. -/
theorem jordanTotient_apply_prime_pow {k p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    jordanTotient k (p ^ r) = (p : ℤ) ^ (k * (r - 1)) * ((p : ℤ) ^ k - 1) := by
  have hq : (jordanTotient k (p ^ r) : ℚ) =
      (p : ℚ) ^ (k * (r - 1)) * ((p : ℚ) ^ k - 1) := by
    rw [jordanTotient_eq_prod k (pow_ne_zero r hp.ne_zero), Nat.primeFactors_pow p hr,
      hp.primeFactors, Finset.prod_singleton]
    have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hexp : k * (r - 1) + k = r * k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      simp [Nat.succ_eq_add_one]
      ring
    rw [Nat.cast_pow, ← pow_mul, ← hexp, pow_add, mul_sub, mul_one, mul_assoc,
      mul_inv_cancel₀ hpk0, mul_one, mul_sub, mul_one]
  exact_mod_cast hq

/-- For every $k \neq 0$ and every $n \in \mathbb{N}$, Euler's totient $\varphi(n)$ divides
Jordan's totient $J_k(n)$. -/
theorem totient_dvd_jordanTotient {k n : ℕ} (hk : k ≠ 0) :
    (n.totient : ℤ) ∣ jordanTotient k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← totient_apply, ← natCoe_apply (R := ℤ),
      isMultiplicative_totient.natCast.multiplicative_factorization _ hn,
      (isMultiplicative_jordanTotient k).multiplicative_factorization _ hn, Finsupp.prod,
      Finsupp.prod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hv_ne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [natCoe_apply, totient_apply,
      Nat.totient_prime_pow hp_prime (Nat.pos_of_ne_zero hv_ne),
      jordanTotient_apply_prime_pow hp_prime hv_ne, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
    have hdvd : ∀ j : ℕ, ((p : ℤ) - 1) ∣ ((p : ℤ) ^ j - 1) := fun j ↦ by
      induction j with
      | zero => simp
      | succ m ih =>
        have hsplit :
            (p : ℤ) ^ (m + 1) - 1 = (p : ℤ) ^ m * ((p : ℤ) - 1) + ((p : ℤ) ^ m - 1) := by
          rw [pow_succ]
          ring
        rw [hsplit]
        exact dvd_add (dvd_mul_left _ _) ih
    exact mul_dvd_mul
      (pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))) (hdvd k)

end JordanTotient

/-! ### Dedekind's $\psi_k$, the Jordan–Dedekind identity, and Pillai's theorem -/

section DedekindPsiPillai

/-- Dedekind's $\psi_k$ function is multiplicative for every $k \in \mathbb{N}$. -/
@[arith_mult]
theorem isMultiplicative_dedekindPsiPow (k : ℕ) : (dedekindPsiPow k).IsMultiplicative :=
  isMultiplicative_pow.mul isMultiplicative_moebiusSq

/-- At $k = 0$ and any nonzero $n \in \mathbb{N}$, $\psi_0(n) = 2^{\omega(n)}$. -/
theorem dedekindPsiPow_zero_apply {n : ℕ} (hn : n ≠ 0) :
    dedekindPsiPow 0 n = 2 ^ ω n := by
  rw [dedekindPsiPow_def, pow_zero_eq_zeta, mul_comm, moebiusSq_mul_zeta_apply hn]

/-- Closed-form prime-power evaluation of Dedekind's $\psi_k$: for every prime $p$ and $r \neq 0$,
$\psi_k(p^r) = p^{k(r - 1)}(p^k + 1)$. -/
theorem dedekindPsiPow_apply_prime_pow {k p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    dedekindPsiPow k (p ^ r) = p ^ (k * (r - 1)) * (p ^ k + 1) := by
  rw [dedekindPsiPow_def, mul_comm, mul_apply_prime_pow _ _ hp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Finset.sum_range_succ']
  rcases m with _ | m
  · rw [Finset.sum_range_one, pow_zero, pow_one,
      moebiusSq_apply_of_squarefree hp.squarefree,
      moebiusSq_apply_of_squarefree squarefree_one,
      pow_apply, pow_apply,
      ite_eq_right (fun hc ↦ one_ne_zero hc.2), ite_eq_right (fun hc ↦ hp.ne_zero hc.2)]
    simp [add_comm]
  · rw [Finset.sum_range_succ']
    have hzero : ∑ j ∈ Finset.range (m + 1),
        moebiusSq (p ^ (j + 1 + 1)) *
          ArithmeticFunction.pow k (p ^ (m + 1 + 1 - (j + 1 + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot_sf : ¬ Squarefree (p ^ (j + 1 + 1)) := by
        rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
        omega
      rw [moebiusSq_apply_of_not_squarefree hnot_sf, zero_mul]
    have hsub1 : m + 1 + 1 - 1 = m + 1 := rfl
    rw [hzero, zero_add, pow_zero, pow_one,
      moebiusSq_apply_of_squarefree hp.squarefree,
      moebiusSq_apply_of_squarefree squarefree_one,
      Nat.sub_zero, hsub1, pow_apply, pow_apply,
      ite_eq_right (fun hc ↦ pow_ne_zero _ hp.ne_zero hc.2),
      ite_eq_right (fun hc ↦ pow_ne_zero _ hp.ne_zero hc.2)]
    simp only [one_mul, ← pow_mul]
    have he1 : k * (m + 1) + k = (m + 1 + 1) * k := by ring
    have he2 : (m + 1) * k = k * (m + 1) := by ring
    rw [← he1, pow_add, he2]
    ring

/-- At any prime $p$, Dedekind's $\psi_k$ evaluates to $\psi_k(p) = p^k + 1$. -/
theorem dedekindPsiPow_apply_prime {k p : ℕ} (hp : p.Prime) :
    dedekindPsiPow k p = p ^ k + 1 := by
  simpa using dedekindPsiPow_apply_prime_pow (k := k) hp one_ne_zero

/-- Unique square-squarefree factorization identity in `ArithmeticFunction ℕ`:
$\mu_{\mathrm{sf}} * \mathbf{1}_{\square} = \zeta$. -/
theorem moebiusSq_mul_isSquareIndicator :
    moebiusSq * isSquareIndicator = ζ := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_moebiusSq.mul isMultiplicative_isSquareIndicator) _ isMultiplicative_zeta]
  intro p r hp
  rcases eq_or_ne r 0 with rfl | hr
  · simp [isMultiplicative_moebiusSq.mul isMultiplicative_isSquareIndicator,
      isMultiplicative_zeta]
  · rw [zeta_apply_ne (pow_ne_zero r hp.ne_zero), mul_apply_prime_pow _ _ hp]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rcases Nat.even_or_odd m with hm | hm
    · rw [Finset.sum_eq_single 1]
      · have hsub : m + 1 - 1 = m := rfl
        rw [pow_one, hsub, moebiusSq_apply_of_squarefree hp.squarefree,
          isSquareIndicator_apply_of_ne_zero (pow_ne_zero m hp.ne_zero),
          ite_eq_left ((isSquare_prime_pow_iff hp).mpr hm), one_mul]
      · intro a ha ha1
        rw [Finset.mem_range] at ha
        rcases a with _ | _ | a'
        · rw [Nat.sub_zero, isSquareIndicator_apply_of_ne_zero (pow_ne_zero (m + 1) hp.ne_zero)]
          have hnot : ¬ IsSquare (p ^ (m + 1)) := by
            rw [isSquare_prime_pow_iff hp]
            exact Nat.not_even_iff_odd.mpr hm.add_one
          rw [ite_eq_right hnot, mul_zero]
        · exact (ha1 rfl).elim
        · have hnot_sf : ¬ Squarefree (p ^ (a' + 1 + 1)) := by
            rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
            omega
          rw [moebiusSq_apply_of_not_squarefree hnot_sf, zero_mul]
      · intro h1
        simp at h1
    · rw [Finset.sum_eq_single 0]
      · rw [pow_zero, Nat.sub_zero, moebiusSq_apply_of_squarefree squarefree_one,
          isSquareIndicator_apply_of_ne_zero (pow_ne_zero (m + 1) hp.ne_zero),
          ite_eq_left ((isSquare_prime_pow_iff hp).mpr hm.add_one), one_mul]
      · intro a ha ha0
        rw [Finset.mem_range] at ha
        rcases a with _ | _ | a'
        · exact (ha0 rfl).elim
        · have hsub : m + 1 - 1 = m := rfl
          rw [hsub, isSquareIndicator_apply_of_ne_zero (pow_ne_zero m hp.ne_zero)]
          have hnot : ¬ IsSquare (p ^ m) := by
            rw [isSquare_prime_pow_iff hp]
            exact Nat.not_even_iff_odd.mpr hm
          rw [ite_eq_right hnot, mul_zero]
        · have hnot_sf : ¬ Squarefree (p ^ (a' + 1 + 1)) := by
            rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
            omega
          rw [moebiusSq_apply_of_not_squarefree hnot_sf, zero_mul]
      · intro h0
        simp at h0

/-- Convolving Dedekind's $\psi_k$ with the square indicator recovers the divisor power sum
$\sigma_k$: $\psi_k * \mathbf{1}_{\square} = \sigma_k$. -/
theorem dedekindPsiPow_mul_isSquareIndicator (k : ℕ) :
    dedekindPsiPow k * isSquareIndicator = σ k := by
  rw [dedekindPsiPow_def, mul_assoc, moebiusSq_mul_isSquareIndicator, mul_comm,
    zeta_mul_pow_eq_sigma]

/-- The Jordan–Dedekind pointwise identity: $J_k \cdot_{\mathrm{pt}} \psi_k = J_{2k}$ for every
$k \in \mathbb{N}$. -/
theorem jordanTotient_pmul_dedekindPsiPow (k : ℕ) :
    (jordanTotient k).pmul (dedekindPsiPow k) = jordanTotient (2 * k) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((isMultiplicative_jordanTotient k).pmul (isMultiplicative_dedekindPsiPow k).natCast) _
    (isMultiplicative_jordanTotient (2 * k))]
  intro p r hp
  rcases eq_or_ne r 0 with rfl | hr
  · simp [(isMultiplicative_jordanTotient k).pmul (isMultiplicative_dedekindPsiPow k).natCast,
      isMultiplicative_jordanTotient]
  · rw [pmul_apply, natCoe_apply, jordanTotient_apply_prime_pow hp hr,
      dedekindPsiPow_apply_prime_pow hp hr, jordanTotient_apply_prime_pow hp hr,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    have he1 : 2 * k * (r - 1) = k * (r - 1) + k * (r - 1) := by ring
    have he2 : 2 * k = k + k := by ring
    rw [he1, he2, pow_add, pow_add]
    ring

/-- Pillai's gcd-sum convolution theorem: $P = \mathrm{id} * \varphi$ in `ArithmeticFunction ℕ`. -/
theorem pillai_eq_id_mul_totient :
    pillai = ArithmeticFunction.id * totient := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [pillai_apply, ite_eq_right hn, mul_comm, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦ totient x * ArithmeticFunction.id y]
    have hgcd_expand : ∀ m ∈ Finset.Icc 1 n, m.gcd n = ∑ d ∈ n.divisors,
        if d ∣ m then d.totient else 0 := fun m _ ↦ by
      rw [← Finset.sum_filter]
      have hfilt : {d ∈ n.divisors | d ∣ m} = (m.gcd n).divisors := by
        ext d
        simp [Nat.mem_divisors, hn, Nat.dvd_gcd_iff, and_comm]
      rw [hfilt, Nat.sum_totient]
    calc
      ∑ m ∈ Finset.Icc 1 n, m.gcd n
        = ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors, (if d ∣ m then d.totient else 0) :=
          Finset.sum_congr rfl hgcd_expand
      _ = ∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 n, (if d ∣ m then d.totient else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ n.divisors, totient d * ArithmeticFunction.id (n / d) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, totient_apply, id_apply]
          congr 1
          have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          rw [← Finset.card_range (n / d)]
          refine Finset.card_bij (fun m _ ↦ m / d - 1) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            rw [Finset.mem_range]
            obtain ⟨q, rfl⟩ := hm.2
            have hq_pos : 0 < q := by
              rcases eq_or_ne q 0 with rfl | hq
              · simp at hm
              · exact Nat.pos_of_ne_zero hq
            rw [Nat.mul_div_right _ hd_pos]
            have hq_le : q ≤ n / d := by
              have hle : d * q ≤ d * (n / d) := by
                rw [Nat.mul_div_cancel' hd_dvd]
                exact hm.1.2
              exact Nat.le_of_mul_le_mul_left hle hd_pos
            omega
          · intro m₁ hm₁ m₂ hm₂ h
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
            obtain ⟨q₁, rfl⟩ := hm₁.2
            obtain ⟨q₂, rfl⟩ := hm₂.2
            rw [Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos] at h
            have hq₁ : 0 < q₁ := by
              rcases eq_or_ne q₁ 0 with rfl | hq
              · simp at hm₁
              · exact Nat.pos_of_ne_zero hq
            have hq₂ : 0 < q₂ := by
              rcases eq_or_ne q₂ 0 with rfl | hq
              · simp at hm₂
              · exact Nat.pos_of_ne_zero hq
            have hq : q₁ = q₂ := by omega
            rw [hq]
          · intro j hj
            rw [Finset.mem_range] at hj
            refine ⟨d * (j + 1), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨?_, ?_⟩, dvd_mul_right d (j + 1)⟩
              · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd_pos.ne' (by omega))
              · calc d * (j + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d (by omega)
                _ = n := Nat.mul_div_cancel' hd_dvd
            · rw [Nat.mul_div_right _ hd_pos]
              omega

/-- Pillai's gcd-sum function `pillai` is multiplicative. -/
@[arith_mult]
theorem isMultiplicative_pillai : pillai.IsMultiplicative := by
  rw [pillai_eq_id_mul_totient]
  exact isMultiplicative_id.mul isMultiplicative_totient

/-- Convolving Pillai's function with $\zeta$ yields $\mathrm{id} \cdot_{\mathrm{pt}} \sigma_0$:
$(P * \zeta)(n) = n\,\sigma_0(n)$. -/
theorem pillai_mul_zeta :
    pillai * ζ = ArithmeticFunction.id.pmul (σ 0) := by
  rw [pillai_eq_id_mul_totient, mul_assoc, totient_mul_zeta]
  ext n
  rw [ArithmeticFunction.mul_apply, pmul_apply, id_apply, sigma_zero_apply]
  have h : ∀ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.id x.1 * ArithmeticFunction.id x.2 = n :=
    fun x hx ↦ (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Nat.map_div_right_divisors, Finset.card_map]

/-- Closed-form prime-power evaluation of Pillai's function: for every prime $p$ and $r \neq 0$,
$P(p^r) = p^{r - 1}((r + 1)p - r)$. -/
theorem pillai_apply_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    pillai (p ^ r) = p ^ (r - 1) * ((r + 1) * p - r) := by
  rw [pillai_eq_id_mul_totient, mul_comm, mul_apply_prime_pow _ _ hp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  simp only [totient_apply, id_apply]
  rw [Finset.sum_range_succ']
  have hsum : ∑ k ∈ Finset.range (m + 1), (p ^ (k + 1)).totient * p ^ (m + 1 - (k + 1)) =
      ∑ k ∈ Finset.range (m + 1), p ^ m * (p - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Nat.totient_prime_pow_succ hp k]
    have hpow : p ^ k * p ^ (m + 1 - (k + 1)) = p ^ m := by
      rw [← pow_add]
      congr 1
      omega
    calc
      p ^ k * (p - 1) * p ^ (m + 1 - (k + 1))
        = (p ^ k * p ^ (m + 1 - (k + 1))) * (p - 1) := by ring
      _ = p ^ m * (p - 1) := by rw [hpow]
  have hsub : Nat.succ m - 1 = m := rfl
  have hsucc : Nat.succ m = m + 1 := rfl
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, pow_zero, Nat.totient_one, one_mul,
    hsucc, Nat.sub_zero, hsub, pow_succ]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hle : m + 1 ≤ (m + 1 + 1) * p := by
    calc m + 1 ≤ (m + 1 + 1) * 1 := by omega
    _ ≤ (m + 1 + 1) * p := Nat.mul_le_mul_left _ hp1
  zify [hp1, hle]
  ring

/-- At any prime $p$, Pillai's function evaluates to $P(p) = 2p - 1$. -/
theorem pillai_apply_prime {p : ℕ} (hp : p.Prime) :
    pillai p = 2 * p - 1 := by
  simpa using pillai_apply_prime_pow hp one_ne_zero

end DedekindPsiPillai

end ArithmeticFunction
