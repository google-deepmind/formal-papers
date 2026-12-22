module

public import PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution

/-!
# Unitary Divisors, Eckford Cohen's Unitary Convolution Ring, and Unitary Möbius Inversion

Building on `PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution` and
`TauCeti.Data.Nat.ExactDivisor`, this module
(`PaperLib.NumberTheory.ArithmeticFunction.UnitaryDivisors`) develops additional combinatorics of
unitary divisors, iterated unitary powers, and unitary divisor-count identities on
`ArithmeticFunction R`:

1. **Unitary divisors, antidiagonals, and prime-factor powerset bijection** (`PaperLib.Nat`):
   `PaperLib.Nat.IsUnitaryDivisor` (factored onto `TauCeti.Nat.IsExactDivisor` with `n ≠ 0`),
   prime-factorization criteria (`PaperLib.Nat.isUnitaryDivisor_iff_factorization`), the
   antidiagonal equivalence `PaperLib.Nat.unitaryDivisorsEquivAntidiagonal`, and the powerset
   bijection `PaperLib.Nat.unitaryDivisorsEquivPowerset` (consolidated onto
   `Nat.unitaryDivisorsEquivPowersetPrimeFactors`).
2. **Eckford Cohen's unitary convolution algebra** (`PaperLib.ArithmeticFunction`):
   iterated unitary powers `PaperLib.ArithmeticFunction.unitaryPow`, ring subtraction/negation
   laws, strict separation from Dirichlet convolution, prime-power evaluations, and preservation of
   `ArithmeticFunction.IsMultiplicative` under iterated unitary powers.
3. **Unitary Möbius inversion, unitary divisor count, and unitary totient**
   (`PaperLib.ArithmeticFunction`): pointwise unitary Möbius inversion
   (`PaperLib.ArithmeticFunction.sum_unitaryDivisors_eq_iff`), the unitary divisor-count function
   `PaperLib.ArithmeticFunction.unitaryDivisorCount` (consolidated onto
   `ArithmeticFunction.unitarySigma 0`) together with Cohen's square-divisor identity
   `∑_{d² ∣ n} τ*(n / d²) = σ₀(n)`, and ring-generalized unitary totient convolution identities.

## Main definitions

* `PaperLib.Nat.IsUnitaryDivisor`, `PaperLib.Nat.unitaryDivisorsEquivAntidiagonal`,
  `PaperLib.Nat.unitaryDivisorsEquivPowerset`: unitary divisibility predicate (built on
  `TauCeti.Nat.IsExactDivisor`), antidiagonal bijection, and prime-factor powerset bijection.
* `PaperLib.ArithmeticFunction.unitaryPow`, `PaperLib.ArithmeticFunction.unitaryDivisorCount`:
  iterated unitary convolution powers and the unitary divisor-count function
  (`ArithmeticFunction.unitarySigma 0`).

## Main results

* `PaperLib.Nat.isUnitaryDivisor_iff_factorization`: prime-factorization criterion for unitary
  divisibility.
* `PaperLib.ArithmeticFunction.unitaryPow_add`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.unitaryPow`: additive law and multiplicativity
  preservation for iterated unitary convolution powers.
* `PaperLib.ArithmeticFunction.unitaryMul_zeta_eq_iff`,
  `PaperLib.ArithmeticFunction.sum_unitaryDivisors_eq_iff`: unitary Möbius inversion.
* `PaperLib.ArithmeticFunction.sum_divisors_filter_isSquare_unitaryDivisorCount`,
  `PaperLib.ArithmeticFunction.coe_unitaryTotient_eq_unitaryMul_coe_id_coe_unitaryMoebius`:
  Cohen's square-divisor identity and ring-generalized unitary totient convolution identity.

## References

* E. Cohen, *Arithmetical functions associated with the unitary divisors of an integer*,
  Math. Z. **74** (1960), 66–80. DOI: `10.1007/bf01180473`.
* P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, 1986.
  DOI: `10.1007/978-1-4613-8620-9`.
-/

public section

open Finset

namespace PaperLib.Nat

open _root_.Nat

/-! ### Unitary divisors, antidiagonals, and prime-factor powerset bijection -/

/-- A natural number $d$ is a *unitary divisor* (or *block divisor*) of a nonzero natural number
$n$, written $d \parallel n$, if $d$ is an exact divisor of $n$ (`TauCeti.Nat.IsExactDivisor d n`)
and $n \ne 0$. -/
@[expose] def IsUnitaryDivisor (d n : ℕ) : Prop :=
  TauCeti.Nat.IsExactDivisor d n ∧ n ≠ 0

/-- Equivalence expressing `PaperLib.Nat.IsUnitaryDivisor` in terms of `TauCeti.Nat.IsExactDivisor`
and `n ≠ 0`. -/
theorem isUnitaryDivisor_iff_isExactDivisor {d n : ℕ} :
    IsUnitaryDivisor d n ↔ TauCeti.Nat.IsExactDivisor d n ∧ n ≠ 0 :=
  Iff.rfl

/-- Unfolding equivalence for `PaperLib.Nat.IsUnitaryDivisor`. -/
@[grind =]
theorem isUnitaryDivisor_iff {d n : ℕ} :
    IsUnitaryDivisor d n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  rw [isUnitaryDivisor_iff_isExactDivisor, TauCeti.Nat.isExactDivisor_iff]
  tauto

/-- Propositional unfolding equality for `PaperLib.Nat.IsUnitaryDivisor`. -/
theorem isUnitaryDivisor_def (d n : ℕ) :
    IsUnitaryDivisor d n = (d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d)) :=
  propext isUnitaryDivisor_iff

/-- Decidability of `PaperLib.Nat.IsUnitaryDivisor`. -/
instance instDecidableRelIsUnitaryDivisor : DecidableRel IsUnitaryDivisor :=
  fun d n ↦ decidable_of_iff (d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d)) isUnitaryDivisor_iff.symm

/-- Every unitary divisor of $n$ is an exact divisor (`TauCeti.Nat.IsExactDivisor d n`). -/
theorem IsUnitaryDivisor.isExactDivisor {d n : ℕ} (h : IsUnitaryDivisor d n) :
    TauCeti.Nat.IsExactDivisor d n :=
  h.1

/-- Every unitary divisor of $n$ divides $n$. -/
theorem IsUnitaryDivisor.dvd {d n : ℕ} (h : IsUnitaryDivisor d n) : d ∣ n :=
  h.1.dvd

/-- Any natural number admitting a unitary divisor is nonzero. -/
theorem IsUnitaryDivisor.ne_zero_right {d n : ℕ} (h : IsUnitaryDivisor d n) : n ≠ 0 :=
  h.2

/-- A unitary divisor $d$ of $n$ is coprime to its complementary divisor $n / d$. -/
theorem IsUnitaryDivisor.coprime_div {d n : ℕ} (h : IsUnitaryDivisor d n) : d.Coprime (n / d) :=
  h.1.coprime

/-- Every unitary divisor is nonzero. -/
theorem IsUnitaryDivisor.ne_zero_left {d n : ℕ} (h : IsUnitaryDivisor d n) : d ≠ 0 :=
  h.1.ne_zero

/-- Every unitary divisor of $n$ satisfies $d \le n$. -/
theorem IsUnitaryDivisor.le {d n : ℕ} (h : IsUnitaryDivisor d n) : d ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero h.ne_zero_right) h.dvd

/-- Zero has no unitary divisors. -/
theorem not_isUnitaryDivisor_zero (d : ℕ) : ¬ IsUnitaryDivisor d 0 :=
  fun h ↦ h.2 rfl

/-- Zero is not a unitary divisor of any natural number. -/
theorem not_zero_isUnitaryDivisor (n : ℕ) : ¬ IsUnitaryDivisor 0 n :=
  fun h ↦ h.ne_zero_left rfl

/-- For every nonzero natural number $n$, $1$ is a unitary divisor of $n$. -/
theorem IsUnitaryDivisor.one_left {n : ℕ} (hn : n ≠ 0) : IsUnitaryDivisor 1 n :=
  ⟨TauCeti.Nat.isExactDivisor_one, hn⟩

/-- Every nonzero natural number $n$ is a unitary divisor of itself. -/
theorem IsUnitaryDivisor.self {n : ℕ} (hn : n ≠ 0) : IsUnitaryDivisor n n :=
  ⟨TauCeti.Nat.isExactDivisor_self hn, hn⟩

/-- Complementary divisor symmetry: if $d$ is a unitary divisor of $n$, then so is $n / d$. -/
theorem IsUnitaryDivisor.div_symm {d n : ℕ} (h : IsUnitaryDivisor d n) :
    IsUnitaryDivisor (n / d) n :=
  ⟨h.1.div h.2, h.2⟩

/-- Transitivity of unitary divisibility: if $a \parallel b$ and $b \parallel c$, then
$a \parallel c$. -/
theorem IsUnitaryDivisor.trans {a b c : ℕ} (hab : IsUnitaryDivisor a b)
    (hbc : IsUnitaryDivisor b c) : IsUnitaryDivisor a c := by
  refine ⟨⟨dvd_trans hab.dvd hbc.dvd, ?_⟩, hbc.ne_zero_right⟩
  have hdiv : c / a = (b / a) * (c / b) := by
    apply Nat.eq_of_mul_eq_mul_left hab.1.pos
    calc a * (c / a) = c := Nat.mul_div_cancel' (dvd_trans hab.dvd hbc.dvd)
      _ = b * (c / b) := (Nat.mul_div_cancel' hbc.dvd).symm
      _ = a * (b / a) * (c / b) := by rw [Nat.mul_div_cancel' hab.dvd]
      _ = a * (b / a * (c / b)) := mul_assoc _ _ _
  rw [hdiv]
  exact hab.coprime_div.mul_right (hbc.coprime_div.coprime_dvd_left hab.dvd)

/-- Antisymmetry of unitary divisibility on natural numbers. -/
theorem IsUnitaryDivisor.antisymm {a b : ℕ} (hab : IsUnitaryDivisor a b)
    (hba : IsUnitaryDivisor b a) : a = b :=
  Nat.dvd_antisymm hab.dvd hba.dvd

/-- On a squarefree natural number $n$, unitary divisibility coincides with ordinary
divisibility. -/
theorem isUnitaryDivisor_iff_dvd_of_squarefree {d n : ℕ} (hn : Squarefree n) :
    IsUnitaryDivisor d n ↔ d ∣ n := by
  refine ⟨IsUnitaryDivisor.dvd, fun hdn ↦ ⟨⟨hdn, ?_⟩, hn.ne_zero⟩⟩
  exact coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdn).symm ▸ hn)

/-- Prime-factorization characterization of unitary divisors: for $n \ne 0$, $d$ is a unitary
divisor of $n$ if and only if $d \ne 0$ and for every $p \in \mathbb{N}$, the $p$-adic valuation of
$d$ is either $0$ or equal to that of $n$. -/
theorem isUnitaryDivisor_iff_factorization {d n : ℕ} (hn : n ≠ 0) :
    IsUnitaryDivisor d n ↔
      d ≠ 0 ∧ ∀ p : ℕ, d.factorization p = 0 ∨ d.factorization p = n.factorization p := by
  rw [isUnitaryDivisor_iff_isExactDivisor, and_iff_left hn,
    TauCeti.Nat.isExactDivisor_iff_factorization hn]
  refine ⟨fun ⟨hdn, hfac⟩ ↦ ⟨fun hd0 ↦ hn (zero_dvd_iff.mp (hd0 ▸ hdn)), hfac⟩,
    fun ⟨hd, hfac⟩ ↦ ⟨(Nat.factorization_le_iff_dvd hd hn).mp fun p ↦ ?_, hfac⟩⟩
  rcases hfac p with hp0 | hpeq <;> omega

/-- Positive witness: $4$ is a unitary divisor of $12$ since $4 \mid 12$ and
$\gcd(4, 12 / 4) = \gcd(4, 3) = 1$. -/
theorem isUnitaryDivisor_four_twelve : IsUnitaryDivisor 4 12 := by
  decide

/-- Negative witness: $2$ divides $12$ but is not a unitary divisor of $12$ since
$\gcd(2, 12 / 2) = \gcd(2, 6) = 2 \ne 1$. -/
theorem not_isUnitaryDivisor_two_twelve : ¬ IsUnitaryDivisor 2 12 := by
  decide

/-- Membership in `n.unitaryDivisors` is equivalent to `PaperLib.Nat.IsUnitaryDivisor d n`. -/
theorem mem_unitaryDivisors_iff_isUnitaryDivisor {d n : ℕ} :
    d ∈ n.unitaryDivisors ↔ IsUnitaryDivisor d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [not_isUnitaryDivisor_zero]
  · rw [mem_unitaryDivisors_iff_isExactDivisor hn, isUnitaryDivisor_iff_isExactDivisor,
      and_iff_left hn]

/-- Every unitary divisor of $n$ belongs to `n.divisors`. -/
theorem unitaryDivisors_subset_divisors (n : ℕ) : n.unitaryDivisors ⊆ n.divisors := by
  rw [unitaryDivisors_def]
  exact filter_subset _ _

/-- For squarefree $n$, every divisor of $n$ is unitary. -/
theorem unitaryDivisors_eq_divisors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.unitaryDivisors = n.divisors :=
  (unitaryDivisors_eq_divisors_iff_squarefree hn.ne_zero).mpr hn

/-- For every nonzero natural number $n$, $1$ belongs to `n.unitaryDivisors`. -/
theorem one_mem_unitaryDivisors {n : ℕ} (hn : n ≠ 0) : 1 ∈ n.unitaryDivisors :=
  mem_unitaryDivisors_iff_isUnitaryDivisor.mpr (.one_left hn)

/-- For every nonzero natural number $n$, $n$ belongs to `n.unitaryDivisors`. -/
theorem self_mem_unitaryDivisors {n : ℕ} (hn : n ≠ 0) : n ∈ n.unitaryDivisors :=
  mem_unitaryDivisors_iff_isUnitaryDivisor.mpr (.self hn)

/-- If $d \in \mathrm{unitaryDivisors}(n)$, then $n / d \in \mathrm{unitaryDivisors}(n)$. -/
theorem div_mem_unitaryDivisors {d n : ℕ} (h : d ∈ n.unitaryDivisors) :
    n / d ∈ n.unitaryDivisors :=
  mem_unitaryDivisors_iff_isUnitaryDivisor.mpr
    (mem_unitaryDivisors_iff_isUnitaryDivisor.mp h).div_symm

/-- Every pair in `n.unitaryDivisorsAntidiagonal` belongs to `n.divisorsAntidiagonal`. -/
theorem unitaryDivisorsAntidiagonal_subset_divisorsAntidiagonal (n : ℕ) :
    n.unitaryDivisorsAntidiagonal ⊆ n.divisorsAntidiagonal := by
  rw [unitaryDivisorsAntidiagonal_def]
  exact filter_subset _ _

/-- Swapping coordinates preserves `Nat.unitaryDivisorsAntidiagonal`. -/
theorem map_swap_unitaryDivisorsAntidiagonal (n : ℕ) :
    n.unitaryDivisorsAntidiagonal.map (Equiv.prodComm ℕ ℕ).toEmbedding =
      n.unitaryDivisorsAntidiagonal := by
  ext ⟨a, b⟩
  simp [mul_comm, coprime_comm]

/-- The first coordinate of any pair in `n.unitaryDivisorsAntidiagonal` lies in
`n.unitaryDivisors`. -/
theorem fst_mem_unitaryDivisors_of_mem_antidiagonal {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ n.unitaryDivisorsAntidiagonal) : p.1 ∈ n.unitaryDivisors := by
  rcases mem_unitaryDivisorsAntidiagonal.mp hp with ⟨rfl, hcop, hn⟩
  have hp1 : p.1 ≠ 0 := left_ne_zero_of_mul hn
  rw [mem_unitaryDivisors]
  refine ⟨⟨p.2, rfl⟩, ?_, hn⟩
  rwa [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp1)]

/-- The second coordinate of any pair in `n.unitaryDivisorsAntidiagonal` lies in
`n.unitaryDivisors`. -/
theorem snd_mem_unitaryDivisors_of_mem_antidiagonal {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ n.unitaryDivisorsAntidiagonal) : p.2 ∈ n.unitaryDivisors :=
  fst_mem_unitaryDivisors_of_mem_antidiagonal (swap_mem_unitaryDivisorsAntidiagonal.mpr hp)

/-- The unitary divisors of a prime $p$ are $1$ and $p$. -/
theorem unitaryDivisors_prime {p : ℕ} (hp : p.Prime) : p.unitaryDivisors = {1, p} := by
  simpa using unitaryDivisors_prime_pow hp one_ne_zero

/-- The unitary divisor antidiagonal of a prime $p$ is $\{(1, p), (p, 1)\}$. -/
theorem unitaryDivisorsAntidiagonal_prime {p : ℕ} (hp : p.Prime) :
    p.unitaryDivisorsAntidiagonal = {(1, p), (p, 1)} := by
  simpa using unitaryDivisorsAntidiagonal_prime_pow hp one_ne_zero

/-- Canonical bijection between `n.unitaryDivisors` and `n.unitaryDivisorsAntidiagonal`, mapping
$d \mapsto (d, n / d)$ with inverse $(a, b) \mapsto a$. -/
@[expose] def unitaryDivisorsEquivAntidiagonal (n : ℕ) :
    n.unitaryDivisors ≃ n.unitaryDivisorsAntidiagonal where
  toFun d := ⟨(d.val, n / d.val), by
    rcases mem_unitaryDivisors.mp d.property with ⟨hdn, hcop, hn⟩
    exact mem_unitaryDivisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdn, hcop, hn⟩⟩
  invFun p := ⟨p.val.1, fst_mem_unitaryDivisors_of_mem_antidiagonal p.property⟩
  left_inv d := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    rcases mem_unitaryDivisorsAntidiagonal.mp hp with ⟨hab, _, hn⟩
    have ha : a ≠ 0 := left_ne_zero_of_mul (hab.symm ▸ hn)
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change n / a = b
      rw [← hab, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]

/-- Pointwise characterization of `PaperLib.Nat.unitaryDivisorsEquivAntidiagonal`. -/
@[simp, grind =]
theorem unitaryDivisorsEquivAntidiagonal_apply (n : ℕ) (d : n.unitaryDivisors) :
    (unitaryDivisorsEquivAntidiagonal n d : ℕ × ℕ) = ((d : ℕ), n / (d : ℕ)) :=
  rfl

/-- Pointwise characterization of `(PaperLib.Nat.unitaryDivisorsEquivAntidiagonal n).symm`. -/
@[simp]
theorem unitaryDivisorsEquivAntidiagonal_symm_apply (n : ℕ) (p : n.unitaryDivisorsAntidiagonal) :
    ((unitaryDivisorsEquivAntidiagonal n).symm p : ℕ) = (p : ℕ × ℕ).1 :=
  rfl

/-- The unitary divisor antidiagonal of $n$ has the same cardinality as `n.unitaryDivisors`. -/
@[simp]
theorem card_unitaryDivisorsAntidiagonal (n : ℕ) :
    n.unitaryDivisorsAntidiagonal.card = n.unitaryDivisors.card := by
  simpa using (Fintype.card_congr (unitaryDivisorsEquivAntidiagonal n)).symm

/-- Reindexing a sum over `n.unitaryDivisorsAntidiagonal` as a sum over `n.unitaryDivisors` via
$d \mapsto (n / d, d)$. -/
theorem sum_unitaryDivisorsAntidiagonal' {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ n.unitaryDivisorsAntidiagonal, f p.1 p.2 =
      ∑ d ∈ n.unitaryDivisors, f (n / d) d := by
  rw [← map_swap_unitaryDivisorsAntidiagonal n, sum_map]
  exact sum_unitaryDivisorsAntidiagonal (fun x y ↦ f y x)

/-- Explicit bijection between the unitary divisors of a nonzero natural number $n$ and the
powerset of `n.primeFactors`, consolidated onto
`Nat.unitaryDivisorsEquivPowersetPrimeFactors`. -/
@[expose] def unitaryDivisorsEquivPowerset {n : ℕ} (hn : n ≠ 0) :
    n.unitaryDivisors ≃ n.primeFactors.powerset :=
  unitaryDivisorsEquivPowersetPrimeFactors hn

/-- Definitional equality identifying `PaperLib.Nat.unitaryDivisorsEquivPowerset` with
`Nat.unitaryDivisorsEquivPowersetPrimeFactors`. -/
theorem unitaryDivisorsEquivPowerset_eq {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisorsEquivPowerset hn = unitaryDivisorsEquivPowersetPrimeFactors hn :=
  rfl

/-- Pointwise characterization of `PaperLib.Nat.unitaryDivisorsEquivPowerset`. -/
@[simp, grind =]
theorem unitaryDivisorsEquivPowerset_apply {n : ℕ} (hn : n ≠ 0) (d : n.unitaryDivisors) :
    (unitaryDivisorsEquivPowerset hn d : Finset ℕ) = (d : ℕ).primeFactors :=
  coe_unitaryDivisorsEquivPowersetPrimeFactors hn d

/-- Pointwise characterization of `(PaperLib.Nat.unitaryDivisorsEquivPowerset hn).symm`. -/
@[simp]
theorem unitaryDivisorsEquivPowerset_symm_apply {n : ℕ} (hn : n ≠ 0)
    (S : n.primeFactors.powerset) :
    ((unitaryDivisorsEquivPowerset hn).symm S : ℕ) =
      ∏ p ∈ (S : Finset ℕ), p ^ n.factorization p := by
  rw [unitaryDivisorsEquivPowerset_eq, coe_unitaryDivisorsEquivPowersetPrimeFactors_symm]
  induction (S : Finset ℕ) using Finset.induction with
  | empty => simp [TauCeti.Nat.prodPrimePow_empty]
  | insert p t hpt ih =>
    rw [TauCeti.Nat.prodPrimePow_insert hpt, Finset.prod_insert hpt, ih]

end PaperLib.Nat

namespace PaperLib.ArithmeticFunction

open _root_.Nat _root_.ArithmeticFunction PaperLib.Nat
open scoped _root_.ArithmeticFunction.zeta _root_.ArithmeticFunction.Moebius
  _root_.ArithmeticFunction.sigma

/-! ### Eckford Cohen's unitary convolution algebra -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Unitary convolution expressed as a sum over `n.unitaryDivisors`. -/
theorem unitaryMul_eq_sum_unitaryDivisors (f g : ArithmeticFunction R) (n : ℕ) :
    unitaryMul f g n = ∑ d ∈ n.unitaryDivisors, f d * g (n / d) := by
  rw [unitaryMul_apply]
  exact sum_unitaryDivisorsAntidiagonal (fun x y ↦ f x * g y)

/-- Reflected divisor-sum form of unitary convolution. -/
theorem unitaryMul_eq_sum_unitaryDivisors' (f g : ArithmeticFunction R) (n : ℕ) :
    unitaryMul f g n = ∑ d ∈ n.unitaryDivisors, f (n / d) * g d := by
  rw [unitaryMul_apply]
  exact sum_unitaryDivisorsAntidiagonal' (fun x y ↦ f x * g y) n

/-- Evaluation of unitary convolution at `1`: $(f *_u g)(1) = f(1) g(1)$. -/
theorem unitaryMul_apply_one (f g : ArithmeticFunction R) :
    unitaryMul f g 1 = f 1 * g 1 := by
  simp

/-- Left unitary convolution with `ζ` sums an arithmetic function over unitary divisors. -/
theorem coe_zeta_unitaryMul_apply (f : ArithmeticFunction R) (n : ℕ) :
    unitaryMul (ζ : ArithmeticFunction R) f n = ∑ d ∈ n.unitaryDivisors, f d := by
  rw [unitaryMul_eq_sum_unitaryDivisors']
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdiv : n / d ≠ 0 :=
    (mem_unitaryDivisors_iff_isUnitaryDivisor.mp (div_mem_unitaryDivisors hd)).ne_zero_left
  simp [zeta_apply_ne hdiv]

/-- Right unitary convolution with `ζ` sums an arithmetic function over unitary divisors. -/
theorem unitaryMul_coe_zeta_apply (f : ArithmeticFunction R) (n : ℕ) :
    unitaryMul f (ζ : ArithmeticFunction R) n = ∑ d ∈ n.unitaryDivisors, f d := by
  rw [unitaryMul_eq_sum_unitaryDivisors]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdiv : n / d ≠ 0 :=
    (mem_unitaryDivisors_iff_isUnitaryDivisor.mp (div_mem_unitaryDivisors hd)).ne_zero_left
  simp [zeta_apply_ne hdiv]

/-- Prime-power evaluation of unitary convolution: for a prime $p$ and nonzero $k$,
$(f *_u g)(p^k) = f(1) g(p^k) + f(p^k) g(1)$. -/
theorem unitaryMul_apply_prime_pow (f g : ArithmeticFunction R) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    unitaryMul f g (p ^ k) = f 1 * g (p ^ k) + f (p ^ k) * g 1 := by
  have hne : (1, p ^ k) ≠ (p ^ k, 1) := by
    intro h
    have hpk1 : 1 = p ^ k := congrArg Prod.fst h
    exact (Nat.one_lt_pow hk hp.one_lt).ne hpk1
  rw [unitaryMul_apply, unitaryDivisorsAntidiagonal_prime_pow hp hk, Finset.sum_pair hne]

/-- Prime evaluation of unitary convolution: $(f *_u g)(p) = f(1) g(p) + f(p) g(1)$. -/
theorem unitaryMul_apply_prime (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) :
    unitaryMul f g p = f 1 * g p + f p * g 1 := by
  simpa using unitaryMul_apply_prime_pow f g hp one_ne_zero

/-- Iterated unitary convolution power $f^{*_u k}$ (`1` at `0`, `(f^{*_u k}) *_u f` at `k + 1`). -/
@[expose] def unitaryPow (f : ArithmeticFunction R) : ℕ → ArithmeticFunction R
  | 0 => 1
  | k + 1 => unitaryMul (unitaryPow f k) f

/-- Recursive characterization of `PaperLib.ArithmeticFunction.unitaryPow`. -/
theorem unitaryPow_def (f : ArithmeticFunction R) (k : ℕ) :
    unitaryPow f k =
      match k with
      | 0 => 1
      | k + 1 => unitaryMul (unitaryPow f k) f := by
  cases k <;> rfl

/-- The zeroth iterated unitary convolution power of `f` is `1`. -/
@[simp]
theorem unitaryPow_zero (f : ArithmeticFunction R) : unitaryPow f 0 = 1 :=
  rfl

/-- Successor recurrence for iterated unitary convolution powers (right multiplication by `f`). -/
theorem unitaryPow_succ (f : ArithmeticFunction R) (k : ℕ) :
    unitaryPow f (k + 1) = unitaryMul (unitaryPow f k) f :=
  rfl

/-- The first iterated unitary convolution power of `f` is `f`. -/
@[simp]
theorem unitaryPow_one (f : ArithmeticFunction R) : unitaryPow f 1 = f := by
  rw [unitaryPow_succ, unitaryPow_zero, one_unitaryMul]

/-- Addition law for iterated unitary convolution powers. -/
theorem unitaryPow_add (f : ArithmeticFunction R) (m n : ℕ) :
    unitaryPow f (m + n) = unitaryMul (unitaryPow f m) (unitaryPow f n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, unitaryPow_succ, unitaryPow_succ, ih, unitaryMul_assoc]

/-- Successor recurrence for iterated unitary convolution powers (left multiplication by `f`). -/
theorem unitaryPow_succ' (f : ArithmeticFunction R) (k : ℕ) :
    unitaryPow f (k + 1) = unitaryMul f (unitaryPow f k) := by
  rw [Nat.add_comm, unitaryPow_add, unitaryPow_one]

end Semiring

/-- Left unitary convolution of `ζ` with a `ℕ`-valued arithmetic function sums over
`n.unitaryDivisors`. -/
theorem zeta_unitaryMul_apply (f : ArithmeticFunction ℕ) (n : ℕ) :
    unitaryMul ζ f n = ∑ d ∈ n.unitaryDivisors, f d := by
  simpa using coe_zeta_unitaryMul_apply (R := ℕ) f n

/-- Strict separation between unitary convolution and Dirichlet convolution:
$(\zeta *_u \zeta)(4) = 2 \ne 3 = (\zeta * \zeta)(4)$. -/
theorem unitaryMul_zeta_self_ne_mul_zeta_self :
    unitaryMul (ζ : ArithmeticFunction ℕ) ζ ≠ ζ * ζ := by
  intro h
  have h4 := DFunLike.congr_fun h 4
  have hunit : unitaryMul (ζ : ArithmeticFunction ℕ) ζ 4 = 2 := by
    change unitaryMul ζ ζ (2 ^ 2) = 2
    rw [unitaryMul_apply_prime_pow ζ ζ Nat.prime_two (by decide)]
    decide
  have hdir : ((ζ : ArithmeticFunction ℕ) * ζ) 4 = 3 := by decide
  omega

section Ring

variable {R : Type*} [Ring R]

/-- Negation on the left of `ArithmeticFunction.unitaryMul`. -/
@[simp]
theorem neg_unitaryMul (f g : ArithmeticFunction R) :
    unitaryMul (-f) g = -unitaryMul f g := by
  ext n
  simp

/-- Negation on the right of `ArithmeticFunction.unitaryMul`. -/
@[simp]
theorem unitaryMul_neg (f g : ArithmeticFunction R) :
    unitaryMul f (-g) = -unitaryMul f g := by
  ext n
  simp

/-- Right distributivity of `ArithmeticFunction.unitaryMul` over subtraction. -/
theorem sub_unitaryMul (f g h : ArithmeticFunction R) :
    unitaryMul (f - g) h = unitaryMul f h - unitaryMul g h := by
  rw [sub_eq_add_neg, add_unitaryMul, neg_unitaryMul, ← sub_eq_add_neg]

/-- Left distributivity of `ArithmeticFunction.unitaryMul` over subtraction. -/
theorem unitaryMul_sub (f g h : ArithmeticFunction R) :
    unitaryMul f (g - h) = unitaryMul f g - unitaryMul f h := by
  rw [sub_eq_add_neg, unitaryMul_add, unitaryMul_neg, ← sub_eq_add_neg]

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Iterated unitary powers of a multiplicative arithmetic function are multiplicative. -/
@[arith_mult]
theorem IsMultiplicative.unitaryPow {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (k : ℕ) : (unitaryPow f k).IsMultiplicative := by
  induction k with
  | zero => exact isMultiplicative_one
  | succ k ih => exact ih.unitaryMul hf

end CommSemiring

/-! ### Unitary Möbius function, unitary Möbius inversion, divisor count, and unitary totient -/

/-- Explicit evaluation of `ArithmeticFunction.unitaryMoebius` via `n.primeFactors.card`. -/
@[grind =]
theorem unitaryMoebius_apply (n : ℕ) :
    unitaryMoebius n = if n = 0 then 0 else (-1 : ℤ) ^ n.primeFactors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, unitaryMoebius_apply_of_ne_zero hn,
      cardDistinctFactors_eq_card_primeFactors]

/-- At every prime $p$, $\mu^*(p) = -1$. -/
theorem unitaryMoebius_prime {p : ℕ} (hp : p.Prime) : unitaryMoebius p = -1 := by
  simpa using unitaryMoebius_apply_prime_pow hp one_ne_zero

/-- Separation witness between `unitaryMoebius` and `μ`: $\mu^*(4) = -1 \ne 0 = \mu(4)$. -/
theorem unitaryMoebius_ne_moebius : unitaryMoebius ≠ μ := by
  intro h
  have h4 := DFunLike.congr_fun h 4
  have hu : unitaryMoebius 4 = -1 :=
    unitaryMoebius_apply_prime_pow (k := 2) Nat.prime_two (by decide)
  have hm : μ 4 = 0 := by
    simpa using moebius_apply_prime_pow (k := 2) Nat.prime_two (by decide)
  omega

section Inversion

variable {R : Type*} [Ring R]

/-- **Unitary Möbius Inversion** (right form): $f *_u \zeta = g \iff f = g *_u \mu^*$ for all
arithmetic functions $f, g : \mathbb{N} \to R$ over a ring $R$. -/
theorem unitaryMul_zeta_eq_iff {f g : ArithmeticFunction R} :
    unitaryMul f (ζ : ArithmeticFunction R) = g ↔
      f = unitaryMul g (unitaryMoebius : ArithmeticFunction R) :=
  eq_comm.trans eq_unitaryMul_zeta_iff_eq_unitaryMul_unitaryMoebius

/-- **Unitary Möbius Inversion** (left form): $\zeta *_u f = g \iff f = \mu^* *_u g$. -/
theorem zeta_unitaryMul_eq_iff {f g : ArithmeticFunction R} :
    unitaryMul (ζ : ArithmeticFunction R) f = g ↔
      f = unitaryMul (unitaryMoebius : ArithmeticFunction R) g := by
  constructor
  · rintro rfl
    rw [← unitaryMul_assoc, coe_unitaryMoebius_unitaryMul_coe_zeta, one_unitaryMul]
  · rintro rfl
    rw [← unitaryMul_assoc, coe_zeta_unitaryMul_coe_unitaryMoebius, one_unitaryMul]

/-- Pointwise divisor-sum formulation of unitary Möbius inversion over any ring `R`. -/
theorem sum_unitaryDivisors_eq_iff {f g : ℕ → R} :
    (∀ n ≠ 0, ∑ d ∈ n.unitaryDivisors, f d = g n) ↔
      ∀ n ≠ 0, ∑ p ∈ n.unitaryDivisorsAntidiagonal,
        (unitaryMoebius p.1 : R) * g p.2 = f n := by
  let f' : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else f n, rfl⟩
  let g' : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else g n, rfl⟩
  trans unitaryMul (ζ : ArithmeticFunction R) f' = g'
  · rw [ArithmeticFunction.ext_iff]
    refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [f', g']
      · specialize h n hn
        rw [coe_zeta_unitaryMul_apply]
        simp only [f', g', coe_mk, ite_eq_right hn]
        rwa [Finset.sum_congr rfl fun d hd ↦ ite_eq_right
          (mem_unitaryDivisors_iff_isUnitaryDivisor.mp hd).ne_zero_left]
    · have hn' := h n
      rw [coe_zeta_unitaryMul_apply] at hn'
      simp only [f', g', coe_mk, ite_eq_right hn] at hn'
      rwa [Finset.sum_congr rfl fun d hd ↦ ite_eq_right
        (mem_unitaryDivisors_iff_isUnitaryDivisor.mp hd).ne_zero_left] at hn'
  trans f' = unitaryMul (unitaryMoebius : ArithmeticFunction R) g'
  · exact zeta_unitaryMul_eq_iff
  · rw [ArithmeticFunction.ext_iff]
    refine ⟨fun h n hn ↦ ?_, fun h n ↦ ?_⟩
    · have hn' := (h n).symm
      rw [unitaryMul_apply] at hn'
      simp only [f', g', coe_mk, intCoe_apply, ite_eq_right hn] at hn'
      rwa [Finset.sum_congr rfl fun p hp ↦ by
        have hp2 : p.2 ≠ 0 :=
          (mem_unitaryDivisors_iff_isUnitaryDivisor.mp
            (snd_mem_unitaryDivisors_of_mem_antidiagonal hp)).ne_zero_left
        rw [ite_eq_right hp2]] at hn'
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [f', g']
      · specialize h n hn
        rw [unitaryMul_apply]
        simp only [f', g', coe_mk, intCoe_apply, ite_eq_right hn]
        symm
        rwa [Finset.sum_congr rfl fun p hp ↦ by
          have hp2 : p.2 ≠ 0 :=
            (mem_unitaryDivisors_iff_isUnitaryDivisor.mp
              (snd_mem_unitaryDivisors_of_mem_antidiagonal hp)).ne_zero_left
          rw [ite_eq_right hp2]]

end Inversion

/-- The *unitary divisor-count function* $\tau^* = \sigma_0^* = \zeta *_u \zeta :
\mathbb{N} \to \mathbb{N}$, consolidated onto `ArithmeticFunction.unitarySigma 0` and
satisfying $\tau^*(n) = \#\mathrm{unitaryDivisors}(n) = 2^{\omega(n)}$ for $n \ge 1$. -/
@[expose] def unitaryDivisorCount : ArithmeticFunction ℕ :=
  unitarySigma 0

/-- Definitional equality identifying `PaperLib.ArithmeticFunction.unitaryDivisorCount` with
`ArithmeticFunction.unitarySigma 0`. -/
theorem unitaryDivisorCount_eq_unitarySigma_zero : unitaryDivisorCount = unitarySigma 0 :=
  rfl

/-- Characterization of `PaperLib.ArithmeticFunction.unitaryDivisorCount` as $\zeta *_u \zeta$. -/
theorem unitaryDivisorCount_def : unitaryDivisorCount = unitaryMul ζ ζ := by
  rw [unitaryDivisorCount_eq_unitarySigma_zero, unitarySigma_def, pow_zero_eq_zeta]

/-- Pointwise evaluation of `PaperLib.ArithmeticFunction.unitaryDivisorCount` as
`#n.unitaryDivisors`. -/
@[simp, grind =]
theorem unitaryDivisorCount_apply (n : ℕ) :
    unitaryDivisorCount n = n.unitaryDivisors.card := by
  rw [unitaryDivisorCount_eq_unitarySigma_zero, unitarySigma_apply]
  simp

/-- At `0`, `PaperLib.ArithmeticFunction.unitaryDivisorCount` vanishes. -/
theorem unitaryDivisorCount_zero : unitaryDivisorCount 0 = 0 :=
  unitaryDivisorCount.map_zero

/-- At `1`, `PaperLib.ArithmeticFunction.unitaryDivisorCount` evaluates to `1`. -/
theorem unitaryDivisorCount_one : unitaryDivisorCount 1 = 1 := by
  simp

/-- For $n \ne 0$, the unitary divisor-count function evaluates to $2^{\omega(n)}$. -/
theorem unitaryDivisorCount_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisorCount n = 2 ^ n.primeFactors.card := by
  rw [unitaryDivisorCount_eq_unitarySigma_zero, unitarySigma_zero_apply hn,
    cardDistinctFactors_eq_card_primeFactors]

/-- At any prime power $p^k$ ($k \ne 0$), $\tau^*(p^k) = 2$. -/
theorem unitaryDivisorCount_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    unitaryDivisorCount (p ^ k) = 2 := by
  simp [unitaryDivisorCount_eq_unitarySigma_zero, unitarySigma_apply_prime_pow hp hk]

/-- At every prime $p$, $\tau^*(p) = 2$. -/
theorem unitaryDivisorCount_prime {p : ℕ} (hp : p.Prime) : unitaryDivisorCount p = 2 := by
  simpa using unitaryDivisorCount_prime_pow hp one_ne_zero

/-- On squarefree numbers, `unitaryDivisorCount` agrees with the divisor-count function `σ 0`. -/
theorem unitaryDivisorCount_eq_sigma_zero_of_squarefree {n : ℕ} (hn : Squarefree n) :
    unitaryDivisorCount n = σ 0 n := by
  rw [unitaryDivisorCount_apply, sigma_zero_apply, unitaryDivisors_eq_divisors_of_squarefree hn]

/-- Multiplicativity of `PaperLib.ArithmeticFunction.unitaryDivisorCount`. -/
@[arith_mult]
theorem isMultiplicative_unitaryDivisorCount : IsMultiplicative unitaryDivisorCount :=
  isMultiplicative_unitarySigma

private def posSquareIndicator : ArithmeticFunction ℕ where
  toFun d := if d ≠ 0 ∧ IsSquare d then 1 else 0
  map_zero' := by simp

private theorem posSquareIndicator_apply_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    posSquareIndicator d = if IsSquare d then 1 else 0 := by
  simp [posSquareIndicator, hd]

private theorem isMultiplicative_posSquareIndicator : IsMultiplicative posSquareIndicator := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [posSquareIndicator], fun {a b} ha hb hcop ↦ ?_⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hsq : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
    rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization,
      Nat.isSquare_iff_even_factorization]
    constructor
    · intro h
      refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · have hmin : min (a.factorization p) (b.factorization p) = 0 := by
          have hgcd := congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_gcd ha hb)
          simpa [hcop.gcd_eq_one] using hgcd.symm
        have hp_ab := h p hp
        rw [Nat.factorization_mul ha hb, add_apply] at hp_ab
        rcases min_eq_iff.mp hmin with ⟨ha0, _⟩ | ⟨hb0, _⟩
        · simp [ha0]
        · simpa [hb0] using hp_ab
      · have hmin : min (a.factorization p) (b.factorization p) = 0 := by
          have hgcd := congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_gcd ha hb)
          simpa [hcop.gcd_eq_one] using hgcd.symm
        have hp_ab := h p hp
        rw [Nat.factorization_mul ha hb, add_apply] at hp_ab
        rcases min_eq_iff.mp hmin with ⟨ha0, _⟩ | ⟨hb0, _⟩
        · simpa [ha0] using hp_ab
        · simp [hb0]
    · rintro ⟨ha_sq, hb_sq⟩ p hp
      rw [Nat.factorization_mul ha hb, add_apply]
      exact (ha_sq p hp).add (hb_sq p hp)
  rw [posSquareIndicator_apply_of_ne_zero hab, posSquareIndicator_apply_of_ne_zero ha,
    posSquareIndicator_apply_of_ne_zero hb]
  by_cases h1 : IsSquare a <;> by_cases h2 : IsSquare b
  · rw [ite_eq_left (hsq.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right (fun h ↦ h2 (hsq.mp h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h ↦ h1 (hsq.mp h).1), ite_eq_right h1, zero_mul]
  · rw [ite_eq_right (fun h ↦ h1 (hsq.mp h).1), ite_eq_right h1, zero_mul]

/-- **Eckford Cohen's Square-Divisor Identity**: summing the unitary divisor-count function
$\tau^*(n / d)$ over all square divisors $d$ of $n$ recovers $\sigma_0(n)$. -/
theorem sum_divisors_filter_isSquare_unitaryDivisorCount (n : ℕ) :
    ∑ d ∈ {d ∈ n.divisors | IsSquare d}, unitaryDivisorCount (n / d) = σ 0 n := by
  have hconv : posSquareIndicator * unitaryDivisorCount = σ 0 := by
    rw [(isMultiplicative_posSquareIndicator.mul
      isMultiplicative_unitaryDivisorCount).eq_iff_eq_on_prime_powers _ _ isMultiplicative_sigma]
    intro p k hp
    have hmul_apply : ∀ m : ℕ, (posSquareIndicator * unitaryDivisorCount) (p ^ m) =
        ∑ j ∈ Finset.range (m + 1),
          (if IsSquare (p ^ j) then 1 else 0) * unitaryDivisorCount (p ^ (m - j)) := by
      intro m
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun x y ↦ posSquareIndicator x * unitaryDivisorCount y),
        Nat.divisors_prime_pow hp, Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      change posSquareIndicator (p ^ j) * unitaryDivisorCount (p ^ m / p ^ j) = _
      rw [posSquareIndicator_apply_of_ne_zero (pow_ne_zero j hp.ne_zero),
        Nat.pow_div hle hp.pos]
    rw [sigma_zero_apply_prime_pow hp]
    induction k using Nat.twoStepInduction with
    | zero =>
      rw [hmul_apply 0, Finset.sum_range_one, pow_zero, ite_eq_left IsSquare.one]
      simp
    | one =>
      rw [hmul_apply 1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
        ite_eq_left IsSquare.one, pow_one, ite_eq_right hp.prime.not_isSquare]
      simp [unitaryDivisorCount_prime hp]
    | more k ih _ =>
      rw [hmul_apply] at ih
      rw [hmul_apply (k + 2), Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ x ∈ Finset.range (k + 1),
            (if IsSquare (p ^ (x + 1 + 1)) then 1 else 0) *
              unitaryDivisorCount (p ^ (k + 2 - (x + 1 + 1)))) =
          ∑ j ∈ Finset.range (k + 1),
            (if IsSquare (p ^ j) then 1 else 0) * unitaryDivisorCount (p ^ (k - j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq2 : IsSquare (p ^ (j + 1 + 1)) ↔ IsSquare (p ^ j) := by
          refine ⟨fun ⟨r, hr⟩ ↦ ?_,
            fun ⟨r, hr⟩ ↦ ⟨r * p, by rw [pow_succ, pow_succ, hr]; ring⟩⟩
          have hpr : p ∣ r := by
            have hdvd : p ∣ r * r := ⟨p ^ (j + 1), by rw [← hr]; ring⟩
            exact (hp.dvd_mul.mp hdvd).elim id id
          rcases hpr with ⟨s, rfl⟩
          refine ⟨s, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) ?_⟩
          calc
            p ^ 2 * p ^ j = p ^ (j + 1 + 1) := by ring
            _ = p * s * (p * s) := hr
            _ = p ^ 2 * (s * s) := by ring
        have hite : (if IsSquare (p ^ (j + 1 + 1)) then 1 else 0) =
            (if IsSquare (p ^ j) then 1 else 0) := by
          by_cases hj : IsSquare (p ^ j)
          · rw [ite_eq_left (hsq2.mpr hj), ite_eq_left hj]
          · rw [ite_eq_right (hsq2.not.mpr hj), ite_eq_right hj]
        have hexp : k + 2 - (j + 1 + 1) = k - j := by omega
        rw [hite, hexp]
      rw [htail, ih, pow_zero, ite_eq_left IsSquare.one, pow_one,
        ite_eq_right hp.prime.not_isSquare, Nat.sub_zero,
        unitaryDivisorCount_prime_pow hp (by omega : k + 2 ≠ 0)]
      omega
  rw [← hconv, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ posSquareIndicator x * unitaryDivisorCount y),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [posSquareIndicator_apply_of_ne_zero hd0]
  by_cases hsq : IsSquare d <;> simp [hsq]

/-- Explicit product evaluation of `ArithmeticFunction.unitaryTotient` over `n.primeFactors`. -/
@[grind =]
theorem unitaryTotient_apply (n : ℕ) :
    unitaryTotient n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, unitaryTotient_eq_prod_primeFactors hn]

/-- At every prime $p$, $\varphi^*(p) = p - 1$. -/
theorem unitaryTotient_prime {p : ℕ} (hp : p.Prime) : unitaryTotient p = p - 1 := by
  simpa using unitaryTotient_apply_prime_pow hp one_ne_zero

/-- Separation witness between `unitaryTotient` and `Nat.totient`:
$\varphi^*(4) = 3 \ne 2 = \varphi(4)$. -/
theorem unitaryTotient_four_ne_totient_four : unitaryTotient 4 ≠ Nat.totient 4 := by
  rw [unitaryTotient_four]
  decide

/-- Commuted unitary divisor-sum identity $\zeta *_u \varphi^* = \mathrm{id}$. -/
@[simp]
theorem unitaryMul_zeta_unitaryTotient : unitaryMul ζ unitaryTotient = .id := by
  rw [unitaryMul_comm, unitaryTotient_unitaryMul_zeta]

/-- Summing $\varphi^*(d)$ over all unitary divisors $d$ of $n$ recovers $n$. -/
theorem sum_unitaryDivisors_unitaryTotient (n : ℕ) :
    ∑ d ∈ n.unitaryDivisors, unitaryTotient d = n := by
  rw [← unitaryMul_zeta_apply, unitaryTotient_unitaryMul_zeta, id_apply]

/-- Unitary Möbius inversion representation of the unitary totient over any ring `R`. -/
theorem coe_unitaryTotient_eq_unitaryMul_coe_id_coe_unitaryMoebius {R : Type*} [Ring R] :
    (unitaryTotient : ArithmeticFunction R) =
      unitaryMul (.id : ArithmeticFunction R) (unitaryMoebius : ArithmeticFunction R) := by
  have h : unitaryMul (unitaryTotient : ArithmeticFunction R) (ζ : ArithmeticFunction R) =
      (.id : ArithmeticFunction R) := by
    rw [← natCoe_unitaryMul, unitaryTotient_unitaryMul_zeta]
  exact unitaryMul_zeta_eq_iff.mp h

end PaperLib.ArithmeticFunction
