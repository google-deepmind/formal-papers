module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum

/-!
# Formal Bell Series, Prime-Power Recurrences, and Derivations of the Dirichlet Algebra

This module develops formal Bell series of arithmetic functions, the prime-power support
embedding and retraction, rational Bell series characterizations of complete multiplicativity and
normalized Hecke eigensequences (two-step prime-power recurrences), local Euler factors for
twisted divisor sums, and pointwise derivations and formal logarithmic derivatives on the
Dirichlet convolution algebra:

1. **Bell series and prime-power support embeddings**: defines `ArithmeticFunction.bellSeries`
   ($B_p(f)(X) = \sum_{k=0}^\infty f(p^k)\,X^k \in R\llbracket X \rrbracket$) and the prime-power
   support embedding `ArithmeticFunction.primePowSupport` ($\Phi_q : R\llbracket X \rrbracket \to
   \mathcal{A}(R)$ for $q > 1$ over any semiring $R$), proves that $B_p$ is a surjective
   $R$-algebra homomorphism at every prime $p$ retracting the ring homomorphism $\Phi_q$ ($q > 1$),
   establishes preservation of Dirichlet inverses, and characterizes equality of multiplicative
   functions via Bell series across primes.
2. **Rational Bell series and Hecke prime-power recurrences**: characterizes completely
   multiplicative functions among multiplicative functions by $(1 - f(p)X)\,B_p(f)(X) = 1$,
   derives closed rational Bell series for $\zeta$, $\mu$, $\mathrm{pow}_k$, $\sigma_k$, and
   Liouville's function $\lambda$, proves the equivalence between two-step prime-power recurrences
   $f(p^{r+2}) = f(p)\,f(p^{r+1}) - w(p)\,f(p^r)$ (and `TauCeti.IsHeckeEigensequence`) and
   quadratic denominators $(1 - f(p)X + w(p)X^2)\,B_p(f)(X) = 1$, and deduces the factored local
   Euler identity for `DirichletCharacter.twistedDivisorSum`.
3. **Dirichlet derivations and formal logarithmic derivatives**: bundles pointwise multiplication
   `ArithmeticFunction.pmulLinearMap` ($\partial_D(f) = D \cdot_{\mathrm{pt}} f$), proves that
   $\partial_D$ is a derivation of $(\mathcal{A}(R), +, *)$ if and only if $D$ is completely
   additive (with the Leibniz rule alone sufficient when addition in $R$ is cancellative), derives
   the power and inverse rules, and constructs the formal logarithmic derivative
   `ArithmeticFunction.logDeriv` ($\mathcal{L}_D(f) = \partial_D(f) * f^{-1}$) converting
   Dirichlet products of units into sums and specializing at $\mathcal{L}_{\log}(\zeta) = \Lambda$.

## Main declarations

* `ArithmeticFunction.bellSeries`, `ArithmeticFunction.primePowSupport`: formal Bell series
  $B_p(f)$ at $p \in \mathbb{N}$ and prime-power support embedding $\Phi_q(F)$.
* `ArithmeticFunction.bellSeriesRingHom`, `ArithmeticFunction.bellSeriesAlgHom`,
  `ArithmeticFunction.primePowSupportRingHom`: bundled ring and $R$-algebra homomorphisms for
  $B_p$ ($p$ prime) and $\Phi_q$ ($q > 1$).
* `ArithmeticFunction.bellSeries_primePowSupport`,
  `ArithmeticFunction.bellSeriesAlgHom_surjective`, `ArithmeticFunction.bellSeries_inverse`,
  `ArithmeticFunction.IsMultiplicative.eq_iff_bellSeries_eq`: retraction, surjectivity, inverse
  preservation, and uniqueness of multiplicative functions from Bell series.
* `ArithmeticFunction.IsMultiplicative.isCompletelyMultiplicative_iff_bellSeries`,
  `ArithmeticFunction.one_sub_X_mul_bellSeries_zeta`, `ArithmeticFunction.bellSeries_moebius`,
  `ArithmeticFunction.one_sub_C_pow_mul_X_mul_bellSeries_pow`,
  `ArithmeticFunction.one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma`,
  `ArithmeticFunction.one_add_X_mul_bellSeries_liouville`: linear rational Bell series and
  classical closed forms.
* `ArithmeticFunction.prime_pow_rec_iff_bellSeries`,
  `ArithmeticFunction.isHeckeEigensequence_iff_bellSeries`,
  `DirichletCharacter.bellSeries_twistedDivisorSum_euler`: quadratic Bell-series recurrence
  characterizations and local Euler factors of twisted divisor sums.
* `ArithmeticFunction.pmulLinearMap`, `ArithmeticFunction.IsCompletelyAdditive.pmulDerivation`,
  `ArithmeticFunction.isCompletelyAdditive_iff_pmul_derivation`,
  `ArithmeticFunction.isCompletelyAdditive_iff_pmul_leibniz`,
  `ArithmeticFunction.IsCompletelyAdditive.pmul_pow`,
  `ArithmeticFunction.IsCompletelyAdditive.pmul_inverse`: pointwise derivations of the Dirichlet
  algebra.
* `ArithmeticFunction.logDeriv`, `ArithmeticFunction.IsCompletelyAdditive.logDeriv_one`,
  `ArithmeticFunction.IsCompletelyAdditive.logDeriv_mul`,
  `ArithmeticFunction.IsCompletelyAdditive.logDeriv_inverse`,
  `ArithmeticFunction.logDeriv_log_zeta`: formal logarithmic derivatives and the von Mangoldt
  identity $\mathcal{L}_{\log}(\zeta) = \Lambda$.
-/

public section
open Finset Nat
namespace ArithmeticFunction
open scoped zeta Moebius sigma omega Omega

/-! ### Formal Bell series and prime-power support embeddings -/

section BellSeriesDefs
/-- The formal Bell series $B_p(f)(X) = \sum_{k=0}^\infty f(p^k)\,X^k$ of an arithmetic function
`f` at a base `p : ℕ`. -/
def bellSeries {R : Type*} [Zero R] (p : ℕ) (f : ArithmeticFunction R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ f (p ^ k)

/-- Definitional unfolding of `ArithmeticFunction.bellSeries`. -/
theorem bellSeries_def {R : Type*} [Zero R] (p : ℕ) (f : ArithmeticFunction R) :
    bellSeries p f = PowerSeries.mk fun k ↦ f (p ^ k) := by rfl

/-- Evaluation of `bellSeries p f` as a formal power series at a monomial exponent
`s : Unit →₀ ℕ`. -/
@[simp, grind =]
theorem bellSeries_apply {R : Type*} [Zero R] (p : ℕ) (f : ArithmeticFunction R)
    (s : Unit →₀ ℕ) : bellSeries p f s = f (p ^ s ()) := by rfl

/-- The `k`-th coefficient of `bellSeries p f` is `f (p ^ k)`. -/
@[simp, grind =]
theorem coeff_bellSeries {R : Type*} [Semiring R] (k p : ℕ) (f : ArithmeticFunction R) :
    PowerSeries.coeff k (bellSeries p f) = f (p ^ k) :=
  PowerSeries.coeff_mk k _

/-- The constant coefficient of `bellSeries p f` is `f 1`. -/
@[simp, grind =]
theorem constantCoeff_bellSeries {R : Type*} [Semiring R] (p : ℕ) (f : ArithmeticFunction R) :
    PowerSeries.constantCoeff (bellSeries p f) = f 1 := by simp [bellSeries]

/-- The Bell series of the zero arithmetic function is `0`. -/
@[simp, grind =]
theorem bellSeries_zero_right {R : Type*} [Zero R] (p : ℕ) :
    bellSeries p (0 : ArithmeticFunction R) = 0 := by funext s; rfl

/-- At base `0`, `bellSeries 0 f` is the constant power series `C (f 1)`. -/
theorem bellSeries_zero_left {R : Type*} [Semiring R] (f : ArithmeticFunction R) :
    bellSeries 0 f = PowerSeries.C (f 1) := by ext (_ | k) <;> simp

/-- At base `1`, every coefficient of `bellSeries 1 f` equals `f 1`. -/
theorem bellSeries_one_left {R : Type*} [Zero R] (f : ArithmeticFunction R) :
    bellSeries 1 f = PowerSeries.mk fun _ ↦ f 1 := by
  funext s; rw [bellSeries_apply, one_pow]; rfl

/-- For any integer `p > 1`, the Bell series of the Dirichlet identity `1` at `p` is `1`. -/
theorem bellSeries_one_right {R : Type*} [Semiring R] {p : ℕ} (hp : 1 < p) :
    bellSeries p (1 : ArithmeticFunction R) = 1 := by
  ext (_ | k)
  · simp
  · rw [coeff_bellSeries, one_apply_ne (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne',
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- At any prime `p`, the Bell series of the Dirichlet identity `1` is `1`. -/
@[simp, grind =]
theorem bellSeries_one {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime) :
    bellSeries p (1 : ArithmeticFunction R) = 1 :=
  bellSeries_one_right hp.one_lt

/-- The prime-power support embedding $\Phi_q : R\llbracket X \rrbracket \to \mathcal{A}(R)$
assigning to a formal power series `F` the arithmetic function supported on `{q ^ k : k ∈ ℕ}` with
value `PowerSeries.coeff k F` at `q ^ k` when `1 < q` (and `0` when `q ≤ 1`). -/
noncomputable def primePowSupport {R : Type*} [Semiring R] (q : ℕ) (F : PowerSeries R) :
    ArithmeticFunction R where
  toFun n :=
    if 1 < q ∧ n ≠ 0 ∧ q ^ Nat.log q n = n then PowerSeries.coeff (Nat.log q n) F else 0
  map_zero' := by simp

/-- Definitional unfolding of `ArithmeticFunction.primePowSupport`. -/
theorem primePowSupport_def {R : Type*} [Semiring R] (q : ℕ) (F : PowerSeries R) :
    primePowSupport q F =
      ⟨fun n ↦
        if 1 < q ∧ n ≠ 0 ∧ q ^ Nat.log q n = n then PowerSeries.coeff (Nat.log q n) F else 0,
       by simp⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.primePowSupport`. -/
theorem primePowSupport_apply {R : Type*} [Semiring R] (q : ℕ) (F : PowerSeries R) (n : ℕ) :
    primePowSupport q F n =
      if 1 < q ∧ n ≠ 0 ∧ q ^ Nat.log q n = n then PowerSeries.coeff (Nat.log q n) F else 0 := by
  rfl

/-- For `1 < q`, evaluating `primePowSupport q F` at `q ^ k` recovers the `k`-th coefficient of
`F`. -/
@[simp, grind =]
theorem primePowSupport_apply_pow {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q)
    (F : PowerSeries R) (k : ℕ) :
    primePowSupport q F (q ^ k) = PowerSeries.coeff k F := by
  have hq0 : q ^ k ≠ 0 := pow_ne_zero k (by omega)
  rw [primePowSupport_apply, ite_eq_left ⟨hq, hq0, by rw [Nat.log_pow hq k]⟩, Nat.log_pow hq k]

/-- Away from powers of `q`, `primePowSupport q F` vanishes. -/
theorem primePowSupport_apply_of_forall_pow_ne {R : Type*} [Semiring R] {q n : ℕ}
    (F : PowerSeries R) (h : ∀ k : ℕ, q ^ k ≠ n) :
    primePowSupport q F n = 0 := by
  rw [primePowSupport_apply, ite_eq_right]
  exact fun ⟨_, _, hk⟩ ↦ h (Nat.log q n) hk

/-- When `q ≤ 1`, `primePowSupport q F` is identically `0`. -/
theorem primePowSupport_of_le_one {R : Type*} [Semiring R] {q : ℕ} (hq : q ≤ 1)
    (F : PowerSeries R) : primePowSupport q F = 0 := by
  ext n; rw [primePowSupport_apply, ite_eq_right (fun h ↦ by omega), zero_apply]

/-- The prime-power support embedding sends `0 : PowerSeries R` to `0 : ArithmeticFunction R`. -/
@[simp, grind =]
theorem primePowSupport_zero_right {R : Type*} [Semiring R] (q : ℕ) :
    primePowSupport q (0 : PowerSeries R) = 0 := by ext n; simp [primePowSupport_apply]
end BellSeriesDefs

/-! ### Bell-series algebra homomorphism, retraction, inverses, and uniqueness -/

section BellSeriesHom
private def powProdEmb {q : ℕ} (hq : 1 < q) : ℕ × ℕ ↪ ℕ × ℕ where
  toFun ij := (q ^ ij.1, q ^ ij.2)
  inj' ij₁ ij₂ h := by
    injection h with h1 h2
    exact Prod.ext (Nat.pow_right_injective hq h1) (Nat.pow_right_injective hq h2)

@[simp]
private lemma powProdEmb_apply {q : ℕ} (hq : 1 < q) (ij : ℕ × ℕ) :
    powProdEmb hq ij = (q ^ ij.1, q ^ ij.2) := rfl

private lemma map_powProdEmb_subset {q : ℕ} (hq : 1 < q) (k : ℕ) :
    (Finset.antidiagonal k).map (powProdEmb hq) ⊆ (q ^ k).divisorsAntidiagonal := by
  intro ab hab
  rcases Finset.mem_map.mp hab with ⟨⟨i, j⟩, hij, rfl⟩
  rw [Finset.mem_antidiagonal] at hij
  rw [Nat.mem_divisorsAntidiagonal, powProdEmb_apply]
  exact ⟨by rw [← _root_.pow_add, hij], pow_ne_zero k (by omega)⟩

private lemma map_powProdEmb_eq_of_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Finset.antidiagonal k).map (powProdEmb hp.one_lt) = (p ^ k).divisorsAntidiagonal := by
  refine Finset.Subset.antisymm (map_powProdEmb_subset hp.one_lt k) fun ⟨a, b⟩ hab ↦ ?_
  rw [Nat.mem_divisorsAntidiagonal] at hab
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨b, hab.1.symm⟩
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ i, by rw [mul_comm, hab.1]⟩
  rw [← _root_.pow_add] at hab
  have hij : i + j = k := Nat.pow_right_injective hp.one_lt hab.1
  exact Finset.mem_map.mpr ⟨(i, j), Finset.mem_antidiagonal.mpr hij, rfl⟩

/-- Bell series commute with pointwise addition of arithmetic functions. -/
@[simp, grind =]
theorem bellSeries_add {R : Type*} [Semiring R] (p : ℕ) (f g : ArithmeticFunction R) :
    bellSeries p (f + g) = bellSeries p f + bellSeries p g := by ext k; simp

/-- Bell series commute with scalar multiplication. -/
@[simp, grind =]
theorem bellSeries_smul {S R : Type*} [Semiring S] [Semiring R] [Module S R] (p : ℕ) (c : S)
    (f : ArithmeticFunction R) : bellSeries p (c • f) = c • bellSeries p f := by ext k; simp

/-- Bell series commute with negation over a ring. -/
@[simp, grind =]
theorem bellSeries_neg {R : Type*} [Ring R] (p : ℕ) (f : ArithmeticFunction R) :
    bellSeries p (-f) = -bellSeries p f := by ext k; simp

/-- Bell series commute with subtraction over a ring. -/
@[simp, grind =]
theorem bellSeries_sub {R : Type*} [Ring R] (p : ℕ) (f g : ArithmeticFunction R) :
    bellSeries p (f - g) = bellSeries p f - bellSeries p g := by ext k; simp

/-- At any prime `p`, the Bell series of a Dirichlet convolution `f * g` is the product of the
Bell series `bellSeries p f * bellSeries p g`. -/
@[simp, grind =]
theorem bellSeries_mul {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime)
    (f g : ArithmeticFunction R) :
    bellSeries p (f * g) = bellSeries p f * bellSeries p g := by
  ext k
  rw [coeff_bellSeries, ArithmeticFunction.mul_apply, PowerSeries.coeff_mul,
    ← map_powProdEmb_eq_of_prime hp k, Finset.sum_map]
  exact Finset.sum_congr rfl fun ij _ ↦ by simp

/-- At any prime `p`, the Bell series map `f ↦ bellSeries p f` bundled as a ring homomorphism
`ArithmeticFunction R →+* PowerSeries R`. -/
def bellSeriesRingHom (R : Type*) [Semiring R] {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction R →+* PowerSeries R where
  toFun := bellSeries p
  map_one' := bellSeries_one hp
  map_mul' := bellSeries_mul hp
  map_zero' := bellSeries_zero_right p
  map_add' := bellSeries_add p

/-- Definitional unfolding of `ArithmeticFunction.bellSeriesRingHom`. -/
theorem bellSeriesRingHom_def (R : Type*) [Semiring R] {p : ℕ} (hp : p.Prime) :
    bellSeriesRingHom R hp =
      { toFun := bellSeries p, map_one' := bellSeries_one hp, map_mul' := bellSeries_mul hp,
        map_zero' := bellSeries_zero_right p, map_add' := bellSeries_add p } := by rfl

/-- Application of `ArithmeticFunction.bellSeriesRingHom` agrees with
`ArithmeticFunction.bellSeries`. -/
@[simp, grind =]
theorem bellSeriesRingHom_apply {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime)
    (f : ArithmeticFunction R) : bellSeriesRingHom R hp f = bellSeries p f := by rfl

/-- At any prime `p`, Bell series commute with Dirichlet convolution powers `f ^ m`. -/
@[simp, grind =]
theorem bellSeries_pow {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime)
    (f : ArithmeticFunction R) (m : ℕ) : bellSeries p (f ^ m) = bellSeries p f ^ m :=
  map_pow (bellSeriesRingHom R hp) f m

/-- At any prime `p` over a commutative semiring `R`, the Bell series map bundled as an
`R`-algebra homomorphism `ArithmeticFunction R →ₐ[R] PowerSeries R`. -/
def bellSeriesAlgHom (R : Type*) [CommSemiring R] {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction R →ₐ[R] PowerSeries R where
  toRingHom := bellSeriesRingHom R hp
  commutes' c := by
    rw [RingHom.toFun_eq_coe, bellSeriesRingHom_apply, Algebra.algebraMap_eq_smul_one,
      bellSeries_smul, bellSeries_one hp, Algebra.algebraMap_eq_smul_one]

/-- Definitional unfolding of `ArithmeticFunction.bellSeriesAlgHom`. -/
theorem bellSeriesAlgHom_def (R : Type*) [CommSemiring R] {p : ℕ} (hp : p.Prime) :
    bellSeriesAlgHom R hp =
      { toRingHom := bellSeriesRingHom R hp
        commutes' := fun c ↦ by
          rw [RingHom.toFun_eq_coe, bellSeriesRingHom_apply, Algebra.algebraMap_eq_smul_one,
            bellSeries_smul, bellSeries_one hp, Algebra.algebraMap_eq_smul_one] } := by rfl

/-- Application of `ArithmeticFunction.bellSeriesAlgHom` agrees with
`ArithmeticFunction.bellSeries`. -/
@[simp, grind =]
theorem bellSeriesAlgHom_apply {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (f : ArithmeticFunction R) : bellSeriesAlgHom R hp f = bellSeries p f := by rfl

/-- For `1 < q`, `primePowSupport q` sends `1 : PowerSeries R` to `1 : ArithmeticFunction R`. -/
theorem primePowSupport_one {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q) :
    primePowSupport q (1 : PowerSeries R) = 1 := by
  ext n
  by_cases hn : ∃ k : ℕ, q ^ k = n
  · rcases hn with ⟨_ | k, rfl⟩
    · rw [primePowSupport_apply_pow hq, PowerSeries.coeff_zero_one, _root_.pow_zero, one_one]
    · rw [primePowSupport_apply_pow hq, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k),
        one_apply_ne (one_lt_pow₀ hq (Nat.succ_ne_zero k)).ne']
  · push Not at hn
    have hn1 : n ≠ 1 := fun h1 ↦ hn 0 (by simp [h1])
    rw [primePowSupport_apply_of_forall_pow_ne 1 hn, one_apply_ne hn1]

/-- `primePowSupport q` commutes with addition of formal power series. -/
theorem primePowSupport_add {R : Type*} [Semiring R] (q : ℕ) (F G : PowerSeries R) :
    primePowSupport q (F + G) = primePowSupport q F + primePowSupport q G := by
  ext n
  rw [primePowSupport_apply, add_apply, primePowSupport_apply, primePowSupport_apply]
  split_ifs <;> simp

/-- `primePowSupport q` commutes with scalar multiplication. -/
theorem primePowSupport_smul {S R : Type*} [Semiring S] [Semiring R] [Module S R] (q : ℕ)
    (c : S) (F : PowerSeries R) :
    primePowSupport q (c • F) = c • primePowSupport q F := by
  ext n
  rw [primePowSupport_apply, smul_apply, primePowSupport_apply]
  split_ifs <;> simp

/-- For every integer `q > 1`, `primePowSupport q` sends Cauchy products in `PowerSeries R` to
Dirichlet convolutions in `ArithmeticFunction R`. -/
theorem primePowSupport_mul {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q)
    (F G : PowerSeries R) :
    primePowSupport q (F * G) = primePowSupport q F * primePowSupport q G := by
  ext n
  by_cases hn : ∃ k : ℕ, q ^ k = n
  · rcases hn with ⟨k, rfl⟩
    rw [primePowSupport_apply_pow hq, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply,
      ← Finset.sum_subset (map_powProdEmb_subset hq k), Finset.sum_map]
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [powProdEmb_apply, primePowSupport_apply_pow hq, primePowSupport_apply_pow hq]
    · rintro ⟨a, b⟩ hab hnotmem
      rw [Nat.mem_divisorsAntidiagonal] at hab
      by_cases ha : ∃ i : ℕ, q ^ i = a
      · by_cases hb : ∃ j : ℕ, q ^ j = b
        · rcases ha with ⟨i, rfl⟩
          rcases hb with ⟨j, rfl⟩
          rw [← _root_.pow_add] at hab
          have hij : i + j = k := Nat.pow_right_injective hq hab.1
          exact (hnotmem (Finset.mem_map.mpr
            ⟨(i, j), Finset.mem_antidiagonal.mpr hij, rfl⟩)).elim
        · push Not at hb
          rw [primePowSupport_apply_of_forall_pow_ne G hb, mul_zero]
      · push Not at ha
        rw [primePowSupport_apply_of_forall_pow_ne F ha, zero_mul]
  · push Not at hn
    rw [primePowSupport_apply_of_forall_pow_ne (F * G) hn, ArithmeticFunction.mul_apply]
    symm
    refine Finset.sum_eq_zero fun x hab ↦ ?_
    rcases x with ⟨a, b⟩
    rw [Nat.mem_divisorsAntidiagonal] at hab
    by_cases ha : ∃ i : ℕ, q ^ i = a
    · by_cases hb : ∃ j : ℕ, q ^ j = b
      · rcases ha with ⟨i, rfl⟩
        rcases hb with ⟨j, rfl⟩
        exact (hn (i + j) (by rw [_root_.pow_add, hab.1])).elim
      · push Not at hb
        rw [primePowSupport_apply_of_forall_pow_ne G hb, mul_zero]
    · push Not at ha
      rw [primePowSupport_apply_of_forall_pow_ne F ha, zero_mul]

/-- For every integer `q > 1`, `primePowSupport q` bundled as a ring homomorphism
`PowerSeries R →+* ArithmeticFunction R`. -/
noncomputable def primePowSupportRingHom (R : Type*) [Semiring R] {q : ℕ} (hq : 1 < q) :
    PowerSeries R →+* ArithmeticFunction R where
  toFun := primePowSupport q
  map_one' := primePowSupport_one hq
  map_mul' := primePowSupport_mul hq
  map_zero' := primePowSupport_zero_right q
  map_add' := primePowSupport_add q

/-- Definitional unfolding of `ArithmeticFunction.primePowSupportRingHom`. -/
theorem primePowSupportRingHom_def (R : Type*) [Semiring R] {q : ℕ} (hq : 1 < q) :
    primePowSupportRingHom R hq =
      { toFun := primePowSupport q, map_one' := primePowSupport_one hq,
        map_mul' := primePowSupport_mul hq, map_zero' := primePowSupport_zero_right q,
        map_add' := primePowSupport_add q } := by rfl

/-- Application of `ArithmeticFunction.primePowSupportRingHom` agrees with
`ArithmeticFunction.primePowSupport`. -/
@[simp, grind =]
theorem primePowSupportRingHom_apply {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q)
    (F : PowerSeries R) : primePowSupportRingHom R hq F = primePowSupport q F := by rfl

/-- Retraction identity $B_q(\Phi_q(F)) = F$ for every integer `q > 1` and formal power series
`F`. -/
@[simp, grind =]
theorem bellSeries_primePowSupport {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q)
    (F : PowerSeries R) : bellSeries q (primePowSupport q F) = F := by
  ext k; rw [coeff_bellSeries, primePowSupport_apply_pow hq]

/-- For every integer `q > 1`, `primePowSupport q` is injective. -/
theorem primePowSupport_injective {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q) :
    Function.Injective (primePowSupport q : PowerSeries R → ArithmeticFunction R) :=
  Function.LeftInverse.injective (bellSeries_primePowSupport hq)

/-- For every integer `q > 1`, `bellSeries q` is surjective onto `PowerSeries R`. -/
theorem bellSeries_surjective {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q) :
    Function.Surjective (bellSeries q : ArithmeticFunction R → PowerSeries R) :=
  fun F ↦ ⟨primePowSupport q F, bellSeries_primePowSupport hq F⟩

/-- At every prime `p`, the `R`-algebra homomorphism `bellSeriesAlgHom R hp` is surjective. -/
theorem bellSeriesAlgHom_surjective (R : Type*) [CommSemiring R] {p : ℕ} (hp : p.Prime) :
    Function.Surjective (bellSeriesAlgHom R hp) :=
  bellSeries_surjective hp.one_lt

/-- At any prime `p`, the Bell series of an inverse unit `↑u⁻¹` is a left inverse to the Bell
series of `↑u`. -/
theorem bellSeries_unit_inv_mul {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime)
    (u : (ArithmeticFunction R)ˣ) :
    bellSeries p (↑u⁻¹ : ArithmeticFunction R) * bellSeries p (u : ArithmeticFunction R) = 1 := by
  rw [← bellSeries_mul hp, Units.inv_mul, bellSeries_one hp]

/-- At any prime `p`, the Bell series of an inverse unit `↑u⁻¹` is a right inverse to the Bell
series of `↑u`. -/
theorem bellSeries_mul_unit_inv {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime)
    (u : (ArithmeticFunction R)ˣ) :
    bellSeries p (u : ArithmeticFunction R) * bellSeries p (↑u⁻¹ : ArithmeticFunction R) = 1 := by
  rw [← bellSeries_mul hp, Units.mul_inv, bellSeries_one hp]

/-- Over a commutative ring `R`, for any prime `p` and any `f : ArithmeticFunction R` with
`IsUnit (f 1)`, the Bell series of `Ring.inverse f` equals `Ring.inverse (bellSeries p f)`. -/
theorem bellSeries_inverse {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {f : ArithmeticFunction R} (hf : IsUnit (f 1)) :
    bellSeries p (Ring.inverse f) = Ring.inverse (bellSeries p f) := by
  obtain ⟨u, rfl⟩ := isUnit_iff_isUnit_apply_one.mpr hf
  have hunit : IsUnit (bellSeries p (u : ArithmeticFunction R)) :=
    isUnit_iff_exists_inv.mpr ⟨bellSeries p (↑u⁻¹ : ArithmeticFunction R),
      bellSeries_mul_unit_inv hp u⟩
  rw [Ring.inverse_unit]
  exact ((Ring.eq_mul_inverse_iff_mul_eq (bellSeries p (↑u⁻¹ : ArithmeticFunction R)) 1
    (bellSeries p (u : ArithmeticFunction R)) hunit).mpr
    (bellSeries_unit_inv_mul hp u)).trans (one_mul _)

/-- Over a commutative monoid with zero, two multiplicative arithmetic functions are equal if and
only if their Bell series agree at every prime `p`. -/
theorem IsMultiplicative.eq_iff_bellSeries_eq {R : Type*} [CommMonoidWithZero R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    f = g ↔ ∀ p : ℕ, p.Prime → bellSeries p f = bellSeries p g := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg]
  refine ⟨fun h p hp ↦ funext fun s ↦ h p (s ()) hp, fun h p k hp ↦ ?_⟩
  simpa using congrFun (h p hp) (Finsupp.single () k)
end BellSeriesHom

/-! ### Rational Bell series and quadratic Hecke prime-power recurrences -/

section RationalBellSeries
private lemma one_sub_C_mul_X_mul_eq_one_iff {R : Type*} [Ring R] (c : R) (F : PowerSeries R)
    (h0 : PowerSeries.coeff 0 F = 1) :
    (1 - PowerSeries.C c * PowerSeries.X) * F = 1 ↔
      ∀ k : ℕ, PowerSeries.coeff (k + 1) F = c * PowerSeries.coeff k F := by
  have hexp : (1 - PowerSeries.C c * PowerSeries.X) * F =
      F - PowerSeries.C c * (F * PowerSeries.X) := by
    rw [sub_mul, one_mul, mul_assoc, PowerSeries.X_mul]
  rw [hexp, PowerSeries.ext_iff]
  refine ⟨fun h k ↦ ?_, fun h n ↦ ?_⟩
  · have hk := h (k + 1)
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k)] at hk
    exact sub_eq_zero.mp hk
  · cases n with
    | zero =>
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero,
        h0, PowerSeries.coeff_zero_one]
    | succ k =>
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X, h k, sub_self,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

private lemma quadratic_mul_eq_one_iff {R : Type*} [Ring R] (a b : R) (F : PowerSeries R)
    (h0 : PowerSeries.coeff 0 F = 1) (h1 : PowerSeries.coeff 1 F = a) :
    (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) * F = 1 ↔
      ∀ r : ℕ, PowerSeries.coeff (r + 2) F =
        a * PowerSeries.coeff (r + 1) F - b * PowerSeries.coeff r F := by
  have hexp : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) * F =
      F - PowerSeries.C a * (F * PowerSeries.X) +
        PowerSeries.C b * (F * PowerSeries.X ^ 2) := by
    rw [add_mul, sub_mul, one_mul, mul_assoc, PowerSeries.X_mul, mul_assoc,
      PowerSeries.X_pow_mul]
  rw [hexp, PowerSeries.ext_iff]
  refine ⟨fun h r ↦ ?_, fun h n ↦ ?_⟩
  · have hr := h (r + 2)
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_one,
      ite_eq_right (by omega)] at hr
    rw [← sub_eq_zero]
    calc
      PowerSeries.coeff (r + 2) F -
          (a * PowerSeries.coeff (r + 1) F - b * PowerSeries.coeff r F)
        = PowerSeries.coeff (r + 2) F - a * PowerSeries.coeff (r + 1) F +
            b * PowerSeries.coeff r F := by abel
      _ = 0 := hr
  · rcases n with _ | _ | r
    · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_X_pow',
        ite_eq_right (by omega), mul_zero, mul_zero, sub_zero, add_zero, h0,
        PowerSeries.coeff_zero_one]
    · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
        ite_eq_right (by omega), mul_zero, add_zero, h1, h0, mul_one, sub_self,
        PowerSeries.coeff_one, ite_eq_right (by omega)]
    · change PowerSeries.coeff (r + 2)
          (F - PowerSeries.C a * (F * PowerSeries.X) +
            PowerSeries.C b * (F * PowerSeries.X ^ 2)) =
        PowerSeries.coeff (r + 2) 1
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow, h r,
        PowerSeries.coeff_one, ite_eq_right (by omega)]
      abel

/-- Every completely multiplicative arithmetic function `f` valued in a ring `R` satisfies
`(1 - C (f p) * X) * bellSeries p f = 1` for every `p : ℕ`. -/
theorem IsCompletelyMultiplicative.one_sub_C_mul_X_mul_bellSeries {R : Type*} [Ring R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) (p : ℕ) :
    (1 - PowerSeries.C (f p) * PowerSeries.X) * bellSeries p f = 1 := by
  rw [one_sub_C_mul_X_mul_eq_one_iff (f p) (bellSeries p f) (by simp [hf.map_one])]
  intro k
  rw [coeff_bellSeries, coeff_bellSeries, _root_.pow_succ', hf.map_mul]

/-- Over a commutative ring `R`, a multiplicative arithmetic function `f` is completely
multiplicative if and only if `(1 - C (f p) * X) * bellSeries p f = 1` for every prime `p`. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_bellSeries {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔
      ∀ p : ℕ, p.Prime → (1 - PowerSeries.C (f p) * PowerSeries.X) * bellSeries p f = 1 := by
  rw [hf.isCompletelyMultiplicative_iff_prime_pow]
  refine ⟨fun h p hp ↦ ?_, fun h p k hp ↦ ?_⟩
  · rw [one_sub_C_mul_X_mul_eq_one_iff (f p) (bellSeries p f) (by simp [hf.map_one])]
    intro k
    rw [coeff_bellSeries, coeff_bellSeries, h p (k + 1) hp, h p k hp, _root_.pow_succ']
  · have hp' := (one_sub_C_mul_X_mul_eq_one_iff (f p) (bellSeries p f)
      (by simp [hf.map_one])).mp (h p hp)
    induction k with
    | zero => simp [hf.map_one]
    | succ k ih =>
      have hk := hp' k
      rw [coeff_bellSeries, coeff_bellSeries] at hk
      rw [hk, ih, _root_.pow_succ']

/-- At every prime `p`, the Bell series of `ζ` satisfies `(1 - X) * bellSeries p ζ = 1`. -/
theorem one_sub_X_mul_bellSeries_zeta {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction R) = 1 := by
  have hζ : (ζ : ArithmeticFunction R).IsCompletelyMultiplicative :=
    isCompletelyMultiplicative_zeta.natCast
  have hp0 : p ≠ 0 := hp.ne_zero
  simpa [hp0] using hζ.one_sub_C_mul_X_mul_bellSeries p

/-- At every prime `p` over a commutative ring `R`, the Bell series of the Möbius function `μ` is
`1 - X`. -/
@[simp, grind =]
theorem bellSeries_moebius {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) :
    bellSeries p (μ : ArithmeticFunction R) = 1 - PowerSeries.X := by
  calc
    bellSeries p (μ : ArithmeticFunction R)
      = ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction R)) *
          bellSeries p (μ : ArithmeticFunction R) := by
            rw [one_sub_X_mul_bellSeries_zeta hp, one_mul]
    _ = (1 - PowerSeries.X) *
          bellSeries p ((ζ : ArithmeticFunction R) * (μ : ArithmeticFunction R)) := by
            rw [mul_assoc, bellSeries_mul hp]
    _ = 1 - PowerSeries.X := by
            rw [coe_zeta_mul_coe_moebius, bellSeries_one hp, mul_one]

/-- At every prime `p`, the Bell series of `pow k` satisfies
`(1 - C (p ^ k) * X) * bellSeries p (pow k) = 1`. -/
theorem one_sub_C_pow_mul_X_mul_bellSeries_pow {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) *
      bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction R) = 1 := by
  have hpow : (ArithmeticFunction.pow k : ArithmeticFunction R).IsCompletelyMultiplicative :=
    (isCompletelyMultiplicative_pow k).natCast
  have hp0 : p ≠ 0 := hp.ne_zero
  simpa [hp0] using hpow.one_sub_C_mul_X_mul_bellSeries p

/-- At every prime `p` over a commutative ring `R`, the Bell series of the divisor power sum `σ k`
satisfies `(1 - X) * (1 - C (p ^ k) * X) * bellSeries p (σ k) = 1`. -/
theorem one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma {R : Type*} [CommRing R]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) *
      bellSeries p (σ k : ArithmeticFunction R) = 1 := by
  have hσ : (σ k : ArithmeticFunction R) =
      (ζ : ArithmeticFunction R) * (ArithmeticFunction.pow k : ArithmeticFunction R) := by
    rw [← natCoe_mul, zeta_mul_pow_eq_sigma]
  rw [hσ, bellSeries_mul hp]
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) *
        (bellSeries p (ζ : ArithmeticFunction R) *
          bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction R))
      = ((1 - PowerSeries.X) * bellSeries p (ζ : ArithmeticFunction R)) *
          ((1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) *
            bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction R)) := by ring
    _ = 1 * 1 := by
        rw [one_sub_X_mul_bellSeries_zeta hp, one_sub_C_pow_mul_X_mul_bellSeries_pow hp k]
    _ = 1 := mul_one 1

/-- At every prime `p`, the Bell series of Liouville's function satisfies
`(1 + X) * bellSeries p liouville = 1`. -/
theorem one_add_X_mul_bellSeries_liouville {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) :
    (1 + PowerSeries.X) * bellSeries p (liouville : ArithmeticFunction R) = 1 := by
  have hliouv : (liouville : ArithmeticFunction R).IsCompletelyMultiplicative :=
    isCompletelyMultiplicative_liouville.intCast
  have hval : (liouville : ArithmeticFunction R) p = -1 := by
    rw [intCoe_apply, liouville_apply hp.ne_zero, cardFactors_apply_prime hp, _root_.pow_one,
      Int.cast_neg, Int.cast_one]
  simpa [hval, sub_neg_eq_add] using hliouv.one_sub_C_mul_X_mul_bellSeries p

/-- Local single-base equivalence: for any arithmetic function `f` over a ring `R` with `f 1 = 1`
and any `p : ℕ`, `w : R`, `f` satisfies the two-step recurrence
`f (p ^ (r + 2)) = f p * f (p ^ (r + 1)) - w * f (p ^ r)` for all `r : ℕ` if and only if
`(1 - C (f p) * X + C w * X ^ 2) * bellSeries p f = 1`. -/
theorem prime_pow_rec_iff_bellSeries {R : Type*} [Ring R] {f : ArithmeticFunction R}
    (hf1 : f 1 = 1) (p : ℕ) (w : R) :
    (∀ r : ℕ, f (p ^ (r + 2)) = f p * f (p ^ (r + 1)) - w * f (p ^ r)) ↔
      (1 - PowerSeries.C (f p) * PowerSeries.X + PowerSeries.C w * PowerSeries.X ^ 2) *
        bellSeries p f = 1 := by
  symm
  rw [quadratic_mul_eq_one_iff (f p) w (bellSeries p f) (by simp [hf1]) (by simp)]
  simp only [coeff_bellSeries]

/-- Over a ring `R`, an arithmetic function `f` is a normalized Hecke eigensequence
`TauCeti.IsHeckeEigensequence w f` if and only if `f` is multiplicative and
`(1 - C (f p) * X + C (w p) * X ^ 2) * bellSeries p f = 1` at every prime `p`. -/
theorem isHeckeEigensequence_iff_bellSeries {R : Type*} [Ring R] {f : ArithmeticFunction R}
    (w : ℕ → R) :
    TauCeti.IsHeckeEigensequence w f ↔
      f.IsMultiplicative ∧
        ∀ p : ℕ, p.Prime →
          (1 - PowerSeries.C (f p) * PowerSeries.X + PowerSeries.C (w p) * PowerSeries.X ^ 2) *
            bellSeries p f = 1 := by
  rw [TauCeti.isHeckeEigensequence_iff_mul_of_coprime_and_prime_pow]
  constructor
  · rintro ⟨h1, -, hmul, hrec⟩
    exact ⟨⟨h1, fun {u v} huv ↦ hmul u v huv⟩,
      fun p hp ↦ (prime_pow_rec_iff_bellSeries h1 p (w p)).mp (hrec p hp)⟩
  · rintro ⟨hmul, hbell⟩
    exact ⟨hmul.map_one, fun _ _ ↦ by simp, fun _ _ huv ↦ hmul.map_mul_of_coprime huv,
      fun p hp ↦ (prime_pow_rec_iff_bellSeries hmul.map_one p (w p)).mpr (hbell p hp)⟩

/-- Over any nontrivial commutative ring `R`, there exists a normalized Hecke eigensequence
(`σ 0` with weight `w = 1`, hence multiplicative with a two-step prime-power recurrence) that is
not completely multiplicative. -/
theorem exists_isHeckeEigensequence_and_not_isCompletelyMultiplicative (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ (f : ArithmeticFunction R) (w : ℕ → R),
      TauCeti.IsHeckeEigensequence w f ∧ ¬ f.IsCompletelyMultiplicative := by
  refine ⟨(σ 0 : ArithmeticFunction R), fun _ ↦ 1, ?_, ?_⟩
  · rw [isHeckeEigensequence_iff_bellSeries]
    refine ⟨isMultiplicative_sigma.natCast, fun p hp ↦ ?_⟩
    have hσp : (σ 0 : ArithmeticFunction R) p = 2 := by
      have hp1 := sigma_zero_apply_prime_pow (i := 1) hp
      rw [_root_.pow_one] at hp1
      rw [natCoe_apply, hp1]; norm_num
    have hfac : 1 - PowerSeries.C ((σ 0 : ArithmeticFunction R) p) * PowerSeries.X +
        PowerSeries.C (1 : R) * PowerSeries.X ^ 2 =
        (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ 0) * PowerSeries.X) := by
      rw [hσp, _root_.pow_zero, map_one, map_ofNat]
      ring
    rw [hfac]
    exact one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma hp 0
  · intro hcm
    have h22 := hcm.map_mul 2 2
    have hσ2 : σ 0 2 = 2 := by decide
    have hσ4 : σ 0 (2 * 2) = 3 := by decide
    rw [natCoe_apply, natCoe_apply, hσ4, hσ2] at h22
    have h1 : (1 : R) = 0 := by
      push_cast at h22
      linear_combination -h22
    exact one_ne_zero h1
end RationalBellSeries
end ArithmeticFunction

namespace DirichletCharacter
open ArithmeticFunction

/-- Factored local Euler identity for the Bell series of `twistedDivisorSum e psi phi` at any
prime `p`:
`(1 - C (psi p) * X) * (1 - C (phi p * p ^ e) * X) * bellSeries p (twistedDivisorSum e psi phi) =
1`. -/
theorem bellSeries_twistedDivisorSum_euler {R : Type*} [CommRing R] {u v : ℕ} (e : ℕ)
    (psi : DirichletCharacter R u) (phi : DirichletCharacter R v) {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.C (psi p) * PowerSeries.X) *
      (1 - PowerSeries.C (phi p * (p : R) ^ e) * PowerSeries.X) *
      bellSeries p (twistedDivisorSum e psi phi) = 1 := by
  have hconv : twistedDivisorSum e psi phi =
      toArithmeticFunction (psi ·) *
        (toArithmeticFunction (phi ·)).pmul (ArithmeticFunction.pow e : ArithmeticFunction R) := by
    ext n
    rw [twistedDivisorSum_apply, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' fun a b ↦
        toArithmeticFunction (psi ·) a *
          ((toArithmeticFunction (phi ·)).pmul
            (ArithmeticFunction.pow e : ArithmeticFunction R)) b]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hn : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdiv_pos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd_pos
    simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.pow_apply]
    rw [← psi.apply_eq_toArithmeticFunction_apply hdiv_pos.ne',
      ← phi.apply_eq_toArithmeticFunction_apply hd_pos.ne']
    simp [hd_pos.ne', mul_assoc]
  have hpsi_cm := psi.isCompletelyMultiplicative_toArithmeticFunction
  have hphi_cm : ((toArithmeticFunction (phi ·)).pmul
      (ArithmeticFunction.pow e : ArithmeticFunction R)).IsCompletelyMultiplicative :=
    phi.isCompletelyMultiplicative_toArithmeticFunction.pmul
      (isCompletelyMultiplicative_pow e).natCast
  have hpsi_p : toArithmeticFunction (psi ·) p = psi p :=
    (psi.apply_eq_toArithmeticFunction_apply hp.ne_zero).symm
  have hphi_p : ((toArithmeticFunction (phi ·)).pmul
      (ArithmeticFunction.pow e : ArithmeticFunction R)) p = phi p * (p : R) ^ e := by
    rw [ArithmeticFunction.pmul_apply, ← phi.apply_eq_toArithmeticFunction_apply hp.ne_zero,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
      ite_eq_right (fun h ↦ hp.ne_zero h.2), Nat.cast_pow]
  have he1 : (1 - PowerSeries.C (psi p) * PowerSeries.X) *
      bellSeries p (toArithmeticFunction (psi ·)) = 1 := by
    rw [← hpsi_p]; exact hpsi_cm.one_sub_C_mul_X_mul_bellSeries p
  have he2 : (1 - PowerSeries.C (phi p * (p : R) ^ e) * PowerSeries.X) *
      bellSeries p ((toArithmeticFunction (phi ·)).pmul
        (ArithmeticFunction.pow e : ArithmeticFunction R)) = 1 := by
    rw [← hphi_p]; exact hphi_cm.one_sub_C_mul_X_mul_bellSeries p
  rw [hconv, bellSeries_mul hp]
  calc
    (1 - PowerSeries.C (psi p) * PowerSeries.X) *
        (1 - PowerSeries.C (phi p * (p : R) ^ e) * PowerSeries.X) *
        (bellSeries p (toArithmeticFunction (psi ·)) *
          bellSeries p ((toArithmeticFunction (phi ·)).pmul
            (ArithmeticFunction.pow e : ArithmeticFunction R)))
      = ((1 - PowerSeries.C (psi p) * PowerSeries.X) *
          bellSeries p (toArithmeticFunction (psi ·))) *
          ((1 - PowerSeries.C (phi p * (p : R) ^ e) * PowerSeries.X) *
            bellSeries p ((toArithmeticFunction (phi ·)).pmul
              (ArithmeticFunction.pow e : ArithmeticFunction R))) := by ring
    _ = 1 * 1 := by rw [he1, he2]
    _ = 1 := mul_one 1

end DirichletCharacter

namespace ArithmeticFunction
open scoped zeta Moebius sigma omega Omega

/-! ### Derivations and formal logarithmic derivatives on the Dirichlet algebra -/

section DirichletDerivation
/-- Pointwise left multiplication `f ↦ D.pmul f` bundled as an `R`-linear endomorphism of
`ArithmeticFunction R`. -/
def pmulLinearMap {R : Type*} [CommSemiring R] (D : ArithmeticFunction R) :
    ArithmeticFunction R →ₗ[R] ArithmeticFunction R where
  toFun := D.pmul
  map_add' := pmul_add D
  map_smul' := pmul_smul D

/-- Definitional unfolding of `ArithmeticFunction.pmulLinearMap`. -/
theorem pmulLinearMap_def {R : Type*} [CommSemiring R] (D : ArithmeticFunction R) :
    pmulLinearMap D =
      { toFun := D.pmul, map_add' := pmul_add D, map_smul' := pmul_smul D } := by rfl

/-- Application of `ArithmeticFunction.pmulLinearMap D` to `f` is `D.pmul f`. -/
@[simp, grind =]
theorem pmulLinearMap_apply {R : Type*} [CommSemiring R] (D f : ArithmeticFunction R) :
    pmulLinearMap D f = D.pmul f := by rfl

/-- Pointwise multiplication by a completely additive arithmetic function `D` annihilates the
Dirichlet identity `1`. -/
theorem IsCompletelyAdditive.pmul_one_eq_zero {R : Type*} [Semiring R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) :
    D.pmul (1 : ArithmeticFunction R) = 0 := by
  ext n
  by_cases hn : n = 1
  · subst hn; simp [hD.map_one]
  · simp [hn]

/-- Over a commutative semiring, pointwise multiplication by a completely additive arithmetic
function `D` satisfies the Leibniz rule with respect to Dirichlet convolution. -/
theorem IsCompletelyAdditive.pmul_mul {R : Type*} [CommSemiring R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) (f g : ArithmeticFunction R) :
    D.pmul (f * g) = D.pmul f * g + f * D.pmul g := by
  simpa only [pmul_comm D] using hD.mul_pmul f g

/-- Pointwise multiplication `f ↦ D.pmul f` by a completely additive arithmetic function `D`
bundled as an `R`-derivation `Derivation R (ArithmeticFunction R) (ArithmeticFunction R)`. -/
def IsCompletelyAdditive.pmulDerivation {R : Type*} [CommSemiring R]
    (D : ArithmeticFunction R) (hD : D.IsCompletelyAdditive) :
    Derivation R (ArithmeticFunction R) (ArithmeticFunction R) where
  toLinearMap := pmulLinearMap D
  map_one_eq_zero' := by rw [pmulLinearMap_apply, hD.pmul_one_eq_zero]
  leibniz' f g := by
    rw [pmulLinearMap_apply, pmulLinearMap_apply, pmulLinearMap_apply, smul_eq_mul, smul_eq_mul,
      hD.pmul_mul f g, add_comm, mul_comm g (D.pmul f)]

/-- Definitional unfolding of `ArithmeticFunction.IsCompletelyAdditive.pmulDerivation`. -/
theorem IsCompletelyAdditive.pmulDerivation_def {R : Type*} [CommSemiring R]
    (D : ArithmeticFunction R) (hD : D.IsCompletelyAdditive) :
    IsCompletelyAdditive.pmulDerivation D hD =
      { toLinearMap := pmulLinearMap D
        map_one_eq_zero' := by rw [pmulLinearMap_apply, hD.pmul_one_eq_zero]
        leibniz' := fun f g ↦ by
          rw [pmulLinearMap_apply, pmulLinearMap_apply, pmulLinearMap_apply, smul_eq_mul,
            smul_eq_mul, hD.pmul_mul f g, add_comm, mul_comm g (D.pmul f)] } := by rfl

/-- Application of `IsCompletelyAdditive.pmulDerivation D hD` to `f` is `D.pmul f`. -/
@[simp, grind =]
theorem IsCompletelyAdditive.pmulDerivation_apply {R : Type*} [CommSemiring R]
    (D : ArithmeticFunction R) (hD : D.IsCompletelyAdditive) (f : ArithmeticFunction R) :
    IsCompletelyAdditive.pmulDerivation D hD f = D.pmul f := by rfl

/-- Conversely, over any semiring `R`, if `D.pmul 1 = 0` and `D.pmul` satisfies the Leibniz rule
with respect to Dirichlet convolution, then `D` is completely additive. -/
theorem isCompletelyAdditive_of_pmul_derivation {R : Type*} [Semiring R]
    {D : ArithmeticFunction R} (h1 : D.pmul 1 = 0)
    (hleib : ∀ f g : ArithmeticFunction R, D.pmul (f * g) = D.pmul f * g + f * D.pmul g) :
    D.IsCompletelyAdditive := by
  have hD1 : D 1 = 0 := by simpa using DFunLike.congr_fun h1 1
  refine isCompletelyAdditive_iff.mpr ⟨hD1, fun {m n} hm hn ↦ ?_⟩
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have heq := DFunLike.congr_fun (hleib (single m 1) (single n 1)) (m * n)
  rw [single_mul_single, pmul_single, pmul_single, pmul_single, mul_one, mul_one, mul_one,
    single_mul, single_mul, mul_one, one_mul, add_apply, single_apply_self hmn,
    single_apply_self hmn, single_apply_self hmn] at heq
  exact heq

/-- Over a commutative semiring `R`, `D.pmul` annihilates `1` and satisfies the Leibniz rule on
`ArithmeticFunction R` if and only if `D` is completely additive. -/
theorem isCompletelyAdditive_iff_pmul_derivation {R : Type*} [CommSemiring R]
    {D : ArithmeticFunction R} :
    (D.pmul 1 = 0 ∧ ∀ f g : ArithmeticFunction R,
      D.pmul (f * g) = D.pmul f * g + f * D.pmul g) ↔
      D.IsCompletelyAdditive :=
  ⟨fun ⟨h1, hleib⟩ ↦ isCompletelyAdditive_of_pmul_derivation h1 hleib,
    fun hD ↦ ⟨hD.pmul_one_eq_zero, hD.pmul_mul⟩⟩

/-- Over a semiring `R` with cancellative addition, the Leibniz rule for `D.pmul` alone implies
that `D` is completely additive. -/
theorem isCompletelyAdditive_of_pmul_leibniz {R : Type*} [Semiring R] [IsCancelAdd R]
    {D : ArithmeticFunction R}
    (hleib : ∀ f g : ArithmeticFunction R, D.pmul (f * g) = D.pmul f * g + f * D.pmul g) :
    D.IsCompletelyAdditive := by
  have h11 := DFunLike.congr_fun (hleib 1 1) 1
  rw [one_mul, add_apply, mul_apply_one, mul_apply_one, pmul_apply, one_one, mul_one,
    mul_one, one_mul] at h11
  have hD1 : D 1 = 0 := add_left_cancel (by rw [add_zero]; exact h11.symm)
  refine isCompletelyAdditive_of_pmul_derivation ?_ hleib
  ext n
  by_cases hn : n = 1
  · subst hn; simp [hD1]
  · simp [hn]

/-- Over a commutative semiring `R` with cancellative addition, `D.pmul` satisfies the Leibniz
rule on `ArithmeticFunction R` if and only if `D` is completely additive. -/
theorem isCompletelyAdditive_iff_pmul_leibniz {R : Type*} [CommSemiring R] [IsCancelAdd R]
    {D : ArithmeticFunction R} :
    (∀ f g : ArithmeticFunction R, D.pmul (f * g) = D.pmul f * g + f * D.pmul g) ↔
      D.IsCompletelyAdditive :=
  ⟨isCompletelyAdditive_of_pmul_leibniz, fun hD ↦ hD.pmul_mul⟩

/-- Unconditional power rule for a completely additive derivation `D.pmul` on
`ArithmeticFunction R` for all `m : ℕ` (with `0 - 1 = 0` in `ℕ` annihilated by `0 • _`). -/
theorem IsCompletelyAdditive.pmul_pow_all {R : Type*} [CommSemiring R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) (f : ArithmeticFunction R)
    (m : ℕ) :
    D.pmul (f ^ m) = m • (f ^ (m - 1) * D.pmul f) := by
  have h := (hD.pmulDerivation D).leibniz_pow f m
  rwa [pmulDerivation_apply, pmulDerivation_apply, smul_eq_mul] at h

/-- Power rule for a completely additive derivation `D.pmul` on `ArithmeticFunction R` for
`1 ≤ m`. -/
theorem IsCompletelyAdditive.pmul_pow {R : Type*} [CommSemiring R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) (f : ArithmeticFunction R)
    {m : ℕ} (hm : 1 ≤ m) :
    D.pmul (f ^ m) = m • (f ^ (m - 1) * D.pmul f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact hD.pmul_pow_all f (k + 1)

/-- Inverse rule for a completely additive derivation `D.pmul` applied to an explicit Dirichlet
unit `u : (ArithmeticFunction R)ˣ`. -/
theorem IsCompletelyAdditive.pmul_unit_inv {R : Type*} [CommRing R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) (u : (ArithmeticFunction R)ˣ) :
    D.pmul (↑u⁻¹ : ArithmeticFunction R) =
      - ((↑u⁻¹ : ArithmeticFunction R) * D.pmul u * ↑u⁻¹) := by
  have h := hD.pmul_mul (u : ArithmeticFunction R) (↑u⁻¹ : ArithmeticFunction R)
  rw [Units.mul_inv, hD.pmul_one_eq_zero] at h
  have h2 := congrArg ((↑u⁻¹ : ArithmeticFunction R) * ·) h
  rw [mul_zero, mul_add, ← mul_assoc (↑u⁻¹) (u : ArithmeticFunction R), Units.inv_mul,
    one_mul, ← mul_assoc] at h2
  exact eq_neg_of_add_eq_zero_right h2.symm

/-- Inverse rule for a completely additive derivation `D.pmul` applied to `Ring.inverse f` when
`IsUnit (f 1)`. -/
theorem IsCompletelyAdditive.pmul_inverse {R : Type*} [CommRing R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) {f : ArithmeticFunction R}
    (hf : IsUnit (f 1)) :
    D.pmul (Ring.inverse f) = - (Ring.inverse f * D.pmul f * Ring.inverse f) := by
  obtain ⟨u, rfl⟩ := isUnit_iff_isUnit_apply_one.mpr hf
  rw [Ring.inverse_unit, hD.pmul_unit_inv]

/-- The formal logarithmic derivative $\mathcal{L}_D(f) = \partial_D(f) * f^{-1}$ of an arithmetic
function `f` with respect to an arithmetic function `D` over a commutative ring `R` (using
`Ring.inverse f`, which equals the Dirichlet inverse when `IsUnit (f 1)` and `0` otherwise). -/
noncomputable def logDeriv {R : Type*} [CommRing R] (D f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  D.pmul f * Ring.inverse f

/-- Definitional unfolding of `ArithmeticFunction.logDeriv`. -/
theorem logDeriv_def {R : Type*} [CommRing R] (D f : ArithmeticFunction R) :
    logDeriv D f = D.pmul f * Ring.inverse f := by rfl

/-- On any unit `u : (ArithmeticFunction R)ˣ`, `logDeriv D u = D.pmul u * ↑u⁻¹`. -/
@[simp, grind =]
theorem logDeriv_apply_unit {R : Type*} [CommRing R] (D : ArithmeticFunction R)
    (u : (ArithmeticFunction R)ˣ) :
    logDeriv D (u : ArithmeticFunction R) = D.pmul u * (↑u⁻¹ : ArithmeticFunction R) := by
  rw [logDeriv_def, Ring.inverse_unit]

/-- When `¬ IsUnit (f 1)`, `logDeriv D f = 0`. -/
theorem logDeriv_of_not_isUnit {R : Type*} [CommRing R] (D : ArithmeticFunction R)
    {f : ArithmeticFunction R} (hf : ¬ IsUnit (f 1)) :
    logDeriv D f = 0 := by
  have hfu : ¬ IsUnit f := mt isUnit_iff_isUnit_apply_one.mp hf
  rw [logDeriv_def, Ring.inverse_non_unit f hfu, mul_zero]

/-- At `1`, `logDeriv D 1 = single 1 (D 1)`. -/
@[simp, grind =]
theorem logDeriv_one_right {R : Type*} [CommRing R] (D : ArithmeticFunction R) :
    logDeriv D (1 : ArithmeticFunction R) = single 1 (D 1) := by
  rw [logDeriv_def, Ring.inverse_one, mul_one, ← single_one_one, pmul_single, mul_one]

/-- For a completely additive arithmetic function `D`, `logDeriv D 1 = 0`. -/
theorem IsCompletelyAdditive.logDeriv_one {R : Type*} [CommRing R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) :
    logDeriv D (1 : ArithmeticFunction R) = 0 := by
  rw [logDeriv_def, hD.pmul_one_eq_zero, zero_mul]

/-- For a completely additive arithmetic function `D` over a commutative ring `R`, `logDeriv D`
converts Dirichlet products of invertible arithmetic functions (`IsUnit (f 1)` and `IsUnit (g 1)`)
into sums: `logDeriv D (f * g) = logDeriv D f + logDeriv D g`. -/
theorem IsCompletelyAdditive.logDeriv_mul {R : Type*} [CommRing R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) {f g : ArithmeticFunction R}
    (hf : IsUnit (f 1)) (hg : IsUnit (g 1)) :
    logDeriv D (f * g) = logDeriv D f + logDeriv D g := by
  have hfu : IsUnit f := isUnit_iff_isUnit_apply_one.mpr hf
  have hgu : IsUnit g := isUnit_iff_isUnit_apply_one.mpr hg
  rw [logDeriv_def, logDeriv_def, logDeriv_def, hD.pmul_mul, Ring.inverse_mul (Or.inl hfu),
    add_mul]
  congr 1
  · calc
      D.pmul f * g * (Ring.inverse g * Ring.inverse f)
        = D.pmul f * (g * Ring.inverse g) * Ring.inverse f := by ring
      _ = D.pmul f * Ring.inverse f := by rw [Ring.mul_inverse_cancel g hgu, mul_one]
  · calc
      f * D.pmul g * (Ring.inverse g * Ring.inverse f)
        = (f * Ring.inverse f) * (D.pmul g * Ring.inverse g) := by ring
      _ = D.pmul g * Ring.inverse g := by rw [Ring.mul_inverse_cancel f hfu, one_mul]

/-- For a completely additive arithmetic function `D` over a commutative ring `R` and any `f` with
`IsUnit (f 1)`, `logDeriv D (Ring.inverse f) = - logDeriv D f`. -/
theorem IsCompletelyAdditive.logDeriv_inverse {R : Type*} [CommRing R]
    {D : ArithmeticFunction R} (hD : D.IsCompletelyAdditive) {f : ArithmeticFunction R}
    (hf : IsUnit (f 1)) :
    logDeriv D (Ring.inverse f) = - logDeriv D f := by
  have hfu : IsUnit f := isUnit_iff_isUnit_apply_one.mpr hf
  have hinv1 : IsUnit (Ring.inverse f 1) :=
    isUnit_iff_isUnit_apply_one.mp hfu.ringInverse
  have hsum := hD.logDeriv_mul hf hinv1
  rw [Ring.mul_inverse_cancel f hfu, hD.logDeriv_one] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

open scoped ArithmeticFunction in
/-- Over `ℝ` with `D = ArithmeticFunction.log`, the formal logarithmic derivative of `ζ` is the
classical von Mangoldt function `Λ`. -/
@[simp, grind =]
theorem logDeriv_log_zeta :
    logDeriv ArithmeticFunction.log (ζ : ArithmeticFunction ℝ) = Λ := by
  have hinv : Ring.inverse (ζ : ArithmeticFunction ℝ) = (μ : ArithmeticFunction ℝ) := by
    symm
    simpa only [one_mul] using (Ring.eq_mul_inverse_iff_mul_eq (μ : ArithmeticFunction ℝ) 1
      (ζ : ArithmeticFunction ℝ) (isUnit_iff_isUnit_apply_one.mpr (by simp))).mpr
      (by rw [mul_comm, coe_zeta_mul_coe_moebius])
  have hpmul : ArithmeticFunction.log.pmul (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    simp
  rw [logDeriv_def, hpmul, hinv, log_mul_moebius_eq_vonMangoldt]
end DirichletDerivation
end ArithmeticFunction
