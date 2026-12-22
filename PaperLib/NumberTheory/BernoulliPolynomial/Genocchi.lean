module

public import Mathlib.NumberTheory.Bernoulli

/-!
# Classical Genocchi Numbers, Genocchi Polynomials, and Bernoulli Number Bridges

This module develops the classical Genocchi numbers $G_n \in \mathbb{Q}$, the Genocchi polynomials
$G_n(X) \in \mathbb{Q}[X]$, and their exponential generating power series over commutative
$\mathbb{Q}$-algebras, following:
* recursive definition of `genocchiNumber` from the umbral recurrence
  $\sum_{k=0}^n \binom{n}{k} G_k + G_n = 2\delta_{n,1}$, and the Appell polynomial family
  `Polynomial.genocchi`;
* exponential generating series `PowerSeries.genocchi` and `PowerSeries.genocchiPoly`, their
  functional equations $(\exp(X) + 1)\,G(X) = 2X$, $G(x, X) = G(X)\exp(x X)$, and
  $G(x + 1, X) + G(x, X) = 2X\exp(x X)$, and the Bernoulli series identity
  $G(X) = 2(B(X) - B(2X))$;
* explicit Bernoulli bridge $G_n = 2(1 - 2^n)B_n$, odd vanishing $G_n = 0$ for odd $n > 1$,
  polynomial difference equation $G_n(X + 1) + G_n(X) = 2 n X^{n-1}$, and reflection symmetry
  $G_n(1 - X) = (-1)^{n+1} G_n(X)$.

## Main declarations

- `genocchiNumber`, `sum_choose_genocchiNumber_add_genocchiNumber`,
  `genocchiNumber_eq_mul_bernoulli`, `genocchiNumber_eq_zero_of_odd`: Genocchi numbers, umbral
  recurrence, Bernoulli bridge, and odd vanishing
- `Polynomial.genocchi`, `Polynomial.genocchi_comp_X_add_one_add`,
  `Polynomial.genocchi_comp_one_sub_X`: Genocchi polynomials, difference equation, and reflection
- `PowerSeries.genocchi`, `PowerSeries.genocchiPoly`, `PowerSeries.exp_add_one_mul_genocchi`,
  `PowerSeries.genocchiPoly_eq_genocchi_mul_rescale_exp`,
  `PowerSeries.exp_add_one_mul_genocchiPoly`, `PowerSeries.genocchiPoly_add_one_add`,
  `PowerSeries.genocchi_eq_sub_rescale_bernoulliPowerSeries`: exponential generating series and
  functional identities over commutative $\mathbb{Q}$-algebras

## References

* Serkan Araci, Elif Cetin, Mehmet Acikgoz, Ismail Naci Cangul, *Some New Identities on the
  (h,q)-Genocchi numbers and polynomials with weight alpha*, arXiv:1206.5461 (2012) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

section GenocchiNumbers

/-- The classical Genocchi numbers $G_n \in \mathbb{Q}$ ($n \in \mathbb{N}$), defined recursively
by $G_0 = 0$ and $G_{n+1} = \delta_{n,0} - \frac{1}{2}\sum_{k=0}^n \binom{n+1}{k} G_k$. -/
def genocchiNumber : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    (if n = 0 then 1 else 0) -
      (1 / 2 : ℚ) * ∑ k : Fin (n + 1), ((n + 1).choose k : ℚ) * genocchiNumber k

/-- At $n = 0$, the zeroth Genocchi number vanishes: $G_0 = 0$. -/
@[simp, grind =] theorem genocchiNumber_zero : genocchiNumber 0 = 0 := by rw [genocchiNumber]

/-- Step recurrence for `genocchiNumber` over `Finset.range (n + 1)`. -/
@[grind =] theorem genocchiNumber_succ (n : ℕ) :
    genocchiNumber (n + 1) =
      (if n = 0 then 1 else 0) -
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℚ) * genocchiNumber k := by
  rw [genocchiNumber, ← Fin.sum_univ_eq_sum_range]

/-- Unfolded recursive characterization of `genocchiNumber` over `Finset.range`. -/
theorem genocchiNumber_def (n : ℕ) :
    genocchiNumber n =
      match n with
      | 0 => 0
      | m + 1 =>
        (if m = 0 then 1 else 0) -
          (1 / 2 : ℚ) * ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) * genocchiNumber k := by
  cases n with
  | zero => exact genocchiNumber_zero
  | succ m => exact genocchiNumber_succ m

/-- At $n = 1$, the first Genocchi number equals $1$: $G_1 = 1$. -/
@[simp, grind =] theorem genocchiNumber_one : genocchiNumber 1 = 1 := by
  rw [genocchiNumber_succ]; simp

/-- Umbral recurrence: $\sum_{k=0}^n \binom{n}{k} G_k + G_n = 2\delta_{n,1}$. -/
theorem sum_choose_genocchiNumber_add_genocchiNumber (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * genocchiNumber k) + genocchiNumber n =
      if n = 1 then 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, genocchiNumber_succ]
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · have hm1 : m + 1 ≠ 1 := by omega
      simp only [hm, hm1, ↓reduceIte]; ring

end GenocchiNumbers

namespace Polynomial

section GenocchiPolynomials

/-- The $n$-th Genocchi polynomial $G_n(X) = \sum_{k=0}^n \binom{n}{k} G_k X^{n-k}$. -/
noncomputable def genocchi (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : ℚ) * genocchiNumber k)

/-- Explicit binomial expansion defining `Polynomial.genocchi`. -/
theorem genocchi_def (n : ℕ) :
    Polynomial.genocchi n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : ℚ) * genocchiNumber k) := rfl

/-- Evaluating `Polynomial.genocchi n` at $x \in R$ in any commutative $\mathbb{Q}$-algebra $R$. -/
@[grind =] theorem aeval_genocchi {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval x (Polynomial.genocchi n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * algebraMap ℚ R (genocchiNumber k) *
        x ^ (n - k) := by
  simp [genocchi_def, mul_assoc]

/-- Evaluating `Polynomial.genocchi n` at $x \in \mathbb{Q}$ as a binomial sum. -/
@[grind =] theorem eval_genocchi (n : ℕ) (x : ℚ) :
    (Polynomial.genocchi n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * genocchiNumber k * x ^ (n - k) := by
  simpa using aeval_genocchi (R := ℚ) n x

/-- At $n = 0$, the Genocchi polynomial vanishes: $G_0(X) = 0$. -/
@[simp, grind =] theorem genocchi_zero : Polynomial.genocchi 0 = 0 := by simp [genocchi_def]

/-- At $n = 1$, the Genocchi polynomial is $G_1(X) = 1$. -/
@[simp, grind =] theorem genocchi_one : Polynomial.genocchi 1 = 1 := by
  simp [genocchi_def, Finset.sum_range_succ]

/-- Evaluating $G_n(X)$ at $0 \in \mathbb{Q}$ recovers $G_n$. -/
@[simp, grind =] theorem eval_genocchi_zero (n : ℕ) :
    (Polynomial.genocchi n).eval 0 = genocchiNumber n := by
  rw [eval_genocchi, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, one_mul]
  have hzero :
      ∑ k ∈ Finset.range n, (n.choose k : ℚ) * genocchiNumber k * (0 : ℚ) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hzero, zero_add]

/-- Evaluating $G_n(X)$ at $0 \in R$ yields the image of $G_n$ in $R$. -/
@[simp, grind =] theorem aeval_genocchi_zero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (0 : R) (Polynomial.genocchi n) = algebraMap ℚ R (genocchiNumber n) := by
  rw [← eval_map_algebraMap, eval_zero_map, eval_genocchi_zero]

/-- Umbral boundary relation at $x = 1$: $G_n(1) + G_n = 2\delta_{n,1}$. -/
theorem eval_genocchi_one_add_genocchiNumber (n : ℕ) :
    (Polynomial.genocchi n).eval 1 + genocchiNumber n = if n = 1 then 2 else 0 := by
  simpa [eval_genocchi] using sum_choose_genocchiNumber_add_genocchiNumber n

end GenocchiPolynomials

end Polynomial

namespace PowerSeries

section GeneratingSeries

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- Exponential generating series $\sum_{n=0}^\infty G_n \frac{X^n}{n!}$ over $A$. -/
def genocchi : PowerSeries A :=
  PowerSeries.mk fun n ↦ algebraMap ℚ A (genocchiNumber n / n.factorial)

/-- Explicit power series definition of `PowerSeries.genocchi`. -/
theorem genocchi_def :
    PowerSeries.genocchi A =
      PowerSeries.mk fun n ↦ algebraMap ℚ A (genocchiNumber n / n.factorial) := rfl

variable {A}

/-- The $n$-th coefficient of `PowerSeries.genocchi A` is the image of $G_n / n!$ in $A$. -/
@[simp, grind =] theorem coeff_genocchi (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.genocchi A) =
      algebraMap ℚ A (genocchiNumber n / n.factorial) :=
  PowerSeries.coeff_mk n _

/-- Exponential generating series $\sum_{n=0}^\infty G_n(x) \frac{X^n}{n!}$ at $x \in A$. -/
noncomputable def genocchiPoly (x : A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.genocchi n)

/-- Explicit power series definition of `PowerSeries.genocchiPoly`. -/
theorem genocchiPoly_def (x : A) :
    PowerSeries.genocchiPoly x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.genocchi n) := rfl

/-- The $n$-th coefficient of `PowerSeries.genocchiPoly x` is $(n!)^{-1} \cdot G_n(x)$. -/
@[simp, grind =] theorem coeff_genocchiPoly (x : A) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.genocchiPoly x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.genocchi n) :=
  PowerSeries.coeff_mk n _

/-- At $x = 0$, `PowerSeries.genocchiPoly` specializes to `PowerSeries.genocchi A`. -/
@[simp, grind =] theorem genocchiPoly_zero :
    PowerSeries.genocchiPoly (0 : A) = PowerSeries.genocchi A := by
  ext n
  rw [coeff_genocchiPoly, Polynomial.aeval_genocchi_zero, coeff_genocchi, Algebra.smul_def,
    ← map_mul, div_eq_inv_mul]

/-- Cauchy product coefficient formula for an exponential generating series multiplied by
$\exp(x X)$ over a commutative $\mathbb{Q}$-algebra $A$. -/
theorem coeff_mk_div_factorial_mul_rescale_exp (a : ℕ → ℚ) (x : A) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.mk (fun k ↦ algebraMap ℚ A (a k / k.factorial)) *
          PowerSeries.rescale x (PowerSeries.exp A)) =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : A) * algebraMap ℚ A (a k) * x ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrat : a k / (k.factorial : ℚ) * (1 / ((n - k).factorial : ℚ)) =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) * a k := by
    rw [div_mul_div_comm, ← div_eq_inv_mul _ (n.factorial : ℚ), ← mul_div_right_comm,
      div_eq_div_iff (mul_ne_zero hk_ne hnk_ne) hn_ne, ← hchoose]
    ring
  calc
    algebraMap ℚ A (a k / k.factorial) * (x ^ (n - k) * algebraMap ℚ A (1 / (n - k).factorial))
        = algebraMap ℚ A (a k / k.factorial * (1 / (n - k).factorial)) * x ^ (n - k) := by
          rw [map_mul]; ring
    _ = algebraMap ℚ A ((n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) * a k) * x ^ (n - k) := by rw [hrat]
    _ = (n.factorial : ℚ)⁻¹ • ((n.choose k : A) * algebraMap ℚ A (a k) * x ^ (n - k)) := by
          rw [Algebra.smul_def, map_mul, map_mul, map_natCast]; ring

/-- Factorization of `PowerSeries.genocchiPoly x` as `genocchi A * rescale x (exp A)`. -/
theorem genocchiPoly_eq_genocchi_mul_rescale_exp (x : A) :
    PowerSeries.genocchiPoly x =
      PowerSeries.genocchi A * PowerSeries.rescale x (PowerSeries.exp A) := by
  ext n
  rw [coeff_genocchiPoly, Polynomial.aeval_genocchi, genocchi_def,
    coeff_mk_div_factorial_mul_rescale_exp]

variable (A) in
/-- Exponential generating function identity: $(\exp(X) + 1)\,G(X) = 2 X$ over $A$. -/
theorem exp_add_one_mul_genocchi :
    (PowerSeries.exp A + 1) * PowerSeries.genocchi A = 2 • PowerSeries.X := by
  ext n
  have h1 : (PowerSeries.exp A + 1) * PowerSeries.genocchi A =
      PowerSeries.genocchi A * PowerSeries.rescale (1 : A) (PowerSeries.exp A) +
        PowerSeries.genocchi A := by
    rw [PowerSeries.rescale_one, RingHom.id_apply]; ring
  rw [h1, map_add, genocchi_def, coeff_mk_div_factorial_mul_rescale_exp, PowerSeries.coeff_mk,
    map_nsmul, PowerSeries.coeff_X]
  have hsum :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : A) * algebraMap ℚ A (genocchiNumber k) *
          (1 : A) ^ (n - k)) =
        algebraMap ℚ A (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * genocchiNumber k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, map_mul, map_natCast]
  rw [hsum, Algebra.smul_def, ← map_mul, ← map_add]
  have hcomb :
      (n.factorial : ℚ)⁻¹ *
          (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * genocchiNumber k) +
        genocchiNumber n / (n.factorial : ℚ) =
      ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * genocchiNumber k) + genocchiNumber n) /
        (n.factorial : ℚ) := by rw [div_eq_inv_mul, div_eq_inv_mul, mul_add]
  rw [hcomb, sum_choose_genocchiNumber_add_genocchiNumber]
  rcases eq_or_ne n 1 with rfl | hn
  · simp [two_smul, one_add_one_eq_two, map_ofNat]
  · simp [hn]

/-- Exponential generating function identity: $(\exp(X) + 1)\,G(x, X) = (2 X)\exp(x X)$ over $A$. -/
theorem exp_add_one_mul_genocchiPoly (x : A) :
    (PowerSeries.exp A + 1) * PowerSeries.genocchiPoly x =
      (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp A) := by
  rw [genocchiPoly_eq_genocchi_mul_rescale_exp, ← mul_assoc, exp_add_one_mul_genocchi]

/-- Shift addition law: $G(x + 1, X) + G(x, X) = (2 X)\exp(x X)$ in $A\llbracket X \rrbracket$. -/
theorem genocchiPoly_add_one_add (x : A) :
    PowerSeries.genocchiPoly (x + 1) + PowerSeries.genocchiPoly x =
      (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp A) := by
  have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp A) =
      PowerSeries.rescale x (PowerSeries.exp A) * PowerSeries.exp A := by
    rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  calc
    PowerSeries.genocchiPoly (x + 1) + PowerSeries.genocchiPoly x
        = PowerSeries.genocchi A * PowerSeries.rescale (x + 1) (PowerSeries.exp A) +
            PowerSeries.genocchi A * PowerSeries.rescale x (PowerSeries.exp A) := by
          rw [genocchiPoly_eq_genocchi_mul_rescale_exp, genocchiPoly_eq_genocchi_mul_rescale_exp]
    _ = (PowerSeries.exp A + 1) *
          (PowerSeries.genocchi A * PowerSeries.rescale x (PowerSeries.exp A)) := by
          rw [hexp]; ring
    _ = (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp A) := by
          rw [← genocchiPoly_eq_genocchi_mul_rescale_exp, exp_add_one_mul_genocchiPoly]

private lemma exp_add_one_ne_zero : (PowerSeries.exp ℚ + 1 : PowerSeries ℚ) ≠ 0 := fun h ↦ by
  simpa using congr_arg (PowerSeries.coeff 0) h

private lemma genocchi_rat_eq_sub_rescale_bernoulliPowerSeries :
    PowerSeries.genocchi ℚ =
      2 • (bernoulliPowerSeries ℚ - PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) := by
  have hsub : (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := fun h ↦ by
    simpa using congr_arg (PowerSeries.coeff 1) h
  apply mul_left_cancel₀ (mul_ne_zero exp_add_one_ne_zero hsub)
  have hb1 : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hb2 : PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) *
      (PowerSeries.exp ℚ ^ 2 - 1) = 2 * PowerSeries.X := by
    have hr := congr_arg (PowerSeries.rescale (2 : ℚ)) hb1
    have hexp2 : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 :=
      (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2).symm
    simpa [map_mul, map_sub, map_one, map_ofNat, hexp2, PowerSeries.rescale_X] using hr
  calc
    (PowerSeries.exp ℚ + 1) * (PowerSeries.exp ℚ - 1) * PowerSeries.genocchi ℚ
        = (PowerSeries.exp ℚ - 1) * ((PowerSeries.exp ℚ + 1) * PowerSeries.genocchi ℚ) := by ring
    _ = (PowerSeries.exp ℚ - 1) * (2 * PowerSeries.X) := by
          rw [exp_add_one_mul_genocchi ℚ, two_smul, two_mul]
    _ = 2 * ((PowerSeries.exp ℚ + 1) * (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) -
          PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) *
            (PowerSeries.exp ℚ ^ 2 - 1)) := by rw [hb1, hb2]; ring
    _ = (PowerSeries.exp ℚ + 1) * (PowerSeries.exp ℚ - 1) *
          (2 • (bernoulliPowerSeries ℚ -
            PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ))) := by rw [nsmul_eq_mul]; ring

variable (A) in
/-- Bernoulli power series relation: $G(X) = 2(B(X) - B(2X))$ in $A\llbracket X \rrbracket$. -/
theorem genocchi_eq_sub_rescale_bernoulliPowerSeries :
    PowerSeries.genocchi A =
      2 • (bernoulliPowerSeries A - PowerSeries.rescale (2 : A) (bernoulliPowerSeries A)) := by
  have hmap := congr_arg (PowerSeries.map (algebraMap ℚ A))
    genocchi_rat_eq_sub_rescale_bernoulliPowerSeries
  have hg : PowerSeries.map (algebraMap ℚ A) (PowerSeries.genocchi ℚ) = PowerSeries.genocchi A := by
    ext n; simp
  have hb : PowerSeries.map (algebraMap ℚ A) (bernoulliPowerSeries ℚ) =
      bernoulliPowerSeries A := by ext n; simp [bernoulliPowerSeries]
  have hr : PowerSeries.map (algebraMap ℚ A)
      (PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) =
      PowerSeries.rescale (2 : A) (bernoulliPowerSeries A) := by
    have h2 : algebraMap ℚ A (2 : ℚ) = (2 : A) := map_ofNat (algebraMap ℚ A) 2
    rw [← PowerSeries.rescale_map (algebraMap ℚ A) (2 : ℚ) (bernoulliPowerSeries ℚ), h2, hb]
  simpa only [hg, map_nsmul, map_sub, hb, hr] using hmap

end GeneratingSeries

end PowerSeries

section BernoulliBridgeAndValues

/-- Classical bridge between Genocchi numbers and Bernoulli numbers: $G_n = 2 (1 - 2^n) B_n$. -/
theorem genocchiNumber_eq_mul_bernoulli (n : ℕ) :
    genocchiNumber n = 2 * (1 - 2 ^ n) * bernoulli n := by
  have hc := congr_arg (PowerSeries.coeff n)
    (PowerSeries.genocchi_eq_sub_rescale_bernoulliPowerSeries ℚ)
  rw [PowerSeries.coeff_genocchi, map_nsmul, map_sub, PowerSeries.coeff_rescale] at hc
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    nsmul_eq_mul, Nat.cast_ofNat] at hc
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc' := congr_arg (· * (n.factorial : ℚ)) hc
  have hmul : (2 * (bernoulli n / (n.factorial : ℚ) -
      2 ^ n * (bernoulli n / (n.factorial : ℚ)))) * (n.factorial : ℚ) =
      2 * (bernoulli n / (n.factorial : ℚ) * (n.factorial : ℚ) -
        2 ^ n * (bernoulli n / (n.factorial : ℚ) * (n.factorial : ℚ))) := by ring
  rw [div_mul_cancel₀ _ hn, hmul, div_mul_cancel₀ _ hn] at hc'
  linear_combination hc'

/-- Every odd Genocchi number of index $n > 1$ vanishes: $G_n = 0$. -/
theorem genocchiNumber_eq_zero_of_odd {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    genocchiNumber n = 0 := by
  rw [genocchiNumber_eq_mul_bernoulli, bernoulli_eq_zero_of_odd hn h1, mul_zero]

/-- At $n = 2$, $G_2 = -1$. -/
@[simp, grind =] theorem genocchiNumber_two : genocchiNumber 2 = -1 := by
  rw [genocchiNumber_eq_mul_bernoulli, bernoulli_two]; norm_num

/-- At $n = 3$, $G_3 = 0$. -/
@[simp, grind =] theorem genocchiNumber_three : genocchiNumber 3 = 0 :=
  genocchiNumber_eq_zero_of_odd ⟨1, by ring⟩ (by decide)

/-- At $n = 4$, $G_4 = 1$. -/
@[simp, grind =] theorem genocchiNumber_four : genocchiNumber 4 = 1 := by
  norm_num [genocchiNumber_eq_mul_bernoulli, bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_four]

/-- At $n = 5$, $G_5 = 0$. -/
@[simp, grind =] theorem genocchiNumber_five : genocchiNumber 5 = 0 :=
  genocchiNumber_eq_zero_of_odd ⟨2, by ring⟩ (by decide)

/-- At $n = 6$, $G_6 = -3$. -/
@[simp, grind =] theorem genocchiNumber_six : genocchiNumber 6 = -3 := by
  have hc2 : (Nat.choose 6 2 : ℚ) = 15 := mod_cast (by decide : Nat.choose 6 2 = 15)
  have hc4 : (Nat.choose 6 4 : ℚ) = 15 := mod_cast (by decide : Nat.choose 6 4 = 15)
  have hr := sum_choose_genocchiNumber_add_genocchiNumber 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five, hc2, hc4]
    at hr
  norm_num at hr; linarith

end BernoulliBridgeAndValues

namespace Polynomial

section DifferenceAndReflection

/-- At $n = 2$, the Genocchi polynomial is $G_2(X) = 2 X - 1$. -/
theorem genocchi_two : Polynomial.genocchi 2 = 2 * X - 1 := by
  apply Polynomial.funext
  intro x
  simp [eval_genocchi, Finset.sum_range_succ]; ring

/-- Pointwise difference equation on $\mathbb{Q}$: $G_n(x + 1) + G_n(x) = 2 n x^{n-1}$. -/
theorem eval_genocchi_add_one_add (n : ℕ) (x : ℚ) :
    (Polynomial.genocchi n).eval (x + 1) + (Polynomial.genocchi n).eval x =
      2 * (n : ℚ) * x ^ (n - 1) := by
  have hc := congr_arg (PowerSeries.coeff n) (PowerSeries.genocchiPoly_add_one_add (A := ℚ) x)
  rw [smul_mul_assoc, map_add, PowerSeries.coeff_genocchiPoly, PowerSeries.coeff_genocchiPoly,
    coe_aeval_eq_eval, coe_aeval_eq_eval, smul_eq_mul, smul_eq_mul, ← mul_add, map_nsmul,
    nsmul_eq_mul, Nat.cast_ofNat] at hc
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply] at hc
    have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) :=
      mod_cast Nat.factorial_succ m
    rw [one_div] at hc
    have hm_inv : (m.factorial : ℚ) * (m.factorial : ℚ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hsucc_inv : ((m + 1).factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))
    linear_combination
      ((m + 1).factorial : ℚ) * hc -
        ((Polynomial.genocchi (m + 1)).eval (x + 1) + (Polynomial.genocchi (m + 1)).eval x) *
          hsucc_inv +
        2 * x ^ m * (m.factorial : ℚ)⁻¹ * hfac +
        2 * ((m + 1 : ℕ) : ℚ) * x ^ m * hm_inv

/-- Polynomial difference equation in $\mathbb{Q}[X]$: $G_n(X + 1) + G_n(X) = 2 n X^{n-1}$. -/
theorem genocchi_comp_X_add_one_add (n : ℕ) :
    (Polynomial.genocchi n).comp (X + 1) + Polynomial.genocchi n =
      2 * (n : ℚ[X]) * X ^ (n - 1) := by
  apply Polynomial.funext
  intro x
  simp [eval_comp, eval_genocchi_add_one_add]

/-- Difference equation over any $\mathbb{Q}$-algebra $R$: $G_n(x + 1) + G_n(x) = 2 n x^{n-1}$. -/
theorem aeval_genocchi_add_one_add {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval (x + 1) (Polynomial.genocchi n) + aeval x (Polynomial.genocchi n) =
      2 * (n : R) * x ^ (n - 1) := by
  have h := congr_arg (aeval x) (genocchi_comp_X_add_one_add n)
  simpa [map_add, map_ofNat, aeval_comp] using h

/-- Pointwise reflection symmetry on $\mathbb{Q}$: $G_n(1 - x) = (-1)^{n+1} G_n(x)$. -/
theorem eval_genocchi_one_sub (n : ℕ) (x : ℚ) :
    (Polynomial.genocchi n).eval (1 - x) = (-1) ^ (n + 1) * (Polynomial.genocchi n).eval x := by
  have hseries :
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.genocchiPoly (1 - x)) =
        -PowerSeries.genocchiPoly x := by
    apply mul_left_cancel₀ PowerSeries.exp_add_one_ne_zero
    have hr := congr_arg (PowerSeries.rescale (-1 : ℚ))
      (PowerSeries.exp_add_one_mul_genocchiPoly (A := ℚ) (1 - x))
    simp only [map_mul, map_add, map_one, map_nsmul, PowerSeries.rescale_X, map_neg,
      PowerSeries.rescale_rescale] at hr
    have hm := congr_arg (PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) * ·) hr
    have h1 : PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) *
        (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) + 1) = PowerSeries.exp ℚ + 1 := by
      rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel,
        PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one,
        PowerSeries.rescale_one, RingHom.id_apply, add_comm]
    have hx : (1 : ℚ) + (1 - x) * -1 = x := by ring
    have h2 : PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.rescale ((1 - x) * -1) (PowerSeries.exp ℚ) =
        PowerSeries.rescale x (PowerSeries.exp ℚ) := by rw [PowerSeries.exp_mul_exp_eq_exp_add, hx]
    have hm' :
        (PowerSeries.exp ℚ + 1) *
            PowerSeries.rescale (-1 : ℚ) (PowerSeries.genocchiPoly (1 - x)) =
          -((2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp ℚ)) := by
      calc
        (PowerSeries.exp ℚ + 1) *
              PowerSeries.rescale (-1 : ℚ) (PowerSeries.genocchiPoly (1 - x))
            = PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) *
                ((PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) + 1) *
                  PowerSeries.rescale (-1 : ℚ) (PowerSeries.genocchiPoly (1 - x))) := by
              rw [← mul_assoc, h1]
        _ = PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) *
              ((2 • (-1 * PowerSeries.X)) *
                PowerSeries.rescale ((1 - x) * -1) (PowerSeries.exp ℚ)) := hm
        _ = -((2 • PowerSeries.X) * (PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) *
              PowerSeries.rescale ((1 - x) * -1) (PowerSeries.exp ℚ))) := by
              simp only [nsmul_eq_mul]; ring
        _ = -((2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp ℚ)) := by rw [h2]
    rw [hm', mul_neg, PowerSeries.exp_add_one_mul_genocchiPoly]
  have hc := congr_arg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_genocchiPoly,
    PowerSeries.coeff_genocchiPoly, coe_aeval_eq_eval, coe_aeval_eq_eval, smul_eq_mul,
    smul_eq_mul] at hc
  have hinv : (n.factorial : ℚ) * (n.factorial : ℚ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hsign : ((-1 : ℚ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [pow_succ]
  linear_combination
    ((n.factorial : ℚ) * (-1 : ℚ) ^ n) * hc -
      ((-1 : ℚ) ^ n) ^ 2 * (Polynomial.genocchi n).eval (1 - x) * hinv -
      (-1 : ℚ) ^ n * (Polynomial.genocchi n).eval x * hinv -
      (Polynomial.genocchi n).eval (1 - x) * hsign

/-- Polynomial reflection symmetry in $\mathbb{Q}[X]$: $G_n(1 - X) = (-1)^{n+1} G_n(X)$. -/
theorem genocchi_comp_one_sub_X (n : ℕ) :
    (Polynomial.genocchi n).comp (1 - X) = (-1) ^ (n + 1) * Polynomial.genocchi n := by
  apply Polynomial.funext
  intro x
  simp [eval_comp, eval_genocchi_one_sub]

/-- Reflection symmetry in a commutative $\mathbb{Q}$-algebra: $G_n(1 - x) = (-1)^{n+1} G_n(x)$. -/
theorem aeval_genocchi_one_sub {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval (1 - x) (Polynomial.genocchi n) = (-1) ^ (n + 1) * aeval x (Polynomial.genocchi n) := by
  have h := congr_arg (aeval x) (genocchi_comp_one_sub_X n)
  simpa [aeval_comp] using h

/-- Midpoint vanishing of the fourth Genocchi polynomial: $G_4(1 / 2) = 0$. -/
theorem eval_genocchi_four_one_half : (Polynomial.genocchi 4).eval (1 / 2) = 0 := by
  have h := eval_genocchi_one_sub 4 (1 / 2)
  norm_num at h; linarith

end DifferenceAndReflection

end Polynomial
