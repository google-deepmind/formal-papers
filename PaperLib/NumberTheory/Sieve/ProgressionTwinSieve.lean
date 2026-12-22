module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.TwoStepPrime

import PaperLib.NumberTheory.Sieve.VaughanCharacterSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted Twin Primes in Arithmetic Progressions via Selberg's Two-Dimensional Sieve

Counting functions for the larger members of twin-prime pairs in arithmetic progressions
modulo $q$, explicit reduction to a uniform $g = 2$ linear-form sieve system, and unconditional
Selberg upper bounds across moduli $q \ge 1$ and prime moduli $p \le \sqrt{x} / (\log x)^B$.

## Main declarations

- `Nat.IsTwinPrimeLarger`, `Nat.twinPrimesModCount`, `Nat.progressionTwinSiftingProd`:
  larger-twin-prime predicate ($q$ and $q - 2$ both prime), progression twin-prime counting
  function $\Pi_2(x; q, a)$, and sifting product $P_q(z) = \prod_{p \le z,\; p \nmid 2q} p$.
- `BoundingSieve.progressionTwin`,
  `BoundingSieve.log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_progressionTwin`:
  progression twin-prime Selberg bounding sieve and quadratic harmonic lower bound on its
  Selberg sum.
- `Nat.twinPrimesModCount_le_mul_div_totient_log_div_sq`,
  `Nat.twinPrimesModCount_prime_le_div_sub_one_mul_log_div_sq`,
  `Nat.twinPrimesModCount_prime_le_of_le_sqrt_div_rpow_log`,
  `Nat.exists_twinPrimesModCount_prime_le`: unconditional Selberg $g = 2$ upper bounds for
  $\Pi_2(x; q, a)$ and uniform bounds for primes $p \le \sqrt{x} / (\log x)^B$ under standard Lean
  axioms.

## References

* Benoit Cloitre, *Primes in LCM recurrences*, arXiv:2510.18891 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset

namespace Nat

/-! ### Shifted twin primes in arithmetic progressions -/

/-- Predicate asserting that $q$ is the larger member of a twin-prime pair, i.e., both $q$ and
$q - 2$ are prime (necessarily $q \ge 5$). -/
def IsTwinPrimeLarger (q : ℕ) : Prop := q.Prime ∧ (q - 2).Prime

/-- Logical characterization of `Nat.IsTwinPrimeLarger`. -/
@[simp, grind =]
lemma isTwinPrimeLarger_iff {q : ℕ} : IsTwinPrimeLarger q ↔ q.Prime ∧ (q - 2).Prime :=
  Iff.rfl

/-- Decidability of `Nat.IsTwinPrimeLarger`. -/
instance instDecidablePredIsTwinPrimeLarger : DecidablePred IsTwinPrimeLarger :=
  fun _ ↦ decidable_of_iff _ isTwinPrimeLarger_iff.symm

/-- Primality of $q$ from `Nat.IsTwinPrimeLarger q`. -/
lemma IsTwinPrimeLarger.prime {q : ℕ} (hq : IsTwinPrimeLarger q) : q.Prime := hq.1

/-- Primality of $q - 2$ from `Nat.IsTwinPrimeLarger q`. -/
lemma IsTwinPrimeLarger.sub_two_prime {q : ℕ} (hq : IsTwinPrimeLarger q) : (q - 2).Prime := hq.2

/-- Every larger twin prime $q$ satisfies $5 \le q$. -/
theorem five_le_of_isTwinPrimeLarger {q : ℕ} (hq : IsTwinPrimeLarger q) : 5 ≤ q := by
  have h1 := hq.1.two_le
  have h2 := hq.2.two_le
  have hne4 : q ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hq.1
  omega

/-- No natural number strictly less than $5$ satisfies `Nat.IsTwinPrimeLarger`. -/
lemma not_isTwinPrimeLarger_of_lt_five {q : ℕ} (hq : q < 5) : ¬ IsTwinPrimeLarger q :=
  fun h ↦ absurd (five_le_of_isTwinPrimeLarger h) (not_le_of_gt hq)

/-- Zero does not satisfy `Nat.IsTwinPrimeLarger`. -/
lemma not_isTwinPrimeLarger_zero : ¬ IsTwinPrimeLarger 0 :=
  not_isTwinPrimeLarger_of_lt_five (by decide)

/-- One does not satisfy `Nat.IsTwinPrimeLarger`. -/
lemma not_isTwinPrimeLarger_one : ¬ IsTwinPrimeLarger 1 :=
  not_isTwinPrimeLarger_of_lt_five (by decide)

/-- Positive witness for `Nat.IsTwinPrimeLarger`: $5$ and $5 - 2 = 3$ are both prime. -/
theorem isTwinPrimeLarger_five : IsTwinPrimeLarger 5 := by
  rw [isTwinPrimeLarger_iff]; decide

/-- Positive witness for `Nat.IsTwinPrimeLarger`: $7$ and $7 - 2 = 5$ are both prime. -/
theorem isTwinPrimeLarger_seven : IsTwinPrimeLarger 7 := by
  rw [isTwinPrimeLarger_iff]; decide

/-- Negative witness for `Nat.IsTwinPrimeLarger`: $11$ is prime, but $11 - 2 = 9$ is composite. -/
theorem not_isTwinPrimeLarger_eleven : ¬ IsTwinPrimeLarger 11 := by
  rw [isTwinPrimeLarger_iff]; decide

/-- Existential positive witness for `Nat.IsTwinPrimeLarger`. -/
theorem exists_isTwinPrimeLarger : ∃ q : ℕ, IsTwinPrimeLarger q :=
  ⟨5, isTwinPrimeLarger_five⟩

/-- Existential negative witness for `Nat.IsTwinPrimeLarger`. -/
theorem exists_not_isTwinPrimeLarger : ∃ q : ℕ, ¬ IsTwinPrimeLarger q :=
  ⟨11, not_isTwinPrimeLarger_eleven⟩

/-- Counting function $\Pi_2(x; q, a)$ of primes $p \le \lfloor x \rfloor_+$ such that
$p - 2$ is also prime and $p \equiv a \pmod q$. -/
noncomputable def twinPrimesModCount (x : ℝ) (q : ℕ) (a : ℤ) : ℕ :=
  ((Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ IsTwinPrimeLarger p ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card

/-- Definitional unfolding of `Nat.twinPrimesModCount`. -/
lemma twinPrimesModCount_def (x : ℝ) (q : ℕ) (a : ℤ) :
    twinPrimesModCount x q a =
      ((Ioc 0 ⌊x⌋₊).filter
        (fun p : ℕ ↦ IsTwinPrimeLarger p ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card := rfl

/-- When $x < 5$, `Nat.twinPrimesModCount x q a` vanishes. -/
@[simp, grind =]
lemma twinPrimesModCount_of_lt_five {x : ℝ} (hx : x < 5) (q : ℕ) (a : ℤ) :
    twinPrimesModCount x q a = 0 := by
  rw [twinPrimesModCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hmem
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast five_le_of_isTwinPrimeLarger hmem.1
  by_cases hx0 : 0 ≤ x
  · have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (mem_Ioc.mp hp).2
    linarith
  · rw [Nat.floor_of_nonpos (not_le.mp hx0).le] at hp
    simp at hp

/-- At cutoff $x = 0$, `Nat.twinPrimesModCount` vanishes. -/
@[grind =]
lemma twinPrimesModCount_zero_left (q : ℕ) (a : ℤ) : twinPrimesModCount 0 q a = 0 :=
  twinPrimesModCount_of_lt_five (by norm_num) q a

/-- For nonpositive cutoffs $x \le 0$, `Nat.twinPrimesModCount` vanishes. -/
lemma twinPrimesModCount_of_nonpos {x : ℝ} (hx : x ≤ 0) (q : ℕ) (a : ℤ) :
    twinPrimesModCount x q a = 0 :=
  twinPrimesModCount_of_lt_five (by linarith) q a

/-- Monotonicity of `Nat.twinPrimesModCount` in the real cutoff $x$. -/
theorem twinPrimesModCount_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (q : ℕ) (a : ℤ) :
    twinPrimesModCount x₁ q a ≤ twinPrimesModCount x₂ q a := by
  rw [twinPrimesModCount_def, twinPrimesModCount_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hx)))

/-- Residue congruence invariance of `Nat.twinPrimesModCount`. -/
theorem twinPrimesModCount_congr (x : ℝ) {q : ℕ} {a₁ a₂ : ℤ} (h : a₁ ≡ a₂ [ZMOD (q : ℤ)]) :
    twinPrimesModCount x q a₁ = twinPrimesModCount x q a₂ := by
  rw [twinPrimesModCount_def, twinPrimesModCount_def]
  congr 2
  ext p
  exact and_congr_right fun _ ↦ ⟨(·.trans h), (·.trans h.symm)⟩

/-- Upper bound `Nat.twinPrimesModCount x q a ≤ Nat.primeCountingMod x q a`. -/
theorem twinPrimesModCount_le_primeCountingMod (x : ℝ) (q : ℕ) (a : ℤ) :
    twinPrimesModCount x q a ≤ primeCountingMod x q a := by
  rw [twinPrimesModCount_def, primeCountingMod_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases mem_filter.mp hp with ⟨hI, htw, hmod⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨htw.1.one_le, (mem_Ioc.mp hI).2⟩, htw.1, hmod⟩

/-- Concrete evaluation: among primes $p \le 20$ with $p - 2$ prime and $p \equiv -2 \pmod 3$,
exactly $3$ occur ($7, 13, 19$). -/
theorem twinPrimesModCount_twenty_three_neg_two : twinPrimesModCount 20 3 (-2) = 3 := by
  have hfl : ⌊(20 : ℝ)⌋₊ = 20 := by simp
  rw [twinPrimesModCount_def, hfl]
  decide

/-- Concrete evaluation: among primes $p \le 20$ with $p - 2$ prime and $p \equiv -2 \pmod 5$,
exactly $1$ occurs ($13$). -/
theorem twinPrimesModCount_twenty_five_neg_two : twinPrimesModCount 20 5 (-2) = 1 := by
  have hfl : ⌊(20 : ℝ)⌋₊ = 20 := by simp
  rw [twinPrimesModCount_def, hfl]
  decide

/-! ### Sifting product and reduction to a $g = 2$ linear-form sieve -/

/-- Sifting product $P_q(z) = \prod_{1 \le p \le z,\; p\text{ prime},\; p \nmid 2 q} p$. -/
def progressionTwinSiftingProd (q z : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 2 * q), p

/-- Definitional unfolding of `Nat.progressionTwinSiftingProd`. -/
lemma progressionTwinSiftingProd_def (q z : ℕ) :
    progressionTwinSiftingProd q z =
      ∏ p ∈ (Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 2 * q), p := rfl

/-- At sifting level $z = 0$, `Nat.progressionTwinSiftingProd` equals $1$. -/
@[simp, grind =]
lemma progressionTwinSiftingProd_zero (q : ℕ) : progressionTwinSiftingProd q 0 = 1 := by
  simp [progressionTwinSiftingProd_def]

/-- Being a product of distinct primes, `Nat.progressionTwinSiftingProd` is squarefree. -/
theorem squarefree_progressionTwinSiftingProd (q z : ℕ) :
    Squarefree (progressionTwinSiftingProd q z) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hne))
    (fun _ hp ↦ (mem_filter.mp hp).2.1.squarefree)

/-- No prime divisor of `Nat.progressionTwinSiftingProd q z` divides $2 q$. -/
lemma not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd {q z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ progressionTwinSiftingProd q z) : ¬ p ∣ 2 * q := by
  rw [progressionTwinSiftingProd_def] at hpP
  rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
  exact ((mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr |>.symm ▸ (mem_filter.mp hrS).2.2

/-- Every prime divisor $p$ of `Nat.progressionTwinSiftingProd q z` satisfies $p \ge 3$. -/
theorem three_le_of_prime_dvd_progressionTwinSiftingProd {q z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ progressionTwinSiftingProd q z) : 3 ≤ p := by
  have hnot : ¬ p ∣ 2 * q := not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd hp hpP
  have hp_ne2 : p ≠ 2 := fun h2 ↦ hnot ⟨q, by rw [h2]⟩
  have hp2 := hp.two_le
  omega

/-- No prime divisor of `Nat.progressionTwinSiftingProd q z` divides $q$. -/
theorem not_dvd_of_prime_dvd_progressionTwinSiftingProd {q z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ progressionTwinSiftingProd q z) : ¬ p ∣ q := fun ⟨c, hc⟩ ↦
  not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd hp hpP ⟨2 * c, by rw [hc]; ring⟩

/-- Every prime divisor of `Nat.progressionTwinSiftingProd q z` is at most $z$. -/
theorem le_of_prime_dvd_progressionTwinSiftingProd {q z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ progressionTwinSiftingProd q z) : p ≤ z := by
  rw [progressionTwinSiftingProd_def] at hpP
  rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
  exact (((mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr).symm ▸
    (mem_Icc.mp (mem_filter.mp hrS).1).2

/-- Reduction of `Nat.twinPrimesModCount x q a` ($q \ge 1$) to `Int.linearFormsPrimeCount 2`
for the two linear forms $q m + b$ and $q m + (b - 2)$ with $b = (a \bmod q) - q$ up to
$x / q + 1$. -/
theorem twinPrimesModCount_le_linearFormsPrimeCount {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (x : ℝ) :
    twinPrimesModCount x q a ≤
      Int.linearFormsPrimeCount 2 (fun _ ↦ (q : ℤ))
        (Fin.cons (((a % (q : ℤ)).toNat : ℤ) - q)
          (fun _ ↦ (((a % (q : ℤ)).toNat : ℤ) - q) - 2))
        (x / (q : ℝ) + 1) := by
  by_cases hx0 : x < 0
  · rw [twinPrimesModCount_of_lt_five (by linarith) q a]
    exact Nat.zero_le _
  have hx : 0 ≤ x := not_lt.mp hx0
  let a₀ : ℕ := (a % (q : ℤ)).toNat
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have ha₀_coe : (a₀ : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hqZ)
  rw [twinPrimesModCount_def, Int.linearFormsPrimeCount_def]
  let S := (Ioc 0 ⌊x⌋₊).filter
    (fun p : ℕ ↦ IsTwinPrimeLarger p ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
  have hmod_eq : ∀ p ∈ S, p % q = a₀ := fun p hp ↦ by
    have hcongr : (p : ℤ) % (q : ℤ) = a % (q : ℤ) := (mem_filter.mp hp).2.2
    rw [← ha₀_coe, ← Int.natCast_emod] at hcongr
    exact Int.ofNat.inj hcongr
  refine Finset.card_le_card_of_injOn (fun p : ℕ ↦ p / q + 1) (fun p hp ↦ ?_)
    fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  · rcases mem_filter.mp hp with ⟨hpI, htw, _⟩
    have hp5 : 5 ≤ p := five_le_of_isTwinPrimeLarger htw
    have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (mem_Ioc.mp hpI).2
    have hdiv_eq : q * (p / q) + a₀ = p := by simpa [hmod_eq p hp] using Nat.div_add_mod p q
    have hm_le : ((p / q + 1 : ℕ) : ℝ) ≤ x / (q : ℝ) + 1 := by
      have hqp : ((q * (p / q) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le.intro hdiv_eq)
      have hdiv_le : ((p / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        calc ((p / q : ℕ) : ℝ) * (q : ℝ) = ((q * (p / q) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (p : ℝ) := hqp
          _ ≤ x := hpx
      push_cast
      linarith
    rw [Finset.mem_coe, Int.mem_linearFormsPrimeFinset_iff, Fin.forall_fin_two]
    refine ⟨⟨Nat.le_add_left 1 _, (Nat.le_floor_iff (by positivity)).mpr hm_le⟩,
      ⟨p, htw.1, ?_⟩, ⟨p - 2, htw.2, ?_⟩⟩
    · have hcast : (q : ℤ) * ((p / q : ℕ) : ℤ) + (a₀ : ℤ) = (p : ℤ) := by exact_mod_cast hdiv_eq
      dsimp only [a₀] at hcast
      simp only [Fin.cons_zero, Nat.cast_add, Nat.cast_one]
      linarith
    · have hcast : (q : ℤ) * ((p / q : ℕ) : ℤ) + (a₀ : ℤ) = (p : ℤ) := by exact_mod_cast hdiv_eq
      dsimp only [a₀] at hcast
      have hsub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
      simp only [Fin.cons_one, Nat.cast_add, Nat.cast_one]
      linarith
  · dsimp only at heq
    have hdiv_eq : p₁ / q = p₂ / q := by omega
    calc p₁ = q * (p₁ / q) + p₁ % q := (Nat.div_add_mod p₁ q).symm
      _ = q * (p₂ / q) + p₂ % q := by rw [hdiv_eq, hmod_eq p₁ hp₁, hmod_eq p₂ hp₂]
      _ = p₂ := Nat.div_add_mod p₂ q

end Nat

namespace Int

/-! ### Local congruence counts and Selberg remainder sums -/

/-- For every prime $p \nmid 2 q$ and every $b \in \mathbb{Z}$, the congruence
$(q x + b)(q x + b - 2) \equiv 0 \pmod p$ has exactly $2$ solutions in
$\mathbb{Z} / p \mathbb{Z}$. -/
theorem linearFormSolutionCount_progressionTwin_eq_two_of_prime {q p : ℕ} (b : ℤ)
    (hp : p.Prime) (hp2q : ¬ p ∣ 2 * q) :
    linearFormSolutionCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpq : ¬ p ∣ q := fun ⟨k, hk⟩ ↦ hp2q ⟨2 * k, by rw [hk]; ring⟩
  have hp2 : ¬ p ∣ 2 := fun ⟨k, hk⟩ ↦ hp2q ⟨q * k, by rw [hk]; ring⟩
  have hq0 : (q : ZMod p) ≠ 0 := fun h0 ↦ hpq ((ZMod.natCast_eq_zero_iff q p).mp h0)
  have h20 : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 (by simpa using (ZMod.natCast_eq_zero_iff 2 p).mp h0)
  rw [linearFormSolutionCount_eq_card_zmod]
  let a₂ : Fin 2 → ℤ := fun _ ↦ (q : ℤ)
  let b₂ : Fin 2 → ℤ := Fin.cons b (fun _ ↦ b - 2)
  let x₀ : ZMod p := -(b : ZMod p) * (q : ZMod p)⁻¹
  let x₁ : ZMod p := -((b - 2 : ℤ) : ZMod p) * (q : ZMod p)⁻¹
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    have hmul := congrArg (· * (q : ZMod p)) h
    simp only [x₀, x₁, mul_assoc, inv_mul_cancel₀ hq0, mul_one, Int.cast_sub,
      Int.cast_ofNat] at hmul
    exact h20 (by linear_combination -hmul)
  have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦
      ∏ i : Fin 2, ((a₂ i : ZMod p) * x + (b₂ i : ZMod p)) = 0) = {x₀, x₁} := by
    ext x
    dsimp only [a₂, b₂]
    simp only [mem_filter, mem_univ, true_and, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one,
      Int.cast_natCast, mul_eq_zero, mem_insert, mem_singleton]
    refine ⟨fun h ↦ h.imp (fun h0 ↦ ?_) (fun h1 ↦ ?_),
      fun h ↦ h.elim (fun hx ↦ Or.inl ?_) (fun hx ↦ Or.inr ?_)⟩
    · rw [← inv_mul_cancel_left₀ hq0 x, eq_neg_of_add_eq_zero_left h0]
      dsimp only [x₀]; ring
    · rw [← inv_mul_cancel_left₀ hq0 x, eq_neg_of_add_eq_zero_left h1]
      dsimp only [x₁]; ring
    · rw [hx]; dsimp only [x₀]
      calc (q : ZMod p) * (-(b : ZMod p) * (q : ZMod p)⁻¹) + (b : ZMod p)
          = -((b : ZMod p) * ((q : ZMod p) * (q : ZMod p)⁻¹)) + (b : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hq0, mul_one, neg_add_cancel]
    · rw [hx]; dsimp only [x₁]
      calc (q : ZMod p) * (-((b - 2 : ℤ) : ZMod p) * (q : ZMod p)⁻¹) + ((b - 2 : ℤ) : ZMod p)
          = -(((b - 2 : ℤ) : ZMod p) * ((q : ZMod p) * (q : ZMod p)⁻¹)) +
              ((b - 2 : ℤ) : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hq0, mul_one, neg_add_cancel]
  rw [hset, Finset.card_pair hx_ne]

/-- Multiplicative evaluation $\rho(d) = \tau(d)$ for every squarefree $d \in \mathbb{N}$
coprime to $2 q$. -/
theorem linearFormSolutionCount_progressionTwin_eq_card_divisors {q d : ℕ} (b : ℤ)
    (hd : Squarefree d) (hcop : ∀ p ∈ d.primeFactors, ¬ p ∣ 2 * q) :
    linearFormSolutionCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) d =
      d.divisors.card := by
  have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * q) →
      linearFormSolutionCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) (∏ p ∈ S, p) =
        (∏ p ∈ S, p).divisors.card := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => intro _; simp
    | cons p T hpT ih =>
      intro hST
      have hp_i := hST p (mem_cons_self p T)
      have hT_i : ∀ r ∈ T, r.Prime ∧ ¬ r ∣ 2 * q := fun r hr ↦ hST r (mem_cons_of_mem hr)
      have hcop_pT : p.Coprime (∏ r ∈ T, r) := Nat.Coprime.prod_right fun r hr ↦
        (Nat.coprime_primes hp_i.1 (hT_i r hr).1).mpr fun heq ↦ hpT (heq ▸ hr)
      rw [prod_cons, linearFormSolutionCount_mul_of_coprime _ _ _ hcop_pT,
        linearFormSolutionCount_progressionTwin_eq_two_of_prime b hp_i.1 hp_i.2,
        ih hT_i, hcop_pT.card_divisors_mul, hp_i.1.divisors, Finset.card_pair hp_i.1.ne_one.symm]
  have key := hpf d.primeFactors fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, hcop p hp⟩
  rwa [Nat.prod_primeFactors_of_squarefree hd] at key

/-- Positivity $\rho(p) > 0$ for every prime divisor $p \mid P_q(z)$. -/
theorem linearFormSolutionCount_progressionTwin_pos_of_dvd {z q p : ℕ} (b : ℤ) (hp : p.Prime)
    (hpP : p ∣ Nat.progressionTwinSiftingProd q z) :
    0 < linearFormSolutionCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) p := by
  rw [linearFormSolutionCount_progressionTwin_eq_two_of_prime b hp
    (Nat.not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd hp hpP)]
  decide

/-- Strict upper bound $\rho(p) < p$ for every prime divisor $p \mid P_q(z)$. -/
theorem linearFormSolutionCount_progressionTwin_lt_of_dvd {z q p : ℕ} (b : ℤ) (hp : p.Prime)
    (hpP : p ∣ Nat.progressionTwinSiftingProd q z) :
    linearFormSolutionCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) p < p := by
  have hp3 := Nat.three_le_of_prime_dvd_progressionTwinSiftingProd hp hpP
  rw [linearFormSolutionCount_progressionTwin_eq_two_of_prime b hp
    (Nat.not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd hp hpP)]
  omega

/-- Upper bound $z^2 (1 + \log(2 z))^3$ for the progression-twin Selberg remainder sum
$\sum_{d_1 \mid P_q(z),\, d_1 \le z} \sum_{d_2 \mid P_q(z),\, d_2 \le z}
\rho(\mathrm{lcm}(d_1, d_2))$ for $z \ge 1$. -/
theorem sum_divisors_progressionTwinSiftingProd_lcm_le (q : ℕ) (b : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ (Nat.progressionTwinSiftingProd q z).divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∑ d₂ ∈ (Nat.progressionTwinSiftingProd q z).divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2))
          (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 := by
  let P : ℕ := Nat.progressionTwinSiftingProd q z
  have hP_sq : Squarefree P := Nat.squarefree_progressionTwinSiftingProd q z
  let a₂ : Fin 2 → ℤ := fun _ ↦ (q : ℤ)
  let b₂ : Fin 2 → ℤ := Fin.cons b (fun _ ↦ b - 2)
  have hpt : ∀ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∀ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ) ≤
          (d₁.divisors.card : ℝ) * d₂.divisors.card := fun d₁ hd₁ d₂ hd₂ ↦ by
    have hdvd : d₁.lcm d₂ ∣ P := Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1)
    rw [linearFormSolutionCount_progressionTwin_eq_card_divisors b
      (hP_sq.squarefree_of_dvd hdvd) fun p hp ↦
        Nat.not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd
          (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdvd)]
    have hd1_ne : d₁ ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1).ne'
    have hd2_ne : d₂ ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1).ne'
    exact_mod_cast (Finset.card_le_card (Nat.divisors_subset_of_dvd (mul_ne_zero hd1_ne hd2_ne)
      (Nat.lcm_dvd_mul d₁ d₂))).trans (Nat.card_divisors_mul_le d₁ d₂)
  have hsum_d : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (d.divisors.card : ℝ)) ≤
      (z : ℝ) * (1 + Real.log (2 * (z : ℝ))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
      fun _ _ _ ↦ by positivity).trans (Nat.sum_Icc_card_divisors_le hz)
  have h1log : 1 ≤ 1 + Real.log (2 * (z : ℝ)) := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
  calc (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            (linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ))
      ≤ (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (d.divisors.card : ℝ)) ^ 2 := by
        refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ((z : ℝ) * (1 + Real.log (2 * (z : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2
    _ = (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 2 := by ring
    _ ≤ (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1log (by decide)) (sq_nonneg _)

end Int

namespace BoundingSieve

/-! ### Progression-twin bounding sieve and Selberg sum lower bound -/

/-- Selberg upper-bound sieve associated to the two linear forms $q m + b$ and $q m + (b - 2)$,
upper cutoff $y$, and sifting product $P_q(z)$. -/
noncomputable def progressionTwin (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ) : BoundingSieve :=
  Int.linearFormsBoundingSieve 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2))
    y (Nat.progressionTwinSiftingProd q z) (Nat.squarefree_progressionTwinSiftingProd q z)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_progressionTwin_pos_of_dvd b hp hpP)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_progressionTwin_lt_of_dvd b hp hpP)

/-- Definitional unfolding of `BoundingSieve.progressionTwin`. -/
lemma progressionTwin_def (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ) :
    progressionTwin q b y z =
      Int.linearFormsBoundingSieve 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2))
        y (Nat.progressionTwinSiftingProd q z) (Nat.squarefree_progressionTwinSiftingProd q z)
        (fun _ hp hpP ↦ Int.linearFormSolutionCount_progressionTwin_pos_of_dvd b hp hpP)
        (fun _ hp hpP ↦ Int.linearFormSolutionCount_progressionTwin_lt_of_dvd b hp hpP) := rfl

/-- Sifting product of `BoundingSieve.progressionTwin`. -/
@[simp, grind =]
lemma progressionTwin_prodPrimes (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ) :
    (progressionTwin q b y z).prodPrimes = Nat.progressionTwinSiftingProd q z := by
  rw [progressionTwin_def, Int.linearFormsBoundingSieve_prodPrimes]

/-- Total mass of `BoundingSieve.progressionTwin`. -/
@[simp, grind =]
lemma progressionTwin_totalMass (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ) :
    (progressionTwin q b y z).totalMass = max y 0 := by
  rw [progressionTwin_def, Int.linearFormsBoundingSieve_totalMass]

/-- Multiplicative local density of `BoundingSieve.progressionTwin`. -/
@[simp, grind =]
lemma progressionTwin_nu (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ) :
    (progressionTwin q b y z).nu =
      Int.linearFormNu 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) := by
  rw [progressionTwin_def, Int.linearFormsBoundingSieve_nu]

/-- Sifted sum of `BoundingSieve.progressionTwin`. -/
@[simp, grind =]
lemma progressionTwin_siftedSum (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ) :
    (progressionTwin q b y z).siftedSum =
      (Int.linearFormsSiftedCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2))
        y (Nat.progressionTwinSiftingProd q z) : ℝ) := by
  rw [progressionTwin_def, Int.linearFormsBoundingSieve_siftedSum]

/-- Explicit evaluation of the Selberg term $\prod_{p \mid l} \frac{2 / p}{1 - 2 / p}$ for every
divisor $l \mid P_q(z)$ in `BoundingSieve.progressionTwin`. -/
theorem progressionTwin_selbergTerms_eq (q : ℕ) (b : ℤ) (y : ℝ) (z : ℕ)
    {l : ℕ} (hl : l ∣ Nat.progressionTwinSiftingProd q z) :
    (progressionTwin q b y z).selbergTerms l =
      ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
  have hl_sq : Squarefree l := (Nat.squarefree_progressionTwinSiftingProd q z).squarefree_of_dvd hl
  have hl_prod : (∏ p ∈ l.primeFactors, p) = l := Nat.prod_primeFactors_of_squarefree hl_sq
  rw [BoundingSieve.selbergTerms_apply, Finset.prod_mul_distrib]
  have hnu_l : (progressionTwin q b y z).nu l = ∏ p ∈ l.primeFactors, (2 / (p : ℝ)) := by
    rw [progressionTwin_nu, Int.linearFormNu_apply, ite_eq_right_iff.mpr (hl_sq.ne_zero · |>.elim),
      Int.linearFormSolutionCount_progressionTwin_eq_card_divisors b hl_sq fun p hp ↦
        Nat.not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd
          (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hl)]
    have hcard_eq : (l.divisors.card : ℝ) = ∏ _p ∈ l.primeFactors, (2 : ℝ) := by
      rw [Nat.card_divisors hl_sq.ne_zero, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have he1 : l.factorization p = 1 := le_antisymm (hl_sq.natFactorization_le_one p)
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hl_sq.ne_zero
          (Nat.dvd_of_mem_primeFactors hp))
      rw [he1]; norm_num
    have hl_cast : (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) := by
      simpa only [Nat.cast_prod] using (congrArg (Nat.cast : ℕ → ℝ) hl_prod).symm
    rw [hcard_eq, hl_cast, ← Finset.prod_div_distrib]
  have hnu_p : (∏ p ∈ l.primeFactors, (1 - (progressionTwin q b y z).nu p)⁻¹) =
      ∏ p ∈ l.primeFactors, (1 - 2 / (p : ℝ))⁻¹ := Finset.prod_congr rfl fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hl
    rw [progressionTwin_nu, Int.linearFormNu_apply, ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim),
      Int.linearFormSolutionCount_progressionTwin_eq_two_of_prime b hp_pr
        (Nat.not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd hp_pr hpP), Nat.cast_ofNat]
  rw [hnu_l, hnu_p]

private lemma prime_mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ f q)).mp hdvd with ⟨q, hqS, hpq⟩
  exact (((hS q hqS).dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm ▸ hqS

/-- Quadratic harmonic lower bound
$(\log(\lfloor \sqrt{z} \rfloor_+ + 1))^2 \le (2 q / \varphi(2 q))^2 S(z)$ for
`BoundingSieve.progressionTwin` ($q \ge 1$). -/
theorem log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_progressionTwin
    {q : ℕ} (hq : 1 ≤ q) (b : ℤ) (y : ℝ) (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      (((2 * q : ℕ) : ℝ) / (2 * q).totient) ^ 2 * (progressionTwin q b y z).selbergSum z := by
  let E₀ : ℕ := 2 * q
  let P : ℕ := Nat.progressionTwinSiftingProd q z
  have hP : Squarefree P := Nat.squarefree_progressionTwinSiftingProd q z
  have hE₀_pos : 1 ≤ E₀ := Nat.mul_pos (by decide) hq
  refine (Nat.log_sqrt_add_one_sq_le_sum_Icc_card_divisors_div z).trans ?_
  let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ E₀.primeFactors, p
  have hL_info : ∀ m ∈ Icc 1 z, L m ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) ∧
      ∃ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors),
      ∃ w ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ (L m).primeFactors),
        m = u * (L m * w) := fun m hm ↦ by
    rcases mem_Icc.mp hm with ⟨hm1, hmz⟩
    have hm_ne0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
    have hsubP : m.primeFactors \ E₀.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
      rcases mem_sdiff.mp hp with ⟨hpm, hpE⟩
      have hp' := Nat.prime_of_mem_primeFactors hpm
      have hp_dvd : p ∣ P := by
        dsimp only [P]; rw [Nat.progressionTwinSiftingProd_def]
        exact Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le,
          (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans hmz⟩,
          hp', fun hd ↦ hpE (Nat.mem_primeFactors.mpr ⟨hp', hd, Nat.pos_iff_ne_zero.mp hE₀_pos⟩)⟩)
      exact Nat.mem_primeFactors.mpr ⟨hp', hp_dvd, hP.ne_zero⟩
    have hLm_dvd_m : L m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
      (Nat.prod_primeFactors_dvd m)
    have hLm_mem : L m ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id hsubP).trans
        (Nat.prod_primeFactors_dvd P), hP.ne_zero⟩, (Nat.le_of_dvd hm1 hLm_dvd_m).trans hmz⟩
    have hm_fac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm_ne0
    let u : ℕ := ∏ p ∈ m.primeFactors ∩ E₀.primeFactors, p ^ m.factorization p
    let v : ℕ := ∏ p ∈ m.primeFactors \ E₀.primeFactors, p ^ m.factorization p
    have huv : u * v = m := by
      dsimp only [u, v]
      rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter, hm_fac]
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at huv; omega
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at huv; omega
    have hLm_dvd_v : L m ∣ v :=
      Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ m.factorization p) fun p hp ↦ by
        have hpm := (mem_sdiff.mp hp).1
        exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hpm) hm_ne0 (Nat.dvd_of_mem_primeFactors hpm)).ne'
    let w : ℕ := v / L m
    have hvw : L m * w = v := Nat.mul_div_cancel' hLm_dvd_v
    have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hvw; omega
    have hLm_pos : 1 ≤ L m := Nat.pos_of_dvd_of_pos hLm_dvd_v hv_pos
    have hv_le : v ≤ z := (Nat.le_mul_of_pos_left v hu_pos).trans (huv ▸ hmz)
    have hw_le : w ≤ z := (Nat.le_mul_of_pos_left w hLm_pos).trans (hvw ▸ hv_le)
    have hu_pf : u.primeFactors ⊆ E₀.primeFactors := fun p hp ↦ (mem_inter.mp
      (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1)
        m.factorization (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).2
    have hw_pf : w.primeFactors ⊆ (L m).primeFactors := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, Finset.dvd_prod_of_mem id
        (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)
          m.factorization hp_pr
          ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm_dvd_v))),
        Nat.pos_iff_ne_zero.mp hLm_pos⟩
    exact ⟨hLm_mem, u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos,
      (Nat.le_mul_of_pos_right u hv_pos).trans (huv ▸ hmz)⟩, hu_pf⟩,
      w, mem_filter.mpr ⟨mem_Icc.mpr ⟨hw_pos, hw_le⟩, hw_pf⟩, by rw [hvw, huv]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm ↦ (hL_info m hm).1),
    BoundingSieve.selbergSum_def, progressionTwin_prodPrimes, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_dvd_P : l ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
  let U_E := (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors)
  let W_l := (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ l.primeFactors)
  have hsub_img : (Icc 1 z).filter (fun m ↦ L m = l) ⊆
      (U_E ×ˢ W_l).image (fun uw : ℕ × ℕ ↦ uw.1 * (l * uw.2)) := fun m hm ↦ by
    rcases mem_filter.mp hm with ⟨hmI, hLm_eq⟩
    rcases (hL_info m hmI).2 with ⟨u, hu, w, hw, hm_eq⟩
    rw [hLm_eq] at hw hm_eq; exact mem_image.mpr ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, hm_eq.symm⟩
  calc (∑ m ∈ (Icc 1 z).filter (fun m ↦ L m = l), (m.divisors.card : ℝ) / (m : ℝ))
      ≤ ∑ uw ∈ U_E ×ˢ W_l,
          (((uw.1 * (l * uw.2)).divisors.card : ℝ) / ((uw.1 * (l * uw.2) : ℕ) : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ uw ∈ U_E ×ˢ W_l, (((uw.1.divisors.card : ℝ) / uw.1) *
          (((l * uw.2).divisors.card : ℝ) / ((l * uw.2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun ⟨u, w⟩ _ ↦ by
          have hcard : ((u * (l * w)).divisors.card : ℝ) ≤
              (u.divisors.card : ℝ) * (l * w).divisors.card := by
            exact_mod_cast Nat.card_divisors_mul_le u (l * w)
          rw [Nat.cast_mul, ← mul_div_mul_comm]
          exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) *
          (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) := by
        rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 * (progressionTwin q b y z).selbergTerms l := by
        have h1 : (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
          (Nat.sum_divisors_card_div_primeFactors_subset_le
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z).trans_eq
            (Nat.prod_primeFactors_inv_one_sub_inv_sq_eq_div_totient_sq hE₀_pos)
        have h2 : (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) ≤
            ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
          have hsub := Nat.sum_divisors_card_div_mul_primeFactors_subset_le (T := l.primeFactors)
            (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
              Nat.three_le_of_prime_dvd_progressionTwinSiftingProd
                (Nat.prime_of_mem_primeFactors hp)
                ((Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P)⟩) z
          rwa [Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hl_dvd_P)] at hsub
        rw [progressionTwin_selbergTerms_eq q b y z hl_dvd_P]
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

end BoundingSieve

namespace Nat

/-! ### Uniform Selberg upper bounds for `Nat.twinPrimesModCount` -/

private lemma one_le_totient_ratio_sq {q : ℕ} (hq : 1 ≤ q) : 1 ≤ ((q : ℝ) / q.totient) ^ 2 :=
  one_le_pow₀ ((one_le_div (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr
    (by exact_mod_cast Nat.totient_le q))

/-- Explicit Selberg $g = 2$ upper bound for the progression-twin linear-form prime count
$\mathcal{N}(2, (q, q), (b, b - 2); y)$ when $q \ge 1$ and $y \ge 3$. -/
theorem linearFormsPrimeCount_progressionTwin_le {q : ℕ} (hq : 1 ≤ q) (b : ℤ)
    {y : ℝ} (hy : 3 ≤ y) :
    (Int.linearFormsPrimeCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2)) y : ℝ) ≤
      (2 : ℝ) ^ 16 * (((2 * q : ℕ) : ℝ) / (2 * q).totient) ^ 2 * (y / (Real.log y) ^ 2) := by
  have hy_pos : 0 < y := by linarith
  have hlog1 : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le hy_pos).mpr (Real.exp_one_lt_three.le.trans hy)
  have hlog_pos : 0 < Real.log y := by linarith
  let E₀ : ℕ := 2 * q
  have hphi_ge1 : 1 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
    one_le_totient_ratio_sq (Nat.mul_pos (by decide) hq)
  let R : ℝ := y ^ (1 / 4 : ℝ)
  have hR1 : 1 < R := Real.one_lt_rpow (by linarith) (by norm_num)
  let z : ℕ := ⌊R⌋₊
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1.le)
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le (by positivity)
  let z₀ : ℕ := ⌊Real.sqrt z⌋₊
  have hlog_z₀ : Real.log y / 8 ≤ Real.log ((z₀ : ℝ) + 1) := by
    have hm := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg z) (Nat.lt_floor_add_one (Real.sqrt z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z), ← sq] at hm
    have hz_lt_sq : z < (z₀ + 1) ^ 2 := by exact_mod_cast hm
    have hz1_le : (z : ℝ) + 1 ≤ ((z₀ : ℝ) + 1) ^ 2 := by exact_mod_cast hz_lt_sq
    have hlog_R := Real.log_lt_log (by positivity) ((Nat.lt_floor_add_one R).trans_le hz1_le)
    dsimp only [R] at hlog_R
    rw [Real.log_rpow hy_pos, Real.log_pow, Nat.cast_ofNat] at hlog_R
    linarith only [hlog_R]
  let P : ℕ := progressionTwinSiftingProd q z
  let a₂ : Fin 2 → ℤ := fun _ ↦ (q : ℤ)
  let b₂ : Fin 2 → ℤ := Fin.cons b (fun _ ↦ b - 2)
  let s := BoundingSieve.progressionTwin q b y z
  have hS_pos : 0 < s.selbergSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz1)
  have hmain : y / s.selbergSum z ≤ 64 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) := by
    have h1 : (Real.log y) ^ 2 / 64 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergSum z :=
      ((by ring : (Real.log y) ^ 2 / 64 = (Real.log y / 8) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) hlog_z₀ 2)).trans
        (BoundingSieve.log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_progressionTwin
          hq b y z)
    rw [div_le_iff₀ hS_pos]
    calc y = (64 * y / (Real.log y) ^ 2) * ((Real.log y) ^ 2 / 64) := by field_simp
      _ ≤ (64 * y / (Real.log y) ^ 2) * (((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergSum z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 64 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) * s.selbergSum z := by ring
  have herr : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
      38400 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) := by
    have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt y :=
      (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_R 2).trans_eq <| by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le, Real.sqrt_eq_rpow]
        norm_num
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt y :=
      (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq_sqrt
    have hlog_2z : 1 + Real.log (2 * (z : ℝ)) ≤ 2 * Real.log y := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : z ≠ 0))]
      have hlogz : Real.log z ≤ Real.log y / 4 :=
        (Real.log_le_log (by exact_mod_cast hz1) hz_le_R).trans_eq <| by
          dsimp only [R]; rw [Real.log_rpow hy_pos]; ring
      linarith [Real.log_two_lt_d9]
    have h1log_nn : 0 ≤ 1 + Real.log (2 * (z : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
    have hpoly : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
        10 * Real.sqrt y * (Real.log y) ^ 3 := by
      have ht2 : (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
          Real.sqrt y * (8 * (Real.log y) ^ 3) :=
        mul_le_mul hz_sq_sqrt ((pow_le_pow_left₀ h1log_nn hlog_2z 3).trans_eq (by ring))
          (pow_nonneg h1log_nn 3) (Real.sqrt_nonneg y)
      have ht1 : 2 * (z : ℝ) ≤ 2 * Real.sqrt y * (Real.log y) ^ 3 :=
        (by linarith only [hz_sqrt] : 2 * (z : ℝ) ≤ 2 * Real.sqrt y * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by positivity))
      linarith only [ht1, ht2]
    have hexp5 : (Real.log y) ^ 5 ≤ 3840 * Real.sqrt y := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log y / 2) (by positivity) 5
      have hexp_sq : Real.exp (Real.log y / 2) = Real.sqrt y := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy_pos]; congr 1; ring
      rw [hexp_sq, div_pow, show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at h1
      linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
    have hy_bound : 10 * Real.sqrt y * (Real.log y) ^ 3 ≤ 38400 * (y / (Real.log y) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 2)]
      calc 10 * Real.sqrt y * (Real.log y) ^ 3 * (Real.log y) ^ 2
          = 10 * Real.sqrt y * (Real.log y) ^ 5 := by ring
        _ ≤ 10 * Real.sqrt y * (3840 * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hexp5 (by positivity)
        _ = 38400 * (Real.sqrt y * Real.sqrt y) := by ring
        _ = 38400 * y := by rw [Real.mul_self_sqrt hy_pos.le]
    exact (hpoly.trans hy_bound).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_ge1 (by norm_num : (0 : ℝ) ≤ 38400))
        (by positivity : 0 ≤ y / (Real.log y) ^ 2))
  have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 a₂ b₂ y P
    (squarefree_progressionTwinSiftingProd q z)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_progressionTwin_pos_of_dvd b hp hpP)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_progressionTwin_lt_of_dvd b hp hpP) hz1
  rw [max_eq_left hy_pos.le, ← BoundingSieve.progressionTwin_def] at hsift
  have hred : (Int.linearFormsPrimeCount 2 a₂ b₂ y : ℝ) ≤
      2 * (z : ℝ) + (Int.linearFormsSiftedCount 2 a₂ b₂ y P : ℝ) := by
    have ha_ne : ∀ i : Fin 2, a₂ i ≠ 0 := fun _ ↦ Int.ofNat_ne_zero.mpr (by omega)
    exact_mod_cast Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2 ha_ne y
      fun p hp hpP ↦ le_of_prime_dvd_progressionTwinSiftingProd hp hpP
  have hrem_sum := Int.sum_divisors_progressionTwinSiftingProd_lcm_le q b hz1
  have hcomb : (Int.linearFormsPrimeCount 2 a₂ b₂ y : ℝ) ≤
      (64 + 38400) * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) := by
    dsimp only [s] at hmain
    linarith only [hred, hsift, hmain, hrem_sum, herr]
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (64 + 38400 : ℝ) ≤ 2 ^ 16) (by positivity))
    (by positivity))

/-- General unconditional Selberg $g = 2$ upper bound for `Nat.twinPrimesModCount`: for every
modulus $q \ge 1$, every residue $a \in \mathbb{Z}$, and every $x \ge 3 q$,
$\Pi_2(x; q, a) \le 2^{19} \frac{q}{\varphi(q)} \frac{x}{\varphi(q) (\log(x / q))^2}$. -/
theorem twinPrimesModCount_le_mul_div_totient_log_div_sq {q : ℕ} (hq : 1 ≤ q) (a : ℤ)
    {x : ℝ} (hx : 3 * (q : ℝ) ≤ x) :
    (twinPrimesModCount x q a : ℝ) ≤
      (2 : ℝ) ^ 19 * ((q : ℝ) / q.totient) *
        (x / ((q.totient : ℝ) * (Real.log (x / (q : ℝ))) ^ 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hxq3 : 3 ≤ x / (q : ℝ) := (le_div_iff₀ hq_pos).mpr hx
  have hxq_pos : 0 < x / (q : ℝ) := by linarith
  have hy3 : 3 ≤ x / (q : ℝ) + 1 := by linarith
  have hy_pos : 0 < x / (q : ℝ) + 1 := by linarith
  have hlog_xq1 : 1 ≤ Real.log (x / (q : ℝ)) :=
    (Real.le_log_iff_exp_le hxq_pos).mpr (Real.exp_one_lt_three.le.trans hxq3)
  have hlog_xq_pos : 0 < Real.log (x / (q : ℝ)) := by linarith
  have hlog_le : Real.log (x / (q : ℝ)) ≤ Real.log (x / (q : ℝ) + 1) :=
    Real.log_le_log hxq_pos (by linarith)
  have hy_ratio : (x / (q : ℝ) + 1) / (Real.log (x / (q : ℝ) + 1)) ^ 2 ≤
      (4 / 3) * ((x / (q : ℝ)) / (Real.log (x / (q : ℝ))) ^ 2) := by
    have hnum : x / (q : ℝ) + 1 ≤ (4 / 3) * (x / (q : ℝ)) := by linarith
    have hden : (Real.log (x / (q : ℝ))) ^ 2 ≤ (Real.log (x / (q : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hlog_xq_pos.le hlog_le 2
    calc (x / (q : ℝ) + 1) / (Real.log (x / (q : ℝ) + 1)) ^ 2
        ≤ (x / (q : ℝ) + 1) / (Real.log (x / (q : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_left hy_pos.le (pow_pos hlog_xq_pos 2) hden
      _ ≤ ((4 / 3) * (x / (q : ℝ))) / (Real.log (x / (q : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (4 / 3) * ((x / (q : ℝ)) / (Real.log (x / (q : ℝ))) ^ 2) := by ring
  have htot_2q : (((2 * q : ℕ) : ℝ) / (2 * q).totient) ^ 2 ≤ 4 * ((q : ℝ) / q.totient) ^ 2 := by
    have htot_le : q.totient ≤ (2 * q).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos (by decide) hq))
        (Nat.totient_dvd_of_dvd ⟨2, by ring⟩)
    have h2q_pos : (0 : ℝ) < ((2 * q).totient : ℝ) :=
      by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by decide) hq)
    have hratio : ((2 * q : ℕ) : ℝ) / (2 * q).totient ≤ 2 * ((q : ℝ) / q.totient) := by
      calc ((2 * q : ℕ) : ℝ) / (2 * q).totient
          ≤ ((2 * q : ℕ) : ℝ) / (q.totient : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) htot_pos (by exact_mod_cast htot_le)
        _ = 2 * ((q : ℝ) / q.totient) := by push_cast; ring
    have hsq := pow_le_pow_left₀ (by positivity) hratio 2
    linarith [hsq]
  let b : ℤ := ((a % (q : ℤ)).toNat : ℤ) - q
  have hred : (twinPrimesModCount x q a : ℝ) ≤
      (Int.linearFormsPrimeCount 2 (fun _ ↦ (q : ℤ)) (Fin.cons b (fun _ ↦ b - 2))
        (x / (q : ℝ) + 1) : ℝ) :=
    Nat.cast_le.mpr (twinPrimesModCount_le_linearFormsPrimeCount hq a x)
  have hsieve := linearFormsPrimeCount_progressionTwin_le hq b hy3
  have hcomb : (twinPrimesModCount x q a : ℝ) ≤
      ((2 : ℝ) ^ 16 * 4 * (4 / 3)) * (((q : ℝ) / q.totient) ^ 2 *
        ((x / (q : ℝ)) / (Real.log (x / (q : ℝ))) ^ 2)) :=
    hred.trans (hsieve.trans <| by
      calc (2 : ℝ) ^ 16 * (((2 * q : ℕ) : ℝ) / (2 * q).totient) ^ 2 *
              ((x / (q : ℝ) + 1) / (Real.log (x / (q : ℝ) + 1)) ^ 2)
          ≤ (2 : ℝ) ^ 16 * (4 * ((q : ℝ) / q.totient) ^ 2) *
              ((4 / 3) * ((x / (q : ℝ)) / (Real.log (x / (q : ℝ))) ^ 2)) := by
            gcongr
        _ = ((2 : ℝ) ^ 16 * 4 * (4 / 3)) * (((q : ℝ) / q.totient) ^ 2 *
              ((x / (q : ℝ)) / (Real.log (x / (q : ℝ))) ^ 2)) := by ring)
  have hrew : ((q : ℝ) / q.totient) ^ 2 * ((x / (q : ℝ)) / (Real.log (x / (q : ℝ))) ^ 2) =
      ((q : ℝ) / q.totient) * (x / ((q.totient : ℝ) * (Real.log (x / (q : ℝ))) ^ 2)) := by
    field_simp [hq_pos.ne', htot_pos.ne', hlog_xq_pos.ne']
  have hx_nn : 0 ≤ x := by linarith
  rw [hrew] at hcomb
  exact hcomb.trans ((mul_le_mul_of_nonneg_right
    (by norm_num : (2 : ℝ) ^ 16 * 4 * (4 / 3) ≤ 2 ^ 19)
    (by positivity : 0 ≤ ((q : ℝ) / q.totient) *
      (x / ((q.totient : ℝ) * (Real.log (x / (q : ℝ))) ^ 2)))).trans_eq (by ring))

/-- Prime-modulus unconditional Selberg $g = 2$ upper bound for `Nat.twinPrimesModCount`: for
every prime $p$, every residue $a \in \mathbb{Z}$, and every $x \ge 3 p$,
$\Pi_2(x; p, a) \le 2^{20} \frac{x}{(p - 1) (\log(x / p))^2}$. -/
theorem twinPrimesModCount_prime_le_div_sub_one_mul_log_div_sq {p : ℕ} (hp : p.Prime)
    (a : ℤ) {x : ℝ} (hx : 3 * (p : ℝ) ≤ x) :
    (twinPrimesModCount x p a : ℝ) ≤
      (2 : ℝ) ^ 20 * x / (((p - 1 : ℕ) : ℝ) * (Real.log (x / (p : ℝ))) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 := hp.two_le
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hxq3 : 3 ≤ x / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hx
  have hlog_xq1 : 1 ≤ Real.log (x / (p : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hxq3)
  have hratio : (p : ℝ) / p.totient ≤ 2 := by
    rw [Nat.totient_prime hp, div_le_iff₀ hp1_pos]
    exact_mod_cast (by omega : p ≤ 2 * (p - 1))
  have hgen := twinPrimesModCount_le_mul_div_totient_log_div_sq hp.one_le a hx
  rw [Nat.totient_prime hp] at hgen hratio
  have hbound : (2 : ℝ) ^ 19 * ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
      (x / (((p - 1 : ℕ) : ℝ) * (Real.log (x / (p : ℝ))) ^ 2)) ≤
      (2 : ℝ) ^ 19 * 2 * (x / (((p - 1 : ℕ) : ℝ) * (Real.log (x / (p : ℝ))) ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity))
      (div_nonneg (by linarith) (by positivity))
  exact (hgen.trans hbound).trans_eq (by ring)

/-- Uniform prime-modulus Selberg $g = 2$ upper bound for `Nat.twinPrimesModCount` up to
$p \le \sqrt{x} / (\log x)^B$: for all $x \ge 9$, $B \ge 0$, prime $p \le \sqrt{x} / (\log x)^B$,
and $a \in \mathbb{Z}$, $\Pi_2(x; p, a) \le 2^{22} \frac{x}{(p - 1)(\log x)^2}$. -/
theorem twinPrimesModCount_prime_le_of_le_sqrt_div_rpow_log {x B : ℝ} (hx : 9 ≤ x) (hB : 0 ≤ B)
    {p : ℕ} (hp : p.Prime) (hp_le : (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B) (a : ℤ) :
    (twinPrimesModCount x p a : ℝ) ≤
      (2 : ℝ) ^ 22 * x / (((p - 1 : ℕ) : ℝ) * (Real.log x) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have h3_sqrt : 3 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hlog3 : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hlogx1 : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogx_pos : 0 < Real.log x := by linarith
  have hrpow1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hlogx1 hB
  have hp_sqrt : (p : ℝ) ≤ Real.sqrt x := hp_le.trans (_root_.div_le_self hsqrt_pos.le hrpow1)
  have h3p_le_x : 3 * (p : ℝ) ≤ x := by
    calc 3 * (p : ℝ) ≤ 3 * Real.sqrt x := by linarith
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right h3_sqrt hsqrt_pos.le
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsqrt_le_div : Real.sqrt x ≤ x / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    calc Real.sqrt x * (p : ℝ) ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hp_sqrt hsqrt_pos.le
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hlog_half : Real.log x / 2 ≤ Real.log (x / (p : ℝ)) := by
    have hsqrt_log : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
    exact hsqrt_log ▸ Real.log_le_log hsqrt_pos hsqrt_le_div
  have hlog_sq : (Real.log x) ^ 2 / 4 ≤ (Real.log (x / (p : ℝ))) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log x / 2) hlog_half 2
    linarith
  have hp2 := hp.two_le
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hmain := twinPrimesModCount_prime_le_div_sub_one_mul_log_div_sq hp a h3p_le_x
  have hden_pos : 0 < ((p - 1 : ℕ) : ℝ) * ((Real.log x) ^ 2 / 4) :=
    mul_pos hp1_pos (_root_.div_pos (pow_pos hlogx_pos 2) (by norm_num : (0 : ℝ) < 4))
  have hden_le : ((p - 1 : ℕ) : ℝ) * ((Real.log x) ^ 2 / 4) ≤
      ((p - 1 : ℕ) : ℝ) * (Real.log (x / (p : ℝ))) ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_sq hp1_pos.le
  refine hmain.trans ((div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 20 * x)
    hden_pos hden_le).trans_eq ?_)
  ring

/-- Existential uniform Selberg $g = 2$ upper bound for `Nat.twinPrimesModCount` at prime
moduli $p \le \sqrt{x} / (\log x)^B$: there exists an absolute constant $C_0 > 0$ such that for
all $B \ge 0$, $x \ge 9$, prime $p \le \sqrt{x} / (\log x)^B$, and $a \in \mathbb{Z}$,
$\Pi_2(x; p, a) \le C_0 \frac{x}{(p - 1)(\log x)^2}$. -/
theorem exists_twinPrimesModCount_prime_le :
    ∃ C₀ > 0, ∀ B : ℝ, 0 ≤ B → ∀ x : ℝ, 9 ≤ x → ∀ p : ℕ, p.Prime →
      (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B → ∀ a : ℤ,
      (twinPrimesModCount x p a : ℝ) ≤ C₀ * x / (((p - 1 : ℕ) : ℝ) * (Real.log x) ^ 2) :=
  ⟨(2 : ℝ) ^ 22, by positivity, fun _ hB _ hx _ hp hp_le a ↦
    twinPrimesModCount_prime_le_of_le_sqrt_div_rpow_log hx hB hp hp_le a⟩

end Nat
