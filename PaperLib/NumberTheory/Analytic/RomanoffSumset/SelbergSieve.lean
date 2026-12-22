module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases

/-!
# Abstract Selberg $\Lambda^2$-Sieve and 4-Dimensional Weight Lower Bound

Elementary Selberg $\Lambda^2$-sieve machinery and a uniform 4-dimensional lower bound on the
Selberg denominator:

1. **Abstract Selberg $\Lambda^2$-sieve** (`sieveSet`, `gMul`, `fMul`, `wMul`, `selbergG`,
   `selbergLambda`, `selbergG_pos`, `selbergLambda_one`, `abs_selbergLambda_le_one`,
   `selberg_quadratic_eq`, `selberg_sifted_sum_le`): for any multiplicative local density
   $g(p) \in (0, 1)$ on primes coprime to a modulus $M$, the optimal Selberg weights
   $\lambda_d$ satisfy $\lambda_1 = 1$, $|\lambda_d| \le 1$, exact quadratic form value
   $\sum_{d_1, d_2} \lambda_{d_1}\lambda_{d_2} g([d_1, d_2]) = G(z)^{-1}$, and the upper-bound
   sieve inequality.
2. **4-dimensional Selberg denominator lower bound** (`exists_selbergG_four_ge`): uniform
   lower bound
   $\sum_{q \in \mathcal{D}(z, 210 M_0)} 4^{\omega(q)} / q \ge
   c_0 (\log z)^4 \prod_{p \mid M_0} (1 + 8/p)^{-1}$ via fourth powers of the harmonic sum,
   squarefree-coprime factorization, and a finite Euler product over bad prime powers.

## Main definitions

- `PaperLib.NumberTheory.RomanoffSumset.sieveSet`
- `PaperLib.NumberTheory.RomanoffSumset.gMul`
- `PaperLib.NumberTheory.RomanoffSumset.fMul`
- `PaperLib.NumberTheory.RomanoffSumset.wMul`
- `PaperLib.NumberTheory.RomanoffSumset.selbergG`
- `PaperLib.NumberTheory.RomanoffSumset.selbergLambda`

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.selbergG_pos`
- `PaperLib.NumberTheory.RomanoffSumset.selbergLambda_one`
- `PaperLib.NumberTheory.RomanoffSumset.abs_selbergLambda_le_one`
- `PaperLib.NumberTheory.RomanoffSumset.selberg_quadratic_eq`
- `PaperLib.NumberTheory.RomanoffSumset.selberg_sifted_sum_le`
- `PaperLib.NumberTheory.RomanoffSumset.exists_selbergG_four_ge`

## References

- J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications **57**,
  Amer. Math. Soc., Providence, RI, 2010. DOI: `10.1090/coll/057`.
-/

public section

open Finset

namespace PaperLib.NumberTheory.RomanoffSumset

/-! ### 1. Abstract Selberg $\Lambda^2$-Sieve Machinery -/

/-- The finite set of squarefree positive integers $d \le z$ coprime to $M$. -/
@[expose] def sieveSet (z M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d ↦ Squarefree d ∧ Nat.Coprime d M)

/-- Multiplicative local density product $\prod_{p \mid d} g(p)$. -/
@[expose] noncomputable def gMul (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, g p

/-- Multiplicative Selberg factor $\prod_{p \mid d} (1 - g(p)) / g(p)$. -/
@[expose] noncomputable def fMul (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (1 - g p) / g p

/-- Multiplicative Selberg weight $\prod_{p \mid d} g(p) / (1 - g(p))$. -/
@[expose] noncomputable def wMul (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, g p / (1 - g p)

/-- The Selberg sieve denominator $G(z) = \sum_{q \in \mathcal{D}(z, M)} w(q)$. -/
@[expose] noncomputable def selbergG (g : ℕ → ℝ) (z M : ℕ) : ℝ :=
  ∑ q ∈ sieveSet z M, wMul g q

/-- Optimal Selberg $\Lambda^2$-sieve weights $\lambda_d$ supported on `sieveSet z M`. -/
@[expose] noncomputable def selbergLambda (g : ℕ → ℝ) (z M d : ℕ) : ℝ :=
  if d ∈ sieveSet z M then
    (ArithmeticFunction.moebius d : ℝ) / (gMul g d * fMul g d * selbergG g z M) *
      ∑ r ∈ (sieveSet (z / d) M).filter (fun r ↦ Nat.Coprime r d), wMul g r
  else 0

/-- Definitional unfolding of `sieveSet`. -/
theorem sieveSet_def (z M : ℕ) :
    sieveSet z M = (Finset.Icc 1 z).filter (fun d ↦ Squarefree d ∧ Nat.Coprime d M) := by rfl

/-- Definitional unfolding of `gMul`. -/
theorem gMul_def (g : ℕ → ℝ) (d : ℕ) : gMul g d = ∏ p ∈ d.primeFactors, g p := by rfl

/-- The multiplicative local density evaluates to $1$ at $d = 1$. -/
@[simp]
theorem gMul_one (g : ℕ → ℝ) : gMul g 1 = 1 := by
  simp [gMul]

/-- Definitional unfolding of `wMul`. -/
theorem wMul_def (g : ℕ → ℝ) (d : ℕ) : wMul g d = ∏ p ∈ d.primeFactors, g p / (1 - g p) := by rfl

/-- Definitional unfolding of `selbergG`. -/
theorem selbergG_def (g : ℕ → ℝ) (z M : ℕ) :
    selbergG g z M = ∑ q ∈ sieveSet z M, wMul g q := by rfl

private lemma one_mem_sieveSet {z M : ℕ} (hz : 1 ≤ z) : 1 ∈ sieveSet z M := by
  simp [sieveSet, hz]

private lemma mem_sieveSet_iff {z M d : ℕ} :
    d ∈ sieveSet z M ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ Nat.Coprime d M := by
  simp [sieveSet, and_assoc]

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ A, q) : ∃ q ∈ A, p ∣ q := by
  induction A using Finset.induction_on with
  | empty => simp only [prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, mem_insert_self a s, h⟩
    · obtain ⟨q, hqs, hpq⟩ := ih h
      exact ⟨q, mem_insert_of_mem hqs, hpq⟩

private lemma primeFactors_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A := by
  have hne : (∏ p ∈ A, p) ≠ 0 := (Finset.prod_pos fun p hp ↦ (hA p hp).pos).ne'
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hne]
  exact ⟨fun ⟨hp, hpd⟩ ↦ by
      obtain ⟨q, hqA, hpq⟩ := prime_dvd_finset_prod hp hpd
      exact ((Nat.prime_dvd_prime_iff_eq hp (hA q hqA)).mp hpq) ▸ hqA,
    fun hpA ↦ ⟨hA p hpA, Finset.dvd_prod_of_mem _ hpA⟩⟩

private lemma prod_primeFactors_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b)
    (h : ℕ → ℝ) :
    ∏ p ∈ (a * b).primeFactors, h p =
      (∏ p ∈ a.primeFactors, h p) * ∏ p ∈ b.primeFactors, h p := by
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma sum_divisors_prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d)
    (h : ℕ → ℝ) :
    ∑ e ∈ d.divisors, (∏ p ∈ e.primeFactors, h p) = ∏ p ∈ d.primeFactors, (1 + h p) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  rw [show ∏ p ∈ d.primeFactors, (1 + h p) = ∑ A ∈ d.primeFactors.powerset, ∏ p ∈ A, h p by
    simpa [add_comm] using Finset.prod_add h (fun _ : ℕ ↦ (1 : ℝ)) d.primeFactors]
  refine Finset.sum_bij (fun e _ ↦ e.primeFactors) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun e he ↦ mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hd0)
  · intro e₁ he₁ e₂ he₂ heq
    rw [← Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors he₁)),
      ← Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors he₂)),
      heq]
  · intro A hA
    have hAp : ∀ p ∈ A, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)
    have hdvd : (∏ p ∈ A, p) ∣ d := by
      have h1 : (∏ p ∈ A, p) ∣ ∏ p ∈ d.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset A d.primeFactors id (mem_powerset.mp hA)
      rwa [Nat.prod_primeFactors_of_squarefree hd] at h1
    exact ⟨∏ p ∈ A, p, Nat.mem_divisors.mpr ⟨hdvd, hd0⟩, primeFactors_prod_primes hAp⟩

private lemma gMul_pos_of_coprime {g : ℕ → ℝ} {M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) (hcop : d.Coprime M) :
    0 < gMul g d :=
  Finset.prod_pos fun p hp ↦ (hg p (Nat.prime_of_mem_primeFactors hp)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))).1

private lemma fMul_pos_of_coprime {g : ℕ → ℝ} {M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) (hcop : d.Coprime M) :
    0 < fMul g d := Finset.prod_pos fun p hp ↦ by
  have h := hg p (Nat.prime_of_mem_primeFactors hp)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  exact div_pos (sub_pos.mpr h.2) h.1

private lemma wMul_pos_of_coprime {g : ℕ → ℝ} {M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) (hcop : d.Coprime M) :
    0 < wMul g d := Finset.prod_pos fun p hp ↦ by
  have h := hg p (Nat.prime_of_mem_primeFactors hp)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  exact div_pos h.1 (sub_pos.mpr h.2)

private lemma fMul_mul_wMul_eq_one {g : ℕ → ℝ} {M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) (hcop : d.Coprime M) :
    fMul g d * wMul g d = 1 := by
  unfold fMul wMul; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have h := hg p (Nat.prime_of_mem_primeFactors hp)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  field_simp [(sub_pos.mpr h.2).ne', h.1.ne']

private lemma gMul_mul_fMul_inv_eq_sum_wMul {g : ℕ → ℝ} {M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1)
    (hsf : Squarefree d) (hcop : d.Coprime M) :
    (gMul g d * fMul g d)⁻¹ = ∑ e ∈ d.divisors, wMul g e := by
  unfold gMul fMul wMul
  rw [sum_divisors_prod_primeFactors_of_squarefree hsf, ← Finset.prod_mul_distrib,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h := hg p (Nat.prime_of_mem_primeFactors hp)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  field_simp [(sub_pos.mpr h.2).ne', h.1.ne']; ring

private lemma gMul_inv_eq_sum_fMul {g : ℕ → ℝ} {M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1)
    (hsf : Squarefree d) (hcop : d.Coprime M) :
    (gMul g d)⁻¹ = ∑ q ∈ d.divisors, fMul g q := by
  unfold gMul fMul
  rw [sum_divisors_prod_primeFactors_of_squarefree hsf, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h := hg p (Nat.prime_of_mem_primeFactors hp)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  field_simp [h.1.ne']; ring

private lemma moebius_sq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn]; push_cast
  rw [← pow_mul, mul_comm, pow_mul]; simp

private lemma abs_moebius_of_squarefree {n : ℕ} (hn : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn]; push_cast; simp

private lemma sum_divisors_moebius_real {n : ℕ} (hn : 1 ≤ n) :
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℝ) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℝ ↦ f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.1 *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2 =
      ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b ↦
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hdiv : n / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors he))
      (Nat.pos_of_mem_divisors he)).ne'
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.zeta_apply, hdiv]
  rw [← hsum, h]

/-- Positivity of the Selberg sieve denominator $G(z)$ for $z \ge 1$. -/
theorem selbergG_pos {g : ℕ → ℝ} {z M : ℕ} (hz : 1 ≤ z)
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) :
    0 < selbergG g z M := by
  have h1 : (1 : ℝ) ≤ selbergG g z M := by
    rw [show (1 : ℝ) = wMul g 1 by simp [wMul]]
    exact Finset.single_le_sum (f := wMul g)
      (fun q hq ↦ (wMul_pos_of_coprime hg (mem_sieveSet_iff.mp hq).2.2.2).le)
      (one_mem_sieveSet hz)
  linarith

/-- Normalization of the optimal Selberg weights: $\lambda_1 = 1$. -/
theorem selbergLambda_one {g : ℕ → ℝ} {z M : ℕ} (hz : 1 ≤ z)
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) :
    selbergLambda g z M 1 = 1 := by
  have hG : selbergG g z M ≠ 0 := (selbergG_pos hz hg).ne'
  simp only [selbergLambda, one_mem_sieveSet hz, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, gMul, fMul, Nat.primeFactors_one, prod_empty, one_mul, Nat.div_one,
    Nat.coprime_one_right_eq_true, filter_true, one_div]
  exact inv_mul_cancel₀ hG

/-- Uniform bound $|\lambda_d| \le 1$ for all $d \in \mathcal{D}(z, M)$. -/
theorem abs_selbergLambda_le_one {g : ℕ → ℝ} {z M : ℕ} (hz : 1 ≤ z)
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1)
    {d : ℕ} (hd : d ∈ sieveSet z M) :
    |selbergLambda g z M d| ≤ 1 := by
  rcases mem_sieveSet_iff.mp hd with ⟨hd1, _, hsf, hcop⟩
  have hG_pos : 0 < selbergG g z M := selbergG_pos hz hg
  have hgf_pos : 0 < gMul g d * fMul g d :=
    mul_pos (gMul_pos_of_coprime hg hcop) (fMul_pos_of_coprime hg hcop)
  set R := (sieveSet (z / d) M).filter (fun r ↦ Nat.Coprime r d)
  have hR_nn : 0 ≤ ∑ r ∈ R, wMul g r :=
    Finset.sum_nonneg fun r hr ↦
      (wMul_pos_of_coprime hg (mem_sieveSet_iff.mp (mem_filter.mp hr).1).2.2.2).le
  have habs : |selbergLambda g z M d| =
      ((gMul g d * fMul g d)⁻¹ * ∑ r ∈ R, wMul g r) / selbergG g z M := by
    simp only [selbergLambda, hd, ↓reduceIte, R, abs_mul, abs_div, abs_moebius_of_squarefree hsf,
      abs_of_pos (mul_pos hgf_pos hG_pos), abs_of_nonneg hR_nn]
    field_simp [hgf_pos.ne', hG_pos.ne']
  rw [habs, div_le_one hG_pos, gMul_mul_fMul_inv_eq_sum_wMul hg hsf hcop,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod_eq : ∑ p ∈ d.divisors ×ˢ R, wMul g p.1 * wMul g p.2 =
      ∑ p ∈ d.divisors ×ˢ R, wMul g (p.1 * p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases mem_product.mp hp with ⟨he, hr⟩
    have hcop_er : p.1.Coprime p.2 :=
      ((mem_filter.mp hr).2.coprime_dvd_right (Nat.dvd_of_mem_divisors he)).symm
    exact (prod_primeFactors_mul (Nat.pos_of_mem_divisors he).ne'
      (by have := (mem_sieveSet_iff.mp (mem_filter.mp hr).1).1; omega) hcop_er _).symm
  rw [hprod_eq]
  have hmap : ∀ p ∈ d.divisors ×ˢ R, p.1 * p.2 ∈ sieveSet z M := by
    intro p hp; rcases mem_product.mp hp with ⟨he, hr⟩
    rcases mem_sieveSet_iff.mp (mem_filter.mp hr).1 with ⟨hr1, hrz, hrsf, hrcop⟩
    have he_dvd := Nat.dvd_of_mem_divisors he
    have hcop_er : p.1.Coprime p.2 := ((mem_filter.mp hr).2.coprime_dvd_right he_dvd).symm
    exact mem_sieveSet_iff.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors he) hr1,
      (Nat.mul_le_mul (Nat.le_of_dvd hd1 he_dvd) hrz).trans (Nat.mul_div_le z d),
      (Nat.squarefree_mul hcop_er).mpr ⟨hsf.squarefree_of_dvd he_dvd, hrsf⟩,
      (hcop.coprime_dvd_left he_dvd).mul_left hrcop⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) (↑(d.divisors ×ˢ R) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨he₁, hr₁⟩
    rcases mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨he₂, hr₂⟩
    have h12 : p₁.1 ∣ p₂.1 :=
      ((mem_filter.mp hr₂).2.coprime_dvd_right
        (Nat.dvd_of_mem_divisors he₁)).symm.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
    have h21 : p₂.1 ∣ p₁.1 :=
      ((mem_filter.mp hr₁).2.coprime_dvd_right
        (Nat.dvd_of_mem_divisors he₂)).symm.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
    have he_eq := Nat.dvd_antisymm h12 h21
    exact Prod.ext he_eq
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors he₁)
        (by dsimp only at heq; rw [← he_eq] at heq; exact heq))
  calc ∑ p ∈ d.divisors ×ˢ R, wMul g (p.1 * p.2)
      = ∑ q ∈ (d.divisors ×ˢ R).image (fun p ↦ p.1 * p.2), wMul g q :=
          (Finset.sum_image hinj).symm
    _ ≤ selbergG g z M :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun q hq _ ↦ (wMul_pos_of_coprime hg (mem_sieveSet_iff.mp hq).2.2.2).le

private lemma selbergLambda_mul_gMul_eq_sum {g : ℕ → ℝ} {z M d : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1)
    (hd : d ∈ sieveSet z M) :
    selbergLambda g z M d * gMul g d =
      ∑ m ∈ (sieveSet z M).filter (d ∣ ·),
        (ArithmeticFunction.moebius (m / d) : ℝ) *
          ((ArithmeticFunction.moebius m : ℝ) * wMul g m / selbergG g z M) := by
  rcases mem_sieveSet_iff.mp hd with ⟨hd1, _, hdsf, hdcop⟩
  have hg_ne : gMul g d ≠ 0 := (gMul_pos_of_coprime hg hdcop).ne'
  have hf_ne : fMul g d ≠ 0 := (fMul_pos_of_coprime hg hdcop).ne'
  simp only [selbergLambda, hd, ↓reduceIte]
  have hLHS : (ArithmeticFunction.moebius d : ℝ) / (gMul g d * fMul g d * selbergG g z M) *
      (∑ r ∈ (sieveSet (z / d) M).filter (fun r ↦ Nat.Coprime r d), wMul g r) * gMul g d =
      ∑ r ∈ (sieveSet (z / d) M).filter (fun r ↦ Nat.Coprime r d),
        (ArithmeticFunction.moebius d : ℝ) * (wMul g d * wMul g r) / selbergG g z M := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [eq_inv_of_mul_eq_one_right (fMul_mul_wMul_eq_one hg hdcop)]
    field_simp [hg_ne, hf_ne]
  rw [hLHS]
  refine Finset.sum_bij (fun r _ ↦ d * r) ?_ (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd1 h) ?_ ?_
  · intro r hr; rcases mem_sieveSet_iff.mp (mem_filter.mp hr).1 with ⟨hr1, hrz, hrsf, hrcop⟩
    have hcop_dr : d.Coprime r := (mem_filter.mp hr).2.symm
    exact mem_filter.mpr ⟨mem_sieveSet_iff.mpr ⟨Nat.mul_pos hd1 hr1,
      (Nat.mul_le_mul_left d hrz).trans (Nat.mul_div_le z d),
      (Nat.squarefree_mul hcop_dr).mpr ⟨hdsf, hrsf⟩, hdcop.mul_left hrcop⟩, dvd_mul_right d r⟩
  · intro m hm; rcases mem_sieveSet_iff.mp (mem_filter.mp hm).1 with ⟨hm1, hmz, hmsf, hmcop⟩
    have hdm : d ∣ m := (mem_filter.mp hm).2
    have hrm : m / d ∣ m := Nat.div_dvd_of_dvd hdm
    have hcop_dr : d.Coprime (m / d) :=
      (Nat.squarefree_mul_iff.mp (by rwa [Nat.mul_div_cancel' hdm])).1
    exact ⟨m / d, mem_filter.mpr ⟨mem_sieveSet_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd1,
      Nat.div_le_div_right hmz, hmsf.squarefree_of_dvd hrm, hmcop.coprime_dvd_left hrm⟩,
      hcop_dr.symm⟩, Nat.mul_div_cancel' hdm⟩
  · intro r hr; rcases mem_sieveSet_iff.mp (mem_filter.mp hr).1 with ⟨hr1, _, hrsf, _⟩
    have hcop_dr : d.Coprime r := (mem_filter.mp hr).2.symm
    have hw_mul : wMul g (d * r) = wMul g d * wMul g r :=
      prod_primeFactors_mul (by omega) (by omega) hcop_dr (fun p ↦ g p / (1 - g p))
    have hmoeb : (ArithmeticFunction.moebius (d * r) : ℝ) =
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dr
    rw [Nat.mul_div_cancel_left r hd1, hw_mul, hmoeb]
    have hmul : (ArithmeticFunction.moebius r : ℝ) *
        ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ)) =
        (ArithmeticFunction.moebius d : ℝ) := by
      calc _ = (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ) ^ 2 := by
              ring
        _ = (ArithmeticFunction.moebius d : ℝ) := by rw [moebius_sq_of_squarefree hrsf, mul_one]
    calc (ArithmeticFunction.moebius d : ℝ) * (wMul g d * wMul g r) / selbergG g z M
        = (ArithmeticFunction.moebius r : ℝ) *
            ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ)) *
            (wMul g d * wMul g r) / selbergG g z M := by rw [hmul]
      _ = _ := by ring

private lemma sum_selbergLambda_mul_gMul_eq {g : ℕ → ℝ} {z M q : ℕ}
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1)
    (hq : q ∈ sieveSet z M) :
    ∑ d ∈ (sieveSet z M).filter (q ∣ ·), selbergLambda g z M d * gMul g d =
      (ArithmeticFunction.moebius q : ℝ) * wMul g q / selbergG g z M := by
  let y : ℕ → ℝ := fun m ↦ (ArithmeticFunction.moebius m : ℝ) * wMul g m / selbergG g z M
  have hrew : ∑ d ∈ (sieveSet z M).filter (q ∣ ·), selbergLambda g z M d * gMul g d =
      ∑ d ∈ (sieveSet z M).filter (q ∣ ·), ∑ m ∈ sieveSet z M,
        if d ∣ m then (ArithmeticFunction.moebius (m / d) : ℝ) * y m else 0 :=
    Finset.sum_congr rfl fun d hd ↦ by
      rw [selbergLambda_mul_gMul_eq_sum hg (mem_filter.mp hd).1, Finset.sum_filter]
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ m ∈ sieveSet z M,
      (∑ d ∈ (sieveSet z M).filter (q ∣ ·),
        if d ∣ m then (ArithmeticFunction.moebius (m / d) : ℝ) * y m else 0) =
      if m = q then y q else 0 := by
    intro m hm
    by_cases hqm : q ∣ m
    · rcases mem_sieveSet_iff.mp hm with ⟨hm1, hmz, hmsf, hmcop⟩
      rcases mem_sieveSet_iff.mp hq with ⟨hq1, _, _, _⟩
      rw [show (∑ d ∈ (sieveSet z M).filter (q ∣ ·),
            if d ∣ m then (ArithmeticFunction.moebius (m / d) : ℝ) * y m else 0) =
          (∑ d ∈ ((sieveSet z M).filter (q ∣ ·)).filter (· ∣ m),
            (ArithmeticFunction.moebius (m / d) : ℝ)) * y m by
        rw [← Finset.sum_filter, Finset.sum_mul]]
      have hbij : ∑ d ∈ ((sieveSet z M).filter (q ∣ ·)).filter (· ∣ m),
            (ArithmeticFunction.moebius (m / d) : ℝ) =
          ∑ e ∈ (m / q).divisors, (ArithmeticFunction.moebius e : ℝ) := by
        refine Finset.sum_bij (fun d _ ↦ m / d) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro d hd
          obtain ⟨a, ha⟩ := (mem_filter.mp (mem_filter.mp hd).1).2
          obtain ⟨b, hb⟩ := (mem_filter.mp hd).2
          have hd0 : 0 < d := (mem_sieveSet_iff.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
          refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hm1 hqm) hq1).ne'⟩
          rw [hb, Nat.mul_div_cancel_left b hd0, ha, mul_assoc, Nat.mul_div_cancel_left _ hq1]
          exact dvd_mul_left b a
        · intro d₁ hd₁ d₂ hd₂ heq
          have hdm₁ := (mem_filter.mp hd₁).2; have hdm₂ := (mem_filter.mp hd₂).2
          have he_pos := Nat.div_pos (Nat.le_of_dvd hm1 hdm₁)
            (mem_sieveSet_iff.mp (mem_filter.mp (mem_filter.mp hd₁).1).1).1
          have h1 := Nat.mul_div_cancel' hdm₁
          have h2 := Nat.mul_div_cancel' hdm₂
          exact Nat.eq_of_mul_eq_mul_right he_pos (by rw [h1, heq, h2])
        · intro e he
          have hek := Nat.dvd_of_mem_divisors he
          let d := q * ((m / q) / e)
          have hmul : d * e = m := by
            dsimp [d]; rw [mul_assoc, Nat.div_mul_cancel hek, Nat.mul_div_cancel' hqm]
          have hdm : d ∣ m := ⟨e, hmul.symm⟩
          have hd1 : 1 ≤ d := Nat.mul_pos hq1
            (Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm1 hqm) hq1) hek)
              (Nat.pos_of_mem_divisors he))
          exact ⟨d, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sieveSet_iff.mpr
            ⟨hd1, (Nat.le_of_dvd hm1 hdm).trans hmz, hmsf.squarefree_of_dvd hdm,
              hmcop.coprime_dvd_left hdm⟩, dvd_mul_right q _⟩, hdm⟩,
            by rw [← hmul, Nat.mul_div_cancel_left e hd1]⟩
      rw [hbij, sum_divisors_moebius_real (Nat.div_pos (Nat.le_of_dvd hm1 hqm) hq1)]
      have hdiv_eq : m / q = 1 ↔ m = q :=
        ⟨fun h1 ↦ by have := Nat.mul_div_cancel' hqm; rw [h1, mul_one] at this; exact this.symm,
          fun h1 ↦ by rw [h1, Nat.div_self hq1]⟩
      by_cases heq : m = q
      · rw [heq, Nat.div_self hq1]; simp
      · have hmqne : m / q ≠ 1 := mt hdiv_eq.mp heq
        simp [hmqne, heq]
    · have hne : m ≠ q := fun h ↦ hqm (h ▸ dvd_rfl)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hnd : ¬ d ∣ m := fun hdm ↦ hqm ((mem_filter.mp hd).2.trans hdm)
      simp [hnd]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ _ (fun _ ↦ y q)]
  simp [hq, y]

/-- Exact evaluation of the Selberg quadratic form:
$\sum_{d_1, d_2 \in \mathcal{D}(z, M)} \lambda_{d_1} \lambda_{d_2} g([d_1, d_2]) = G(z)^{-1}$. -/
theorem selberg_quadratic_eq {g : ℕ → ℝ} {z M : ℕ} (hz : 1 ≤ z)
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) :
    ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
      selbergLambda g z M d₁ * selbergLambda g z M d₂ * gMul g (Nat.lcm d₁ d₂) =
      (selbergG g z M)⁻¹ := by
  have hlcm : ∀ d₁ ∈ sieveSet z M, ∀ d₂ ∈ sieveSet z M,
      gMul g (Nat.lcm d₁ d₂) =
        gMul g d₁ * gMul g d₂ * ∑ q ∈ sieveSet z M,
          if q ∣ d₁ ∧ q ∣ d₂ then fMul g q else 0 := by
    intro d₁ hd₁ d₂ hd₂
    rcases mem_sieveSet_iff.mp hd₁ with ⟨h1, h1z, h1sf, h1cop⟩
    rcases mem_sieveSet_iff.mp hd₂ with ⟨h2, _, _, _⟩
    have hlcm_pf : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
      ext p
      rw [mem_union, Nat.mem_primeFactors_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)),
        Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega)]
      exact ⟨fun ⟨hp, hdvd⟩ ↦ (hp.prime.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul d₁ d₂))).imp
          (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
        fun h ↦ h.elim (fun ⟨hp, h⟩ ↦ ⟨hp, h.trans (Nat.dvd_lcm_left d₁ d₂)⟩)
          (fun ⟨hp, h⟩ ↦ ⟨hp, h.trans (Nat.dvd_lcm_right d₁ d₂)⟩)⟩
    have hgcd_pf : (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
      ext p
      rw [mem_inter, Nat.mem_primeFactors_of_ne_zero (Nat.gcd_ne_zero_left (by omega)),
        Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega),
        Nat.dvd_gcd_iff]; tauto
    have hprod : gMul g (Nat.lcm d₁ d₂) * gMul g (Nat.gcd d₁ d₂) = gMul g d₁ * gMul g d₂ := by
      unfold gMul; rw [hlcm_pf, hgcd_pf, Finset.prod_union_inter]
    have hgcd_cop := h1cop.coprime_dvd_left (Nat.gcd_dvd_left d₁ d₂)
    have hgcd_sf := h1sf.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = (sieveSet z M).filter (fun q ↦ q ∣ d₁ ∧ q ∣ d₂) := by
      ext q; rw [Nat.mem_divisors, mem_filter, mem_sieveSet_iff, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hq1, hq2⟩, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hq1 h1,
          (Nat.le_of_dvd h1 hq1).trans h1z, h1sf.squarefree_of_dvd hq1,
          h1cop.coprime_dvd_left hq1⟩, hq1, hq2⟩,
        fun ⟨_, hq1, hq2⟩ ↦ ⟨⟨hq1, hq2⟩, Nat.gcd_ne_zero_left (by omega)⟩⟩
    rw [show gMul g (Nat.lcm d₁ d₂) = gMul g d₁ * gMul g d₂ * (gMul g (Nat.gcd d₁ d₂))⁻¹ by
        rw [← hprod, mul_inv_cancel_right₀ (gMul_pos_of_coprime hg hgcd_cop).ne'],
      gMul_inv_eq_sum_fMul hg hgcd_sf hgcd_cop, hdiv_eq, Finset.sum_filter]
  have hstep1 :
      ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
        selbergLambda g z M d₁ * selbergLambda g z M d₂ * gMul g (Nat.lcm d₁ d₂) =
      ∑ q ∈ sieveSet z M, fMul g q *
        (∑ d ∈ (sieveSet z M).filter (q ∣ ·), selbergLambda g z M d * gMul g d) ^ 2 := by
    have h1 :
        ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ * gMul g (Nat.lcm d₁ d₂) =
        ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M, ∑ q ∈ sieveSet z M,
          if q ∣ d₁ ∧ q ∣ d₂ then
            fMul g q * (selbergLambda g z M d₁ * gMul g d₁) *
              (selbergLambda g z M d₂ * gMul g d₂)
          else 0 :=
      Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ by
        rw [hlcm d₁ hd₁ d₂ hd₂, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [h1, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    by_cases hq1 : q ∣ d₁
    · simp only [hq1, ↓reduceIte, true_and, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · simp [hq1]
  rw [hstep1]
  have hG_ne : selbergG g z M ≠ 0 := (selbergG_pos hz hg).ne'
  have hstep2 : ∑ q ∈ sieveSet z M, fMul g q *
        (∑ d ∈ (sieveSet z M).filter (q ∣ ·), selbergLambda g z M d * gMul g d) ^ 2 =
      ∑ q ∈ sieveSet z M, wMul g q * ((selbergG g z M) ^ 2)⁻¹ := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rcases mem_sieveSet_iff.mp hq with ⟨_, _, hqsf, hqcop⟩
    rw [sum_selbergLambda_mul_gMul_eq hg hq]
    calc fMul g q * ((ArithmeticFunction.moebius q : ℝ) * wMul g q / selbergG g z M) ^ 2
        = (fMul g q * wMul g q) * (ArithmeticFunction.moebius q : ℝ) ^ 2 *
            (wMul g q * ((selbergG g z M) ^ 2)⁻¹) := by ring
      _ = wMul g q * ((selbergG g z M) ^ 2)⁻¹ := by
            rw [fMul_mul_wMul_eq_one hg hqcop, moebius_sq_of_squarefree hqsf]; ring
  rw [hstep2, ← Finset.sum_mul]
  change selbergG g z M * ((selbergG g z M) ^ 2)⁻¹ = (selbergG g z M)⁻¹
  field_simp [hG_ne]

/-- Abstract Selberg $\Lambda^2$-sieve upper bound for any nonnegative weight function `wt` on a
finite set `S` and sifting map `f : α → ℕ`. -/
theorem selberg_sifted_sum_le {α : Type*} (S : Finset α) (wt : α → ℝ)
    (hwt : ∀ x ∈ S, 0 ≤ wt x) (f : α → ℕ) (g : ℕ → ℝ) (z M : ℕ) (hz : 1 ≤ z)
    (hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1) :
    ∑ x ∈ S.filter (fun x ↦ ∀ p ≤ z, p.Prime → Nat.Coprime p M → ¬ p ∣ f x), wt x ≤
      ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
        selbergLambda g z M d₁ * selbergLambda g z M d₂ *
          ∑ x ∈ S.filter (fun x ↦ Nat.lcm d₁ d₂ ∣ f x), wt x := by
  let S' := S.filter (fun x ↦ ∀ p ≤ z, p.Prime → Nat.Coprime p M → ¬ p ∣ f x)
  have hsifted_one : ∀ x ∈ S',
      ∑ d ∈ (sieveSet z M).filter (· ∣ f x), selbergLambda g z M d = 1 := by
    intro x hx
    have hfilt : (sieveSet z M).filter (· ∣ f x) = {1} := by
      ext d; simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hd, hdf⟩ ↦ by_contra fun hd1 ↦ ?_, fun h ↦ h ▸ ⟨one_mem_sieveSet hz, one_dvd _⟩⟩
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      rcases mem_sieveSet_iff.mp hd with ⟨hd_pos, hdz, _, hdcop⟩
      exact (mem_filter.mp hx).2 p ((Nat.le_of_dvd hd_pos hpd).trans hdz) hp
        (hdcop.coprime_dvd_left hpd) (hpd.trans hdf)
    rw [hfilt, Finset.sum_singleton, selbergLambda_one hz hg]
  have h1 : ∑ x ∈ S', wt x ≤
      ∑ x ∈ S, wt x * (∑ d ∈ (sieveSet z M).filter (· ∣ f x), selbergLambda g z M d) ^ 2 :=
    (Finset.sum_congr rfl fun x hx ↦ by rw [hsifted_one x hx]; ring).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ ↦
        mul_nonneg (hwt x hx) (sq_nonneg _))
  have h2 : ∑ x ∈ S, wt x *
        (∑ d ∈ (sieveSet z M).filter (· ∣ f x), selbergLambda g z M d) ^ 2 =
      ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
        selbergLambda g z M d₁ * selbergLambda g z M d₂ *
          ∑ x ∈ S.filter (fun x ↦ Nat.lcm d₁ d₂ ∣ f x), wt x := by
    have hexp : ∀ x ∈ S,
        wt x * (∑ d ∈ (sieveSet z M).filter (· ∣ f x), selbergLambda g z M d) ^ 2 =
          ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
            if Nat.lcm d₁ d₂ ∣ f x then
              selbergLambda g z M d₁ * selbergLambda g z M d₂ * wt x
            else 0 := by
      intro x _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      by_cases h1 : d₁ ∣ f x
      · simp only [h1, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        by_cases h2 : d₂ ∣ f x
        · simp only [h2, Nat.lcm_dvd h1 h2, ↓reduceIte]; ring
        · simp [h2, show ¬ Nat.lcm d₁ d₂ ∣ f x from fun h ↦ h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)]
      · simp [h1, show ∀ d₂, ¬ Nat.lcm d₁ d₂ ∣ f x from
          fun d₂ h ↦ h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  exact h1.trans_eq h2

/-! ### 2. 4-Dimensional Lower Bound on $\sum_{q \in \mathcal{D}(z, 210 M_0)} 4^{\omega(q)} / q$ -/

private def tau2 : ArithmeticFunction ℕ := ArithmeticFunction.zeta * ArithmeticFunction.zeta

private def tau4 : ArithmeticFunction ℕ := tau2 * tau2

private lemma isMultiplicative_tau2 : tau2.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_zeta

private lemma isMultiplicative_tau4 : tau4.IsMultiplicative :=
  isMultiplicative_tau2.mul isMultiplicative_tau2

private lemma tau2_prime {p : ℕ} (hp : p.Prime) : tau2 p = 2 := by
  rw [tau2, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f := fun a b ↦ ArithmeticFunction.zeta a * ArithmeticFunction.zeta b),
    hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [ArithmeticFunction.zeta_apply, hp.ne_zero]

private lemma tau4_prime {p : ℕ} (hp : p.Prime) : tau4 p = 4 := by
  rw [tau4, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b ↦ tau2 a * tau2 b),
    hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [isMultiplicative_tau2.map_one, tau2_prime hp, Nat.div_self hp.pos]

private lemma tau4_of_squarefree {q : ℕ} (hq : Squarefree q) :
    tau4 q = 4 ^ q.primeFactors.card := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization tau4 isMultiplicative_tau4
    hq.ne_zero, Nat.prod_factorization_eq_prod_primeFactors]
  calc ∏ p ∈ q.primeFactors, tau4 (p ^ q.factorization p)
      = ∏ _p ∈ q.primeFactors, 4 := Finset.prod_congr rfl fun p hp ↦ by
          have hp' := Nat.prime_of_mem_primeFactors hp
          have hpos := hp'.factorization_pos_of_dvd hq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
          have hle1 : q.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p * p ∣ q := by
              rw [← sq]; exact (hp'.pow_dvd_iff_le_factorization hq.ne_zero).mpr (by omega)
            exact hp'.ne_one (Nat.isUnit_iff.mp (hq p hd2))
          rw [show q.factorization p = 1 by omega, pow_one, tau4_prime hp']
    _ = 4 ^ q.primeFactors.card := by simp

private lemma sum_tau4_prime_pow_le {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      (1 - (p : ℝ)⁻¹)⁻¹ ^ 4 := by
  set t : ℝ := (p : ℝ)⁻¹
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have ht_nn : 0 ≤ t := by positivity
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr (by dsimp [t]; rw [inv_lt_one_iff₀]; right; linarith)
  let R := Finset.range (E + 1)
  have hgeom : ∑ i ∈ R, t ^ i ≤ (1 - t)⁻¹ := by
    have hmul : (∑ i ∈ R, t ^ i) * (1 - t) = 1 - t ^ (E + 1) := by
      have := geom_sum_mul_neg t (E + 1); linarith
    rw [← one_div, le_div_iff₀ h1mt_pos]; rw [hmul]; linarith [pow_nonneg ht_nn (E + 1)]
  have htau2_eq : ∀ k : ℕ, tau2 (p ^ k) = k + 1 := fun k ↦ by
    rw [tau2, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun a b ↦ ArithmeticFunction.zeta a * ArithmeticFunction.zeta b),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    calc ∑ i ∈ Finset.range (k + 1),
            ArithmeticFunction.zeta (p ^ i) * ArithmeticFunction.zeta (p ^ k / p ^ i)
        = ∑ _i ∈ Finset.range (k + 1), 1 := Finset.sum_congr rfl fun i hi ↦ by
            have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
            have h2 : p ^ k / p ^ i ≠ 0 := by
              rw [Nat.pow_div hik hp.pos]; exact pow_ne_zero _ hp.ne_zero
            simp [ArithmeticFunction.zeta_apply, hp.ne_zero, h2]
      _ = k + 1 := by simp
  have htau4_eq : ∀ e : ℕ,
      tau4 (p ^ e) = ∑ k ∈ Finset.range (e + 1), tau2 (p ^ k) * tau2 (p ^ (e - k)) := by
    intro e
    rw [tau4, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b ↦ tau2 a * tau2 b),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hk)) hp.pos]
  have hconv : ∀ (a : ℕ → ℝ), (∀ k, 0 ≤ a k) →
      ∑ e ∈ R, (∑ k ∈ Finset.range (e + 1), a k * a (e - k)) * t ^ e ≤
        (∑ k ∈ R, a k * t ^ k) ^ 2 := by
    intro a ha
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hLHS : ∑ e ∈ R, (∑ k ∈ Finset.range (e + 1), a k * a (e - k)) * t ^ e =
        ∑ e ∈ R, ∑ u ∈ (R ×ˢ R).filter (fun u ↦ u.1 + u.2 = e),
          a u.1 * t ^ u.1 * (a u.2 * t ^ u.2) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heE : e ≤ E := Nat.lt_succ_iff.mp (mem_range.mp he)
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun k _ ↦ (k, e - k)) ?_ ?_ ?_ ?_
      · intro k hk
        have hke : k ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hk)
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).1
      · intro u hu; have hsum := (mem_filter.mp hu).2
        exact ⟨u.1, mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
      · intro k hk
        have hke : k ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show t ^ e = t ^ k * t ^ (e - k) by rw [← pow_add, Nat.add_sub_of_le hke]]; ring
    rw [hLHS, ← Finset.sum_biUnion fun e₁ _ e₂ _ hne ↦
      Finset.disjoint_left.mpr fun u h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
      fun u _ _ ↦ by have := ha u.1; have := ha u.2; positivity
  have hsq1 : ∑ k ∈ R, (tau2 (p ^ k) : ℝ) * t ^ k ≤ (∑ i ∈ R, t ^ i) ^ 2 := by
    simpa [htau2_eq] using hconv (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  have hsq2 : ∑ e ∈ R, (tau4 (p ^ e) : ℝ) * t ^ e ≤ (∑ k ∈ R, (tau2 (p ^ k) : ℝ) * t ^ k) ^ 2 := by
    simpa [htau4_eq, Nat.cast_sum, Nat.cast_mul] using
      hconv (fun k ↦ (tau2 (p ^ k) : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
  calc ∑ e ∈ R, (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e
      = ∑ e ∈ R, (tau4 (p ^ e) : ℝ) * t ^ e :=
          Finset.sum_congr rfl fun _ _ ↦ by dsimp [t]; rw [inv_pow, div_eq_mul_inv]
    _ ≤ (∑ k ∈ R, (tau2 (p ^ k) : ℝ) * t ^ k) ^ 2 := hsq2
    _ ≤ ((∑ i ∈ R, t ^ i) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsq1 2
    _ = (∑ i ∈ R, t ^ i) ^ 4 := by ring
    _ ≤ (1 - t)⁻¹ ^ 4 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht_nn _) hgeom 4

private lemma inv_one_sub_pow_four_sub_le {p : ℕ} (hp : 11 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ^ 4 - 4 / (p : ℝ) ≤ 1 + 20 / (p : ℝ) ^ 2 := by
  set t : ℝ := (p : ℝ)⁻¹
  have hp11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 11 := by dsimp [t]; rw [one_div]; exact inv_anti₀ (by norm_num) hp11
  have h4 : (1 - t) ^ 4 > 0 := pow_pos (by linarith) 4
  have hpoly : 1 ≤ (1 + 4 * t + 20 * t ^ 2) * (1 - t) ^ 4 := by
    have : (1 + 4 * t + 20 * t ^ 2) * (1 - t) ^ 4 - 1 =
        t ^ 2 * (10 * (1 - 6 * t) + t ^ 2 * (105 - 76 * t) + 20 * t ^ 4) := by ring
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hdiv : (1 - t)⁻¹ ^ 4 ≤ 1 + 4 * t + 20 * t ^ 2 := by
    rw [inv_pow, ← one_div, div_le_iff₀ h4]; linarith
  have hrew1 : 4 / (p : ℝ) = 4 * t := by dsimp [t]; ring
  have hrew2 : 20 / (p : ℝ) ^ 2 = 20 * t ^ 2 := by dsimp [t]; rw [inv_pow]; ring
  linarith

private lemma inv_one_sub_pow_four_le_one_add_eight_div {p : ℕ} (hp : 8 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ^ 4 ≤ 1 + 8 / (p : ℝ) := by
  set t : ℝ := (p : ℝ)⁻¹
  have hp8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 8 := by dsimp [t]; rw [one_div]; exact inv_anti₀ (by norm_num) hp8
  have h4 : (1 - t) ^ 4 > 0 := pow_pos (by linarith) 4
  have hpoly : 1 ≤ (1 + 8 * t) * (1 - t) ^ 4 := by
    have : (1 + 8 * t) * (1 - t) ^ 4 - 1 =
        t * (4 - 26 * t) + t ^ 3 * (44 - 31 * t) + 8 * t ^ 5 := by ring
    nlinarith [pow_nonneg ht_pos.le 3, pow_nonneg ht_pos.le 5]
  rw [inv_pow, ← one_div, div_le_iff₀ h4, show 8 / (p : ℝ) = 8 * t by dsimp [t]; ring]
  exact hpoly

private lemma sum_inv_sq_primesLE_le_one (z : ℕ) :
    ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : Nat.primesLE z ⊆ Finset.Icc 2 z := fun p hp ↦
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, (Nat.mem_primesLE.mp hp).1⟩
  have hle_Icc : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsum_le : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.Icc 2 k, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (k : ℝ) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      rw [show Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) by
          ext x; simp only [mem_Icc, mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
            1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)]; ring]
        exact one_div_le_one_div_of_le (mul_pos hr_pos hr1_pos) (by push_cast; nlinarith)
      linarith
  cases z with
  | zero => simp
  | succ m =>
    have := hsum_le (m + 1) (by omega)
    have hnn : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma log_le_four_mul_harmonic {z : ℕ} (hz : 1 ≤ z) :
    Real.log (z : ℝ) / 4 ≤
      ∑ n ∈ Finset.Icc 1 ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊, (1 : ℝ) / (n : ℝ) := by
  set K := ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have h1 : Real.log (z : ℝ) / 4 ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
    have hlt : (z : ℝ) ^ ((1 : ℝ) / 4) < (K : ℝ) + 1 :=
      Nat.lt_floor_add_one ((z : ℝ) ^ ((1 : ℝ) / 4))
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) hlt.le
    rw [Real.log_rpow hz_pos] at hlog; push_cast; linarith
  have h2 : ∀ k : ℕ, Real.log ((k + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / (n : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [mem_Icc, mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hm2.ne' hm1.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
        have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
        linarith
      linarith
  exact h1.trans (h2 K)

private lemma prod_one_le_of_subset {s t : Finset ℕ} (h : s ⊆ t) {f : ℕ → ℝ}
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have h1 : ∀ u : Finset ℕ, (∀ x ∈ u, 1 ≤ f x) → 1 ≤ ∏ x ∈ u, f x := by
    intro u; induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a u ha ih =>
      intro hu; rw [Finset.prod_insert ha]
      nlinarith [hu a (mem_insert_self a u), ih fun x hx ↦ hu x (mem_insert_of_mem hx)]
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun x hx ↦ le_trans zero_le_one (hf x (h hx)))
    (h1 _ fun x hx ↦ hf x (mem_sdiff.mp hx).1)

private lemma mul_sum_div_le_conv {f g : ArithmeticFunction ℕ} {A B : ℕ} :
    (∑ a ∈ Finset.Icc 1 A, (f a : ℝ) / (a : ℝ)) *
      (∑ b ∈ Finset.Icc 1 B, (g b : ℝ) / (b : ℝ)) ≤
      ∑ N ∈ Finset.Icc 1 (A * B), (((f * g) N : ℕ) : ℝ) / (N : ℝ) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 A ×ˢ Finset.Icc 1 B)
    (t := Finset.Icc 1 (A * B)) (g := fun p ↦ p.1 * p.2)
    (f := fun p ↦ (f p.1 : ℝ) / (p.1 : ℝ) * ((g p.2 : ℝ) / (p.2 : ℝ)))
    (fun p hp ↦ by
      simp only [mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩)
  rw [← hfib]
  refine Finset.sum_le_sum fun N hN ↦ ?_
  have hN1 : 1 ≤ N := (mem_Icc.mp hN).1
  have hrew : ∑ p ∈ (Finset.Icc 1 A ×ˢ Finset.Icc 1 B).filter (fun p ↦ p.1 * p.2 = N),
      (f p.1 : ℝ) / (p.1 : ℝ) * ((g p.2 : ℝ) / (p.2 : ℝ)) =
      (∑ p ∈ (Finset.Icc 1 A ×ˢ Finset.Icc 1 B).filter (fun p ↦ p.1 * p.2 = N),
        (f p.1 : ℝ) * (g p.2 : ℝ)) * (N : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmul : ((p.1 * p.2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    push_cast at hmul; rw [← hmul]; ring
  rw [hrew, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum]
  have hsub : (Finset.Icc 1 A ×ˢ Finset.Icc 1 B).filter (fun p ↦ p.1 * p.2 = N) ⊆
      N.divisorsAntidiagonal := fun p hp ↦
    Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, by omega⟩
  simpa only [Nat.cast_mul] using
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma log_pow_four_div_le_sum_tau4 {z : ℕ} (hz : 1 ≤ z) :
    (Real.log (z : ℝ)) ^ 4 / 256 ≤ ∑ N ∈ Finset.Icc 1 z, (tau4 N : ℝ) / (N : ℝ) := by
  set K := ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hK4_le : K ^ 4 ≤ z := by
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity) :
      (K : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / 4)) 4
    have hpow : ((z : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
    rw [hpow] at h4; exact_mod_cast h4
  have h1 : (Real.log (z : ℝ)) ^ 4 / 256 ≤ (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) ^ 4 := by
    have := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by exact_mod_cast hz)) (by norm_num))
      (log_le_four_mul_harmonic hz) 4
    linarith [show (Real.log (z : ℝ) / 4) ^ 4 = (Real.log (z : ℝ)) ^ 4 / 256 by ring]
  have hzeta_eq : ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 K, (ArithmeticFunction.zeta n : ℝ) / (n : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      simp [ArithmeticFunction.zeta_apply, show n ≠ 0 by have := (mem_Icc.mp hn).1; omega]
  have h2 : (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 (K * K), (tau2 m : ℝ) / (m : ℝ) := by
    rw [hzeta_eq, sq]; exact mul_sum_div_le_conv
  have h3 : (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) ^ 4 ≤
      ∑ N ∈ Finset.Icc 1 (K * K * (K * K)), (tau4 N : ℝ) / (N : ℝ) := by
    calc (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) ^ 4
        = ((∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) ^ 2) ^ 2 := by ring
      _ ≤ (∑ m ∈ Finset.Icc 1 (K * K), (tau2 m : ℝ) / (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ ∑ N ∈ Finset.Icc 1 (K * K * (K * K)), (tau4 N : ℝ) / (N : ℝ) := by
          rw [sq]; exact mul_sum_div_le_conv
  have hsub : Finset.Icc 1 (K * K * (K * K)) ⊆ Finset.Icc 1 z := fun N hN ↦
    mem_Icc.mpr ⟨(mem_Icc.mp hN).1,
      (mem_Icc.mp hN).2.trans (by simpa [pow_succ, mul_assoc] using hK4_le)⟩
  exact h1.trans (h3.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity))

private def badPartSet (z M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter fun s ↦ ∀ p ∈ s.primeFactors, p ∣ M ∨ 2 ≤ s.factorization p

private lemma sum_tau4_le_sieveSet_mul_badPartSet (z M : ℕ) :
    ∑ N ∈ Finset.Icc 1 z, (tau4 N : ℝ) / (N : ℝ) ≤
      (∑ q ∈ sieveSet z M, (4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
        ∑ s ∈ badPartSet z M, (tau4 s : ℝ) / (s : ℝ) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let goodP : ℕ → Finset ℕ := fun N ↦
    N.primeFactors.filter fun p ↦ Nat.Coprime p M ∧ N.factorization p = 1
  let qOf : ℕ → ℕ := fun N ↦ ∏ p ∈ goodP N, p
  let sOf : ℕ → ℕ := fun N ↦ N / qOf N
  have hfactor : ∀ N ∈ Finset.Icc 1 z,
      (qOf N, sOf N) ∈ sieveSet z M ×ˢ badPartSet z M ∧ qOf N * sOf N = N ∧
        (tau4 N : ℝ) / (N : ℝ) =
          ((4 : ℝ) ^ (qOf N).primeFactors.card / (qOf N : ℝ)) *
            ((tau4 (sOf N) : ℝ) / (sOf N : ℝ)) := by
    intro N hN
    have hN1 : 1 ≤ N := (mem_Icc.mp hN).1; have hNz : N ≤ z := (mem_Icc.mp hN).2
    have hN0 : N ≠ 0 := by omega
    have hgp_prime : ∀ p ∈ goodP N, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    set q := qOf N; set s := sOf N
    have hq_pos : 1 ≤ q := Finset.one_le_prod fun p hp ↦ (hgp_prime p hp).one_lt.le
    have hq_dvd_N : q ∣ N := by
      have h1 : q ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
        calc q = ∏ p ∈ goodP N, p ^ N.factorization p :=
              Finset.prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2.2, pow_one]
          _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
              Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      rwa [← Nat.prod_factorization_eq_prod_primeFactors,
        Nat.prod_factorization_pow_eq_self hN0] at h1
    have hqs_eq : q * s = N := Nat.mul_div_cancel' hq_dvd_N
    have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hN1 hq_dvd_N) hq_pos
    have hq0 : q ≠ 0 := by omega
    have hs0 : s ≠ 0 := by omega
    have hq_sf : Squarefree q := by
      have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert p t hp ih =>
          intro hS; rw [Finset.prod_insert hp]
          have hcop : p.Coprime (∏ r ∈ t, r) := Nat.Coprime.prod_right fun r hr ↦
            (Nat.coprime_primes (hS p (mem_insert_self p t))
              (hS r (mem_insert_of_mem hr))).mpr (ne_of_mem_of_not_mem hr hp).symm
          exact (Nat.squarefree_mul hcop).mpr
            ⟨(hS p (mem_insert_self p t)).squarefree, ih fun r hr ↦ hS r (mem_insert_of_mem hr)⟩
      exact haux (goodP N) hgp_prime
    have hq_copM : q.Coprime M := Nat.Coprime.prod_left fun p hp ↦ (mem_filter.mp hp).2.1
    have hcop_qs : q.Coprime s := by
      refine Nat.Coprime.prod_left fun p hp ↦ (hgp_prime p hp).coprime_iff_not_dvd.mpr fun hps ↦ ?_
      have h2 : p ^ 2 ∣ N := by
        rw [sq, ← hqs_eq]; exact mul_dvd_mul (Finset.dvd_prod_of_mem _ hp) hps
      have hle := ((hgp_prime p hp).pow_dvd_iff_le_factorization hN0).mp h2
      have h1 := (mem_filter.mp hp).2.2; omega
    have hs_bad : s ∈ badPartSet z M := by
      refine mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hs_pos, (Nat.le_of_dvd hN1 ⟨q, by linarith⟩).trans hNz⟩, fun p hp ↦ ?_⟩
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hps := Nat.dvd_of_mem_primeFactors hp
      have hpN : p ∣ N := hps.trans ⟨q, by linarith⟩
      have hfac_eq : s.factorization p = N.factorization p := by
        have h1 : N.factorization p = q.factorization p + s.factorization p := by
          rw [← hqs_eq, Nat.factorization_mul hq0 hs0, add_apply]
        have hqp : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpd ↦
          hp'.not_dvd_one (hcop_qs.gcd_eq_one ▸ Nat.dvd_gcd hpd hps)
        omega
      by_cases hpM : p ∣ M
      · exact Or.inl hpM
      · right
        have hpos_f := hp'.factorization_pos_of_dvd hN0 hpN
        have hne1 : N.factorization p ≠ 1 := fun h1 ↦
          hp'.not_dvd_one (hcop_qs.gcd_eq_one ▸ Nat.dvd_gcd
            (Finset.dvd_prod_of_mem _ (mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hp', hpN, hN0⟩, hp'.coprime_iff_not_dvd.mpr hpM, h1⟩))
            hps)
        omega
    have htau_eq : (tau4 N : ℝ) / (N : ℝ) =
        ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * ((tau4 s : ℝ) / (s : ℝ)) := by
      have h1 : tau4 N = 4 ^ q.primeFactors.card * tau4 s := by
        rw [← hqs_eq, isMultiplicative_tau4.map_mul_of_coprime hcop_qs, tau4_of_squarefree hq_sf]
      rw [h1, ← hqs_eq]; push_cast; ring
    exact ⟨mem_product.mpr ⟨mem_sieveSet_iff.mpr
      ⟨hq_pos, (Nat.le_of_dvd hN1 hq_dvd_N).trans hNz, hq_sf, hq_copM⟩, hs_bad⟩, hqs_eq, htau_eq⟩
  have hinj : Set.InjOn (fun N ↦ (qOf N, sOf N)) (↑(Finset.Icc 1 z) : Set ℕ) := by
    intro N₁ hN₁ N₂ hN₂ heq
    rcases Prod.mk.inj heq with ⟨hq, hs⟩
    rw [← (hfactor N₁ (Finset.mem_coe.mp hN₁)).2.1, ← (hfactor N₂ (Finset.mem_coe.mp hN₂)).2.1,
      hq, hs]
  calc ∑ N ∈ Finset.Icc 1 z, (tau4 N : ℝ) / (N : ℝ)
      = ∑ N ∈ Finset.Icc 1 z,
          ((4 : ℝ) ^ (qOf N).primeFactors.card / (qOf N : ℝ)) *
            ((tau4 (sOf N) : ℝ) / (sOf N : ℝ)) :=
          Finset.sum_congr rfl fun N hN ↦ (hfactor N hN).2.2
    _ = ∑ p ∈ (Finset.Icc 1 z).image (fun N ↦ (qOf N, sOf N)),
          ((4 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * ((tau4 p.2 : ℝ) / (p.2 : ℝ)) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ ↦
            ((4 : ℝ) ^ p.1.primeFactors.card / (p.1 : ℝ)) * ((tau4 p.2 : ℝ) / (p.2 : ℝ)))
            hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun N hN ↦ (hfactor N hN).1) fun _ _ _ ↦ by positivity

private lemma sum_le_euler_of_primeFactors_subset {z M : ℕ} (P : Finset ℕ) :
    (∀ p ∈ P, p.Prime) → ∀ S : Finset ℕ,
      (∀ s ∈ S, 1 ≤ s ∧ s ≤ z ∧ s.primeFactors ⊆ P ∧
        ∀ p ∈ s.primeFactors, p ∣ M ∨ 2 ≤ s.factorization p) →
      ∑ s ∈ S, (tau4 s : ℝ) / (s : ℝ) ≤
        ∏ p ∈ P,
          ∑ e ∈ (if p ∣ M then Finset.range (z + 1) else insert 0 (Finset.Icc 2 z)),
            (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e := by
  induction P using Finset.induction_on with
  | empty =>
    intro _ S hS
    have hsub : S ⊆ {1} := fun s hs ↦ by
      rcases hS s hs with ⟨hs1, _, hpf, _⟩
      have hpe : s.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have h1 : s = 1 := by
        rw [← Nat.prod_factorization_pow_eq_self (by omega : s ≠ 0),
          Nat.prod_factorization_eq_prod_primeFactors, hpe, prod_empty]
      exact mem_singleton.mpr h1
    rw [prod_empty]
    calc ∑ s ∈ S, (tau4 s : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ ({1} : Finset ℕ), (tau4 s : ℝ) / (s : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp [isMultiplicative_tau4.map_one]
  | @insert p P hp_not ih =>
    intro hP S hS
    have hp : p.Prime := hP p (mem_insert_self p P)
    let E_p : Finset ℕ := if p ∣ M then Finset.range (z + 1) else insert 0 (Finset.Icc 2 z)
    let rOf : ℕ → ℕ := fun s ↦ s / p ^ s.factorization p
    let S' : Finset ℕ := S.image rOf
    have hfactor : ∀ s ∈ S,
        s.factorization p ∈ E_p ∧ rOf s ∈ S' ∧ p ^ s.factorization p * rOf s = s ∧
          (tau4 s : ℝ) / (s : ℝ) =
            ((tau4 (p ^ s.factorization p) : ℝ) / (p : ℝ) ^ s.factorization p) *
              ((tau4 (rOf s) : ℝ) / (rOf s : ℝ)) := by
      intro s hs
      rcases hS s hs with ⟨hs1, hsz, _, hsbad⟩
      have hs0 : s ≠ 0 := by omega
      set e := s.factorization p
      set r := rOf s
      have hpow_dvd : p ^ e ∣ s := Nat.ordProj_dvd s p
      have hmul : p ^ e * r = s := Nat.mul_div_cancel' hpow_dvd
      have hcop : (p ^ e).Coprime r := by
        have hnd : ¬ p ∣ r := by
          intro hpr
          have h1 : p ^ (e + 1) ∣ s := by
            rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hpr
          have hle := (hp.pow_dvd_iff_le_factorization hs0).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left _
      have he_mem : e ∈ E_p := by
        have hle_z : e ≤ z := by
          have h1 : e < 2 ^ e := Nat.lt_two_pow_self
          have h2 := Nat.pow_le_pow_left hp.two_le e
          have h3 := Nat.le_of_dvd hs1 hpow_dvd; omega
        dsimp [E_p]
        by_cases hpM : p ∣ M
        · simp only [hpM, ↓reduceIte]; exact mem_range.mpr (by omega)
        · simp only [hpM, ↓reduceIte]
          by_cases h0 : e = 0
          · simp [h0]
          · have hps : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr
              ⟨hp, (hp.dvd_iff_one_le_factorization hs0).mpr (by omega), hs0⟩
            exact mem_insert_of_mem (mem_Icc.mpr ⟨(hsbad p hps).resolve_left hpM, hle_z⟩)
      have htau : (tau4 s : ℝ) / (s : ℝ) =
          ((tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e) * ((tau4 r : ℝ) / (r : ℝ)) := by
        have ht : tau4 s = tau4 (p ^ e) * tau4 r := by
          rw [← hmul]; exact isMultiplicative_tau4.map_mul_of_coprime hcop
        rw [ht, ← hmul]; push_cast; ring
      exact ⟨he_mem, mem_image_of_mem rOf hs, hmul, htau⟩
    have hS' : ∀ r ∈ S', 1 ≤ r ∧ r ≤ z ∧ r.primeFactors ⊆ P ∧
        ∀ q ∈ r.primeFactors, q ∣ M ∨ 2 ≤ r.factorization q := by
      intro r hr; obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
      rcases hS s hs with ⟨hs1, hsz, hpf, hsbad⟩
      have hs0 : s ≠ 0 := by omega
      set e := s.factorization p
      set r' := rOf s
      have hpow_dvd : p ^ e ∣ s := Nat.ordProj_dvd s p
      have hmul : p ^ e * r' = s := Nat.mul_div_cancel' hpow_dvd
      have hr1 : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hs1 hpow_dvd) (pow_pos hp.pos _)
      have hrz : r' ≤ z := (Nat.le_of_dvd hs1 ⟨p ^ e, by linarith⟩).trans hsz
      have hndp : ¬ p ∣ r' := fun hpr ↦ by
        have h1 : p ^ (e + 1) ∣ s := by
          rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hpr
        have hle := (hp.pow_dvd_iff_le_factorization hs0).mp h1; omega
      have hpf_sub : r'.primeFactors ⊆ P := fun q hq ↦ by
        have hq' := Nat.prime_of_mem_primeFactors hq
        have hqr := Nat.dvd_of_mem_primeFactors hq
        have hqs : q ∈ s.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq', hqr.trans ⟨p ^ e, by linarith⟩, hs0⟩
        rcases mem_insert.mp (hpf hqs) with rfl | hqP
        · exact absurd hqr hndp
        · exact hqP
      refine ⟨hr1, hrz, hpf_sub, fun q hq ↦ ?_⟩
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqr := Nat.dvd_of_mem_primeFactors hq
      have hqs : q ∈ s.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq', hqr.trans ⟨p ^ e, by linarith⟩, hs0⟩
      have hqp : q ≠ p := fun h ↦ hndp (h ▸ hqr)
      have hfeq : r'.factorization q = s.factorization q := by
        have h1 : s.factorization q = (p ^ e).factorization q + r'.factorization q := by
          rw [← hmul, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega),
            add_apply]
        have h2 : (p ^ e).factorization q = 0 := by
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hp.factorization,
            Finsupp.single_apply]
          simp [hqp]
        omega
      rw [hfeq]; exact hsbad q hqs
    have hinj : Set.InjOn (fun s ↦ (s.factorization p, rOf s)) (↑S : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rcases Prod.mk.inj heq with ⟨he, hr⟩
      rw [← (hfactor s₁ (Finset.mem_coe.mp hs₁)).2.2.1,
        ← (hfactor s₂ (Finset.mem_coe.mp hs₂)).2.2.1, he, hr]
    rw [Finset.prod_insert hp_not]
    calc ∑ s ∈ S, (tau4 s : ℝ) / (s : ℝ)
        = ∑ s ∈ S, ((tau4 (p ^ s.factorization p) : ℝ) / (p : ℝ) ^ s.factorization p) *
            ((tau4 (rOf s) : ℝ) / (rOf s : ℝ)) :=
            Finset.sum_congr rfl fun s hs ↦ (hfactor s hs).2.2.2
      _ = ∑ u ∈ S.image (fun s ↦ (s.factorization p, rOf s)),
            ((tau4 (p ^ u.1) : ℝ) / (p : ℝ) ^ u.1) * ((tau4 u.2 : ℝ) / (u.2 : ℝ)) :=
            (Finset.sum_image (f := fun u : ℕ × ℕ ↦
              ((tau4 (p ^ u.1) : ℝ) / (p : ℝ) ^ u.1) * ((tau4 u.2 : ℝ) / (u.2 : ℝ)))
              hinj).symm
      _ ≤ ∑ u ∈ E_p ×ˢ S',
            ((tau4 (p ^ u.1) : ℝ) / (p : ℝ) ^ u.1) * ((tau4 u.2 : ℝ) / (u.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr fun s hs ↦
                mem_product.mpr ⟨(hfactor s hs).1, (hfactor s hs).2.1⟩) fun _ _ _ ↦ by positivity
      _ = (∑ e ∈ E_p, (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e) *
            ∑ r ∈ S', (tau4 r : ℝ) / (r : ℝ) := by rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ (∑ e ∈ E_p, (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e) *
            ∏ q ∈ P, ∑ e ∈ (if q ∣ M then Finset.range (z + 1) else insert 0 (Finset.Icc 2 z)),
              (tau4 (q ^ e) : ℝ) / (q : ℝ) ^ e :=
            mul_le_mul_of_nonneg_left
              (ih (fun q hq ↦ hP q (mem_insert_of_mem hq)) S' hS')
              (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma sum_badPartSet_le_euler (z M : ℕ) :
    ∑ s ∈ badPartSet z M, (tau4 s : ℝ) / (s : ℝ) ≤
      ∏ p ∈ Nat.primesLE z,
        ∑ e ∈ (if p ∣ M then Finset.range (z + 1) else insert 0 (Finset.Icc 2 z)),
          (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e :=
  sum_le_euler_of_primeFactors_subset (Nat.primesLE z)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (badPartSet z M) fun s hs ↦ by
    rcases mem_filter.mp hs with ⟨hsI, hsbad⟩
    rcases mem_Icc.mp hsI with ⟨hs1, hsz⟩
    exact ⟨hs1, hsz, fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hs1 (Nat.dvd_of_mem_primeFactors hp)).trans hsz,
        Nat.prime_of_mem_primeFactors hp⟩, hsbad⟩

private lemma euler_badPart_bound {M₀ z : ℕ} (hM₀ : 1 ≤ M₀) (hz : 1 ≤ z) :
    ∏ p ∈ Nat.primesLE z,
        ∑ e ∈ (if p ∣ 210 * M₀ then Finset.range (z + 1) else insert 0 (Finset.Icc 2 z)),
          (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e ≤
      400 * Real.exp 20 * ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)) := by
  set M := 210 * M₀
  let P := Nat.primesLE z
  let E : ℕ → Finset ℕ := fun p ↦ if p ∣ M then Finset.range (z + 1) else insert 0 (Finset.Icc 2 z)
  let term : ℕ → ℕ → ℝ := fun p e ↦ (tau4 (p ^ e) : ℝ) / (p : ℝ) ^ e
  have hsplit1 := (Finset.prod_filter_mul_prod_filter_not P (· ∣ M)
    (fun p ↦ ∑ e ∈ E p, term p e)).symm
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not (P.filter (· ∣ M)) (· ∣ 210)
    (fun p ↦ ∑ e ∈ E p, term p e)).symm
  have hprime_le10 : ∀ p : ℕ, p.Prime → p ≤ 10 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    intro p hp h10
    have h2 := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 3 (by norm_num) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
  have hge11 : ∀ p : ℕ, p.Prime → ¬ p ∣ 210 → 11 ≤ p := by
    intro p hp hndvd; by_contra hlt
    rcases hprime_le10 p hp (by omega) with rfl | rfl | rfl | rfl <;>
      exact hndvd (by norm_num)
  have hA : ∏ p ∈ (P.filter (· ∣ M)).filter (· ∣ 210), ∑ e ∈ E p, term p e ≤ 400 := by
    have hsub : (P.filter (· ∣ M)).filter (· ∣ 210) ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
      have h210 : p ∣ 2 * 3 * 5 * 7 := (mem_filter.mp hp).2
      have hle7 : p ≤ 7 := by
        rcases hp'.dvd_mul.mp h210 with h1 | h7
        · rcases hp'.dvd_mul.mp h1 with h2 | h5
          · rcases hp'.dvd_mul.mp h2 with h2' | h3
            · exact (Nat.le_of_dvd (by norm_num) h2').trans (by norm_num)
            · exact (Nat.le_of_dvd (by norm_num) h3).trans (by norm_num)
          · exact (Nat.le_of_dvd (by norm_num) h5).trans (by norm_num)
        · exact Nat.le_of_dvd (by norm_num) h7
      rcases hprime_le10 p hp' (by omega) with rfl | rfl | rfl | rfl <;> simp
    have hprod210 : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 - (p : ℝ)⁻¹)⁻¹ ^ 4 ≤ 400 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      norm_num
    calc _ ≤ ∏ p ∈ (P.filter (· ∣ M)).filter (· ∣ 210), (1 - (p : ℝ)⁻¹)⁻¹ ^ 4 :=
            Finset.prod_le_prod₀
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity)
              fun p hp ↦ by
                have hpM := (mem_filter.mp (mem_filter.mp hp).1).2
                have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
                simp only [E, hpM, ↓reduceIte]; exact sum_tau4_prime_pow_le hp' z
      _ ≤ ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 - (p : ℝ)⁻¹)⁻¹ ^ 4 :=
            prod_one_le_of_subset hsub fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                simp only [mem_insert, mem_singleton] at hp
                rcases hp with rfl | rfl | rfl | rfl <;> norm_num
              exact one_le_pow₀ ((one_le_inv₀
                (sub_pos.mpr (by rw [inv_lt_one_iff₀]; right; linarith))).mpr
                (by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ (p : ℝ))]))
      _ ≤ 400 := hprod210
  have hB : ∏ p ∈ (P.filter (· ∣ M)).filter (fun p ↦ ¬ p ∣ 210), ∑ e ∈ E p, term p e ≤
      ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)) := by
    have hsub : (P.filter (· ∣ M)).filter (fun p ↦ ¬ p ∣ 210) ⊆ M₀.primeFactors := fun p hp ↦ by
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
      exact Nat.mem_primeFactors.mpr
        ⟨hp', (hp'.dvd_mul.mp (mem_filter.mp (mem_filter.mp hp).1).2).resolve_left
          (mem_filter.mp hp).2, by omega⟩
    calc _ ≤ ∏ p ∈ (P.filter (· ∣ M)).filter (fun p ↦ ¬ p ∣ 210), (1 + 8 / (p : ℝ)) :=
            Finset.prod_le_prod₀
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity)
              fun p hp ↦ by
                have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
                have hpM := (mem_filter.mp (mem_filter.mp hp).1).2
                have h11 := hge11 p hp' (mem_filter.mp hp).2
                simp only [E, hpM, ↓reduceIte]
                exact (sum_tau4_prime_pow_le hp' z).trans
                  (inv_one_sub_pow_four_le_one_add_eight_div (by omega))
      _ ≤ ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)) :=
            prod_one_le_of_subset hsub fun p _ ↦ by
              have hnn : (0 : ℝ) ≤ 8 / (p : ℝ) := by positivity
              linarith
  have hC : ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), ∑ e ∈ E p, term p e ≤ Real.exp 20 := by
    have hle : ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), ∑ e ∈ E p, term p e ≤
        ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), (1 + 20 / (p : ℝ) ^ 2) := by
      refine Finset.prod_le_prod₀
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity) fun p hp ↦ ?_
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hpM := (mem_filter.mp hp).2
      have h11 := hge11 p hp' (fun h ↦ hpM (h.trans (dvd_mul_right 210 M₀)))
      simp only [E, hpM, ↓reduceIte]
      have hsub_rng : insert 0 (Finset.Icc 2 z) ⊆ (Finset.range (z + 1)).erase 1 := fun e he ↦ by
        simp only [mem_insert, mem_Icc, mem_erase, mem_range] at he ⊢
        rcases he with rfl | ⟨_, _⟩ <;> omega
      have hsum_er : ∑ e ∈ insert 0 (Finset.Icc 2 z), term p e ≤
          (∑ e ∈ Finset.range (z + 1), term p e) - 4 / (p : ℝ) := by
        have h1mem : 1 ∈ Finset.range (z + 1) := mem_range.mpr (by omega)
        have hadd := Finset.add_sum_erase (Finset.range (z + 1)) (term p) h1mem
        have hterm1 : term p 1 = 4 / (p : ℝ) := by simp [term, tau4_prime hp']
        have hle_er := Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (f := term p)
          fun _ _ _ ↦ by dsimp [term]; positivity
        linarith
      exact hsum_er.trans ((sub_le_sub_right (sum_tau4_prime_pow_le hp' z) _).trans
        (inv_one_sub_pow_four_sub_le h11))
    calc _ ≤ ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), (1 + 20 / (p : ℝ) ^ 2) := hle
      _ ≤ Real.exp (∑ p ∈ P.filter (fun p ↦ ¬ p ∣ M), 20 / (p : ℝ) ^ 2) :=
            Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity
      _ ≤ Real.exp 20 := Real.exp_le_exp.mpr <| by
            calc ∑ p ∈ P.filter (fun p ↦ ¬ p ∣ M), 20 / (p : ℝ) ^ 2
                ≤ ∑ p ∈ P, 20 / (p : ℝ) ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun _ _ _ ↦ by positivity
              _ = 20 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ 20 * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_primesLE_le_one z) (by norm_num)
              _ = 20 := mul_one 20
  calc ∏ p ∈ P, ∑ e ∈ E p, term p e
      = (∏ p ∈ (P.filter (· ∣ M)).filter (· ∣ 210), ∑ e ∈ E p, term p e) *
          (∏ p ∈ (P.filter (· ∣ M)).filter (fun p ↦ ¬ p ∣ 210), ∑ e ∈ E p, term p e) *
          (∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), ∑ e ∈ E p, term p e) := by rw [hsplit1, hsplit2]
    _ ≤ (400 * ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ))) * Real.exp 20 :=
          mul_le_mul (mul_le_mul hA hB
            (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity)
            (by norm_num)) hC
            (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity)
            (by positivity)
    _ = 400 * Real.exp 20 * ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)) := by ring

/-- Uniform 4-dimensional lower bound on the Selberg denominator over squarefree integers coprime
to $210 M_0$:
$$\sum_{q \in \mathcal{D}(z, 210 M_0)} \frac{4^{\omega(q)}}{q}
  \ge c_0 (\log z)^4 \prod_{p \mid M_0} \left(1 + \frac{8}{p}\right)^{-1}.$$ -/
theorem exists_selbergG_four_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M₀ z : ℕ), 1 ≤ M₀ → 1 ≤ z →
      c₀ * (Real.log (z : ℝ)) ^ 4 * (∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)))⁻¹ ≤
        ∑ q ∈ sieveSet z (210 * M₀), (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  let c₀ : ℝ := 1 / (256 * 400 * Real.exp 20)
  refine ⟨c₀, by positivity, fun M₀ z hM₀ hz ↦ ?_⟩
  have hstep1 := log_pow_four_div_le_sum_tau4 hz
  have hstep2 := sum_tau4_le_sieveSet_mul_badPartSet z (210 * M₀)
  have hstep3 := (sum_badPartSet_le_euler z (210 * M₀)).trans (euler_badPart_bound hM₀ hz)
  have hprod_pos : 0 < ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hden_pos : 0 < 400 * Real.exp 20 * ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)) := by positivity
  have hdiv := (div_le_iff₀ hden_pos).mpr <|
    hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3
      (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  calc c₀ * (Real.log (z : ℝ)) ^ 4 * (∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ)))⁻¹
      = (Real.log (z : ℝ)) ^ 4 / 256 /
          (400 * Real.exp 20 * ∏ p ∈ M₀.primeFactors, (1 + 8 / (p : ℝ))) := by
          dsimp [c₀]; field_simp [hprod_pos.ne', (Real.exp_pos 20).ne']
    _ ≤ ∑ q ∈ sieveSet z (210 * M₀), (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) := hdiv

end PaperLib.NumberTheory.RomanoffSumset
