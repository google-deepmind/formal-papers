module

public import PaperLib.NumberTheory.EulerProduct.MertensProduct
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.BombieriVinogradov
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset

/-!
# Mertens's Theorem for Primes in Arithmetic Progressions

This module develops the Meissel–Mertens asymptotic formula and Williams's (1974) Mertens
product theorem for primes in a reduced residue class $b \pmod a$, unconditionally under
standard Lean axioms (K. S. Williams, *Mertens' Theorem for Arithmetic Progressions*,
J. Number Theory 6 (1974), 353–359):
* the prime reciprocal summatory function `EulerProduct.mertensAPSum`
  $M(x; a, b) = \sum_{p \le \lfloor x \rfloor,\, p \equiv b \pmod a} 1 / p$, the truncated Euler
  product `EulerProduct.mertensAPProd`
  $P(x; a, b) = \prod_{p \le \lfloor x \rfloor,\, p \equiv b \pmod a} (1 - 1 / p)$, and the
  logarithmic defect `EulerProduct.mertensAPLogDefect`
  $d_{a, b}(p) = -\log(1 - 1 / p) - 1 / p$ supported on primes $p \equiv b \pmod a$;
* the Meissel–Mertens estimate in arithmetic progressions: for $a \ge 1$ and $\gcd(a, b) = 1$,
  there exist $M \in \mathbb{R}$ and $C > 0$ such that
  $|M(x; a, b) - \varphi(a)^{-1} \log\log x - M| \le C / \log x$ for all $x \ge 2$, deduced
  from the Siegel–Walfisz theorem, prime-power comparison, and Abel summation;
* the asymptotic constants `EulerProduct.mertensAPSumConst` and `EulerProduct.mertensAPConst`,
  Williams's limit $P(x; a, b) (\log x)^{1 / \varphi(a)} \to C(a, b) > 0$, the asymptotic
  equivalence $P(x; a, b) \sim C(a, b) / (\log x)^{1 / \varphi(a)}$, the exponential-interval
  product limit $\prod_{e^{Ak} < p \le e^{Bk},\, p \equiv b \pmod a} (1 - 1 / p) \to
  (A / B)^{1 / \varphi(a)}$, and modulus-$1$ / concrete specializations.

## Main declarations

- `EulerProduct.mertensAPSum`, `EulerProduct.mertensAPSum_of_lt_two`,
  `EulerProduct.mertensAPSum_nonneg`, `EulerProduct.mertensAPSum_mono`,
  `EulerProduct.mertensAPSum_congr`
- `EulerProduct.mertensAPProd`, `EulerProduct.mertensAPProd_of_lt_two`,
  `EulerProduct.mertensAPProd_pos`, `EulerProduct.mertensAPProd_ne_zero`,
  `EulerProduct.mertensAPProd_le_one`, `EulerProduct.mertensAPProd_antitone`,
  `EulerProduct.mertensAPProd_congr`
- `EulerProduct.mertensAPLogDefect`, `EulerProduct.mertensAPLogDefect_nonneg`,
  `EulerProduct.summable_mertensAPLogDefect`
- `EulerProduct.exists_mertensAPSum_sub_inv_totient_mul_log_log_bound`,
  `EulerProduct.mertensAPSumConst`,
  `EulerProduct.tendsto_mertensAPSum_sub_inv_totient_mul_log_log`
- `EulerProduct.mertensAPConst`, `EulerProduct.mertensAPConst_pos`,
  `EulerProduct.tendsto_mertensAPProd_mul_rpow_log`,
  `EulerProduct.isEquivalent_mertensAPProd`,
  `EulerProduct.tendsto_prod_primes_Ioc_modEq_one_sub_inv`

## References

* Karin Halupczok, Marvin Ohst, *Density properties of fractions with Euler's totient function*,
  arXiv:2411.11065 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Asymptotics Topology

namespace EulerProduct

/-! ### Prime Reciprocal Sums, Products, and Logarithmic Defects in Arithmetic Progressions -/

section BasicDefs

private lemma primesLE_floor_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) :
    Nat.primesLE ⌊x⌋₊ = ∅ := by
  ext p
  simp only [Nat.mem_primesLE, notMem_empty, iff_false, not_and]
  intro hp_le hp
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hx0 : 0 ≤ x
  · have hlt : ⌊x⌋₊ < 2 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx); omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)] at hp_le; omega

private lemma one_sub_inv_prime_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  linarith [(div_lt_one (zero_lt_one.trans hp1)).mpr hp1]

private lemma filter_primesLE_subset_of_le (a b : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]) ⊆
      (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p ≡ b [MOD a]) := by
  intro p hp
  simp only [mem_filter, Nat.mem_primesLE] at hp ⊢
  exact ⟨⟨hp.1.1.trans (Nat.floor_mono hxy), hp.1.2⟩, hp.2⟩

/-- The prime reciprocal summatory function in the residue class $b \pmod a$:
$M(x; a, b) = \sum_{p \le \lfloor x \rfloor,\, p \equiv b \pmod a} 1 / p$. -/
noncomputable def mertensAPSum (a b : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 / (p : ℝ))

/-- Function-level defining equation for `EulerProduct.mertensAPSum`. -/
lemma mertensAPSum_def :
    mertensAPSum = fun (a b : ℕ) (x : ℝ) ↦
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 / (p : ℝ)) := rfl

/-- Evaluation of `EulerProduct.mertensAPSum` as a finite sum over primes in $b \pmod a$. -/
@[simp, grind =]
lemma mertensAPSum_apply (a b : ℕ) (x : ℝ) :
    mertensAPSum a b x =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 / (p : ℝ)) := rfl

/-- Below $2$, there are no primes at most $\lfloor x \rfloor$, so `mertensAPSum a b x = 0`. -/
theorem mertensAPSum_of_lt_two (a b : ℕ) {x : ℝ} (hx : x < 2) : mertensAPSum a b x = 0 := by
  rw [mertensAPSum_apply, primesLE_floor_eq_empty_of_lt_two hx]; simp

/-- The prime reciprocal sum `mertensAPSum a b x` is nonnegative everywhere. -/
theorem mertensAPSum_nonneg (a b : ℕ) (x : ℝ) : 0 ≤ mertensAPSum a b x :=
  sum_nonneg fun _ _ ↦ by positivity

/-- For fixed modulus $a$ and residue $b$, `mertensAPSum a b` is monotone on $\mathbb{R}$. -/
theorem mertensAPSum_mono (a b : ℕ) : Monotone (mertensAPSum a b) := fun _ _ hxy ↦
  sum_le_sum_of_subset_of_nonneg (filter_primesLE_subset_of_le a b hxy) fun _ _ _ ↦ by positivity

/-- `mertensAPSum a b x` depends on $b$ only through its residue class modulo $a$. -/
theorem mertensAPSum_congr {a b₁ b₂ : ℕ} (h : b₁ ≡ b₂ [MOD a]) (x : ℝ) :
    mertensAPSum a b₁ x = mertensAPSum a b₂ x := by
  rw [mertensAPSum_apply, mertensAPSum_apply]
  congr 1
  exact filter_congr fun _ _ ↦ ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩

/-- The truncated Mertens Euler product over primes in the residue class $b \pmod a$:
$P(x; a, b) = \prod_{p \le \lfloor x \rfloor,\, p \equiv b \pmod a} (1 - 1 / p)$. -/
noncomputable def mertensAPProd (a b : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 - 1 / (p : ℝ))

/-- Function-level defining equation for `EulerProduct.mertensAPProd`. -/
lemma mertensAPProd_def :
    mertensAPProd = fun (a b : ℕ) (x : ℝ) ↦
      ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)) := rfl

/-- Evaluation of `EulerProduct.mertensAPProd` as a finite product over primes in $b \pmod a$. -/
@[simp, grind =]
lemma mertensAPProd_apply (a b : ℕ) (x : ℝ) :
    mertensAPProd a b x =
      ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)) := rfl

/-- Below $2$, the truncated product is empty, so `mertensAPProd a b x = 1`. -/
theorem mertensAPProd_of_lt_two (a b : ℕ) {x : ℝ} (hx : x < 2) : mertensAPProd a b x = 1 := by
  rw [mertensAPProd_apply, primesLE_floor_eq_empty_of_lt_two hx]; simp

/-- For all $a, b \in \mathbb{N}$ and $x \in \mathbb{R}$, `mertensAPProd a b x` is positive. -/
theorem mertensAPProd_pos (a b : ℕ) (x : ℝ) : 0 < mertensAPProd a b x :=
  prod_pos fun _ hp ↦ one_sub_inv_prime_pos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

/-- For all $a, b \in \mathbb{N}$ and $x \in \mathbb{R}$, `mertensAPProd a b x` is nonzero. -/
theorem mertensAPProd_ne_zero (a b : ℕ) (x : ℝ) : mertensAPProd a b x ≠ 0 :=
  (mertensAPProd_pos a b x).ne'

/-- Every factor $1 - 1 / p$ lies in $(0, 1]$, so `mertensAPProd a b x ≤ 1`. -/
theorem mertensAPProd_le_one (a b : ℕ) (x : ℝ) : mertensAPProd a b x ≤ 1 :=
  Finset.prod_le_one₀
    (fun _ hp ↦ (one_sub_inv_prime_pos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).le)
    (fun _ _ ↦ sub_le_self 1 (by positivity))

/-- For fixed modulus $a$ and residue $b$, `mertensAPProd a b` is antitone on $\mathbb{R}$. -/
theorem mertensAPProd_antitone (a b : ℕ) : Antitone (mertensAPProd a b) := fun x y hxy ↦ by
  rw [mertensAPProd_apply, mertensAPProd_apply,
    ← prod_sdiff (filter_primesLE_subset_of_le a b hxy)]
  have h1 : ∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p ≡ b [MOD a]) \
      (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun _ hp ↦ (one_sub_inv_prime_pos
        (Nat.mem_primesLE.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2).le)
      (fun _ _ ↦ sub_le_self 1 (by positivity))
  have h2 : 0 ≤ ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)) :=
    (mertensAPProd_pos a b x).le
  nlinarith

/-- `mertensAPProd a b x` depends on $b$ only through its residue class modulo $a$. -/
theorem mertensAPProd_congr {a b₁ b₂ : ℕ} (h : b₁ ≡ b₂ [MOD a]) (x : ℝ) :
    mertensAPProd a b₁ x = mertensAPProd a b₂ x := by
  rw [mertensAPProd_apply, mertensAPProd_apply]
  congr 1
  exact filter_congr fun _ _ ↦ ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩

/-- The prime logarithmic defect supported on primes $p \equiv b \pmod a$:
$d_{a, b}(p) = -\log(1 - 1 / p) - 1 / p$ when $p$ is prime with $p \equiv b \pmod a$, and $0$
otherwise. -/
noncomputable def mertensAPLogDefect (a b : ℕ) (p : ℕ) : ℝ :=
  if p.Prime ∧ p ≡ b [MOD a] then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

/-- Function-level defining equation for `EulerProduct.mertensAPLogDefect`. -/
lemma mertensAPLogDefect_def :
    mertensAPLogDefect = fun (a b p : ℕ) ↦
      if p.Prime ∧ p ≡ b [MOD a] then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0 := rfl

/-- Evaluation equation for `EulerProduct.mertensAPLogDefect`. -/
lemma mertensAPLogDefect_apply (a b p : ℕ) :
    mertensAPLogDefect a b p =
      if p.Prime ∧ p ≡ b [MOD a] then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0 := rfl

/-- Evaluation of `mertensAPLogDefect` at a prime congruent to $b \pmod a$. -/
@[simp, grind =]
lemma mertensAPLogDefect_of_prime_modEq {a b p : ℕ} (hp : p.Prime) (hmod : p ≡ b [MOD a]) :
    mertensAPLogDefect a b p = -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, hmod⟩ h

/-- `mertensAPLogDefect` vanishes at non-primes. -/
@[simp, grind =]
lemma mertensAPLogDefect_of_not_prime (a b : ℕ) {p : ℕ} (hp : ¬ p.Prime) :
    mertensAPLogDefect a b p = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.1 hp

/-- `mertensAPLogDefect` vanishes outside the residue class $b \pmod a$. -/
@[simp, grind =]
lemma mertensAPLogDefect_of_not_modEq {a b p : ℕ} (hmod : ¬ p ≡ b [MOD a]) :
    mertensAPLogDefect a b p = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2 hmod

/-- `mertensAPLogDefect` vanishes at $p = 0$. -/
@[simp, grind =]
lemma mertensAPLogDefect_zero (a b : ℕ) : mertensAPLogDefect a b 0 = 0 :=
  mertensAPLogDefect_of_not_prime a b Nat.not_prime_zero

/-- `mertensAPLogDefect` vanishes at $p = 1$. -/
@[simp, grind =]
lemma mertensAPLogDefect_one (a b : ℕ) : mertensAPLogDefect a b 1 = 0 :=
  mertensAPLogDefect_of_not_prime a b Nat.not_prime_one

/-- `mertensAPLogDefect a b p` depends on $b$ only through its residue class modulo $a$. -/
theorem mertensAPLogDefect_congr {a b₁ b₂ : ℕ} (h : b₁ ≡ b₂ [MOD a]) (p : ℕ) :
    mertensAPLogDefect a b₁ p = mertensAPLogDefect a b₂ p := by
  rw [mertensAPLogDefect_apply, mertensAPLogDefect_apply]
  exact if_congr (and_congr_right fun _ ↦ ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩) rfl rfl

/-- Every prime logarithmic defect in an arithmetic progression is nonnegative. -/
theorem mertensAPLogDefect_nonneg (a b p : ℕ) : 0 ≤ mertensAPLogDefect a b p := by
  rw [mertensAPLogDefect_apply]
  split_ifs with h
  · rw [← primeLogDefect_apply_of_prime h.1]; exact primeLogDefect_nonneg p
  · exact le_rfl

/-- Pointwise domination of `mertensAPLogDefect` by `EulerProduct.primeLogDefect`. -/
theorem mertensAPLogDefect_le_primeLogDefect (a b p : ℕ) :
    mertensAPLogDefect a b p ≤ primeLogDefect p := by
  rw [mertensAPLogDefect_apply]
  split_ifs with h
  · rw [primeLogDefect_apply_of_prime h.1]
  · exact primeLogDefect_nonneg p

/-- The series $\sum_p d_{a, b}(p)$ of logarithmic defects over primes in $b \pmod a$ is
summable. -/
theorem summable_mertensAPLogDefect (a b : ℕ) : Summable (mertensAPLogDefect a b) :=
  summable_primeLogDefect.of_nonneg_of_le (mertensAPLogDefect_nonneg a b)
    (mertensAPLogDefect_le_primeLogDefect a b)

end BasicDefs

/-! ### Chebyshev $\theta(x; a, b)$ Error Bound via Siegel–Walfisz -/

section ChebyshevAPBound

private noncomputable def thetaAP (a b : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ p ≡ b [MOD a]), Real.log (p : ℝ)

private lemma thetaAP_mono (a b : ℕ) : Monotone (thetaAP a b) := fun _ _ hxy ↦
  sum_le_sum_of_subset_of_nonneg (filter_primesLE_subset_of_le a b hxy)
    fun p _ _ ↦ Real.log_natCast_nonneg p

private lemma thetaAP_nonneg (a b : ℕ) (t : ℝ) : 0 ≤ thetaAP a b t :=
  sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p

private lemma thetaAP_eq_thetaIntMod (a b : ℕ) (t : ℝ) :
    thetaAP a b t = Chebyshev.thetaIntMod t a (b : ℤ) := by
  rw [thetaAP, Chebyshev.thetaIntMod_def]
  congr 1; ext p
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, Int.natCast_modEq_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2.pos, h1⟩, h2, h3⟩, fun ⟨⟨_, h1⟩, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

private lemma two_mul_sqrt_mul_log_le {t : ℝ} (ht : 2 ≤ t) :
    2 * Real.sqrt t * Real.log t ≤ 432 * t / Real.log t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hu : Real.log t / 6 ≤ Real.exp (Real.log t / 6) := by
    linarith [Real.add_one_le_exp (Real.log t / 6)]
  have hcube : (Real.log t / 6) ^ 3 ≤ Real.sqrt t := by
    refine (pow_le_pow_left₀ (by positivity) hu 3).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    have hsq : (Real.exp ((3 : ℕ) * (Real.log t / 6))) ^ 2 = t := by
      rw [← Real.exp_natCast_mul, show (2 : ℕ) * ((3 : ℕ) * (Real.log t / 6)) = Real.log t by
        push_cast; ring, Real.exp_log ht0]
    exact ((Real.sqrt_eq_iff_eq_sq ht0.le (Real.exp_pos _).le).mpr hsq.symm).symm
  have hdiv : (Real.log t / 6) ^ 3 = Real.log t ^ 3 / 216 := by ring
  have hlog3 : Real.log t ^ 3 ≤ 216 * Real.sqrt t := by linarith
  rw [le_div_iff₀ (sq_pos_of_pos hlog_pos),
    show 2 * Real.sqrt t * Real.log t * Real.log t ^ 2 = 2 * Real.sqrt t * Real.log t ^ 3 by ring]
  calc 2 * Real.sqrt t * Real.log t ^ 3
      ≤ 2 * Real.sqrt t * (216 * Real.sqrt t) := by gcongr
    _ = 432 * (Real.sqrt t * Real.sqrt t) := by ring
    _ = 432 * t := by rw [Real.mul_self_sqrt ht0.le]

private lemma exists_abs_thetaAP_sub_div_totient_le {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    ∃ C > 0, ∀ t : ℝ, 2 ≤ t →
      |thetaAP a b t - t / (a.totient : ℝ)| ≤ C * t / Real.log t ^ 2 := by
  have : NeZero a := ⟨ha.ne'⟩
  obtain ⟨C₁, hC₁_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_psiMod 2 (by norm_num)
  let X₀ : ℝ := max 3 (Real.exp (Real.sqrt (a : ℝ)))
  have hX₀_ge3 : 3 ≤ X₀ := le_max_left _ _
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  have hunit : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
  let C_small : ℝ := (thetaAP a b X₀ + X₀) * Real.log X₀ ^ 2 / 2
  let C : ℝ := max (C₁ + 432) (C_small + 1)
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun t ht2 ↦ ?_⟩
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  by_cases htX : X₀ ≤ t
  · have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.log t :=
      (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans htX)
    have ha_le : (a : ℝ) ≤ Real.log t ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← Real.sq_sqrt (Nat.cast_nonneg a)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hpsi := hSW t (hX₀_ge3.trans htX) a ha_le (b : ZMod a) hunit
    rw [Real.rpow_two, ← Int.cast_natCast (R := ZMod a) b,
      ← Chebyshev.psiIntMod_eq_psiMod] at hpsi
    have hdiff_nn : 0 ≤ Chebyshev.psiIntMod t a (b : ℤ) - Chebyshev.thetaIntMod t a (b : ℤ) :=
      sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod t a (b : ℤ))
    have hdiff_le : Chebyshev.psiIntMod t a (b : ℤ) - Chebyshev.thetaIntMod t a (b : ℤ) ≤
        432 * t / Real.log t ^ 2 :=
      (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta t a (b : ℤ)).trans
        ((Chebyshev.psi_sub_theta_le (by linarith)).trans (two_mul_sqrt_mul_log_le ht2))
    rw [thetaAP_eq_thetaIntMod]
    have htri : |Chebyshev.thetaIntMod t a (b : ℤ) - t / (a.totient : ℝ)| ≤
        (Chebyshev.psiIntMod t a (b : ℤ) - Chebyshev.thetaIntMod t a (b : ℤ)) +
          |Chebyshev.psiIntMod t a (b : ℤ) - t / (a.totient : ℝ)| := by
      have hsplit : Chebyshev.thetaIntMod t a (b : ℤ) - t / (a.totient : ℝ) =
          -(Chebyshev.psiIntMod t a (b : ℤ) - Chebyshev.thetaIntMod t a (b : ℤ)) +
            (Chebyshev.psiIntMod t a (b : ℤ) - t / (a.totient : ℝ)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg hdiff_nn])
    have hC1 : C₁ + 432 ≤ C := le_max_left _ _
    calc |Chebyshev.thetaIntMod t a (b : ℤ) - t / (a.totient : ℝ)|
        ≤ 432 * t / Real.log t ^ 2 + C₁ * t / Real.log t ^ 2 :=
          htri.trans (add_le_add hdiff_le hpsi)
      _ = (C₁ + 432) * t / Real.log t ^ 2 := by ring
      _ ≤ C * t / Real.log t ^ 2 := by gcongr
  · push Not at htX
    have htheta_le : thetaAP a b t ≤ thetaAP a b X₀ := thetaAP_mono a b htX.le
    have htot1 : (1 : ℝ) ≤ (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
    have hdiv_le : t / (a.totient : ℝ) ≤ X₀ := by
      have : t / (a.totient : ℝ) ≤ t / 1 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_one htot1
      linarith [div_one t]
    have habs_le : |thetaAP a b t - t / (a.totient : ℝ)| ≤ thetaAP a b X₀ + X₀ := by
      have h1 : 0 ≤ thetaAP a b t := thetaAP_nonneg a b t
      have h2 : 0 ≤ t / (a.totient : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hC_small_nn : 0 ≤ C_small := by
      have : 0 ≤ thetaAP a b X₀ := thetaAP_nonneg a b X₀
      positivity
    have hC2 : C_small ≤ C := by linarith [le_max_right (C₁ + 432) (C_small + 1)]
    have hfrac : 2 / Real.log X₀ ^ 2 ≤ t / Real.log t ^ 2 :=
      div_le_div₀ (by linarith) ht2 (sq_pos_of_pos hlogt_pos)
        (pow_le_pow_left₀ hlogt_pos.le (Real.log_le_log (by linarith) htX.le) 2)
    have hrew : thetaAP a b X₀ + X₀ = C_small * (2 / Real.log X₀ ^ 2) := by
      have : Real.log X₀ ^ 2 ≠ 0 := (sq_pos_of_pos hlogX₀_pos).ne'
      simp only [C_small]; field_simp
    calc |thetaAP a b t - t / (a.totient : ℝ)|
        ≤ C_small * (2 / Real.log X₀ ^ 2) := habs_le.trans_eq hrew
      _ ≤ C_small * (t / Real.log t ^ 2) := mul_le_mul_of_nonneg_left hfrac hC_small_nn
      _ = C_small * t / Real.log t ^ 2 := by ring
      _ ≤ C * t / Real.log t ^ 2 := by gcongr

end ChebyshevAPBound

/-! ### Meissel–Mertens Formula in Arithmetic Progressions -/

section MeisselMertensAP

private lemma hasDerivAt_inv_mul_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (u * Real.log u)⁻¹)
      (-((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) t := by
  have ht0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
  have hinv := hmul.inv (mul_ne_zero ht0 hlog0)
  convert hinv using 1
  field_simp

private lemma mertensAPSum_abel_identity (a b : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    mertensAPSum a b x =
      (1 / (a.totient : ℝ)) * Real.log (Real.log x) +
        (1 / (a.totient : ℝ)) * ((Real.log 2)⁻¹ - Real.log (Real.log 2)) +
        (thetaAP a b x - x / (a.totient : ℝ)) / (x * Real.log x) +
        ∫ t in Set.Ioc 2 x,
          (thetaAP a b t - t / (a.totient : ℝ)) *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime ∧ n ≡ b [MOD a] then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (t * Real.log t)⁻¹
  let g : ℝ → ℝ := fun t ↦ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
  have hc_sum (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = thetaAP a b t := by
    simp only [c, thetaAP, Nat.primesLE_eq_filter_Icc_zero, filter_filter, sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc 2 x, HasDerivAt f (-g t) t := fun t ht ↦
    hasDerivAt_inv_mul_log (one_lt_two.trans_le ht.1)
  have hIcc_Ioi : Set.Icc 2 x ⊆ Set.Ioi 1 := fun t ht ↦ one_lt_two.trans_le ht.1
  have hcont_g : ContinuousOn g (Set.Icc 2 x) := by
    have hlog : ContinuousOn Real.log (Set.Icc 2 x) :=
      Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne'
    refine (hlog.add continuousOn_const).div ((continuousOn_pow 2).mul (hlog.pow 2)) fun t ht ↦ ?_
    exact mul_ne_zero (pow_ne_zero 2 (by linarith [ht.1] : (0 : ℝ) < t).ne')
      (pow_ne_zero 2 (Real.log_pos (one_lt_two.trans_le ht.1)).ne')
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) :=
    hcont_g.integrableOn_Icc.neg.congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c
    (ite_eq_right_iff.mpr fun h ↦ absurd h.1 Nat.not_prime_zero)
    (ite_eq_right_iff.mpr fun h ↦ absurd h.1 Nat.not_prime_one) x
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Icc 0 ⌊x⌋₊, f k * c k = mertensAPSum a b x := by
    rw [mertensAPSum_apply, Nat.primesLE_eq_filter_Icc_zero, filter_filter, sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]; split_ifs with hk
    · have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk.1.pos).ne'
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.1.one_lt)).ne'
      field_simp
    · ring
  have hint_eq : ∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc 2 x,
        ((1 / (a.totient : ℝ)) * (t⁻¹ / Real.log t) +
          (1 / (a.totient : ℝ)) * (t⁻¹ / Real.log t ^ 2) +
          (thetaAP a b t - t / (a.totient : ℝ)) * g t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (one_lt_two.trans ht.1)).ne'
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
    simp only [g]; field_simp; ring
  have hint₁ : IntegrableOn (fun t : ℝ ↦ (1 / (a.totient : ℝ)) * (t⁻¹ / Real.log t))
      (Set.Ioc 2 x) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Ioc 2 x) := by
      simpa only [pow_one] using
        ((TauCeti.Real.continuousOn_inv_div_log_pow 1).mono hIcc_Ioi).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    exact h1.const_mul _
  have hint₂ : IntegrableOn (fun t : ℝ ↦ (1 / (a.totient : ℝ)) * (t⁻¹ / Real.log t ^ 2))
      (Set.Ioc 2 x) :=
    (((TauCeti.Real.continuousOn_inv_div_log_pow 2).mono hIcc_Ioi).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).const_mul _
  have hint₁₂ : IntegrableOn (fun t : ℝ ↦
      (1 / (a.totient : ℝ)) * (t⁻¹ / Real.log t) +
        (1 / (a.totient : ℝ)) * (t⁻¹ / Real.log t ^ 2)) (Set.Ioc 2 x) := hint₁.add hint₂
  have hint₃ : IntegrableOn (fun t ↦ (thetaAP a b t - t / (a.totient : ℝ)) * g t)
      (Set.Ioc 2 x) := by
    have hθ_int : IntegrableOn (fun t ↦ g t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) (Set.Icc 2 x) :=
      integrableOn_mul_sum_Icc c zero_le_two hcont_g.integrableOn_Icc
    have hlin_int : IntegrableOn (fun t ↦ g t * (t / (a.totient : ℝ))) (Set.Icc 2 x) :=
      (hcont_g.mul (continuousOn_id.div_const _)).integrableOn_Icc
    refine ((hθ_int.sub hlin_int).mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply, hc_sum]; ring) measurableSet_Ioc
  rw [hlhs, hc_sum, hint_eq, integral_add hint₁₂ hint₃, integral_add hint₁ hint₂,
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_of_le hx,
    integral_inv_div_log one_lt_two (one_lt_two.trans_le hx),
    integral_inv_div_log_sq one_lt_two (one_lt_two.trans_le hx)] at habel
  have hfx : f x * thetaAP a b x =
      (1 / (a.totient : ℝ)) * (Real.log x)⁻¹ +
        (thetaAP a b x - x / (a.totient : ℝ)) / (x * Real.log x) := by
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (one_lt_two.trans_le hx)).ne'
    simp only [f]; field_simp; ring
  linarith [habel, hfx]

/-- **Meissel–Mertens estimate for primes in arithmetic progressions**: for every $a \ge 1$ and
$b \in \mathbb{N}$ with $\gcd(a, b) = 1$, there exist $M \in \mathbb{R}$ and $C > 0$ such that
$|M(x; a, b) - \varphi(a)^{-1} \log\log x - M| \le C / \log x$ for all $x \ge 2$. -/
theorem exists_mertensAPSum_sub_inv_totient_mul_log_log_bound {a b : ℕ} (ha : 0 < a)
    (hcop : a.Coprime b) :
    ∃ M : ℝ, ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x) - M| ≤
        C / Real.log x := by
  obtain ⟨C₂, hC₂_pos, hθ⟩ := exists_abs_thetaAP_sub_div_totient_le ha hcop
  let R : ℝ → ℝ := fun t ↦
    (thetaAP a b t - t / (a.totient : ℝ)) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hR_le (t : ℝ) (ht : 2 ≤ t) : ‖R t‖ ≤ 6 * C₂ * (t⁻¹ / Real.log t ^ 2) := by
    have ht0 : 0 < t := by linarith
    have hlog_ge : (1 / 2 : ℝ) < Real.log t :=
      hlog2_gt.trans_le (Real.log_le_log zero_lt_two ht)
    have hlog_pos : 0 < Real.log t := by linarith
    have hfac_pos : 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac_pos]
    have h1 : Real.log t + 1 ≤ 3 * Real.log t := by linarith
    have h2 : (Real.log t)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hlog_pos).mpr (by linarith)
    calc |thetaAP a b t - t / (a.totient : ℝ)| *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
        ≤ (C₂ * t / Real.log t ^ 2) * ((3 * Real.log t) / (t ^ 2 * Real.log t ^ 2)) := by
          gcongr; exact hθ t ht
      _ = 3 * C₂ * (Real.log t)⁻¹ * (t⁻¹ / Real.log t ^ 2) := by
          have := ht0.ne'; have := hlog_pos.ne'; field_simp
      _ ≤ 3 * C₂ * 2 * (t⁻¹ / Real.log t ^ 2) := by gcongr
      _ = 6 * C₂ * (t⁻¹ / Real.log t ^ 2) := by ring
  have hR_meas : AEStronglyMeasurable R :=
    (((thetaAP_mono a b).measurable.sub (measurable_id.div_const _)).mul
      ((Real.measurable_log.add measurable_const).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2)))).aestronglyMeasurable
  have hR_int {c : ℝ} (hc : 2 ≤ c) : IntegrableOn R (Set.Ioi c) :=
    ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le hc)).const_mul (6 * C₂)).mono'
      hR_meas.restrict ((ae_restrict_mem measurableSet_Ioi).mono
        fun t (ht : c < t) ↦ hR_le t (hc.trans ht.le))
  refine ⟨(1 / (a.totient : ℝ)) * ((Real.log 2)⁻¹ - Real.log (Real.log 2)) +
      ∫ t in Set.Ioi 2, R t, 10 * C₂, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx_gt : (1 / 2 : ℝ) < Real.log x := hlog2_gt.trans_le (Real.log_le_log zero_lt_two hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsplit : ∫ t in Set.Ioc 2 x, R t = (∫ t in Set.Ioi 2, R t) - ∫ t in Set.Ioi x, R t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((hR_int le_rfl).mono_set Set.Ioc_subset_Ioi_self) (hR_int hx)]; ring
  have htail : |∫ t in Set.Ioi x, R t| ≤ 6 * C₂ / Real.log x := by
    rw [← Real.norm_eq_abs, div_eq_mul_inv,
      ← integral_inv_div_log_sq_Ioi (one_lt_two.trans_le hx), ← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le hx)).const_mul (6 * C₂))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : x < t) ↦ hR_le t (hx.trans ht.le))
  have hbdry : |(thetaAP a b x - x / (a.totient : ℝ)) / (x * Real.log x)| ≤
      4 * C₂ / Real.log x := by
    rw [abs_div, abs_of_pos (mul_pos hx0 hlogx_pos)]
    have hinv2 : (Real.log x ^ 2)⁻¹ ≤ 4 := by
      have h1 : (Real.log x)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hlogx_pos).mpr (by linarith)
      calc (Real.log x ^ 2)⁻¹ = ((Real.log x)⁻¹) ^ 2 := (inv_pow _ 2).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 := by norm_num
    calc |thetaAP a b x - x / (a.totient : ℝ)| / (x * Real.log x)
        ≤ (C₂ * x / Real.log x ^ 2) / (x * Real.log x) := by gcongr; exact hθ x hx
      _ = C₂ * (Real.log x ^ 2)⁻¹ / Real.log x := by
          have := hx0.ne'; have := hlogx_pos.ne'; field_simp
      _ ≤ C₂ * 4 / Real.log x := by gcongr
      _ = 4 * C₂ / Real.log x := by ring
  have hrew : mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x) -
      ((1 / (a.totient : ℝ)) * ((Real.log 2)⁻¹ - Real.log (Real.log 2)) +
        ∫ t in Set.Ioi 2, R t) =
      (thetaAP a b x - x / (a.totient : ℝ)) / (x * Real.log x) - ∫ t in Set.Ioi x, R t := by
    rw [mertensAPSum_abel_identity a b hx]
    have hsplit' : ∫ t in Set.Ioc 2 x,
        (thetaAP a b t - t / (a.totient : ℝ)) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) =
        (∫ t in Set.Ioi 2, R t) - ∫ t in Set.Ioi x, R t := hsplit
    rw [hsplit']; ring
  rw [hrew]
  calc |(thetaAP a b x - x / (a.totient : ℝ)) / (x * Real.log x) - ∫ t in Set.Ioi x, R t|
      ≤ |(thetaAP a b x - x / (a.totient : ℝ)) / (x * Real.log x)| +
          |∫ t in Set.Ioi x, R t| := abs_sub _ _
    _ ≤ 4 * C₂ / Real.log x + 6 * C₂ / Real.log x := add_le_add hbdry htail
    _ = 10 * C₂ / Real.log x := by ring

/-- The Meissel–Mertens constant for the residue class $b \pmod a$:
$M(a, b) = \lim_{x \to \infty} \bigl(M(x; a, b) - \varphi(a)^{-1} \log\log x\bigr)$. -/
noncomputable def mertensAPSumConst (a b : ℕ) : ℝ :=
  limUnder atTop (fun x : ℝ ↦
    mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x))

/-- Function-level defining equation for `EulerProduct.mertensAPSumConst`. -/
lemma mertensAPSumConst_def :
    mertensAPSumConst = fun (a b : ℕ) ↦
      limUnder atTop (fun x : ℝ ↦
        mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x)) := rfl

/-- Evaluation equation for `EulerProduct.mertensAPSumConst`. -/
lemma mertensAPSumConst_apply (a b : ℕ) :
    mertensAPSumConst a b =
      limUnder atTop (fun x : ℝ ↦
        mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x)) := rfl

private lemma tendsto_mertensAPSum_of_bound {a b : ℕ} {M C : ℝ}
    (h : ∀ x : ℝ, 2 ≤ x →
      |mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x) - M| ≤
        C / Real.log x) :
    Tendsto (fun x : ℝ ↦ mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x))
      atTop (𝓝 M) := by
  have hzero : Tendsto (fun x : ℝ ↦
      mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x) - M)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun x : ℝ ↦ C / Real.log x) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs]; exact h x hx
  simpa using hzero.add_const M

/-- **Meissel–Mertens theorem in arithmetic progressions (limit form)**: for every $a \ge 1$ and
$\gcd(a, b) = 1$, $M(x; a, b) - \varphi(a)^{-1} \log\log x \to M(a, b)$ as $x \to \infty$. -/
theorem tendsto_mertensAPSum_sub_inv_totient_mul_log_log {a b : ℕ} (ha : 0 < a)
    (hcop : a.Coprime b) :
    Tendsto (fun x : ℝ ↦ mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x))
      atTop (𝓝 (mertensAPSumConst a b)) := by
  obtain ⟨_, _, _, hM⟩ := exists_mertensAPSum_sub_inv_totient_mul_log_log_bound ha hcop
  have hlim := tendsto_mertensAPSum_of_bound hM
  rw [mertensAPSumConst_apply, hlim.limUnder_eq]; exact hlim

/-- **Quantitative Meissel–Mertens bound with `mertensAPSumConst`**: for every $a \ge 1$ and
$\gcd(a, b) = 1$, there exists $C > 0$ such that
$|M(x; a, b) - \varphi(a)^{-1} \log\log x - M(a, b)| \le C / \log x$ for all $x \ge 2$. -/
theorem exists_abs_mertensAPSum_sub_inv_totient_mul_log_log_sub_const_le {a b : ℕ} (ha : 0 < a)
    (hcop : a.Coprime b) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |mertensAPSum a b x - (1 / (a.totient : ℝ)) * Real.log (Real.log x) -
          mertensAPSumConst a b| ≤ C / Real.log x := by
  obtain ⟨_, C, hC, hM⟩ := exists_mertensAPSum_sub_inv_totient_mul_log_log_bound ha hcop
  have hlim := tendsto_mertensAPSum_of_bound hM
  rw [mertensAPSumConst_apply, hlim.limUnder_eq]; exact ⟨C, hC, hM⟩

end MeisselMertensAP

/-! ### Williams's Mertens Theorem for Arithmetic Progressions and Interval Ratios -/

section WilliamsTheorem

/-- The positive asymptotic constant in Williams's Mertens product theorem for the residue class
$b \pmod a$: $C(a, b) = \exp\bigl(-M(a, b) - \sum_p d_{a, b}(p)\bigr)$. -/
noncomputable def mertensAPConst (a b : ℕ) : ℝ :=
  Real.exp (-mertensAPSumConst a b - ∑' p : ℕ, mertensAPLogDefect a b p)

/-- Function-level defining equation for `EulerProduct.mertensAPConst`. -/
lemma mertensAPConst_def :
    mertensAPConst = fun (a b : ℕ) ↦
      Real.exp (-mertensAPSumConst a b - ∑' p : ℕ, mertensAPLogDefect a b p) := rfl

/-- Evaluation equation for `EulerProduct.mertensAPConst`. -/
lemma mertensAPConst_apply (a b : ℕ) :
    mertensAPConst a b =
      Real.exp (-mertensAPSumConst a b - ∑' p : ℕ, mertensAPLogDefect a b p) := rfl

/-- The Mertens arithmetic-progression product constant `mertensAPConst a b` is positive. -/
theorem mertensAPConst_pos (a b : ℕ) : 0 < mertensAPConst a b :=
  Real.exp_pos _

/-- The Mertens arithmetic-progression product constant `mertensAPConst a b` is nonzero. -/
theorem mertensAPConst_ne_zero (a b : ℕ) : mertensAPConst a b ≠ 0 :=
  (mertensAPConst_pos a b).ne'

/-- **Williams's Mertens theorem for arithmetic progressions**: for every $a \ge 1$ and
$\gcd(a, b) = 1$,
$P(x; a, b) (\log x)^{1 / \varphi(a)} \to C(a, b)$ as $x \to \infty$. -/
theorem tendsto_mertensAPProd_mul_rpow_log {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    Tendsto (fun x : ℝ ↦ mertensAPProd a b x * (Real.log x) ^ (1 / (a.totient : ℝ)))
      atTop (𝓝 (mertensAPConst a b)) := by
  have hsum_lim := (tendsto_mertensAPSum_sub_inv_totient_mul_log_log ha hcop).neg
  have hfloor_tend : Tendsto (fun x : ℝ ↦ ⌊x⌋₊ + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ hx ↦ (Nat.le_floor hx).trans (Nat.le_succ _)⟩
  have hdef_lim : Tendsto (fun x : ℝ ↦ ∑ p ∈ Finset.range (⌊x⌋₊ + 1), mertensAPLogDefect a b p)
      atTop (𝓝 (∑' p : ℕ, mertensAPLogDefect a b p)) :=
    (summable_mertensAPLogDefect a b).hasSum.tendsto_sum_nat.comp hfloor_tend
  have hlog_lim : Tendsto (fun x : ℝ ↦
      Real.log (mertensAPProd a b x * (Real.log x) ^ (1 / (a.totient : ℝ))))
      atTop (𝓝 (-mertensAPSumConst a b - ∑' p : ℕ, mertensAPLogDefect a b p)) := by
    refine (hsum_lim.sub hdef_lim).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hprod_nz : ∀ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]),
        1 - 1 / (p : ℝ) ≠ 0 :=
      fun _ hp ↦ (one_sub_inv_prime_pos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).ne'
    have hdef_eq : ∑ p ∈ Finset.range (⌊x⌋₊ + 1), mertensAPLogDefect a b p =
        ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]),
          (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
      rw [Nat.primesLE_eq_filter_range, filter_filter, sum_filter]
      exact sum_congr rfl fun _ _ ↦ rfl
    rw [Real.log_mul (mertensAPProd_ne_zero a b x) (Real.rpow_pos_of_pos hlogx_pos _).ne',
      Real.log_rpow hlogx_pos, mertensAPProd_apply, Real.log_prod hprod_nz,
      mertensAPSum_apply, hdef_eq, sum_sub_distrib, sum_neg_distrib]
    ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
  rw [← mertensAPConst_apply] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  dsimp only [Function.comp_apply]
  exact Real.exp_log (mul_pos (mertensAPProd_pos a b x)
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _))

/-- **Asymptotic equivalence form of Williams's Mertens theorem**: for every $a \ge 1$ and
$\gcd(a, b) = 1$, $P(x; a, b) \sim C(a, b) / (\log x)^{1 / \varphi(a)}$ as $x \to \infty$. -/
theorem isEquivalent_mertensAPProd {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    (fun x : ℝ ↦ mertensAPProd a b x) ~[atTop]
      (fun x : ℝ ↦ mertensAPConst a b / (Real.log x) ^ (1 / (a.totient : ℝ))) := by
  have hnz : ∀ᶠ x : ℝ in atTop,
      mertensAPConst a b / (Real.log x) ^ (1 / (a.totient : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_ne_zero (mertensAPConst_ne_zero a b)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
  have hdiv := (tendsto_mertensAPProd_mul_rpow_log ha hcop).div_const (mertensAPConst a b)
  rw [div_self (mertensAPConst_ne_zero a b)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hpow : (Real.log x) ^ (1 / (a.totient : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).ne'
  have hC : mertensAPConst a b ≠ 0 := mertensAPConst_ne_zero a b
  dsimp only [Pi.div_apply]; field_simp

/-- **Exponential-interval Euler product limit**: for every $a \ge 1$ with $\gcd(a, b) = 1$ and
real exponents $0 < A < B$,
$\prod_{e^{A k} < p \le e^{B k},\, p \equiv b \pmod a} (1 - 1 / p) \to (A / B)^{1 / \varphi(a)}$
as $k \to \infty$. -/
theorem tendsto_prod_primes_Ioc_modEq_one_sub_inv {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Tendsto (fun k : ℕ ↦
      ∏ p ∈ (Finset.Ioc ⌊Real.exp (A * k)⌋₊ ⌊Real.exp (B * k)⌋₊).filter
        (fun p ↦ p.Prime ∧ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)))
      atTop (𝓝 ((A / B) ^ (1 / (a.totient : ℝ)))) := by
  let α : ℝ := 1 / (a.totient : ℝ)
  have hB : 0 < B := hA.trans hAB
  have hlimA := (tendsto_mertensAPProd_mul_rpow_log ha hcop).comp
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hA))
  have hlimB := (tendsto_mertensAPProd_mul_rpow_log ha hcop).comp
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hB))
  have hratio : Tendsto (fun k : ℕ ↦
      ((mertensAPProd a b (Real.exp (B * k)) * (Real.log (Real.exp (B * k))) ^ α) /
        (mertensAPProd a b (Real.exp (A * k)) * (Real.log (Real.exp (A * k))) ^ α)) *
        (A / B) ^ α)
      atTop (𝓝 ((A / B) ^ α)) := by
    have hq := (hlimB.div hlimA (mertensAPConst_ne_zero a b)).mul_const ((A / B) ^ α)
    rw [div_self (mertensAPConst_ne_zero a b), one_mul] at hq
    exact hq
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hxy : Real.exp (A * k) ≤ Real.exp (B * k) := Real.exp_le_exp.mpr (by nlinarith)
  have hset : (Finset.Ioc ⌊Real.exp (A * k)⌋₊ ⌊Real.exp (B * k)⌋₊).filter
      (fun p ↦ p.Prime ∧ p ≡ b [MOD a]) =
      (Nat.primesLE ⌊Real.exp (B * k)⌋₊).filter (fun p ↦ p ≡ b [MOD a]) \
        (Nat.primesLE ⌊Real.exp (A * k)⌋₊).filter (fun p ↦ p ≡ b [MOD a]) := by
    ext p
    simp only [mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨h1, h2⟩, hp, hm⟩ ↦ ⟨⟨⟨h2, hp⟩, hm⟩, fun h ↦ by omega⟩,
      fun ⟨⟨⟨h2, hp⟩, hm⟩, hnot⟩ ↦
        ⟨⟨by by_contra! hle; exact hnot ⟨⟨hle, hp⟩, hm⟩, h2⟩, hp, hm⟩⟩
  have hprod_div : ∏ p ∈ (Finset.Ioc ⌊Real.exp (A * k)⌋₊ ⌊Real.exp (B * k)⌋₊).filter
      (fun p ↦ p.Prime ∧ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)) =
      mertensAPProd a b (Real.exp (B * k)) / mertensAPProd a b (Real.exp (A * k)) := by
    rw [hset, eq_div_iff (mertensAPProd_ne_zero a b _), mertensAPProd_apply, mertensAPProd_apply]
    exact prod_sdiff (filter_primesLE_subset_of_le a b hxy)
  rw [hprod_div, Real.log_exp, Real.log_exp]
  have hAk_pos : 0 < A * (k : ℝ) := mul_pos hA hk_pos
  have hBk_pos : 0 < B * (k : ℝ) := mul_pos hB hk_pos
  rw [show (A / B) ^ α = (A * (k : ℝ)) ^ α / (B * (k : ℝ)) ^ α by
    rw [← Real.div_rpow hAk_pos.le hBk_pos.le, mul_div_mul_right A B hk_pos.ne']]
  have hA_nz : (A * (k : ℝ)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hAk_pos α).ne'
  have hB_nz : (B * (k : ℝ)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hBk_pos α).ne'
  have hP_nz : mertensAPProd a b (Real.exp (A * k)) ≠ 0 := mertensAPProd_ne_zero a b _
  field_simp

end WilliamsTheorem

/-! ### Base-Case Specializations and Concrete Evaluations -/

section Specializations

/-- At modulus $a = 1$, `mertensAPSum 1 b x` coincides with `EulerProduct.mertensSecondSum x`. -/
theorem mertensAPSum_one_eq_mertensSecondSum (b : ℕ) (x : ℝ) :
    mertensAPSum 1 b x = mertensSecondSum x := by
  rw [mertensAPSum_apply, mertensSecondSum_eq]; congr 1; ext p; simp [Nat.modEq_one]

/-- At modulus $a = 1$, `mertensAPProd 1 b x` coincides with `EulerProduct.mertensGenProd 1 x`. -/
theorem mertensAPProd_one_eq_mertensGenProd_one (b : ℕ) (x : ℝ) :
    mertensAPProd 1 b x = mertensGenProd 1 x := by
  rw [mertensAPProd_apply, mertensGenProd_one_eq_prod_prime, Nat.primesLE_eq_filter_Icc_one]
  congr 1; ext p; simp [Nat.modEq_one]

/-- At modulus $a = 1$, `mertensAPSumConst 1 b` equals the classical Meissel–Mertens constant. -/
theorem mertensAPSumConst_one (b : ℕ) : mertensAPSumConst 1 b = meisselMertensConstant := by
  rw [mertensAPSumConst_apply, meisselMertensConstant_def]; congr 1; ext x
  rw [mertensAPSum_one_eq_mertensSecondSum]; simp

/-- At modulus $a = 1$, `mertensAPConst 1 b` equals $e^{-\gamma}$, recovering the classical
Mertens product constant. -/
theorem mertensAPConst_one (b : ℕ) :
    mertensAPConst 1 b = Real.exp (-Real.eulerMascheroniConstant) := by
  rw [mertensAPConst_apply, mertensAPSumConst_one]
  have hdef : (fun p : ℕ ↦ mertensAPLogDefect 1 b p) = primeLogDefect := by
    ext p; rw [mertensAPLogDefect_apply, primeLogDefect_def]; simp [Nat.modEq_one]
  rw [hdef, ← meisselMertensConstant_add_tsum_primeLogDefect]; congr 1; ring

/-- Concrete evaluation: the only prime $p \le 5$ with $p \equiv 1 \pmod 4$ is $5$, so
`mertensAPProd 4 1 5 = 4 / 5`. -/
theorem mertensAPProd_four_one_five : mertensAPProd 4 1 5 = 4 / 5 := by
  rw [mertensAPProd_apply, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
  have hset : (Nat.primesLE 5).filter (fun p ↦ p ≡ 1 [MOD 4]) = {5} := by
    ext p; simp only [mem_filter, Nat.mem_primesLE, mem_singleton]
    refine ⟨fun ⟨⟨hp_le, hp⟩, hmod⟩ ↦ ?_, by rintro rfl; exact ⟨⟨le_rfl, Nat.prime_five⟩, rfl⟩⟩
    have hp2 : 2 ≤ p := hp.two_le; interval_cases p <;> simp_all [Nat.ModEq]
  rw [hset, prod_singleton]; norm_num

/-- Concrete evaluation: the only prime $p \le 3$ with $p \equiv 3 \pmod 4$ is $3$, so
`mertensAPSum 4 3 3 = 1 / 3`. -/
theorem mertensAPSum_four_three_three : mertensAPSum 4 3 3 = 1 / 3 := by
  rw [mertensAPSum_apply, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]
  have hset : (Nat.primesLE 3).filter (fun p ↦ p ≡ 3 [MOD 4]) = {3} := by
    ext p; simp only [mem_filter, Nat.mem_primesLE, mem_singleton]
    refine ⟨fun ⟨⟨hp_le, hp⟩, hmod⟩ ↦ ?_, by rintro rfl; exact ⟨⟨le_rfl, Nat.prime_three⟩, rfl⟩⟩
    have hp2 : 2 ≤ p := hp.two_le; interval_cases p <;> simp_all [Nat.ModEq]
  rw [hset, sum_singleton]; norm_num

end Specializations

end EulerProduct
