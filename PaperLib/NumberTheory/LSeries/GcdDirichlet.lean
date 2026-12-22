module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.Dilate
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# GCD-Twisted Dirichlet Series, Finite Euler Products, and Two-Variable Continuation

This module develops the analytic and arithmetic theory of the GCD-twisted Dirichlet series
$$\sum_{c = 1}^{\infty} \frac{\gcd(c, d)^k}{c^{s + k}}
  \quad \text{and} \quad
  \sum_{c = 1}^{\infty} \frac{\log \gcd(c, d)}{c^s}$$
for positive natural moduli $d \in \mathbb{N}$ ($d \ne 0$):
* the local Euler factor `LSeries.gcdEulerFactor`, the finite Euler product
  `LSeries.gcdEulerProduct` over prime factors of $d$, its prime-power and coprime multiplicativity
  identities, telescoping evaluation at $s = -k$, finite Möbius-divisor expansion, and entireness
  in both complex variables $(s, k) \in \mathbb{C}^2$;
* the two-variable meromorphic continuation `LSeries.gcdDirichletSeries` in the shifted coordinates
  $(t_1, t_2) = (-s - k, k)$, holomorphic in $t_1$ away from $t_1 = -1$ and entire in $t_2$ for
  every $t_1 \in \mathbb{C}$;
* absolute summability and exact Dirichlet-series evaluations on $\mathrm{Re}(s + k) > 1$ (and
  $\mathrm{Re}(t_1) < -1$), together with the logarithmic GCD Dirichlet series identity involving
  the finite von Mangoldt divisor sum on $\mathrm{Re}(s) > 1$;
* special values at trivial zeros $s + k = -2m$ ($m \ge 1$) and at $s + k = 0$, partial derivatives
  at $t_2 = 0$, and termwise partial derivatives with respect to $t_1$ and $t_2$ on
  $\mathrm{Re}(t_1) < -1$.

## Main declarations

- `LSeries.gcdEulerFactor`, `LSeries.gcdEulerProduct`, `LSeries.gcdDirichletSeries`: local Euler
  factor, finite Euler product over `d.primeFactors`, and two-variable meromorphic continuation
  `riemannZeta (-t₁) * gcdEulerProduct d (-t₁ - t₂) t₂`.
- `LSeries.gcdEulerFactor_neg_left`, `LSeries.gcdEulerProduct_mul_of_coprime`,
  `LSeries.gcdEulerProduct_neg_left`, `LSeries.gcdEulerProduct_eq_sum_divisors`: telescoping at
  `s = -k`, coprime multiplicativity, and the finite Möbius-inverse divisor-sum bridge.
- `LSeries.differentiable_gcdEulerProduct_left`, `LSeries.differentiable_gcdEulerProduct_right`,
  `LSeries.differentiableAt_gcdDirichletSeries_left`,
  `LSeries.differentiable_gcdDirichletSeries_right`: entireness of `gcdEulerProduct` in `s` and `k`,
  holomorphy of `gcdDirichletSeries` in `t₁ ≠ -1`, and entireness in `t₂`.
- `LSeries.summable_gcd_cpow_div_cpow`, `LSeries.tsum_gcd_cpow_div_cpow`,
  `LSeries.summable_cpow_mul_gcd_cpow`, `LSeries.tsum_cpow_mul_gcd_cpow`,
  `LSeries.summable_log_gcd_div_cpow`, `LSeries.tsum_log_gcd_div_cpow`: absolute convergence and
  exact closed forms for the power-twisted and logarithmically twisted GCD Dirichlet series.
- `LSeries.riemannZeta_mul_gcdEulerProduct_neg_two_mul_nat`,
  `LSeries.riemannZeta_mul_gcdEulerProduct_of_add_eq_zero`,
  `LSeries.deriv_gcdDirichletSeries_left_zero`, `LSeries.deriv_gcdDirichletSeries_right_zero`,
  `LSeries.deriv_gcdDirichletSeries_left_eq_tsum`,
  `LSeries.deriv_gcdDirichletSeries_right_eq_tsum`: special values, partial derivatives at
  `t₂ = 0`, and termwise partial derivatives on `t₁.re < -1`.

## References

* Kim Klinger-Logan, Ksenia Fedosova, *Shifted convolution sums motivated by string theory*,
  arXiv:2307.03144 (2023) (source licensed under CC BY 4.0).
-/

namespace LSeries

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Private Algebraic and Dirichlet-Series Helpers -/

private lemma natCast_pow_cpow {p : ℕ} (hp : p ≠ 0) (n : ℕ) (w : ℂ) :
    ((p ^ n : ℕ) : ℂ) ^ w = (p : ℂ) ^ ((n : ℂ) * w) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_cpow, ih, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, Complex.cpow_add _ _ hp0]

private lemma natCast_prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (w : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ w = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_cpow, ih]

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z
    rw [funext fun w : ℂ ↦ (Finset.prod_empty : (∏ i ∈ (∅ : Finset ι), f i w) = 1)]
    exact (hasDerivAt_const z (1 : ℂ)).differentiableAt
  | insert a s ha ih =>
    intro z
    rw [funext fun w : ℂ ↦ Finset.prod_insert ha]
    have hfa := (hf a (Finset.mem_insert_self a s) z).hasDerivAt
    have hfs := (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) z).hasDerivAt
    exact (hfa.mul hfs).differentiableAt

private noncomputable def cpowArith (w : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else (n : ℂ) ^ w, rfl⟩

private lemma isMultiplicative_cpowArith (w : ℂ) : (cpowArith w).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [cpowArith], fun {m n} hm hn _ ↦ ?_⟩
  simp [cpowArith, hm, hn, mul_ne_zero hm hn, Complex.natCast_mul_cpow]

private noncomputable def gcdDivisorArith (s k : ℂ) : ArithmeticFunction ℂ :=
  (ζ : ArithmeticFunction ℂ) * (((μ : ArithmeticFunction ℂ) * cpowArith k).pmul
    (cpowArith (-(s + k))))

private lemma isMultiplicative_gcdDivisorArith (s k : ℂ) :
    (gcdDivisorArith s k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    ((ArithmeticFunction.isMultiplicative_moebius.intCast.mul (isMultiplicative_cpowArith k)).pmul
      (isMultiplicative_cpowArith (-(s + k))))

private lemma gcdDivisorArith_apply (d : ℕ) (s k : ℂ) :
    gcdDivisorArith s k d =
      ∑ l ∈ d.divisors,
        (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ k) * (l : ℂ) ^ (-(s + k)) := by
  rw [gcdDivisorArith, ArithmeticFunction.coe_zeta_mul_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors hl).ne'
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ ((μ : ArithmeticFunction ℂ) x) * cpowArith k y)]
  simp only [cpowArith, ArithmeticFunction.coe_mk, hl0, ↓reduceIte, ArithmeticFunction.intCoe_apply]
  congr 1
  exact Finset.sum_congr rfl fun e he ↦ by simp [(Nat.pos_of_mem_divisors he).ne']

private noncomputable def moebiusCoeff (φ : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ e ∈ l.divisors, (μ (l / e) : ℂ) * φ e

private lemma sum_divisors_moebiusCoeff (φ : ℕ → ℂ) {m : ℕ} (hm : 0 < m) :
    ∑ l ∈ m.divisors, moebiusCoeff φ l = φ m := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := moebiusCoeff φ) (g := φ)).mpr fun n _ ↦ by
      rw [moebiusCoeff, ← Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * φ y)]
  exact hinv m hm

private lemma gcd_apply_eq_sum_divisors_dilate (φ : ℕ → ℂ) {d : ℕ} (hd : d ≠ 0) {c : ℕ}
    (hc : c ≠ 0) :
    φ (Nat.gcd c d) =
      ∑ l ∈ d.divisors, moebiusCoeff φ l * LSeries.dilate l (1 : ℕ → ℂ) c := by
  have hgcd_pos : 0 < Nat.gcd c d := Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero hd)
  rw [← sum_divisors_moebiusCoeff φ hgcd_pos]
  have hsub : (Nat.gcd c d).divisors ⊆ d.divisors :=
    Nat.divisors_subset_of_dvd hd (Nat.gcd_dvd_right c d)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlc : l ∣ c := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hl)).1
    rw [LSeries.dilate_of_dvd hc hlc, Pi.one_apply, mul_one]
  · intro l hld hl_not
    have hnlc : ¬ l ∣ c := fun hlc ↦ hl_not <|
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hlc (Nat.dvd_of_mem_divisors hld), hgcd_pos.ne'⟩
    rw [LSeries.dilate_of_not_dvd hnlc, mul_zero]

private lemma pnat_cpow_mul_eq_term {f : ℕ → ℂ} {d : ℕ} (hd : d ≠ 0) (φ : ℕ → ℂ)
    (hf : f = ∑ l ∈ d.divisors, moebiusCoeff φ l • LSeries.dilate l (1 : ℕ → ℂ))
    (t₁ : ℂ) (c : ℕ+) :
    ((c : ℕ) : ℂ) ^ t₁ * φ (Nat.gcd (c : ℕ) d) = LSeries.term f (-t₁) (c : ℕ) := by
  rw [LSeries.term_of_ne_zero c.ne_zero, hf, Finset.sum_apply]
  have hsum : (∑ l ∈ d.divisors, (moebiusCoeff φ l • LSeries.dilate l (1 : ℕ → ℂ)) (c : ℕ)) =
      φ (Nat.gcd (c : ℕ) d) := by
    rw [gcd_apply_eq_sum_divisors_dilate φ hd c.ne_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, div_eq_mul_inv, Complex.cpow_neg, inv_inv, mul_comm]

private lemma abscissaOfAbsConv_sum_moebiusCoeff_dilate_lt (φ : ℕ → ℂ) (d : ℕ) {t₁ : ℂ}
    (ht₁ : t₁.re < -1) :
    LSeries.abscissaOfAbsConv
      (∑ l ∈ d.divisors, moebiusCoeff φ l • LSeries.dilate l (1 : ℕ → ℂ)) < (-t₁).re := by
  have hs : 1 < (-t₁).re := by rw [Complex.neg_re]; linarith
  have hsE : (1 : EReal) < ((-t₁).re : EReal) := by exact_mod_cast hs
  refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦ ?_).trans_lt hsE
  have hy' : 1 < ((y : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact_mod_cast hy
  exact LSeriesSummable.sum fun l hl ↦
    ((LSeriesSummable_one_iff.mpr hy').dilate
      (Nat.pos_of_mem_divisors hl).ne').smul _

private lemma summable_and_tsum_cpow_mul_gcd_apply (φ : ℕ → ℂ) {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ}
    (ht₁ : t₁.re < -1) :
    Summable (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ t₁ * φ (Nat.gcd (c : ℕ) d)) ∧
      (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ t₁ * φ (Nat.gcd (c : ℕ) d)) =
        riemannZeta (-t₁) * ∑ l ∈ d.divisors, moebiusCoeff φ l * (l : ℂ) ^ t₁ := by
  have hs : 1 < (-t₁).re := by rw [Complex.neg_re]; linarith
  let f : ℕ → ℂ := ∑ l ∈ d.divisors, moebiusCoeff φ l • LSeries.dilate l (1 : ℕ → ℂ)
  have hf_sum : LSeriesSummable f (-t₁) :=
    LSeriesSummable.sum fun l hl ↦
      ((LSeriesSummable_one_iff.mpr hs).dilate (Nat.pos_of_mem_divisors hl).ne').smul _
  have hcongr : (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ t₁ * φ (Nat.gcd (c : ℕ) d)) =
      fun c : ℕ+ ↦ LSeries.term f (-t₁) (c : ℕ) :=
    funext (pnat_cpow_mul_eq_term hd φ rfl t₁)
  rw [hcongr]
  refine ⟨summable_pnat_iff_summable_nat.mpr hf_sum, ?_⟩
  rw [tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero f (-t₁)), ← LSeries,
    LSeries_sum fun l hl ↦
      ((LSeriesSummable_one_iff.mpr hs).dilate (Nat.pos_of_mem_divisors hl).ne').smul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors hl).ne'
  rw [LSeries_smul, LSeries_dilate hl0, LSeries_one_eq_riemannZeta hs, neg_neg]
  ring

private lemma moebiusCoeff_log_eq_vonMangoldt (l : ℕ) :
    moebiusCoeff (fun e ↦ (Real.log e : ℂ)) l = (ArithmeticFunction.vonMangoldt l : ℂ) := by
  have hΛ := congrArg (fun f : ArithmeticFunction ℝ ↦ f l)
    ArithmeticFunction.log_mul_moebius_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply] at hΛ
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ ArithmeticFunction.log x * (μ y : ℝ))] at hΛ
  rw [moebiusCoeff, ← hΛ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [ArithmeticFunction.log_apply, mul_comm]

/-! ### Finite Euler Factor, Euler Product, and Two-Variable Continuation -/

public section

/-- Local Euler factor at `(p, ν)` of the GCD-twisted Dirichlet series
`∑_{c ≥ 1} gcd(c, d)^k / c^{s + k}`:
`1 + (1 - p ^ (-k)) * ∑ j ∈ Finset.Icc 1 ν, p ^ (-j * s)`. -/
@[expose] noncomputable def gcdEulerFactor (p ν : ℕ) (s k : ℂ) : ℂ :=
  1 + (1 - (p : ℂ) ^ (-k)) * ∑ j ∈ Finset.Icc 1 ν, (p : ℂ) ^ (-(j : ℂ) * s)

/-- Definitional unfolding of `LSeries.gcdEulerFactor`. -/
theorem gcdEulerFactor_def (p ν : ℕ) (s k : ℂ) :
    gcdEulerFactor p ν s k =
      1 + (1 - (p : ℂ) ^ (-k)) * ∑ j ∈ Finset.Icc 1 ν, (p : ℂ) ^ (-(j : ℂ) * s) :=
  rfl

/-- At valuation `ν = 0`, `LSeries.gcdEulerFactor` evaluates to `1`. -/
@[simp, grind =]
theorem gcdEulerFactor_zero_nu (p : ℕ) (s k : ℂ) :
    gcdEulerFactor p 0 s k = 1 := by
  simp [gcdEulerFactor_def]

/-- At exponent `k = 0`, `LSeries.gcdEulerFactor` evaluates to `1`. -/
@[simp, grind =]
theorem gcdEulerFactor_zero_right (p ν : ℕ) (s : ℂ) :
    gcdEulerFactor p ν s 0 = 1 := by
  simp [gcdEulerFactor_def]

/-- Telescoping evaluation of `LSeries.gcdEulerFactor` along the line `s = -k` for `p ≠ 0`:
`gcdEulerFactor p ν (-k) k = p ^ (ν * k)`. -/
theorem gcdEulerFactor_neg_left {p : ℕ} (hp : p ≠ 0) (ν : ℕ) (k : ℂ) :
    gcdEulerFactor p ν (-k) k = (p : ℂ) ^ ((ν : ℂ) * k) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [gcdEulerFactor_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 ν), mul_add, ← add_assoc,
      ← gcdEulerFactor_def, ih]
    have hexp1 : -((ν + 1 : ℕ) : ℂ) * (-k) = ((ν : ℂ) + 1) * k := by push_cast; ring
    have hexp2 : (p : ℂ) ^ (-k) * (p : ℂ) ^ (((ν : ℂ) + 1) * k) = (p : ℂ) ^ ((ν : ℂ) * k) := by
      rw [← Complex.cpow_add _ _ hp0]
      congr 1
      ring
    rw [hexp1, sub_mul, one_mul, hexp2, Nat.cast_add, Nat.cast_one]
    ring

/-- Finite Euler product over the prime divisors of `d` for the GCD-twisted Dirichlet series:
`∏ p ∈ d.primeFactors, gcdEulerFactor p (d.factorization p) s k`. -/
@[expose] noncomputable def gcdEulerProduct (d : ℕ) (s k : ℂ) : ℂ :=
  ∏ p ∈ d.primeFactors, gcdEulerFactor p (d.factorization p) s k

/-- Definitional unfolding of `LSeries.gcdEulerProduct`. -/
theorem gcdEulerProduct_def (d : ℕ) (s k : ℂ) :
    gcdEulerProduct d s k = ∏ p ∈ d.primeFactors, gcdEulerFactor p (d.factorization p) s k :=
  rfl

/-- At `d = 0`, `LSeries.gcdEulerProduct` evaluates to the empty product `1`. -/
@[simp, grind =]
theorem gcdEulerProduct_zero_left (s k : ℂ) :
    gcdEulerProduct 0 s k = 1 := by
  simp [gcdEulerProduct_def]

/-- At `d = 1`, `LSeries.gcdEulerProduct` evaluates to the empty product `1`. -/
@[simp, grind =]
theorem gcdEulerProduct_one (s k : ℂ) :
    gcdEulerProduct 1 s k = 1 := by
  simp [gcdEulerProduct_def]

/-- At `k = 0`, `LSeries.gcdEulerProduct d s 0` evaluates to `1` for every `d` and `s`. -/
@[simp, grind =]
theorem gcdEulerProduct_zero_right (d : ℕ) (s : ℂ) :
    gcdEulerProduct d s 0 = 1 := by
  simp [gcdEulerProduct_def]

/-- On a prime power `p ^ ν` (`p.Prime`), `LSeries.gcdEulerProduct` reduces to the single local
factor `gcdEulerFactor p ν s k`. -/
theorem gcdEulerProduct_prime_pow {p : ℕ} (hp : p.Prime) (ν : ℕ) (s k : ℂ) :
    gcdEulerProduct (p ^ ν) s k = gcdEulerFactor p ν s k := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  · rw [gcdEulerProduct_def, Nat.primeFactors_prime_pow hν hp, Finset.prod_singleton,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

/-- Multiplicativity of `LSeries.gcdEulerProduct` across coprime moduli `d₁` and `d₂`. -/
theorem gcdEulerProduct_mul_of_coprime {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) (s k : ℂ) :
    gcdEulerProduct (d₁ * d₂) s k = gcdEulerProduct d₁ s k * gcdEulerProduct d₂ s k := by
  rcases eq_or_ne d₁ 0 with rfl | hd₁
  · obtain rfl := Nat.coprime_zero_left d₂ |>.mp hcop
    simp
  rcases eq_or_ne d₂ 0 with rfl | hd₂
  · obtain rfl := Nat.coprime_zero_right d₁ |>.mp hcop
    simp
  rw [gcdEulerProduct_def, gcdEulerProduct_def, gcdEulerProduct_def,
    hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : d₂.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hd₂⟩)
    rw [Nat.factorization_mul hd₁ hd₂, add_apply, hp2, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : d₁.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hd₁⟩)
    rw [Nat.factorization_mul hd₁ hd₂, add_apply, hp1, zero_add]

/-- Along `s = -k`, `LSeries.gcdEulerProduct d (-k) k` evaluates to `d ^ k` for every `d ≠ 0`. -/
theorem gcdEulerProduct_neg_left {d : ℕ} (hd : d ≠ 0) (k : ℂ) :
    gcdEulerProduct d (-k) k = (d : ℂ) ^ k := by
  rw [gcdEulerProduct_def]
  have hprod : (∏ p ∈ d.primeFactors, gcdEulerFactor p (d.factorization p) (-k) k) =
      ∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℂ) ^ k := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [gcdEulerFactor_neg_left hp0, natCast_pow_cpow hp0]
  rw [hprod, ← natCast_prod_cpow, ← Nat.prod_primeFactors_pow_factorization hd]

end

private lemma gcdDivisorArith_prime_pow {p : ℕ} (hp : p.Prime) (ν : ℕ) (s k : ℂ) :
    gcdDivisorArith s k (p ^ ν) = gcdEulerFactor p ν s k := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpc0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  rw [gcdDivisorArith_apply (p ^ ν) s k, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  have h0 : (∑ e ∈ (p ^ 0).divisors, (μ (p ^ 0 / e) : ℂ) * (e : ℂ) ^ k) *
      ((p ^ 0 : ℕ) : ℂ) ^ (-(s + k)) = 1 := by simp
  rw [h0, add_comm, gcdEulerFactor_def]
  congr 1
  have hterm (m : ℕ) :
      (∑ e ∈ (p ^ (m + 1)).divisors, (μ (p ^ (m + 1) / e) : ℂ) * (e : ℂ) ^ k) *
          ((p ^ (m + 1) : ℕ) : ℂ) ^ (-(s + k)) =
        (1 - (p : ℂ) ^ (-k)) * (p : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by
    let n := p ^ (m + 1)
    have hdiv_swap :
        ∑ e ∈ n.divisors, (μ (n / e) : ℂ) * (e : ℂ) ^ k =
          ∑ a ∈ n.divisors, (μ a : ℂ) * ((n / a : ℕ) : ℂ) ^ k := by
      have hsub := Nat.sum_div_divisors n fun a ↦ (μ a : ℂ) * ((n / a : ℕ) : ℂ) ^ k
      rw [← hsub]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (pow_ne_zero (m + 1) hp0)]
    rw [hdiv_swap]
    dsimp only [n]
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ r ∈ Finset.range m,
        (μ (p ^ (r + 2)) : ℂ) * ((p ^ (m + 1) / p ^ (r + 2) : ℕ) : ℂ) ^ k = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        Int.cast_zero, zero_mul]
    have hpdiv : p ^ (m + 1) / p = p ^ m := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [htail, zero_add, pow_zero, Nat.div_one, ArithmeticFunction.moebius_apply_one, Int.cast_one,
      one_mul, pow_one, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one,
      hpdiv, natCast_pow_cpow hp0, natCast_pow_cpow hp0, natCast_pow_cpow hp0]
    have hmul1 : (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * k) * (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * -(s + k)) =
        (p : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by
      rw [← Complex.cpow_add _ _ hpc0]
      congr 1
      ring
    have hmul2 : (p : ℂ) ^ ((m : ℂ) * k) * (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * -(s + k)) =
        (p : ℂ) ^ (-k) * (p : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by
      rw [← Complex.cpow_add _ _ hpc0, ← Complex.cpow_add _ _ hpc0]
      congr 1
      push_cast
      ring
    calc
      (-(1 : ℂ) * (p : ℂ) ^ ((m : ℂ) * k) + (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * k)) *
          (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * -(s + k))
        = (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * k) * (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * -(s + k)) -
            (p : ℂ) ^ ((m : ℂ) * k) * (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * -(s + k)) := by ring
      _ = (p : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) -
            (p : ℂ) ^ (-k) * (p : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by rw [hmul1, hmul2]
      _ = (1 - (p : ℂ) ^ (-k)) * (p : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by ring
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum]
  congr 1
  induction ν with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

public section

/-- **Finite divisor-sum representation of `LSeries.gcdEulerProduct`**: for every `d ≠ 0` and all
`s, k : ℂ`, `gcdEulerProduct d s k` equals the finite Dirichlet polynomial over `l ∈ d.divisors`
weighted by the Möbius inverse `∑ e ∈ l.divisors, μ(l / e) * e ^ k`. -/
theorem gcdEulerProduct_eq_sum_divisors {d : ℕ} (hd : d ≠ 0) (s k : ℂ) :
    gcdEulerProduct d s k =
      ∑ l ∈ d.divisors,
        (∑ e ∈ l.divisors, (ArithmeticFunction.moebius (l / e) : ℂ) * (e : ℂ) ^ k) *
          (l : ℂ) ^ (-(s + k)) := by
  rw [← gcdDivisorArith_apply d s k]
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hd
  | one =>
    rw [gcdEulerProduct_one, (isMultiplicative_gcdDivisorArith s k).map_one]
  | prime_pow p ν hp _ =>
    rw [gcdEulerProduct_prime_pow hp ν s k, gcdDivisorArith_prime_pow hp ν s k]
  | coprime a b ha hb hab iha ihb =>
    rw [gcdEulerProduct_mul_of_coprime hab s k,
      (isMultiplicative_gcdDivisorArith s k).map_mul_of_coprime hab,
      iha (by omega), ihb (by omega)]

end

private lemma differentiable_gcdEulerFactor_comp {p : ℕ} (hp : p ≠ 0) (ν : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z ↦ gcdEulerFactor p ν (f z) (g z)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  intro z
  rw [funext fun w ↦ gcdEulerFactor_def p ν (f w) (g w)]
  have h1 := ((hg z).hasDerivAt.neg.const_cpow (Or.inl hp0))
  have hsub := (hasDerivAt_const z (1 : ℂ)).sub h1
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 ν) fun j _ ↦
    (((hf z).hasDerivAt.const_mul (-(j : ℂ))).const_cpow (Or.inl hp0))
  exact ((hasDerivAt_const z (1 : ℂ)).add (hsub.mul hsum)).differentiableAt

private lemma differentiable_gcdEulerProduct_comp (d : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z ↦ gcdEulerProduct d (f z) (g z)) := by
  rw [funext fun z ↦ gcdEulerProduct_def d (f z) (g z)]
  exact differentiable_finset_prod d.primeFactors fun p hp ↦
    differentiable_gcdEulerFactor_comp (Nat.prime_of_mem_primeFactors hp).ne_zero
      (d.factorization p) hf hg

public section

/-- For fixed `d : ℕ` and `k : ℂ`, `s ↦ gcdEulerProduct d s k` is an entire function on `ℂ`. -/
theorem differentiable_gcdEulerProduct_left (d : ℕ) (k : ℂ) :
    Differentiable ℂ (fun s ↦ gcdEulerProduct d s k) :=
  differentiable_gcdEulerProduct_comp d differentiable_id (differentiable_const k)

/-- For fixed `d : ℕ` and `s : ℂ`, `k ↦ gcdEulerProduct d s k` is an entire function on `ℂ`. -/
theorem differentiable_gcdEulerProduct_right (d : ℕ) (s : ℂ) :
    Differentiable ℂ (fun k ↦ gcdEulerProduct d s k) :=
  differentiable_gcdEulerProduct_comp d (differentiable_const s) differentiable_id

/-- Meromorphic continuation of the two-variable GCD-twisted Dirichlet series
`∑_{c ≥ 1} c ^ t₁ * gcd(c, d) ^ t₂` in `(t₁, t₂) = (-s - k, k)` coordinates:
`riemannZeta (-t₁) * gcdEulerProduct d (-t₁ - t₂) t₂`. -/
@[expose] noncomputable def gcdDirichletSeries (d : ℕ) (t₁ t₂ : ℂ) : ℂ :=
  riemannZeta (-t₁) * gcdEulerProduct d (-t₁ - t₂) t₂

/-- Definitional unfolding of `LSeries.gcdDirichletSeries`. -/
theorem gcdDirichletSeries_def (d : ℕ) (t₁ t₂ : ℂ) :
    gcdDirichletSeries d t₁ t₂ = riemannZeta (-t₁) * gcdEulerProduct d (-t₁ - t₂) t₂ :=
  rfl

/-- At modulus `d = 1`, `LSeries.gcdDirichletSeries` reduces to `riemannZeta (-t₁)`. -/
@[simp, grind =]
theorem gcdDirichletSeries_one_left (t₁ t₂ : ℂ) :
    gcdDirichletSeries 1 t₁ t₂ = riemannZeta (-t₁) := by
  simp [gcdDirichletSeries_def]

/-- At `t₂ = 0`, `LSeries.gcdDirichletSeries d t₁ 0` equals `riemannZeta (-t₁)`. -/
@[simp, grind =]
theorem gcdDirichletSeries_zero_right (d : ℕ) (t₁ : ℂ) :
    gcdDirichletSeries d t₁ 0 = riemannZeta (-t₁) := by
  simp [gcdDirichletSeries_def]

/-- For every `d : ℕ`, `t₂ : ℂ`, and `t₁ ≠ -1`, `w ↦ gcdDirichletSeries d w t₂` is complex
differentiable at `t₁`. -/
theorem differentiableAt_gcdDirichletSeries_left (d : ℕ) {t₁ : ℂ} (ht₁ : t₁ ≠ -1) (t₂ : ℂ) :
    DifferentiableAt ℂ (fun w ↦ gcdDirichletSeries d w t₂) t₁ := by
  have hneg : -t₁ ≠ 1 := fun h ↦ ht₁ (by linear_combination -h)
  have hζ : HasDerivAt (fun w ↦ riemannZeta (-w))
      (deriv riemannZeta (-t₁) * (-1)) t₁ :=
    (differentiableAt_riemannZeta hneg).hasDerivAt.comp t₁ (hasDerivAt_id t₁).neg
  have hf : Differentiable ℂ (fun w : ℂ ↦ -w - t₂) :=
    fun z ↦ ((hasDerivAt_id z).neg.sub_const t₂).differentiableAt
  have hE : Differentiable ℂ (fun w ↦ gcdEulerProduct d (-w - t₂) t₂) :=
    differentiable_gcdEulerProduct_comp d hf (differentiable_const t₂)
  exact (hζ.mul (hE t₁).hasDerivAt).differentiableAt

/-- For every `d : ℕ` and every `t₁ : ℂ`, `w ↦ gcdDirichletSeries d t₁ w` is an entire function
on `ℂ`. -/
theorem differentiable_gcdDirichletSeries_right (d : ℕ) (t₁ : ℂ) :
    Differentiable ℂ (fun w ↦ gcdDirichletSeries d t₁ w) := by
  have hf : Differentiable ℂ (fun w : ℂ ↦ -t₁ - w) :=
    fun z ↦ ((hasDerivAt_const z (-t₁)).sub (hasDerivAt_id z)).differentiableAt
  have hE : Differentiable ℂ (fun w ↦ gcdEulerProduct d (-t₁ - w) w) :=
    differentiable_gcdEulerProduct_comp d hf differentiable_id
  intro z
  exact ((hE z).hasDerivAt.const_mul (riemannZeta (-t₁))).differentiableAt

/-! ### Convergence and Exact GCD-Twisted Dirichlet Series Identities -/

/-- Absolute summability of `c ↦ c ^ t₁ * gcd(c, d) ^ t₂` over `c : ℕ+` when `d ≠ 0` and
`t₁.re < -1`. -/
theorem summable_cpow_mul_gcd_cpow {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ} (ht₁ : t₁.re < -1) (t₂ : ℂ) :
    Summable (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ t₁ * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ t₂) :=
  (summable_and_tsum_cpow_mul_gcd_apply (fun n : ℕ ↦ (n : ℂ) ^ t₂) hd ht₁).1

/-- Exact Dirichlet-series identity in `(t₁, t₂)`-coordinates: for `d ≠ 0` and `t₁.re < -1`,
`∑' c : ℕ+, c ^ t₁ * gcd(c, d) ^ t₂ = gcdDirichletSeries d t₁ t₂`. -/
theorem tsum_cpow_mul_gcd_cpow {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ} (ht₁ : t₁.re < -1) (t₂ : ℂ) :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ t₁ * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ t₂) =
      gcdDirichletSeries d t₁ t₂ := by
  rw [(summable_and_tsum_cpow_mul_gcd_apply (fun n : ℕ ↦ (n : ℂ) ^ t₂) hd ht₁).2,
    gcdDirichletSeries_def, gcdEulerProduct_eq_sum_divisors hd (-t₁ - t₂) t₂]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp : -(-t₁ - t₂ + t₂) = t₁ := by ring
  rw [hexp, moebiusCoeff]

/-- Absolute summability of `c ↦ gcd(c, d) ^ k / c ^ (s + k)` over `c : ℕ+` when `d ≠ 0` and
`1 < (s + k).re`. -/
theorem summable_gcd_cpow_div_cpow {d : ℕ} (hd : d ≠ 0) {s k : ℂ} (hsk : 1 < (s + k).re) :
    Summable (fun c : ℕ+ ↦ ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ k / ((c : ℕ) : ℂ) ^ (s + k)) := by
  have ht₁ : (-(s + k)).re < -1 := by rw [Complex.neg_re]; linarith
  refine (summable_cpow_mul_gcd_cpow hd ht₁ k).congr fun c ↦ ?_
  rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm]

/-- **Euler-product factorization of the GCD-twisted Dirichlet series**: for `d ≠ 0` and
`1 < (s + k).re`,
`∑' c : ℕ+, gcd(c, d) ^ k / c ^ (s + k) = riemannZeta (s + k) * gcdEulerProduct d s k`. -/
theorem tsum_gcd_cpow_div_cpow {d : ℕ} (hd : d ≠ 0) {s k : ℂ} (hsk : 1 < (s + k).re) :
    (∑' c : ℕ+, ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ k / ((c : ℕ) : ℂ) ^ (s + k)) =
      riemannZeta (s + k) * gcdEulerProduct d s k := by
  have ht₁ : (-(s + k)).re < -1 := by rw [Complex.neg_re]; linarith
  have hcongr : (fun c : ℕ+ ↦ ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ k / ((c : ℕ) : ℂ) ^ (s + k)) =
      fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ (-(s + k)) * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ k :=
    funext fun c ↦ by rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  rw [hcongr, tsum_cpow_mul_gcd_cpow hd ht₁ k, gcdDirichletSeries_def, neg_neg]
  have hexp : s + k - k = s := by ring
  rw [hexp]

/-- Absolute summability of the logarithmic GCD Dirichlet series
`c ↦ Real.log (gcd(c, d)) / c ^ s` over `c : ℕ+` when `1 < s.re`. -/
theorem summable_log_gcd_div_cpow {d : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ+ ↦ (Real.log (Nat.gcd (c : ℕ) d) : ℂ) / ((c : ℕ) : ℂ) ^ s) := by
  have hsE : LSeries.abscissaOfAbsConv 1 < (s.re : EReal) := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have hlog_sum : LSeriesSummable (LSeries.logMul 1) s := LSeriesSummable_logMul_of_lt_re hsE
  have hpnat : Summable (fun c : ℕ+ ↦ ‖LSeries.term (LSeries.logMul 1) s (c : ℕ)‖) :=
    (summable_pnat_iff_summable_nat.mpr hlog_sum).norm
  refine Summable.of_norm_bounded hpnat fun c ↦ ?_
  rw [LSeries.term_of_ne_zero c.ne_zero, LSeries.logMul, Pi.one_apply, mul_one,
    ← Complex.natCast_log, norm_div, norm_div]
  gcongr
  have hpos : 0 < Nat.gcd (c : ℕ) d := Nat.gcd_pos_of_pos_left d c.pos
  have hle : Nat.gcd (c : ℕ) d ≤ (c : ℕ) := Nat.gcd_le_left d c.pos
  have hlog_nonneg : 0 ≤ Real.log (Nat.gcd (c : ℕ) d) :=
    Real.log_nonneg (by exact_mod_cast hpos)
  have hlog_c_nonneg : 0 ≤ Real.log (c : ℕ) :=
    Real.log_nonneg (by exact_mod_cast c.pos)
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlog_nonneg,
    Real.norm_of_nonneg hlog_c_nonneg]
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

/-- **Von Mangoldt factorization of the logarithmic GCD Dirichlet series**: for `d ≠ 0` and
`1 < s.re`,
`∑' c : ℕ+, Real.log (gcd(c, d)) / c ^ s = riemannZeta s * ∑ l ∈ d.divisors, Λ(l) * l ^ (-s)`. -/
theorem tsum_log_gcd_div_cpow {d : ℕ} (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    (∑' c : ℕ+, (Real.log (Nat.gcd (c : ℕ) d) : ℂ) / ((c : ℕ) : ℂ) ^ s) =
      riemannZeta s *
        ∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ (-s) := by
  have ht₁ : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have hcongr : (fun c : ℕ+ ↦ (Real.log (Nat.gcd (c : ℕ) d) : ℂ) / ((c : ℕ) : ℂ) ^ s) =
      fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ (-s) * (Real.log (Nat.gcd (c : ℕ) d) : ℂ) :=
    funext fun c ↦ by rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  rw [hcongr, (summable_and_tsum_cpow_mul_gcd_apply (fun e : ℕ ↦ (Real.log e : ℂ)) hd ht₁).2,
    neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [moebiusCoeff_log_eq_vonMangoldt]

/-! ### Special Values and Partial Derivatives -/

/-- Vanishing of `riemannZeta (s + k) * gcdEulerProduct d s k` at the negative even integers
`s + k = -2 * m` (`m ≠ 0`). -/
theorem riemannZeta_mul_gcdEulerProduct_neg_two_mul_nat {m : ℕ} (hm : m ≠ 0) (d : ℕ) {s k : ℂ}
    (hsk : s + k = -(2 * (m : ℂ))) :
    riemannZeta (s + k) * gcdEulerProduct d s k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have heq : -(2 * ((n + 1 : ℕ) : ℂ)) = -2 * ((n : ℂ) + 1) := by push_cast; ring
  rw [hsk, heq, riemannZeta_neg_two_mul_nat_add_one n, zero_mul]

/-- Special value `riemannZeta (s + k) * gcdEulerProduct d s k = -d ^ k / 2` along `s + k = 0`
when `d ≠ 0`. -/
theorem riemannZeta_mul_gcdEulerProduct_of_add_eq_zero {d : ℕ} (hd : d ≠ 0) {s k : ℂ}
    (hsk : s + k = 0) :
    riemannZeta (s + k) * gcdEulerProduct d s k = -((d : ℂ) ^ k) / 2 := by
  have hs : s = -k := eq_neg_of_add_eq_zero_left hsk
  rw [hsk, hs, riemannZeta_zero, gcdEulerProduct_neg_left hd k]
  ring

/-- Vanishing of `LSeries.gcdDirichletSeries` at positive even first arguments `t₁ = 2 * m`
(`m ≠ 0`). -/
theorem gcdDirichletSeries_two_mul_nat {m : ℕ} (hm : m ≠ 0) (d : ℕ) (t₂ : ℂ) :
    gcdDirichletSeries d (2 * (m : ℂ)) t₂ = 0 := by
  rw [gcdDirichletSeries_def]
  have hsk : (-(2 * (m : ℂ)) - t₂) + t₂ = -(2 * (m : ℂ)) := by ring
  have hval := riemannZeta_mul_gcdEulerProduct_neg_two_mul_nat hm d hsk
  rwa [hsk] at hval

/-- Evaluation of `LSeries.gcdDirichletSeries d 0 t₂` as `-d ^ t₂ / 2` for `d ≠ 0`. -/
theorem gcdDirichletSeries_zero_left {d : ℕ} (hd : d ≠ 0) (t₂ : ℂ) :
    gcdDirichletSeries d 0 t₂ = -((d : ℂ) ^ t₂) / 2 := by
  rw [gcdDirichletSeries_def, neg_zero, zero_sub, riemannZeta_zero,
    gcdEulerProduct_neg_left hd t₂]
  ring

/-- Partial derivative of `LSeries.gcdDirichletSeries` with respect to `t₁` along `t₂ = 0` away
from the simple pole `r₁ = -1`:
`deriv (fun t₁ ↦ gcdDirichletSeries d t₁ 0) r₁ = -deriv riemannZeta (-r₁)`. -/
theorem deriv_gcdDirichletSeries_left_zero (d : ℕ) {r₁ : ℂ} (hr₁ : r₁ ≠ -1) :
    deriv (fun t₁ ↦ gcdDirichletSeries d t₁ 0) r₁ = -deriv riemannZeta (-r₁) := by
  have hζ : HasDerivAt (fun t₁ : ℂ ↦ riemannZeta (-t₁)) (-deriv riemannZeta (-r₁)) r₁ :=
    ((differentiableAt_riemannZeta (fun h ↦ hr₁ (by linear_combination -h))).hasDerivAt.comp r₁
      (hasDerivAt_neg r₁)).congr_deriv (by ring)
  have hfun : (fun t₁ ↦ gcdDirichletSeries d t₁ 0) = fun t₁ ↦ riemannZeta (-t₁) :=
    funext fun t₁ ↦ gcdDirichletSeries_zero_right d t₁
  rw [hfun, hζ.deriv]

end

private lemma hasDerivAt_gcdDirichletSeries_right {d : ℕ} (hd : d ≠ 0) (t₁ t₂ : ℂ) :
    HasDerivAt (fun w ↦ gcdDirichletSeries d t₁ w)
      (riemannZeta (-t₁) *
        ∑ l ∈ d.divisors,
          moebiusCoeff (fun e ↦ (e : ℂ) ^ t₂ * (Real.log e : ℂ)) l * (l : ℂ) ^ t₁) t₂ := by
  have hfun : (fun w ↦ gcdDirichletSeries d t₁ w) = fun w ↦
      riemannZeta (-t₁) *
        ∑ l ∈ d.divisors,
          (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ w) * (l : ℂ) ^ t₁ := by
    ext w
    rw [gcdDirichletSeries_def, gcdEulerProduct_eq_sum_divisors hd (-t₁ - w) w]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp : -(-t₁ - w + w) = t₁ := by ring
    rw [hexp]
  rw [hfun]
  refine HasDerivAt.const_mul (riemannZeta (-t₁)) <| HasDerivAt.fun_sum fun l _ ↦ ?_
  refine (HasDerivAt.fun_sum fun e he ↦ ?_).mul_const ((l : ℂ) ^ t₁)
  have he0 : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
  have hcpow : HasDerivAt (fun w : ℂ ↦ (e : ℂ) ^ w)
      ((e : ℂ) ^ t₂ * (Real.log e : ℂ)) t₂ := by
    simpa [Complex.natCast_log] using (hasDerivAt_id t₂).const_cpow (Or.inl he0)
  exact hcpow.const_mul (μ (l / e) : ℂ)

public section

/-- Partial derivative of `LSeries.gcdDirichletSeries` with respect to `t₂` at `t₂ = 0` for
`d ≠ 0`: `deriv (fun t₂ ↦ gcdDirichletSeries d r₁ t₂) 0` equals
`riemannZeta (-r₁) * ∑ l ∈ d.divisors, Λ(l) * l ^ r₁`. -/
theorem deriv_gcdDirichletSeries_right_zero {d : ℕ} (hd : d ≠ 0) (r₁ : ℂ) :
    deriv (fun t₂ ↦ gcdDirichletSeries d r₁ t₂) 0 =
      riemannZeta (-r₁) *
        ∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ r₁ := by
  rw [(hasDerivAt_gcdDirichletSeries_right hd r₁ 0).deriv]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h0 : moebiusCoeff (fun e : ℕ ↦ (e : ℂ) ^ (0 : ℂ) * (Real.log e : ℂ)) l =
      moebiusCoeff (fun e : ℕ ↦ (Real.log e : ℂ)) l := by
    simp [moebiusCoeff]
  rw [h0, moebiusCoeff_log_eq_vonMangoldt]

/-- Absolute summability of the termwise `t₁`-derivative series
`c ↦ c ^ t₁ * gcd(c, d) ^ t₂ * Real.log c` over `c : ℕ+` for `d ≠ 0` and `t₁.re < -1`. -/
theorem summable_cpow_mul_gcd_cpow_mul_log_left {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ} (ht₁ : t₁.re < -1)
    (t₂ : ℂ) :
    Summable (fun c : ℕ+ ↦
      ((c : ℕ) : ℂ) ^ t₁ * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ t₂ * (Real.log (c : ℕ) : ℂ)) := by
  let f : ℕ → ℂ := ∑ l ∈ d.divisors,
    moebiusCoeff (fun n : ℕ ↦ (n : ℂ) ^ t₂) l • LSeries.dilate l (1 : ℕ → ℂ)
  have habs : LSeries.abscissaOfAbsConv f < (-t₁).re :=
    abscissaOfAbsConv_sum_moebiusCoeff_dilate_lt (fun n : ℕ ↦ (n : ℂ) ^ t₂) d ht₁
  have hlog : LSeriesSummable (LSeries.logMul f) (-t₁) := LSeriesSummable_logMul_of_lt_re habs
  refine (summable_pnat_iff_summable_nat.mpr hlog).congr fun c ↦ ?_
  have hterm := pnat_cpow_mul_eq_term hd (fun n : ℕ ↦ (n : ℂ) ^ t₂) rfl t₁ c
  rw [LSeries.term_of_ne_zero c.ne_zero] at hterm ⊢
  rw [LSeries.logMul, ← Complex.natCast_log, mul_div_assoc, ← hterm]
  ring

/-- Termwise `t₁`-partial derivative of `LSeries.gcdDirichletSeries` on `t₁.re < -1` (`d ≠ 0`). -/
theorem deriv_gcdDirichletSeries_left_eq_tsum {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ} (ht₁ : t₁.re < -1)
    (t₂ : ℂ) :
    deriv (fun w ↦ gcdDirichletSeries d w t₂) t₁ =
      ∑' c : ℕ+,
        ((c : ℕ) : ℂ) ^ t₁ * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ t₂ * (Real.log (c : ℕ) : ℂ) := by
  let f : ℕ → ℂ := ∑ l ∈ d.divisors,
    moebiusCoeff (fun n : ℕ ↦ (n : ℂ) ^ t₂) l • LSeries.dilate l (1 : ℕ → ℂ)
  have habs : LSeries.abscissaOfAbsConv f < (-t₁).re :=
    abscissaOfAbsConv_sum_moebiusCoeff_dilate_lt (fun n : ℕ ↦ (n : ℂ) ^ t₂) d ht₁
  have heqOn : (fun w : ℂ ↦ gcdDirichletSeries d w t₂) =ᶠ[nhds t₁] fun w ↦ LSeries f (-w) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds ht₁] with w hw
    rw [← tsum_cpow_mul_gcd_cpow hd hw t₂,
      funext (pnat_cpow_mul_eq_term hd (fun n : ℕ ↦ (n : ℂ) ^ t₂) rfl w),
      tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero f (-w)), LSeries]
  rw [heqOn.deriv_eq, deriv_comp_neg (f := LSeries f), LSeries_deriv habs, neg_neg, LSeries,
    ← tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero (LSeries.logMul f) (-t₁))]
  refine tsum_congr fun c ↦ ?_
  have hterm := pnat_cpow_mul_eq_term hd (fun n : ℕ ↦ (n : ℂ) ^ t₂) rfl t₁ c
  rw [LSeries.term_of_ne_zero c.ne_zero] at hterm ⊢
  rw [LSeries.logMul, ← Complex.natCast_log, mul_div_assoc, ← hterm]
  ring

/-- Absolute summability of the termwise `t₂`-derivative series
`c ↦ c ^ t₁ * gcd(c, d) ^ t₂ * Real.log (gcd(c, d))` over `c : ℕ+` for `d ≠ 0` and
`t₁.re < -1`. -/
theorem summable_cpow_mul_gcd_cpow_mul_log_right {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ} (ht₁ : t₁.re < -1)
    (t₂ : ℂ) :
    Summable (fun c : ℕ+ ↦
      ((c : ℕ) : ℂ) ^ t₁ * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ t₂ *
        (Real.log (Nat.gcd (c : ℕ) d) : ℂ)) := by
  refine (summable_and_tsum_cpow_mul_gcd_apply
    (fun e : ℕ ↦ (e : ℂ) ^ t₂ * (Real.log e : ℂ)) hd ht₁).1.congr fun c ↦ by ring

/-- Termwise `t₂`-partial derivative of `LSeries.gcdDirichletSeries` on `t₁.re < -1` (`d ≠ 0`). -/
theorem deriv_gcdDirichletSeries_right_eq_tsum {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ} (ht₁ : t₁.re < -1)
    (t₂ : ℂ) :
    deriv (fun w ↦ gcdDirichletSeries d t₁ w) t₂ =
      ∑' c : ℕ+,
        ((c : ℕ) : ℂ) ^ t₁ * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ t₂ *
          (Real.log (Nat.gcd (c : ℕ) d) : ℂ) := by
  rw [(hasDerivAt_gcdDirichletSeries_right hd t₁ t₂).deriv,
    ← (summable_and_tsum_cpow_mul_gcd_apply
      (fun e : ℕ ↦ (e : ℂ) ^ t₂ * (Real.log e : ℂ)) hd ht₁).2]
  exact tsum_congr fun c ↦ by ring

end

end LSeries
