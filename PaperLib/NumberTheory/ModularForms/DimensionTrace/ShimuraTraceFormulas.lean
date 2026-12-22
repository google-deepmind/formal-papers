module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.EllipticOrbits
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.ModularForms.SturmBound

import Mathlib.Tactic.LinearCombination
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerTrace
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDimensionFormula
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.FiniteDimensional

/-!
# Shimura Dimension Formulas and Yamauchi–Skoruppa–Zagier Atkin–Lehner Trace Formulas

Computable full-space and newspace rational dimension formulas (Shimura 1971; Martin 2005) and
Atkin–Lehner involution trace formulas (Yamauchi 1973; Skoruppa–Zagier 1988; Martin 2018) for
holomorphic cusp forms $S_{2k}(\Gamma_0(N))$, together with geometric identifications, Möbius-square
Dirichlet convolution, level-one and low-weight verifications, boundary-sharpness counterexamples,
the weight-two Riemann–Hurwitz moonshine genus bridge, and unconditional standard-Lean-axioms proofs
of Shimura's dimension formula and the Yamauchi–Skoruppa–Zagier Atkin–Lehner trace formula.

## Main definitions

- `PaperLib.ModularForm.gamma0Psi`, `PaperLib.ModularForm.gamma0CuspCount`,
  `PaperLib.ModularForm.cuspDimCoeff2`, `PaperLib.ModularForm.cuspDimCoeff3`,
  `PaperLib.ModularForm.shimuraCuspDimRat`: computable full-space arithmetic invariants and
  rational Shimura dimension evaluator.
- `PaperLib.ModularForm.gamma0PsiNew`, `PaperLib.ModularForm.gamma0CuspNew`,
  `PaperLib.ModularForm.gamma0Elliptic2New`, `PaperLib.ModularForm.gamma0Elliptic3New`,
  `PaperLib.ModularForm.martinNewCuspDimRat`: computable newspace multiplicative invariants and
  Martin dimension evaluator.
- `PaperLib.ModularForm.atkinLehnerCuspTraceRat`,
  `PaperLib.ModularForm.fastAtkinLehnerCuspTraceRat`: Hurwitz-class-number and kernel-computable
  Atkin–Lehner trace evaluators.

## Main results

- `PaperLib.ModularForm.gamma0Psi_eq_index`,
  `PaperLib.ModularForm.gamma0CuspCount_eq_card_cuspOrbit`,
  `PaperLib.ModularForm.martinNewCuspDimRat_eq_sum_moebius_sq`: geometric index and cusp-orbit
  identifications and Möbius-square Dirichlet convolution identity.
- `PaperLib.ModularForm.finrank_cuspForm_gamma0`,
  `PaperLib.ModularForm.finrank_cuspForm_gamma0_eq_shimuraCuspDimRat`: Shimura's cusp-form
  dimension formula for $S_{2k}(\Gamma_0(N))$ ($N \ge 1$, $k \ge 1$).
- `PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_of_squarefree`,
  `PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_eq_atkinLehnerCuspTraceRat`,
  `PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_eq_fast`,
  `PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_add_twelve`: Yamauchi–Skoruppa–
  Zagier Atkin–Lehner trace formula and $12$-periodicity for $k \ge 2$.
- `PaperLib.ModularForm.finrank_cuspForm_gamma0_one`,
  `PaperLib.ModularForm.cuspForm_gamma0_eq_zero_of_odd`,
  `PaperLib.ModularForm.shimuraCuspDimRat_zero_ne_finrank`,
  `PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_one`,
  `PaperLib.ModularForm.atkinLehnerCuspTraceRat_one_ne_trace`,
  `PaperLib.ModularForm.atkinLehnerCuspTraceRat_not_periodic_at_one`,
  `PaperLib.ModularForm.sum_atkinLehnerCuspTraceRat_weight_two_eq_moonshineGenusRat`: level-one
  base cases, odd-weight vanishing, hypothesis sharpness, and the weight-two Riemann–Hurwitz
  moonshine genus bridge.

## References

- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the
  Mathematical Society of Japan 11, Princeton University Press, 1971, Theorem 2.24.
- M. Yamauchi, *On the traces of Hecke operators on a space of cusp forms*, J. Math. Kyoto Univ.
  13 (1973), 403–411, Theorem 2.
- N.-P. Skoruppa and D. Zagier, *Jacobi forms and a certain space of modular forms*, Invent. Math.
  94 (1988), 113–146, Theorem 2.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, Theorem 3.5.1.
- G. Martin, *Dimensions of the spaces of cusp forms and newforms on $\Gamma_0(N)$ and
  $\Gamma_1(N)$*, J. Number Theory 112 (2005), 298–331.
- K. Martin, *Refined dimensions of cusp forms, and equidistribution and bias of signs*, J. Number
  Theory 188 (2018), 1–17, Equation (1.6).
* Erick Ross, *Dimension sequences of modular forms*, arXiv:2507.12340 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.ModularForm

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup _root_.ModularForm UpperHalfPlane
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta MatrixGroups _root_.ModularForm
  TauCeti.ExactDivisor

/-! ### 1. Full-space multiplicative arithmetic functions and geometric bridges -/

section FullSpaceArithmetic

private lemma primeFactors_prod_prime_pow {M : Type*} [CommMonoidWithZero M]
    (loc : ℕ → ℕ → M) {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (if p ^ r = 0 then 0 else ∏ q ∈ (p ^ r).primeFactors, loc q ((p ^ r).factorization q)) =
      loc p r := by
  rw [ite_eq_right (pow_ne_zero r hp.ne_zero), Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma primeFactors_prod_mul_of_coprime {M : Type*} [CommMonoidWithZero M]
    (loc : ℕ → ℕ → M) {a b : ℕ} (hab : Nat.Coprime a b) :
    (if a * b = 0 then 0 else ∏ p ∈ (a * b).primeFactors, loc p ((a * b).factorization p)) =
      (if a = 0 then 0 else ∏ p ∈ a.primeFactors, loc p (a.factorization p)) *
        (if b = 0 then 0 else ∏ p ∈ b.primeFactors, loc p (b.factorization p)) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, hab.primeFactors_mul,
    Finset.prod_union hab.disjoint_primeFactors]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_
  · have h0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp <|
      Nat.support_factorization b ▸ Finset.disjoint_left.mp hab.disjoint_primeFactors hp
    rw [Nat.factorization_mul ha hb, add_apply, h0, add_zero]
  · have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp <|
      Nat.support_factorization a ▸ Finset.disjoint_right.mp hab.disjoint_primeFactors hp
    rw [Nat.factorization_mul ha hb, add_apply, h0, zero_add]

/-- Computable Dedekind index $\psi(N) = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$
(with $\psi(0) = 0$). -/
@[expose] def gamma0Psi (N : ℕ) : ℕ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors, (p + 1) * p ^ (N.factorization p - 1)

/-- Defining formula for `PaperLib.ModularForm.gamma0Psi`. -/
theorem gamma0Psi_def (N : ℕ) : gamma0Psi N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors, (p + 1) * p ^ (N.factorization p - 1) := rfl

@[simp, grind =] theorem gamma0Psi_zero : gamma0Psi 0 = 0 := rfl

@[simp, grind =] theorem gamma0Psi_one : gamma0Psi 1 = 1 := by simp [gamma0Psi]

/-- Prime-power evaluation of `PaperLib.ModularForm.gamma0Psi`. -/
@[simp] theorem gamma0Psi_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0Psi (p ^ r) = (p + 1) * p ^ (r - 1) :=
  primeFactors_prod_prime_pow (fun q s ↦ (q + 1) * q ^ (s - 1)) hp hr

/-- Multiplicativity of `PaperLib.ModularForm.gamma0Psi` on coprime levels. -/
theorem gamma0Psi_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0Psi (a * b) = gamma0Psi a * gamma0Psi b :=
  primeFactors_prod_mul_of_coprime (fun q s ↦ (q + 1) * q ^ (s - 1)) hab

/-- Computable cusp count $\nu_\infty(\Gamma_0(N))$ ($\nu_\infty(0) = 0$). -/
@[expose] def gamma0CuspCount (N : ℕ) : ℕ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors,
    let r := N.factorization p
    if r % 2 = 1 then 2 * p ^ ((r - 1) / 2) else (p + 1) * p ^ (r / 2 - 1)

/-- Defining formula for `PaperLib.ModularForm.gamma0CuspCount`. -/
theorem gamma0CuspCount_def (N : ℕ) : gamma0CuspCount N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors,
      let r := N.factorization p
      if r % 2 = 1 then 2 * p ^ ((r - 1) / 2) else (p + 1) * p ^ (r / 2 - 1) := rfl

@[simp, grind =] theorem gamma0CuspCount_zero : gamma0CuspCount 0 = 0 := rfl

@[simp, grind =] theorem gamma0CuspCount_one : gamma0CuspCount 1 = 1 := by simp [gamma0CuspCount]

/-- Prime-power evaluation of `PaperLib.ModularForm.gamma0CuspCount`. -/
@[simp] theorem gamma0CuspCount_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0CuspCount (p ^ r) =
      if r % 2 = 1 then 2 * p ^ ((r - 1) / 2) else (p + 1) * p ^ (r / 2 - 1) :=
  primeFactors_prod_prime_pow
    (fun q s ↦ if s % 2 = 1 then 2 * q ^ ((s - 1) / 2) else (q + 1) * q ^ (s / 2 - 1)) hp hr

/-- Multiplicativity of `PaperLib.ModularForm.gamma0CuspCount` on coprime levels. -/
theorem gamma0CuspCount_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0CuspCount (a * b) = gamma0CuspCount a * gamma0CuspCount b :=
  primeFactors_prod_mul_of_coprime
    (fun q s ↦ if s % 2 = 1 then 2 * q ^ ((s - 1) / 2) else (q + 1) * q ^ (s / 2 - 1)) hab

private abbrev ellLoc (q₀ m p r : ℕ) : ℕ :=
  if p = q₀ then (if r = 1 then 1 else 0) else if p % m = 1 then 2 else 0

private lemma ellipticCount_eq_eulerProd {q₀ m : ℕ} (hq₀ : q₀.Prime) (N : ℕ) :
    (if q₀ ^ 2 ∣ N then 0
      else ∏ p ∈ N.primeFactors, if p = q₀ then 1 else if p % m = 1 then 2 else 0) =
      if N = 0 then 0 else ∏ p ∈ N.primeFactors, ellLoc q₀ m p (N.factorization p) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  rw [ite_eq_right hN]
  have hsq : q₀ ^ 2 ∣ N ↔ 2 ≤ N.factorization q₀ := hq₀.pow_dvd_iff_le_factorization hN
  split_ifs with hNq
  · symm
    refine Finset.prod_eq_zero (i := q₀)
      (Nat.mem_primeFactors.mpr ⟨hq₀, (dvd_pow_self q₀ (by decide)).trans hNq, hN⟩) ?_
    simp [ellLoc, show N.factorization q₀ ≠ 1 by have := hsq.mp hNq; omega]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    rcases eq_or_ne p q₀ with rfl | hpq
    · have hpos := hq₀.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)
      simp [ellLoc, show N.factorization p = 1 by have := mt hsq.mpr hNq; omega]
    · simp [ellLoc, hpq]

private lemma gamma0Elliptic2Count_eq_eulerProd (N : ℕ) : gamma0Elliptic2Count N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors, ellLoc 2 4 p (N.factorization p) :=
  ellipticCount_eq_eulerProd Nat.prime_two N

private lemma gamma0Elliptic3Count_eq_eulerProd (N : ℕ) : gamma0Elliptic3Count N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors, ellLoc 3 3 p (N.factorization p) :=
  ellipticCount_eq_eulerProd Nat.prime_three N

@[simp, grind =] theorem gamma0Elliptic2Count_zero : gamma0Elliptic2Count 0 = 0 := rfl

@[simp, grind =] theorem gamma0Elliptic2Count_one : gamma0Elliptic2Count 1 = 1 := by
  rw [gamma0Elliptic2Count_eq_eulerProd]; simp

/-- Prime-power evaluation of `ModularForm.gamma0Elliptic2Count`. -/
@[simp] theorem gamma0Elliptic2Count_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0Elliptic2Count (p ^ r) =
      if p = 2 then (if r = 1 then 1 else 0) else if p % 4 = 1 then 2 else 0 := by
  rw [gamma0Elliptic2Count_eq_eulerProd]; exact primeFactors_prod_prime_pow (ellLoc 2 4) hp hr

/-- Multiplicativity of `ModularForm.gamma0Elliptic2Count` on coprime levels. -/
theorem gamma0Elliptic2Count_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0Elliptic2Count (a * b) = gamma0Elliptic2Count a * gamma0Elliptic2Count b := by
  rw [gamma0Elliptic2Count_eq_eulerProd, gamma0Elliptic2Count_eq_eulerProd,
    gamma0Elliptic2Count_eq_eulerProd]
  exact primeFactors_prod_mul_of_coprime (ellLoc 2 4) hab

@[simp, grind =] theorem gamma0Elliptic3Count_zero : gamma0Elliptic3Count 0 = 0 := rfl

@[simp, grind =] theorem gamma0Elliptic3Count_one : gamma0Elliptic3Count 1 = 1 := by
  rw [gamma0Elliptic3Count_eq_eulerProd]; simp

/-- Prime-power evaluation of `ModularForm.gamma0Elliptic3Count`. -/
@[simp] theorem gamma0Elliptic3Count_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0Elliptic3Count (p ^ r) =
      if p = 3 then (if r = 1 then 1 else 0) else if p % 3 = 1 then 2 else 0 := by
  rw [gamma0Elliptic3Count_eq_eulerProd]; exact primeFactors_prod_prime_pow (ellLoc 3 3) hp hr

/-- Multiplicativity of `ModularForm.gamma0Elliptic3Count` on coprime levels. -/
theorem gamma0Elliptic3Count_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0Elliptic3Count (a * b) = gamma0Elliptic3Count a * gamma0Elliptic3Count b := by
  rw [gamma0Elliptic3Count_eq_eulerProd, gamma0Elliptic3Count_eq_eulerProd,
    gamma0Elliptic3Count_eq_eulerProd]
  exact primeFactors_prod_mul_of_coprime (ellLoc 3 3) hab

/-- Order-$2$ elliptic coefficient $c_2(k) = \lfloor 2k / 4 \rfloor - (2k - 1) / 4$. -/
@[expose] def cuspDimCoeff2 (k : ℕ) : ℚ := ((2 * k / 4 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 4

/-- Defining formula for `PaperLib.ModularForm.cuspDimCoeff2`. -/
theorem cuspDimCoeff2_def (k : ℕ) :
    cuspDimCoeff2 k = ((2 * k / 4 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 4 := rfl

/-- Order-$3$ elliptic coefficient $c_3(k) = \lfloor 2k / 3 \rfloor - (2k - 1) / 3$. -/
@[expose] def cuspDimCoeff3 (k : ℕ) : ℚ := ((2 * k / 3 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 3

/-- Defining formula for `PaperLib.ModularForm.cuspDimCoeff3`. -/
theorem cuspDimCoeff3_def (k : ℕ) :
    cuspDimCoeff3 k = ((2 * k / 3 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 3 := rfl

/-- Computable rational Shimura dimension expression for $S_{2k}(\Gamma_0(N))$. -/
@[expose] def shimuraCuspDimRat (N k : ℕ) : ℚ :=
  ((2 * (k : ℚ) - 1) / 12) * (gamma0Psi N : ℚ) - (1 / 2 : ℚ) * (gamma0CuspCount N : ℚ) +
    cuspDimCoeff2 k * (gamma0Elliptic2Count N : ℚ) +
    cuspDimCoeff3 k * (gamma0Elliptic3Count N : ℚ) + (if k = 1 then 1 else 0)

/-- Defining formula for `PaperLib.ModularForm.shimuraCuspDimRat`. -/
theorem shimuraCuspDimRat_def (N k : ℕ) : shimuraCuspDimRat N k =
    ((2 * (k : ℚ) - 1) / 12) * (gamma0Psi N : ℚ) - (1 / 2 : ℚ) * (gamma0CuspCount N : ℚ) +
      cuspDimCoeff2 k * (gamma0Elliptic2Count N : ℚ) +
      cuspDimCoeff3 k * (gamma0Elliptic3Count N : ℚ) + (if k = 1 then 1 else 0) := rfl

/-- Identification of `gamma0Psi N` with $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$. -/
theorem gamma0Psi_eq_index (N : ℕ) [NeZero N] :
    gamma0Psi N = (CongruenceSubgroup.Gamma0 N).index := by
  rw [gamma0Psi_def, ite_eq_right (NeZero.ne N),
    CongruenceSubgroup.Gamma0_index_eq_prod_factorization (NeZero.ne N), Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_congr rfl fun p _ ↦ mul_comm _ _

/-- Dedekind product identity $\psi(N) = N \prod_{p \mid N} (1 + 1 / p)$ over $\mathbb{Q}$. -/
theorem gamma0Psi_eq_mul_prod_primeFactors (N : ℕ) :
    (gamma0Psi N : ℚ) = (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have : NeZero N := ⟨hN⟩
  rw [gamma0Psi_eq_index, CongruenceSubgroup.Gamma0_index_eq_mul_prod_one_add_inv]
  simp [one_div]

private def cuspDivSum (n : ℕ) : ℕ := ∑ g ∈ n.divisors, (Nat.gcd g (n / g)).totient

private lemma gcd_mul_right_of_coprime {x y₁ y₂ : ℕ} (hxy₂ : Nat.Coprime x y₂) :
    Nat.gcd x (y₁ * y₂) = Nat.gcd x y₁ :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hxy₂.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))

private lemma gcd_mul_mul_of_coprime {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁y₂ : Nat.Coprime x₁ y₂) (hx₂y₁ : Nat.Coprime x₂ y₁) (hx₁x₂ : Nat.Coprime x₁ x₂) :
    Nat.gcd (x₁ * x₂) (y₁ * y₂) = Nat.gcd x₁ y₁ * Nat.gcd x₂ y₂ := by
  have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hx₁x₂).mpr
    (Nat.gcd_dvd_left (x₁ * x₂) (y₁ * y₂))
  have h₁ : Nat.gcd (Nat.gcd (x₁ * x₂) (y₁ * y₂)) x₁ = Nat.gcd x₁ y₁ := by
    rw [Nat.gcd_comm (x₁ * x₂), Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right x₁ x₂),
      Nat.gcd_comm, gcd_mul_right_of_coprime hx₁y₂]
  have h₂ : Nat.gcd (Nat.gcd (x₁ * x₂) (y₁ * y₂)) x₂ = Nat.gcd x₂ y₂ := by
    rw [Nat.gcd_comm (x₁ * x₂), Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left x₂ x₁),
      Nat.gcd_comm, mul_comm y₁ y₂, gcd_mul_right_of_coprime hx₂y₁]
  rw [← h₁, ← h₂, hsplit]

private lemma cuspDivSum_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) : cuspDivSum (a * b) = cuspDivSum a * cuspDivSum b := by
  rw [cuspDivSum, cuspDivSum, cuspDivSum, Finset.sum_mul_sum, ← Finset.sum_product']; symm
  refine Finset.sum_nbij' (fun p ↦ p.1 * p.2) (fun d ↦ (Nat.gcd d a, Nat.gcd d b))
    (fun ⟨g₁, g₂⟩ hp ↦ ?_) (fun d _ ↦ ?_) (fun ⟨g₁, g₂⟩ hp ↦ ?_) (fun d hd ↦ ?_)
    (fun ⟨g₁, g₂⟩ hp ↦ ?_)
  · rw [Finset.mem_product] at hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1)
      (Nat.dvd_of_mem_divisors hp.2), (mul_pos ha hb).ne'⟩
  · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
  · rw [Finset.mem_product] at hp
    have hg₁ := Nat.dvd_of_mem_divisors hp.1; have hg₂ := Nat.dvd_of_mem_divisors hp.2
    ext <;> dsimp
    · rw [mul_comm g₁ g₂]; exact Nat.gcd_mul_of_coprime_of_dvd (hab.symm.coprime_dvd_left hg₂) hg₁
    · exact Nat.gcd_mul_of_coprime_of_dvd (hab.coprime_dvd_left hg₁) hg₂
  · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr (Nat.dvd_of_mem_divisors hd)
  · rw [Finset.mem_product] at hp; dsimp only at hp ⊢
    have hg₁ := Nat.dvd_of_mem_divisors hp.1; have hg₂ := Nat.dvd_of_mem_divisors hp.2
    rw [← Nat.div_mul_div_comm hg₁ hg₂, gcd_mul_mul_of_coprime
        (hab.coprime_dvd_left hg₁ |>.coprime_dvd_right (Nat.div_dvd_of_dvd hg₂))
        (hab.symm.coprime_dvd_left hg₂ |>.coprime_dvd_right (Nat.div_dvd_of_dvd hg₁))
        (hab.coprime_dvd_left hg₁ |>.coprime_dvd_right hg₂),
      Nat.totient_mul (hab.coprime_dvd_left (Nat.gcd_dvd_left _ _ |>.trans hg₁)
        |>.coprime_dvd_right (Nat.gcd_dvd_left _ _ |>.trans hg₂))]

private lemma sum_range_peel_ends (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), f i = f 0 + (∑ u ∈ Finset.range n, f (u + 1)) + f (n + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]; omega

private lemma prime_pow_min_totient_sum {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range (r + 1), (p ^ min i (r - i)).totient) =
      if r % 2 = 1 then 2 * p ^ ((r - 1) / 2) else (p + 1) * p ^ (r / 2 - 1) := by
  intro r hr
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | hr3
    · rw [show Finset.range 2 = {0, 1} by decide]; simp
    · rw [show Finset.range 3 = {0, 1, 2} by decide]
      have hp1 := hp.one_lt.le; simp [Nat.totient_prime hp]; omega
    · obtain ⟨t, rfl⟩ : ∃ t, r = t + 3 := ⟨r - 3, by omega⟩
      have hstep : (∑ i ∈ Finset.range (t + 4), (p ^ min i (t + 3 - i)).totient) =
          p * ∑ j ∈ Finset.range (t + 2), (p ^ min j (t + 1 - j)).totient := by
        conv_lhs => rw [show t + 4 = (t + 2) + 2 from rfl, sum_range_peel_ends]
        conv_rhs => rw [sum_range_peel_ends]
        simp only [Nat.zero_min, Nat.sub_self, Nat.min_zero, pow_zero, Nat.totient_one]
        have hlhs : (∑ j ∈ Finset.range (t + 2), (p ^ min (j + 1) (t + 3 - (j + 1))).totient) =
            (p - 1) + (∑ u ∈ Finset.range t, (p ^ (min (u + 1) (t - u) + 1)).totient) +
              (p - 1) := by
          rw [Finset.sum_congr rfl fun j hj ↦ by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show min (j + 1) (t + 3 - (j + 1)) = min j (t + 1 - j) + 1 by omega],
            sum_range_peel_ends]
          simp only [Nat.zero_min, Nat.sub_self, Nat.min_zero, zero_add, pow_one,
            Nat.totient_prime hp, show ∀ u, t + 1 - (u + 1) = t - u by omega]
        have hmid : (∑ u ∈ Finset.range t, (p ^ (min (u + 1) (t - u) + 1)).totient) =
            p * ∑ u ∈ Finset.range t, (p ^ min (u + 1) (t + 1 - (u + 1))).totient := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu' : u < t := Finset.mem_range.mp hu
          rw [show t + 1 - (u + 1) = t - u by omega]
          set m := min (u + 1) (t - u); have hm : 1 ≤ m := by omega
          rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp hm,
            Nat.add_sub_cancel, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
        set S := ∑ u ∈ Finset.range t, (p ^ min (u + 1) (t + 1 - (u + 1))).totient
        have hp2 := hp.two_le
        rw [hlhs, hmid, show p * (1 + S + 1) = p * S + 2 * p by ring]; omega
      rw [hstep, ih (t + 1) (by omega) (by omega), show (t + 3) % 2 = (t + 1) % 2 by omega]
      split_ifs with hodd
      · rw [show (t + 3 - 1) / 2 = (t + 1 - 1) / 2 + 1 by omega, pow_succ]; ring
      · rw [show (t + 3) / 2 - 1 = ((t + 1) / 2 - 1) + 1 by omega, pow_succ]; ring

/-- Identification of `gamma0CuspCount N` with the cusp-orbit count of $\Gamma_0(N)$. -/
theorem gamma0CuspCount_eq_card_cuspOrbit (N : ℕ) [NeZero N] :
    gamma0CuspCount N =
      Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit := by
  rw [TauCeti.card_cuspOrbit_Gamma0 N]; change gamma0CuspCount N = cuspDivSum N
  have hN : N ≠ 0 := NeZero.ne N
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hN
  | one => simp [cuspDivSum]
  | prime_pow p r hp hr =>
    rw [cuspDivSum, Nat.sum_divisors_prime_pow hp, gamma0CuspCount_prime_pow hp hr,
      ← prime_pow_min_totient_sum hp r hr]
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div hir hp.pos]
    rcases le_total i (r - i) with hle | hle
    · rw [min_eq_left hle, Nat.gcd_eq_left (pow_dvd_pow p hle)]
    · rw [min_eq_right hle, Nat.gcd_eq_right (pow_dvd_pow p hle)]
  | coprime a b ha hb hab iha ihb =>
    have ha0 := zero_lt_one.trans ha; have hb0 := zero_lt_one.trans hb
    rw [gamma0CuspCount_mul_of_coprime hab, cuspDivSum_mul_of_coprime ha0 hb0 hab,
      iha ha0.ne', ihb hb0.ne']

end FullSpaceArithmetic

/-! ### 2. Newspace multiplicative arithmetic functions and Möbius-square convolution -/

section NewSpaceArithmetic

/-- Computable newspace index function $\psi'(N) = (\mu * \mu * \psi)(N)$ ($\psi'(0) = 0$). -/
@[expose] def gamma0PsiNew (N : ℕ) : ℕ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors,
    let r := N.factorization p
    if r = 1 then p - 1 else if r = 2 then p ^ 2 - p - 1 else (p ^ 2 - 1) * (p - 1) * p ^ (r - 3)

/-- Defining formula for `PaperLib.ModularForm.gamma0PsiNew`. -/
theorem gamma0PsiNew_def (N : ℕ) : gamma0PsiNew N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors,
      let r := N.factorization p
      if r = 1 then p - 1 else if r = 2 then p ^ 2 - p - 1
      else (p ^ 2 - 1) * (p - 1) * p ^ (r - 3) := rfl

@[simp, grind =] theorem gamma0PsiNew_zero : gamma0PsiNew 0 = 0 := rfl

@[simp, grind =] theorem gamma0PsiNew_one : gamma0PsiNew 1 = 1 := by simp [gamma0PsiNew]

/-- Prime-power evaluation of `PaperLib.ModularForm.gamma0PsiNew`. -/
@[simp] theorem gamma0PsiNew_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0PsiNew (p ^ r) = if r = 1 then p - 1 else if r = 2 then p ^ 2 - p - 1
      else (p ^ 2 - 1) * (p - 1) * p ^ (r - 3) :=
  primeFactors_prod_prime_pow (fun q s ↦ if s = 1 then q - 1 else if s = 2 then q ^ 2 - q - 1
    else (q ^ 2 - 1) * (q - 1) * q ^ (s - 3)) hp hr

/-- Multiplicativity of `PaperLib.ModularForm.gamma0PsiNew` on coprime levels. -/
theorem gamma0PsiNew_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0PsiNew (a * b) = gamma0PsiNew a * gamma0PsiNew b :=
  primeFactors_prod_mul_of_coprime (fun q s ↦ if s = 1 then q - 1 else if s = 2 then q ^ 2 - q - 1
    else (q ^ 2 - 1) * (q - 1) * q ^ (s - 3)) hab

/-- Computable newspace cusp function $\nu'_\infty(N) = (\mu * \mu * \nu_\infty)(N)$. -/
@[expose] def gamma0CuspNew (N : ℕ) : ℕ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors,
    let r := N.factorization p
    if r % 2 = 1 then 0 else if r = 2 then p - 2 else (p - 1) ^ 2 * p ^ (r / 2 - 2)

/-- Defining formula for `PaperLib.ModularForm.gamma0CuspNew`. -/
theorem gamma0CuspNew_def (N : ℕ) : gamma0CuspNew N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors,
      let r := N.factorization p
      if r % 2 = 1 then 0 else if r = 2 then p - 2 else (p - 1) ^ 2 * p ^ (r / 2 - 2) := rfl

@[simp, grind =] theorem gamma0CuspNew_zero : gamma0CuspNew 0 = 0 := rfl

@[simp, grind =] theorem gamma0CuspNew_one : gamma0CuspNew 1 = 1 := by simp [gamma0CuspNew]

/-- Prime-power evaluation of `PaperLib.ModularForm.gamma0CuspNew`. -/
@[simp] theorem gamma0CuspNew_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0CuspNew (p ^ r) =
      if r % 2 = 1 then 0 else if r = 2 then p - 2 else (p - 1) ^ 2 * p ^ (r / 2 - 2) :=
  primeFactors_prod_prime_pow
    (fun q s ↦ if s % 2 = 1 then 0 else if s = 2 then q - 2 else (q - 1) ^ 2 * q ^ (s / 2 - 2))
    hp hr

/-- Multiplicativity of `PaperLib.ModularForm.gamma0CuspNew` on coprime levels. -/
theorem gamma0CuspNew_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0CuspNew (a * b) = gamma0CuspNew a * gamma0CuspNew b :=
  primeFactors_prod_mul_of_coprime
    (fun q s ↦ if s % 2 = 1 then 0 else if s = 2 then q - 2 else (q - 1) ^ 2 * q ^ (s / 2 - 2)) hab

/-- Computable newspace order-$2$ elliptic function $\nu'_2(N) = (\mu * \mu * \nu_2)(N)$. -/
@[expose] def gamma0Elliptic2New (N : ℕ) : ℤ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors,
    let r := N.factorization p
    if p = 2 then (if r = 1 ∨ r = 2 then -1 else if r = 3 then 1 else 0)
    else if p % 4 = 1 then (if r = 2 then -1 else 0)
    else (if r = 1 then -2 else if r = 2 then 1 else 0)

/-- Defining formula for `PaperLib.ModularForm.gamma0Elliptic2New`. -/
theorem gamma0Elliptic2New_def (N : ℕ) : gamma0Elliptic2New N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors,
      let r := N.factorization p
      if p = 2 then (if r = 1 ∨ r = 2 then -1 else if r = 3 then 1 else 0)
      else if p % 4 = 1 then (if r = 2 then -1 else 0)
      else (if r = 1 then -2 else if r = 2 then 1 else 0) := rfl

@[simp, grind =] theorem gamma0Elliptic2New_zero : gamma0Elliptic2New 0 = 0 := rfl

@[simp, grind =] theorem gamma0Elliptic2New_one : gamma0Elliptic2New 1 = 1 := by
  simp [gamma0Elliptic2New]

/-- Prime-power evaluation of `PaperLib.ModularForm.gamma0Elliptic2New`. -/
@[simp] theorem gamma0Elliptic2New_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0Elliptic2New (p ^ r) =
      if p = 2 then (if r = 1 ∨ r = 2 then -1 else if r = 3 then 1 else 0)
      else if p % 4 = 1 then (if r = 2 then -1 else 0)
      else (if r = 1 then -2 else if r = 2 then 1 else 0) :=
  primeFactors_prod_prime_pow
    (fun q s ↦ if q = 2 then (if s = 1 ∨ s = 2 then (-1 : ℤ) else if s = 3 then 1 else 0)
      else if q % 4 = 1 then (if s = 2 then -1 else 0)
      else (if s = 1 then -2 else if s = 2 then 1 else 0)) hp hr

/-- Multiplicativity of `PaperLib.ModularForm.gamma0Elliptic2New` on coprime levels. -/
theorem gamma0Elliptic2New_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0Elliptic2New (a * b) = gamma0Elliptic2New a * gamma0Elliptic2New b :=
  primeFactors_prod_mul_of_coprime
    (fun q s ↦ if q = 2 then (if s = 1 ∨ s = 2 then (-1 : ℤ) else if s = 3 then 1 else 0)
      else if q % 4 = 1 then (if s = 2 then -1 else 0)
      else (if s = 1 then -2 else if s = 2 then 1 else 0)) hab

/-- Computable newspace order-$3$ elliptic function $\nu'_3(N) = (\mu * \mu * \nu_3)(N)$. -/
@[expose] def gamma0Elliptic3New (N : ℕ) : ℤ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors,
    let r := N.factorization p
    if p = 3 then (if r = 1 ∨ r = 2 then -1 else if r = 3 then 1 else 0)
    else if p % 3 = 1 then (if r = 2 then -1 else 0)
    else (if r = 1 then -2 else if r = 2 then 1 else 0)

/-- Defining formula for `PaperLib.ModularForm.gamma0Elliptic3New`. -/
theorem gamma0Elliptic3New_def (N : ℕ) : gamma0Elliptic3New N =
    if N = 0 then 0 else ∏ p ∈ N.primeFactors,
      let r := N.factorization p
      if p = 3 then (if r = 1 ∨ r = 2 then -1 else if r = 3 then 1 else 0)
      else if p % 3 = 1 then (if r = 2 then -1 else 0)
      else (if r = 1 then -2 else if r = 2 then 1 else 0) := rfl

@[simp, grind =] theorem gamma0Elliptic3New_zero : gamma0Elliptic3New 0 = 0 := rfl

@[simp, grind =] theorem gamma0Elliptic3New_one : gamma0Elliptic3New 1 = 1 := by
  simp [gamma0Elliptic3New]

/-- Prime-power evaluation of `PaperLib.ModularForm.gamma0Elliptic3New`. -/
@[simp] theorem gamma0Elliptic3New_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0Elliptic3New (p ^ r) =
      if p = 3 then (if r = 1 ∨ r = 2 then -1 else if r = 3 then 1 else 0)
      else if p % 3 = 1 then (if r = 2 then -1 else 0)
      else (if r = 1 then -2 else if r = 2 then 1 else 0) :=
  primeFactors_prod_prime_pow
    (fun q s ↦ if q = 3 then (if s = 1 ∨ s = 2 then (-1 : ℤ) else if s = 3 then 1 else 0)
      else if q % 3 = 1 then (if s = 2 then -1 else 0)
      else (if s = 1 then -2 else if s = 2 then 1 else 0)) hp hr

/-- Multiplicativity of `PaperLib.ModularForm.gamma0Elliptic3New` on coprime levels. -/
theorem gamma0Elliptic3New_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    gamma0Elliptic3New (a * b) = gamma0Elliptic3New a * gamma0Elliptic3New b :=
  primeFactors_prod_mul_of_coprime
    (fun q s ↦ if q = 3 then (if s = 1 ∨ s = 2 then (-1 : ℤ) else if s = 3 then 1 else 0)
      else if q % 3 = 1 then (if s = 2 then -1 else 0)
      else (if s = 1 then -2 else if s = 2 then 1 else 0)) hab

/-- Computable rational Martin dimension expression for $S_{2k}^{\mathrm{new}}(\Gamma_0(N))$. -/
@[expose] def martinNewCuspDimRat (N k : ℕ) : ℚ :=
  ((2 * (k : ℚ) - 1) / 12) * (gamma0PsiNew N : ℚ) - (1 / 2 : ℚ) * (gamma0CuspNew N : ℚ) +
    cuspDimCoeff2 k * (gamma0Elliptic2New N : ℚ) +
    cuspDimCoeff3 k * (gamma0Elliptic3New N : ℚ) +
    (if k = 1 then (ArithmeticFunction.moebius N : ℚ) else 0)

/-- Defining formula for `PaperLib.ModularForm.martinNewCuspDimRat`. -/
theorem martinNewCuspDimRat_def (N k : ℕ) : martinNewCuspDimRat N k =
    ((2 * (k : ℚ) - 1) / 12) * (gamma0PsiNew N : ℚ) - (1 / 2 : ℚ) * (gamma0CuspNew N : ℚ) +
      cuspDimCoeff2 k * (gamma0Elliptic2New N : ℚ) +
      cuspDimCoeff3 k * (gamma0Elliptic3New N : ℚ) +
      (if k = 1 then (ArithmeticFunction.moebius N : ℚ) else 0) := rfl

private abbrev moebiusSq : ArithmeticFunction ℤ :=
  ArithmeticFunction.moebius * ArithmeticFunction.moebius

private lemma moebiusSq_isMultiplicative : moebiusSq.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.mul ArithmeticFunction.isMultiplicative_moebius

private lemma moebiusSq_apply_prime_pow {p k : ℕ} (hp : p.Prime) :
    moebiusSq (p ^ k) = if k = 0 then 1 else if k = 1 then -2 else if k = 2 then 1 else 0 := by
  rw [moebiusSq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦ μ x * μ y, Nat.sum_divisors_prime_pow hp]
  have hdiv : ∀ i ∈ Finset.range (k + 1), p ^ k / p ^ i = p ^ (k - i) := fun i hi ↦
    Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hdiv i hi]]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
  · simp
  · rw [show Finset.range 2 = {0, 1} by decide]; simp [ArithmeticFunction.moebius_apply_prime hp]
  · rw [show Finset.range 3 = {0, 1, 2} by decide]
    simp [ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime_pow hp (by decide : (2 : ℕ) ≠ 0)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases (show 2 ≤ i ∨ 2 ≤ k - i by omega) with h2 | h2
    · rw [ArithmeticFunction.moebius_apply_prime_pow (k := i) hp (by omega),
        ite_eq_right (by omega), zero_mul]
    · rw [ArithmeticFunction.moebius_apply_prime_pow (k := k - i) hp (by omega),
        ite_eq_right (by omega), mul_zero]

private lemma moebiusSq_mul_apply_prime_pow (f : ArithmeticFunction ℤ) {p r : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) : (moebiusSq * f) (p ^ r) =
      f (p ^ r) - 2 * f (p ^ (r - 1)) + if 2 ≤ r then f (p ^ (r - 2)) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y ↦ moebiusSq x * f y,
    Nat.sum_divisors_prime_pow hp]
  have hdiv : ∀ i ∈ Finset.range (r + 1), p ^ r / p ^ i = p ^ (r - i) := fun i hi ↦
    Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hdiv i hi, moebiusSq_apply_prime_pow hp]]
  rcases eq_or_ne r 1 with rfl | hr1
  · rw [show Finset.range 2 = {0, 1} by decide]; simp; ring
  · have hr2 : 2 ≤ r := by omega
    rw [ite_eq_left hr2,
      ← Finset.sum_subset (Finset.range_mono (by omega : 3 ≤ r + 1)) fun i _ hi3 ↦ by
        have : 3 ≤ i := by simpa using hi3
        simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega],
      show Finset.range 3 = {0, 1, 2} by decide]
    simp; ring

private lemma eq_moebiusSq_mul_of_prime_pow (f g : ℕ → ℤ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hfmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b)
    (hg0 : g 0 = 0) (hg1 : g 1 = 1) (hgmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b)
    (hpp : ∀ {p r : ℕ}, p.Prime → 1 ≤ r →
      g (p ^ r) = f (p ^ r) - 2 * f (p ^ (r - 1)) + if 2 ≤ r then f (p ^ (r - 2)) else 0)
    (N : ℕ) : g N = ∑ M ∈ N.divisors, moebiusSq (N / M) * f M := by
  let afF : ArithmeticFunction ℤ := ⟨f, hf0⟩; let afG : ArithmeticFunction ℤ := ⟨g, hg0⟩
  have hF : afF.IsMultiplicative := ⟨hf1, fun hab ↦ hfmul hab⟩
  have hG : afG.IsMultiplicative := ⟨hg1, fun hab ↦ hgmul hab⟩
  have hEq : afG = moebiusSq * afF := by
    ext n; induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => exact hg1.trans (moebiusSq_isMultiplicative.mul hF).map_one.symm
    | prime_pow p r hp hr => rw [moebiusSq_mul_apply_prime_pow afF hp hr]; exact hpp hp hr
    | coprime a b _ _ hab iha ihb =>
      rw [hG.map_mul_of_coprime hab, (moebiusSq_isMultiplicative.mul hF).map_mul_of_coprime hab,
        iha, ihb]
  have hN := congrArg (fun h : ArithmeticFunction ℤ ↦ h N) hEq
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun x y ↦ moebiusSq x * afF y]
    at hN
  exact hN

private lemma gamma0PsiNew_eq_sum_moebiusSq (N : ℕ) :
    (gamma0PsiNew N : ℤ) = ∑ M ∈ N.divisors, moebiusSq (N / M) * (gamma0Psi M : ℤ) := by
  refine eq_moebiusSq_mul_of_prime_pow (fun n ↦ (gamma0Psi n : ℤ)) (fun n ↦ (gamma0PsiNew n : ℤ))
    (by simp) (by simp) (fun hab ↦ by exact_mod_cast gamma0Psi_mul_of_coprime hab)
    (by simp) (by simp) (fun hab ↦ by exact_mod_cast gamma0PsiNew_mul_of_coprime hab)
    (fun {p r} hp hr ↦ ?_) N
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp_psi : gamma0Psi p = p + 1 := by simpa using gamma0Psi_prime_pow hp (le_refl 1)
  rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | hr3
  · rw [gamma0PsiNew_prime_pow hp (le_refl 1), gamma0Psi_prime_pow hp (le_refl 1)]; simp; omega
  · have hp_sq : p + 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
    rw [gamma0PsiNew_prime_pow hp (by decide), gamma0Psi_prime_pow hp (by decide)]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, pow_one, pow_zero, gamma0Psi_one,
      hp_psi, Nat.sub_sub, Nat.cast_sub hp_sq]
    push_cast; ring
  · obtain ⟨u, rfl⟩ : ∃ u, r = u + 3 := ⟨r - 3, by omega⟩
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    rw [gamma0PsiNew_prime_pow hp (by omega), gamma0Psi_prime_pow hp (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      gamma0Psi_prime_pow hp (by omega), gamma0Psi_prime_pow hp (by omega)]
    simp only [Nat.add_sub_cancel, show u + 3 - 1 = u + 2 by omega,
      show u + 3 - 2 = u + 1 by omega, show u + 2 - 1 = u + 1 by omega,
      show u + 1 - 1 = u by omega]
    push_cast [Nat.cast_sub hp1, Nat.cast_sub hp2, pow_add]; ring

private lemma gamma0CuspNew_eq_sum_moebiusSq (N : ℕ) :
    (gamma0CuspNew N : ℤ) = ∑ M ∈ N.divisors, moebiusSq (N / M) * (gamma0CuspCount M : ℤ) := by
  refine eq_moebiusSq_mul_of_prime_pow (fun n ↦ (gamma0CuspCount n : ℤ))
    (fun n ↦ (gamma0CuspNew n : ℤ))
    (by simp) (by simp) (fun hab ↦ by exact_mod_cast gamma0CuspCount_mul_of_coprime hab)
    (by simp) (by simp) (fun hab ↦ by exact_mod_cast gamma0CuspNew_mul_of_coprime hab)
    (fun {p r} hp hr ↦ ?_) N
  rw [gamma0CuspNew_prime_pow hp hr, gamma0CuspCount_prime_pow hp hr]
  have hp2 := hp.two_le
  have hp_cusp : gamma0CuspCount p = 2 := by simpa using gamma0CuspCount_prime_pow hp (le_refl 1)
  rcases (show r = 1 ∨ r = 2 ∨ (3 ≤ r ∧ r % 2 = 1) ∨ (4 ≤ r ∧ r % 2 = 0) by omega) with
    rfl | rfl | ⟨hr3, hodd⟩ | ⟨hr4, heven⟩
  · simp
  · simp [hp_cusp, Nat.cast_sub hp2]; ring
  · rw [ite_eq_left hodd, ite_eq_left hodd, ite_eq_left (by omega),
      gamma0CuspCount_prime_pow hp (by omega), gamma0CuspCount_prime_pow hp (by omega),
      ite_eq_right (show (r - 1) % 2 ≠ 1 by omega), ite_eq_left (show (r - 2) % 2 = 1 by omega),
      show (r - 1) / 2 = ((r - 1) / 2 - 1) + 1 by omega,
      show (r - 2 - 1) / 2 = (r - 1) / 2 - 1 by omega, pow_succ]; push_cast; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), gamma0CuspCount_prime_pow hp (by omega),
      gamma0CuspCount_prime_pow hp (by omega), ite_eq_left (show (r - 1) % 2 = 1 by omega),
      ite_eq_right (show (r - 2) % 2 ≠ 1 by omega),
      show r / 2 - 1 = (r / 2 - 2) + 1 by omega, show (r - 1 - 1) / 2 = (r / 2 - 2) + 1 by omega,
      show (r - 2) / 2 - 1 = r / 2 - 2 by omega, pow_succ]
    push_cast [Nat.cast_sub hp.one_lt.le]; ring

private lemma ellipticNew_prime_pow_step (q₀ m p r : ℕ) (hr : 1 ≤ r) :
    (if p = q₀ then (if r = 1 ∨ r = 2 then (-1 : ℤ) else if r = 3 then 1 else 0)
     else if p % m = 1 then (if r = 2 then -1 else 0)
     else (if r = 1 then -2 else if r = 2 then 1 else 0)) =
      (if p = q₀ then (if r = 1 then (1 : ℤ) else 0) else if p % m = 1 then 2 else 0) -
        2 * (if r - 1 = 0 then 1 else if p = q₀ then (if r - 1 = 1 then 1 else 0)
             else if p % m = 1 then 2 else 0) +
        if 2 ≤ r then (if r - 2 = 0 then 1 else if p = q₀ then (if r - 2 = 1 then 1 else 0)
           else if p % m = 1 then 2 else 0) else 0 := by
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | rfl | hr4
  · by_cases hpq : p = q₀ <;> by_cases hpm : p % m = 1 <;> simp [hpq, hpm]
  · by_cases hpq : p = q₀ <;> by_cases hpm : p % m = 1 <;> simp [hpq, hpm]
  · by_cases hpq : p = q₀ <;> by_cases hpm : p % m = 1 <;> simp [hpq, hpm]
  · have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    have h3 : r ≠ 3 := by omega
    have hr10 : r - 1 ≠ 0 := by omega
    have hr11 : r - 1 ≠ 1 := by omega
    have hr20 : r - 2 ≠ 0 := by omega
    have hr21 : r - 2 ≠ 1 := by omega
    by_cases hpq : p = q₀ <;> by_cases hpm : p % m = 1 <;>
      simp [hpq, hpm, h1, h2, h3, hr10, hr11, hr20, hr21, show 2 ≤ r by omega]

private lemma gamma0Elliptic2New_eq_sum_moebiusSq (N : ℕ) :
    gamma0Elliptic2New N =
      ∑ M ∈ N.divisors, moebiusSq (N / M) * (gamma0Elliptic2Count M : ℤ) := by
  refine eq_moebiusSq_mul_of_prime_pow (fun n ↦ (gamma0Elliptic2Count n : ℤ)) gamma0Elliptic2New
    (by simp) (by simp) (fun hab ↦ by exact_mod_cast gamma0Elliptic2Count_mul_of_coprime hab)
    (by simp) (by simp) gamma0Elliptic2New_mul_of_coprime (fun {p r} hp hr ↦ ?_) N
  have evalF : ∀ s : ℕ, (gamma0Elliptic2Count (p ^ s) : ℤ) =
      if s = 0 then 1 else if p = 2 then (if s = 1 then 1 else 0)
      else if p % 4 = 1 then 2 else 0 := fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs; · simp
    rw [ite_eq_right hs, gamma0Elliptic2Count_prime_pow hp (by omega)]; split_ifs <;> rfl
  rw [gamma0Elliptic2New_prime_pow hp hr, evalF r, evalF (r - 1), evalF (r - 2),
    ite_eq_right (show r ≠ 0 by omega)]
  exact ellipticNew_prime_pow_step 2 4 p r hr

private lemma gamma0Elliptic3New_eq_sum_moebiusSq (N : ℕ) :
    gamma0Elliptic3New N =
      ∑ M ∈ N.divisors, moebiusSq (N / M) * (gamma0Elliptic3Count M : ℤ) := by
  refine eq_moebiusSq_mul_of_prime_pow (fun n ↦ (gamma0Elliptic3Count n : ℤ)) gamma0Elliptic3New
    (by simp) (by simp) (fun hab ↦ by exact_mod_cast gamma0Elliptic3Count_mul_of_coprime hab)
    (by simp) (by simp) gamma0Elliptic3New_mul_of_coprime (fun {p r} hp hr ↦ ?_) N
  have evalF : ∀ s : ℕ, (gamma0Elliptic3Count (p ^ s) : ℤ) =
      if s = 0 then 1 else if p = 3 then (if s = 1 then 1 else 0)
      else if p % 3 = 1 then 2 else 0 := fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs; · simp
    rw [ite_eq_right hs, gamma0Elliptic3Count_prime_pow hp (by omega)]; split_ifs <;> rfl
  rw [gamma0Elliptic3New_prime_pow hp hr, evalF r, evalF (r - 1), evalF (r - 2),
    ite_eq_right (show r ≠ 0 by omega)]
  exact ellipticNew_prime_pow_step 3 3 p r hr

private lemma moebius_eq_sum_moebiusSq {N : ℕ} (hN : 1 ≤ N) :
    ArithmeticFunction.moebius N = ∑ M ∈ N.divisors, moebiusSq (N / M) := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  have hmul : (moebiusSq * (ζ : ArithmeticFunction ℤ)) N = ArithmeticFunction.moebius N := by
    rw [moebiusSq, mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, mul_one]
  rw [← hmul, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' fun x y ↦ moebiusSq x * (ζ : ArithmeticFunction ℤ) y]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hM0 : M ≠ 0 := ne_zero_of_dvd_ne_zero hN0 (Nat.dvd_of_mem_divisors hM)
  simp [ArithmeticFunction.zeta_apply_ne hM0]

/-- Möbius-square Dirichlet convolution identity expressing `martinNewCuspDimRat N k`
in terms of `shimuraCuspDimRat M k` across all divisors $M \mid N$ ($N \ge 1$). -/
theorem martinNewCuspDimRat_eq_sum_moebius_sq {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    martinNewCuspDimRat N k =
      ∑ M ∈ N.divisors,
        (((ArithmeticFunction.moebius * ArithmeticFunction.moebius : ArithmeticFunction ℤ)
            (N / M)) : ℚ) * shimuraCuspDimRat M k := by
  have hpsi : (gamma0PsiNew N : ℚ) =
      ∑ M ∈ N.divisors, (moebiusSq (N / M) : ℚ) * (gamma0Psi M : ℚ) := by
    exact_mod_cast gamma0PsiNew_eq_sum_moebiusSq N
  have hcusp : (gamma0CuspNew N : ℚ) =
      ∑ M ∈ N.divisors, (moebiusSq (N / M) : ℚ) * (gamma0CuspCount M : ℚ) := by
    exact_mod_cast gamma0CuspNew_eq_sum_moebiusSq N
  have hell2 : (gamma0Elliptic2New N : ℚ) =
      ∑ M ∈ N.divisors, (moebiusSq (N / M) : ℚ) * (gamma0Elliptic2Count M : ℚ) := by
    exact_mod_cast gamma0Elliptic2New_eq_sum_moebiusSq N
  have hell3 : (gamma0Elliptic3New N : ℚ) =
      ∑ M ∈ N.divisors, (moebiusSq (N / M) : ℚ) * (gamma0Elliptic3Count M : ℚ) := by
    exact_mod_cast gamma0Elliptic3New_eq_sum_moebiusSq N
  have hmob : (if k = 1 then (ArithmeticFunction.moebius N : ℚ) else 0) =
      ∑ M ∈ N.divisors, (moebiusSq (N / M) : ℚ) * (if k = 1 then 1 else 0) := by
    by_cases hk : k = 1
    · simp only [hk, ↓reduceIte, mul_one]; exact_mod_cast moebius_eq_sum_moebiusSq hN
    · simp [hk]
  rw [martinNewCuspDimRat_def, hpsi, hcusp, hell2, hell3, hmob]
  simp only [shimuraCuspDimRat_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

end NewSpaceArithmetic

/-! ### 3. Computable Atkin–Lehner trace formula and periodicity properties -/

section AtkinLehnerTraceFormula

/-- Rational Yamauchi–Skoruppa–Zagier trace expression for $\mathcal{W}_d$ on
$S_{2k}(\Gamma_0(N))$ ($N$ squarefree, $d \mid N$, $d > 1$, $k \ge 1$). -/
noncomputable def atkinLehnerCuspTraceRat (N d k : ℕ) : ℚ :=
  let m := N / d
  ((-1 : ℚ) ^ k / 2) *
    (if 2 ∣ m then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
     else TauCeti.hurwitzClassNumber (4 * d)) *
    (∏ p ∈ m.primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
  (if d = 2 then TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
    (∏ p ∈ m.primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ))) else 0) -
  (if d = 3 then TauCeti.hurwitzClassNumber 3 *
    ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
    (∏ p ∈ m.primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ))) else 0) + (if k = 1 then 1 else 0)

/-- Defining formula for `PaperLib.ModularForm.atkinLehnerCuspTraceRat`. -/
theorem atkinLehnerCuspTraceRat_def (N d k : ℕ) : atkinLehnerCuspTraceRat N d k =
    let m := N / d
    ((-1 : ℚ) ^ k / 2) *
      (if 2 ∣ m then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
       else TauCeti.hurwitzClassNumber (4 * d)) *
      (∏ p ∈ m.primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
    (if d = 2 then TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
      (∏ p ∈ m.primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ))) else 0) -
    (if d = 3 then TauCeti.hurwitzClassNumber 3 *
      ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
      (∏ p ∈ m.primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ))) else 0) +
    (if k = 1 then 1 else 0) := (rfl)

/-- Kernel-computable evaluator for `PaperLib.ModularForm.atkinLehnerCuspTraceRat`. -/
@[expose] def fastAtkinLehnerCuspTraceRat (N d k : ℕ) : ℚ :=
  let m := N / d
  ((-1 : ℚ) ^ k / 2) *
    (if 2 ∣ m then fastHurwitzClassNumber (4 * d) + 2 * fastHurwitzClassNumber d
     else fastHurwitzClassNumber (4 * d)) *
    (∏ p ∈ m.primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
  (if d = 2 then fastHurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
    (∏ p ∈ m.primeFactors, if p = 2 then (1 : ℚ) else if p % 4 = 1 then 2 else 0) else 0) -
  (if d = 3 then fastHurwitzClassNumber 3 *
    ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
    (∏ p ∈ m.primeFactors, if p = 3 then (1 : ℚ) else if p % 3 = 1 then 2 else 0) else 0) +
  (if k = 1 then 1 else 0)

/-- Defining formula for `PaperLib.ModularForm.fastAtkinLehnerCuspTraceRat`. -/
theorem fastAtkinLehnerCuspTraceRat_def (N d k : ℕ) : fastAtkinLehnerCuspTraceRat N d k =
    let m := N / d
    ((-1 : ℚ) ^ k / 2) *
      (if 2 ∣ m then fastHurwitzClassNumber (4 * d) + 2 * fastHurwitzClassNumber d
       else fastHurwitzClassNumber (4 * d)) *
      (∏ p ∈ m.primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
    (if d = 2 then fastHurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
      (∏ p ∈ m.primeFactors, if p = 2 then (1 : ℚ) else if p % 4 = 1 then 2 else 0) else 0) -
    (if d = 3 then fastHurwitzClassNumber 3 *
      ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
      (∏ p ∈ m.primeFactors, if p = 3 then (1 : ℚ) else if p % 3 = 1 then 2 else 0) else 0) +
    (if k = 1 then 1 else 0) := rfl

private lemma one_add_chi4_rat_of_prime {p : ℕ} (hp : p.Prime) :
    (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)) =
      if p = 2 then (1 : ℚ) else if p % 4 = 1 then 2 else 0 := by
  by_cases hp2 : p = 2
  · subst hp2; have h0 : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [h0]; norm_num
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    rw [ite_eq_right hp2]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, ite_eq_left h]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four h, ite_eq_right (by omega)]; norm_num

private lemma one_add_legendreSym_three_rat_of_prime {p : ℕ} (hp : p.Prime) :
    (1 + (legendreSym 3 (p : ℤ) : ℚ)) =
      if p = 3 then (1 : ℚ) else if p % 3 = 1 then 2 else 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_left,
    show (p : ℤ) % ((3 : ℕ) : ℤ) = ((p % 3 : ℕ) : ℤ) by omega]
  by_cases hp3 : p = 3
  · subst hp3; simp [jacobiSym.zero_left (by decide : 1 < 3)]
  · have hndvd : p % 3 ≠ 0 := fun h0 ↦ hp3 <|
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    rw [ite_eq_right hp3]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> rw [h]
    · simp [jacobiSym.one_left]; norm_num
    · have h2 : jacobiSym (2 : ℤ) 3 = -1 := by decide +kernel
      simp [h2]

/-- Equivalence between `atkinLehnerCuspTraceRat` and `fastAtkinLehnerCuspTraceRat`. -/
theorem atkinLehnerCuspTraceRat_eq_fast (N d k : ℕ) :
    atkinLehnerCuspTraceRat N d k = fastAtkinLehnerCuspTraceRat N d k := by
  rw [atkinLehnerCuspTraceRat_def, fastAtkinLehnerCuspTraceRat_def]; dsimp only
  simp only [hurwitzClassNumber_eq_fastHurwitzClassNumber]
  have h2 : (∏ p ∈ (N / d).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ))) =
      ∏ p ∈ (N / d).primeFactors, if p = 2 then (1 : ℚ) else if p % 4 = 1 then 2 else 0 :=
    Finset.prod_congr rfl fun p hp ↦ one_add_chi4_rat_of_prime (Nat.prime_of_mem_primeFactors hp)
  have h3 : (∏ p ∈ (N / d).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ))) =
      ∏ p ∈ (N / d).primeFactors, if p = 3 then (1 : ℚ) else if p % 3 = 1 then 2 else 0 :=
    Finset.prod_congr rfl fun p hp ↦
      one_add_legendreSym_three_rat_of_prime (Nat.prime_of_mem_primeFactors hp)
  rw [h2, h3]

/-- Periodicity of `cuspDimCoeff2` modulo $2$: $c_2(k + 2) = c_2(k)$. -/
@[simp] theorem cuspDimCoeff2_add_two (k : ℕ) : cuspDimCoeff2 (k + 2) = cuspDimCoeff2 k := by
  rw [cuspDimCoeff2_def, cuspDimCoeff2_def, show 2 * (k + 2) / 4 = 2 * k / 4 + 1 by omega]
  push_cast; ring

/-- Periodicity of `cuspDimCoeff3` modulo $3$: $c_3(k + 3) = c_3(k)$. -/
@[simp] theorem cuspDimCoeff3_add_three (k : ℕ) : cuspDimCoeff3 (k + 3) = cuspDimCoeff3 k := by
  rw [cuspDimCoeff3_def, cuspDimCoeff3_def, show 2 * (k + 3) / 3 = 2 * k / 3 + 2 by omega]
  push_cast; ring

/-- $12$-periodicity of `fastAtkinLehnerCuspTraceRat N d k` in $k$ for all $k \ge 2$. -/
theorem fastAtkinLehnerCuspTraceRat_add_twelve {N d k : ℕ} (hk : 2 ≤ k) :
    fastAtkinLehnerCuspTraceRat N d (k + 12) = fastAtkinLehnerCuspTraceRat N d k := by
  rw [fastAtkinLehnerCuspTraceRat_def, fastAtkinLehnerCuspTraceRat_def]
  have hp1 : (-1 : ℚ) ^ (k + 12) = (-1 : ℚ) ^ k := by rw [pow_add]; norm_num
  have hp2 : (-1 : ℚ) ^ ((k + 12 - 1) / 2) = (-1 : ℚ) ^ ((k - 1) / 2) := by
    rw [show (k + 12 - 1) / 2 = (k - 1) / 2 + 6 by omega, pow_add]; norm_num
  have hp3 : (-1 : ℚ) ^ ((k + 12 - 1) / 3) = (-1 : ℚ) ^ ((k - 1) / 3) := by
    rw [show (k + 12 - 1) / 3 = (k - 1) / 3 + 4 by omega, pow_add]; norm_num
  simp only [show k ≠ 1 by omega, show k + 12 ≠ 1 by omega, ↓reduceIte, hp1, hp2, hp3,
    show (k + 12) % 3 = k % 3 by omega]

/-- $12$-periodicity of `atkinLehnerCuspTraceRat N d k` in $k$ for all $k \ge 2$. -/
theorem atkinLehnerCuspTraceRat_add_twelve {N d k : ℕ} (hk : 2 ≤ k) :
    atkinLehnerCuspTraceRat N d (k + 12) = atkinLehnerCuspTraceRat N d k := by
  rw [atkinLehnerCuspTraceRat_eq_fast, atkinLehnerCuspTraceRat_eq_fast]
  exact fastAtkinLehnerCuspTraceRat_add_twelve hk

end AtkinLehnerTraceFormula

/-! ### 4. Base cases, vanishing, sharpness counterexamples, and Riemann–Hurwitz bridge -/

section StandardAxiomWitnesses

private lemma finrank_cuspForm_congr {G₁ G₂ : Subgroup (GL (Fin 2) ℝ)} [G₁.HasDetOne]
    [G₂.HasDetOne] {w₁ w₂ : ℤ} (hG : G₁ = G₂) (hw : w₁ = w₂) :
    Module.finrank ℂ (CuspForm G₁ w₁) = Module.finrank ℂ (CuspForm G₂ w₂) := by
  subst hG; subst hw; congr

/-- Verification under standard Lean axioms of Shimura's dimension formula at level $N = 1$ for
every even weight $2k \ge 2$ ($k \ge 1$), deduced from `CuspForm.dimension_level_one`. -/
theorem finrank_cuspForm_gamma0_one {k : ℕ} (hk : 1 ≤ k) :
    ((Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ))) : ℕ) : ℚ) = shimuraCuspDimRat 1 k := by
  have hgrp : (CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ) = 𝒮ℒ := by
    rw [CongruenceSubgroup.Gamma0_one_top, Subgroup.map_top]
  rw [finrank_cuspForm_congr hgrp (show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl),
    CuspForm.dimension_level_one (2 * k) (even_two_mul k), shimuraCuspDimRat_def,
    gamma0Psi_one, gamma0CuspCount_one, gamma0Elliptic2Count_one, gamma0Elliptic3Count_one,
    cuspDimCoeff2_def, cuspDimCoeff3_def]
  rcases eq_or_ne k 1 with rfl | hk1; · norm_num
  set q := k / 6; set r := k % 6
  have hkr : (k : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast (Nat.div_add_mod k 6).symm
  rw [ite_eq_right hk1]
  by_cases hr1 : r = 1
  · rw [ite_eq_left (by rw [Nat.ModEq]; omega), show 2 * k / 12 = q by omega,
      Nat.cast_sub (by omega : 1 ≤ q), show 2 * k / 4 = 3 * q by omega,
      show 2 * k / 3 = 4 * q by omega, hkr, hr1]; push_cast; ring
  · rw [ite_eq_right (by rw [Nat.ModEq]; omega), show 2 * k / 12 = q by omega,
      show 2 * k / 4 = 3 * q + 2 * r / 4 by omega,
      show 2 * k / 3 = 4 * q + 2 * r / 3 by omega, hkr]
    rcases (show r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with
      hr | hr | hr | hr | hr <;> (rw [hr]; push_cast; ring)

/-- Every cusp form of odd weight on $\Gamma_0(N)$ vanishes because $-I \in \Gamma_0(N)$. -/
theorem cuspForm_gamma0_eq_zero_of_odd {N : ℕ} {k : ℤ} (hk : Odd k)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    f = 0 :=
  CuspForm.toModularFormₗ_injective <|
    (ModularForm.eq_zero_of_neg_one_mem
      (Subgroup.mem_map.mpr ⟨-1, CongruenceSubgroup.neg_one_mem_Gamma0,
        (mapGL_neg (1 : SL(2, ℤ))).trans (by simp)⟩)
      hk f.toModularFormₗ).trans (map_zero _).symm

/-- **Sharpness of $k \ge 1$ in Shimura's cusp-form dimension formula**: at $(N, k) = (2, 0)$,
`shimuraCuspDimRat 2 0 = -1` whereas $\dim_{\mathbb{C}} S_0(\Gamma_0(2)) = 0$. -/
theorem shimuraCuspDimRat_zero_ne_finrank :
    shimuraCuspDimRat 2 0 ≠
      ((Module.finrank ℂ
          (CuspForm ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ))
            0) : ℕ) : ℚ) := by
  rw [CuspForm.finrank_eq_zero_of_weight_nonpos (le_refl 0), Nat.cast_zero, shimuraCuspDimRat_def,
    show gamma0Psi 2 = 3 by decide +kernel, show gamma0CuspCount 2 = 2 by decide +kernel,
    show gamma0Elliptic2Count 2 = 1 by decide +kernel,
    show gamma0Elliptic3Count 2 = 0 by decide +kernel, cuspDimCoeff2_def, cuspDimCoeff3_def]
  norm_num

/-- At $d = 1$, $\mathcal{W}_1 = \mathrm{id}$ has trace $\dim_{\mathbb{C}} S_k(\Gamma_0(N))$. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_one (N : ℕ) (h1 : 1 ∥ N) (k : ℤ) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
        (h1.normalizedAtkinLehnerOperatorCusp k) =
      (Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
        ℂ) := by
  let V := CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k
  have hid : h1.normalizedAtkinLehnerOperatorCusp k = (LinearMap.id : V →ₗ[ℂ] V) := by ext f z; simp
  rw [hid]
  by_cases hfin : Module.Finite ℂ V
  · exact LinearMap.trace_id ℂ V
  · classical
    have hno : ¬ ∃ s : Finset V, Nonempty (Module.Basis s ℂ V) :=
      fun ⟨_, ⟨b⟩⟩ ↦ hfin (Module.Finite.of_basis b)
    rw [Module.finrank_of_not_finite hfin, Nat.cast_zero, LinearMap.trace, dite_eq_right hno,
      LinearMap.zero_apply]

/-- **Sharpness of $d \neq 1$ in the Atkin–Lehner trace formula**: at $(N, d, k) = (1, 1, 6)$,
`atkinLehnerCuspTraceRat 1 1 6 = 1 / 4` whereas
$\mathrm{Tr}_{S_{12}(\Gamma_0(1))}(\mathcal{W}_1) = 1$. -/
theorem atkinLehnerCuspTraceRat_one_ne_trace :
    (atkinLehnerCuspTraceRat 1 1 6 : ℂ) ≠
      LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12)
        ((TauCeti.Nat.isExactDivisor_one (N := 1)).normalizedAtkinLehnerOperatorCusp 12) := by
  rw [atkinLehnerCuspTraceRat_eq_fast,
    show fastAtkinLehnerCuspTraceRat 1 1 6 = 1 / 4 by decide +kernel,
    trace_normalizedAtkinLehnerOperatorCusp_one]
  have hdim := finrank_cuspForm_gamma0_one (k := 6) (by decide)
  rw [finrank_cuspForm_congr rfl (show (2 * ((6 : ℕ) : ℤ)) = 12 by norm_num),
    show shimuraCuspDimRat 1 6 = 1 by decide +kernel] at hdim
  have hdimN : Module.finrank ℂ
      (CuspForm ((CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12) = 1 :=
    by exact_mod_cast hdim
  rw [hdimN]; norm_num

/-- **Sharpness of $k \ge 2$ for $12$-periodicity**: `atkinLehnerCuspTraceRat 2 2 1 ≠ ... 13`. -/
theorem atkinLehnerCuspTraceRat_not_periodic_at_one :
    atkinLehnerCuspTraceRat 2 2 1 ≠ atkinLehnerCuspTraceRat 2 2 13 := by
  rw [atkinLehnerCuspTraceRat_eq_fast, atkinLehnerCuspTraceRat_eq_fast]; decide +kernel

private lemma gamma0GenusRat_eq_def (N : ℕ) : gamma0GenusRat N =
    1 + (1 / 12 : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) + 1)) -
      (2 ^ N.primeFactors.card : ℚ) / 2 -
      (gamma0Elliptic2Count N : ℚ) / 4 - (gamma0Elliptic3Count N : ℚ) / 3 := rfl

private lemma atkinLehnerSplittingFactor_eq_def (N e : ℕ) : atkinLehnerSplittingFactor N e =
    ∏ p ∈ (N / e).primeFactors.erase 2, (1 + (jacobiSym (-(e : ℤ)) p : ℚ)) / 2 := rfl

private lemma atkinLehnerElliptic2Contrib_eq_def (N e : ℕ) : atkinLehnerElliptic2Contrib N e =
    atkinLehnerSplittingFactor N e *
      (if 2 ∣ N / e then (fastHurwitzClassNumber (4 * e) + 2 * fastHurwitzClassNumber e) /
        (2 ^ e.primeFactors.card : ℚ)
      else (if e = 3 then fastHurwitzClassNumber 12 - fastHurwitzClassNumber 3
        else fastHurwitzClassNumber (4 * e)) / (2 ^ (e.primeFactors.card - 1) : ℚ)) := rfl

private lemma shimuraCuspDimRat_weight_two_of_squarefree {N : ℕ} (hN : 1 ≤ N)
    (hsq : Squarefree N) : shimuraCuspDimRat N 1 = gamma0GenusRat N := by
  have hN0 : N ≠ 0 := by omega
  have hfac : ∀ p ∈ N.primeFactors, N.factorization p = 1 := fun p hp ↦ by
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN0
      (Nat.dvd_of_mem_primeFactors hp)
    have hle := (Nat.squarefree_iff_factorization_le_one hN0).mp hsq p; omega
  have hpsi : (gamma0Psi N : ℚ) = ∏ p ∈ N.primeFactors, ((p : ℚ) + 1) := by
    rw [gamma0Psi_def, ite_eq_right hN0, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac p hp]; simp
  have hcusp : (gamma0CuspCount N : ℚ) = 2 ^ N.primeFactors.card := by
    rw [gamma0CuspCount_def, ite_eq_right hN0, Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac p hp]; simp
  rw [shimuraCuspDimRat_def, gamma0GenusRat_eq_def, hpsi, hcusp, cuspDimCoeff2_def,
    cuspDimCoeff3_def]; norm_num; ring

private lemma jacobiSym_neg_three_eq_legendreSym {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    jacobiSym (-3) p = legendreSym 3 (p : ℤ) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [jacobiSym.legendreSym.to_jacobiSym, show (-3 : ℤ) = (-1 : ℤ) * (3 : ℕ) by norm_num,
    jacobiSym.mul_left, jacobiSym.at_neg_one hodd]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) h4]; ring

private lemma card_divisors_of_squarefree {N : ℕ} (hN : 1 ≤ N) (hsq : Squarefree N) :
    N.divisors.card = 2 ^ N.primeFactors.card := by
  have hN0 : N ≠ 0 := by omega
  rw [Nat.card_divisors hN0, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN0
    (Nat.dvd_of_mem_primeFactors hp)
  have hle := (Nat.squarefree_iff_factorization_le_one hN0).mp hsq p; omega

private def traceEllProd (q₀ m n : ℕ) : ℚ :=
  ∏ p ∈ n.primeFactors, if p = q₀ then (1 : ℚ) else if p % m = 1 then 2 else 0

/-- **Weight-two Riemann–Hurwitz bridge**: for every squarefree level $N \ge 1$ satisfying
`moonshineElliptic2Rat N = (moonshineElliptic2Count N : ℚ)`, averaging `shimuraCuspDimRat N 1` and
`atkinLehnerCuspTraceRat N d 1` across the $2^{\omega(N)}$ divisors $d \mid N$ reproduces
`moonshineGenusRat N`. -/
theorem sum_atkinLehnerCuspTraceRat_weight_two_eq_moonshineGenusRat {N : ℕ} (hN : 1 ≤ N)
    (hsq : Squarefree N) (hν2 : moonshineElliptic2Rat N = (moonshineElliptic2Count N : ℚ)) :
    ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
        (shimuraCuspDimRat N 1 + ∑ d ∈ N.divisors.erase 1, atkinLehnerCuspTraceRat N d 1) =
      moonshineGenusRat N := by
  have hN0 : N ≠ 0 := by omega
  have hRH := riemannHurwitz_gamma0_moonshine (by omega : 0 < N) hν2
  rw [shimuraCuspDimRat_weight_two_of_squarefree hN hsq,
    inv_mul_eq_iff_eq_mul₀ (by positivity : ((2 : ℚ) ^ N.primeFactors.card) ≠ 0)]
  have hcard : ((N.divisors.erase 1).card : ℚ) = (2 ^ N.primeFactors.card : ℚ) - 1 := by
    rw [Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd N, hN0⟩),
      card_divisors_of_squarefree hN hsq, Nat.cast_sub Nat.one_le_two_pow]; simp
  have hterm1 : ∀ d ∈ N.divisors.erase 1,
      ((-1 : ℚ) ^ 1 / 2) *
        (if 2 ∣ N / d then fastHurwitzClassNumber (4 * d) + 2 * fastHurwitzClassNumber d
         else fastHurwitzClassNumber (4 * d)) *
        (∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) =
      -((2 ^ N.primeFactors.card : ℚ) * atkinLehnerElliptic2Contrib N d / 4) -
        (if d = 3 ∧ ¬ 2 ∣ N / 3 then
          (1 / 2 : ℚ) * fastHurwitzClassNumber 3 *
            ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) else 0) := fun d hd ↦ by
    have hd_ne1 := Finset.ne_of_mem_erase hd
    have hd_dvd := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    have hd0 := ne_zero_of_dvd_ne_zero hN0 hd_dvd
    let m := N / d
    have hm0 : m ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd_dvd).mpr ⟨hN0, hd0⟩
    have hdm : d * m = N := Nat.mul_div_cancel' hd_dvd
    have hcop := Nat.coprime_of_squarefree_mul (hdm.symm ▸ hsq)
    have hcardN : N.primeFactors.card = d.primeFactors.card + m.primeFactors.card := by
      rw [← hdm, hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
    have hd_card : 1 ≤ d.primeFactors.card := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd_ne1
      exact Finset.one_le_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩⟩
    have hsplit : ∏ p ∈ m.primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) =
        (2 : ℚ) ^ (m.primeFactors.erase 2).card * atkinLehnerSplittingFactor N d := by
      rw [atkinLehnerSplittingFactor_eq_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by ring
    rw [hsplit, atkinLehnerElliptic2Contrib_eq_def]
    by_cases h2m : 2 ∣ m
    · have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm0⟩
      have hm_card : 1 ≤ m.primeFactors.card := Finset.one_le_card.mpr ⟨2, h2mem⟩
      have herase := Finset.card_erase_of_mem h2mem
      have hpowN : (2 : ℚ) ^ N.primeFactors.card =
          2 * (2 : ℚ) ^ (m.primeFactors.card - 1) * (2 : ℚ) ^ d.primeFactors.card := by
        rw [hcardN, show d.primeFactors.card + m.primeFactors.card =
          1 + (m.primeFactors.card - 1) + d.primeFactors.card by omega]; simp [pow_add]
      have hnot : ¬ (d = 3 ∧ ¬ 2 ∣ N / 3) := by rintro ⟨rfl, hn⟩; exact hn h2m
      simp only [m, h2m, hnot, ↓reduceIte, herase, hpowN, sub_zero]
      field_simp [show (2 : ℚ) ^ d.primeFactors.card ≠ 0 by positivity]; ring
    · have h2nmem : 2 ∉ m.primeFactors := fun h ↦ h2m (Nat.dvd_of_mem_primeFactors h)
      have herase := Finset.erase_eq_of_notMem h2nmem
      have hpowN : (2 : ℚ) ^ N.primeFactors.card =
          2 * (2 : ℚ) ^ m.primeFactors.card * (2 : ℚ) ^ (d.primeFactors.card - 1) := by
        rw [hcardN, show d.primeFactors.card + m.primeFactors.card =
          1 + m.primeFactors.card + (d.primeFactors.card - 1) by omega]; simp [pow_add]
      by_cases hd3 : d = 3
      · subst hd3
        have hjac : ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) =
            (2 : ℚ) ^ (N / 3).primeFactors.card * atkinLehnerSplittingFactor N 3 := by
          rw [atkinLehnerSplittingFactor_eq_def, herase, ← Finset.prod_const,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [← jacobiSym_neg_three_eq_legendreSym (Nat.prime_of_mem_primeFactors hp)
            (fun h ↦ h2nmem (h ▸ hp)), show -((3 : ℕ) : ℤ) = -3 by norm_num]; ring
        have h3pow : (2 : ℚ) ^ ((3 : ℕ).primeFactors.card - 1) = 1 := by
          rw [Nat.prime_three.primeFactors]; norm_num
        simp only [m, h2m, true_and, not_false_eq_true, ↓reduceIte, herase, hjac, hpowN, h3pow,
          show (4 * 3 : ℕ) = 12 by norm_num]; ring
      · have hdpow : (2 : ℚ) ^ (d.primeFactors.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [m, h2m, hd3, false_and, ↓reduceIte, herase, hpowN, sub_zero]
        field_simp [hdpow]; ring
  have hsum2 : (∑ d ∈ N.divisors.erase 1,
      if d = 2 then fastHurwitzClassNumber 4 * ((-1 : ℚ) ^ ((1 - 1) / 2)) *
        traceEllProd 2 4 (N / d) else 0) =
      if 2 ∣ N then (gamma0Elliptic2Count N : ℚ) / 2 else 0 := by
    by_cases h2N : 2 ∣ N
    · have h2mem : 2 ∈ N.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨h2N, hN0⟩⟩
      rw [Finset.sum_eq_single 2 (fun d _ hd2 ↦ ite_eq_right hd2) (fun h ↦ absurd h2mem h),
        ite_eq_left rfl, ite_eq_left h2N, show fastHurwitzClassNumber 4 = 1 / 2 by decide +kernel]
      have hdm : 2 * (N / 2) = N := Nat.mul_div_cancel' h2N
      have hn4 : ¬ 4 ∣ N / 2 := fun h4 ↦ (by norm_num : ¬ IsUnit (2 : ℕ))
        ((hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2N)) 2 (by simpa [sq] using h4))
      have he2 : (gamma0Elliptic2Count N : ℚ) = traceEllProd 2 4 (N / 2) := by
        conv_lhs => rw [← hdm, gamma0Elliptic2Count_mul_of_coprime
          (Nat.coprime_of_squarefree_mul (hdm.symm ▸ hsq))]
        rw [show gamma0Elliptic2Count 2 = 1 by decide +kernel, one_mul]
        have hd' : gamma0Elliptic2Count (N / 2) = if 4 ∣ N / 2 then 0 else
            ∏ p ∈ (N / 2).primeFactors, if p = 2 then 1 else if p % 4 = 1 then 2 else 0 := rfl
        rw [hd', ite_eq_right hn4, Nat.cast_prod, traceEllProd]
        exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> norm_num
      rw [he2]; norm_num; ring
    · rw [ite_eq_right h2N]
      exact Finset.sum_eq_zero fun d hd ↦ ite_eq_right fun (hd2 : d = 2) ↦
        h2N (hd2 ▸ Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))
  have hsum3 : (∑ d ∈ N.divisors.erase 1,
      ((if d = 3 ∧ ¬ 2 ∣ N / 3 then (1 / 2 : ℚ) * fastHurwitzClassNumber 3 *
          ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) else 0) +
       (if d = 3 then fastHurwitzClassNumber 3 *
          ((-1 : ℚ) ^ ((1 - 1) / 3) * (if 1 % 3 = 2 then 2 else 1)) *
          traceEllProd 3 3 (N / d) else 0))) =
      if 3 ∣ N then (gamma0Elliptic3Count N : ℚ) / 2 else 0 := by
    by_cases h3N : 3 ∣ N
    · have h3mem : 3 ∈ N.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨h3N, hN0⟩⟩
      rw [Finset.sum_eq_single 3 (fun d _ hd3 ↦ by simp [hd3]) (fun h ↦ absurd h3mem h),
        ite_eq_left h3N, ite_eq_left rfl, show fastHurwitzClassNumber 3 = 1 / 3 by decide +kernel]
      have hdm : 3 * (N / 3) = N := Nat.mul_div_cancel' h3N
      have hn9 : ¬ 9 ∣ N / 3 := fun h9 ↦ (by norm_num : ¬ IsUnit (3 : ℕ))
        ((hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h3N)) 3 (by simpa [sq] using h9))
      have he3 : (gamma0Elliptic3Count N : ℚ) = traceEllProd 3 3 (N / 3) := by
        conv_lhs => rw [← hdm, gamma0Elliptic3Count_mul_of_coprime
          (Nat.coprime_of_squarefree_mul (hdm.symm ▸ hsq))]
        rw [show gamma0Elliptic3Count 3 = 1 by decide +kernel, one_mul]
        have hd' : gamma0Elliptic3Count (N / 3) = if 9 ∣ N / 3 then 0 else
            ∏ p ∈ (N / 3).primeFactors, if p = 3 then 1 else if p % 3 = 1 then 2 else 0 := rfl
        rw [hd', ite_eq_right hn9, Nat.cast_prod, traceEllProd]
        exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> norm_num
      have hleg : ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) =
          traceEllProd 3 3 (N / 3) :=
        Finset.prod_congr rfl fun p hp ↦
          one_add_legendreSym_three_rat_of_prime (Nat.prime_of_mem_primeFactors hp)
      rw [he3, hleg]
      by_cases h2m : 2 ∣ N / 3
      · have hm0 : N / 3 ≠ 0 := (Nat.div_ne_zero_iff_of_dvd h3N).mpr ⟨hN0, by decide⟩
        have hprod0 : traceEllProd 3 3 (N / 3) = 0 :=
          Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm0⟩) (by decide)
        simp [h2m, hprod0]
      · simp only [true_and, h2m, not_false_eq_true, ↓reduceIte]; norm_num; ring
    · rw [ite_eq_right h3N]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd3 : d ≠ 3 := fun h ↦ h3N (h ▸ Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))
      simp [hd3]
  have hsum_eq : (∑ d ∈ N.divisors.erase 1, atkinLehnerCuspTraceRat N d 1) =
      -((2 ^ N.primeFactors.card : ℚ) *
          (∑ d ∈ N.divisors.erase 1, atkinLehnerElliptic2Contrib N d) / 4) -
        (if 2 ∣ N then (gamma0Elliptic2Count N : ℚ) / 2 else 0) -
        (if 3 ∣ N then (gamma0Elliptic3Count N : ℚ) / 2 else 0) +
        ((2 ^ N.primeFactors.card : ℚ) - 1) := by
    have hpt : ∀ d ∈ N.divisors.erase 1, atkinLehnerCuspTraceRat N d 1 =
        (-((2 ^ N.primeFactors.card : ℚ) * atkinLehnerElliptic2Contrib N d / 4) -
          (if d = 2 then fastHurwitzClassNumber 4 * ((-1 : ℚ) ^ ((1 - 1) / 2)) *
            traceEllProd 2 4 (N / d) else 0) -
          ((if d = 3 ∧ ¬ 2 ∣ N / 3 then (1 / 2 : ℚ) * fastHurwitzClassNumber 3 *
              ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) else 0) +
           (if d = 3 then fastHurwitzClassNumber 3 *
              ((-1 : ℚ) ^ ((1 - 1) / 3) * (if 1 % 3 = 2 then 2 else 1)) *
              traceEllProd 3 3 (N / d) else 0))) + 1 := fun d hd ↦ by
      rw [atkinLehnerCuspTraceRat_eq_fast, fastAtkinLehnerCuspTraceRat_def]; dsimp only
      rw [hterm1 d hd, ite_eq_left rfl, ← traceEllProd, ← traceEllProd]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hsum2, hsum3, Finset.sum_const, nsmul_one, hcard,
      Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hsum_eq]
  by_cases h2 : 2 ∣ N <;> by_cases h3 : 3 ∣ N <;>
    simp only [h2, h3, ↓reduceIte] at hRH ⊢ <;> linear_combination (1 / 2 : ℚ) * hRH

end StandardAxiomWitnesses

/-! ### 5. Shimura dimension formula and Yamauchi–Skoruppa–Zagier trace formula -/

section DimensionAndTraceFormulas

/-- **Shimura's Cusp-Form Dimension Formula** (Shimura 1971, Theorem 2.24; Diamond–Shurman 2005,
Theorem 3.5.1): for every level $N \ge 1$ (`[NeZero N]`) and integer $k \ge 1$, the complex
dimension of $S_{2k}(\Gamma_0(N))$ equals
$$\frac{2k - 1}{12}[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)] - \frac{1}{2}\nu_\infty(\Gamma_0(N))
  + \left(\left\lfloor\frac{2k}{4}\right\rfloor - \frac{2k - 1}{4}\right)\nu_2(\Gamma_0(N))
  + \left(\left\lfloor\frac{2k}{3}\right\rfloor - \frac{2k - 1}{3}\right)\nu_3(\Gamma_0(N))
  + \delta_{k, 1}.$$ -/
theorem finrank_cuspForm_gamma0 (N k : ℕ) [NeZero N] (hk : 1 ≤ k) :
    ((Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ))) : ℕ) : ℚ) =
      ((2 * (k : ℚ) - 1) / 12) * ((CongruenceSubgroup.Gamma0 N).index : ℚ) -
        (1 / 2 : ℚ) *
          (Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit : ℚ) +
        (((2 * k / 4 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 4) *
          (Nat.card {q : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 2} : ℚ) +
        (((2 * k / 3 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 3) *
          (Nat.card {q : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 3} : ℚ) +
        (if k = 1 then 1 else 0) :=
  finrank_cuspForm_gamma0_core N k hk

/-- Computable form of Shimura's dimension formula identifying
$\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))$ ($N \neq 0$, $k \ge 1$) with `shimuraCuspDimRat N k`. -/
theorem finrank_cuspForm_gamma0_eq_shimuraCuspDimRat (N k : ℕ) [NeZero N] (hk : 1 ≤ k) :
    ((Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ))) : ℕ) : ℚ) = shimuraCuspDimRat N k := by
  rw [finrank_cuspForm_gamma0 N k hk, shimuraCuspDimRat_def, gamma0Psi_eq_index N,
    gamma0CuspCount_eq_card_cuspOrbit N, gamma0Elliptic2Count_eq_card N,
    gamma0Elliptic3Count_eq_card N, cuspDimCoeff2_def, cuspDimCoeff3_def]

/-- **Yamauchi–Skoruppa–Zagier Atkin–Lehner Trace Formula** (Yamauchi 1973, Theorem 2;
Skoruppa–Zagier 1988, Theorem 2; Martin 2018, Equation (1.6)): for every squarefree level
$N \ge 1$ (`[NeZero N]`), exact divisor $d \parallel N$ with $d \neq 1$, and integer $k \ge 1$, the
trace of the normalized Atkin–Lehner involution $\mathcal{W}_d$ on $S_{2k}(\Gamma_0(N))$ is given
by the Hurwitz class number and quadratic character sum over primes dividing $N / d$. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_of_squarefree
    {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      (((((-1 : ℚ) ^ k / 2) *
          (if 2 ∣ N / d then
            TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
          else TauCeti.hurwitzClassNumber (4 * d)) *
          (∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) -
        (if d = 2 then
          TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
            (∏ p ∈ (N / d).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)))
        else 0) -
        (if d = 3 then
          TauCeti.hurwitzClassNumber 3 *
            ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
            (∏ p ∈ (N / d).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)))
        else 0) +
        (if k = 1 then 1 else 0)) : ℚ) : ℂ) :=
  trace_normalizedAtkinLehnerOperatorCusp_of_squarefree_core hsq hd hd1 hk

/-- Identification of $\mathrm{Tr}_{S_{2k}(\Gamma_0(N))}(\mathcal{W}_d)$ ($N$ squarefree,
$d \parallel N$, $d \neq 1$, $k \ge 1$) with `atkinLehnerCuspTraceRat N d k`. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_eq_atkinLehnerCuspTraceRat
    {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      (atkinLehnerCuspTraceRat N d k : ℂ) := by
  rw [trace_normalizedAtkinLehnerOperatorCusp_of_squarefree hsq hd hd1 hk,
    atkinLehnerCuspTraceRat_def]

/-- Kernel-computable trace formula identifying
$\mathrm{Tr}_{S_{2k}(\Gamma_0(N))}(\mathcal{W}_d)$ ($N$ squarefree, $d \parallel N$, $d \neq 1$,
$k \ge 1$) with `fastAtkinLehnerCuspTraceRat N d k`. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_eq_fast
    {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) =
      (fastAtkinLehnerCuspTraceRat N d k : ℂ) := by
  rw [trace_normalizedAtkinLehnerOperatorCusp_eq_atkinLehnerCuspTraceRat hsq hd hd1 hk,
    atkinLehnerCuspTraceRat_eq_fast]

/-- $12$-periodicity in $k$ ($k \ge 2$) of the Atkin–Lehner cusp-form trace
$\mathrm{Tr}_{S_{2k}(\Gamma_0(N))}(\mathcal{W}_d)$ for squarefree $N \ge 1$ and $d \parallel N$
($d \neq 1$). -/
theorem trace_normalizedAtkinLehnerOperatorCusp_add_twelve
    {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N) (hd1 : d ≠ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * ((k + 12 : ℕ) : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * ((k + 12 : ℕ) : ℤ))) =
      LinearMap.trace ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ)))
        (hd.normalizedAtkinLehnerOperatorCusp (2 * (k : ℤ))) := by
  rw [trace_normalizedAtkinLehnerOperatorCusp_eq_atkinLehnerCuspTraceRat hsq hd hd1 (by omega),
    trace_normalizedAtkinLehnerOperatorCusp_eq_atkinLehnerCuspTraceRat hsq hd hd1 (by omega),
    atkinLehnerCuspTraceRat_add_twelve hk]

end DimensionAndTraceFormulas

end PaperLib.ModularForm
