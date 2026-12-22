module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import Mathlib.Analysis.Complex.IsIntegral
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.Theorem
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Theorem

/-!
# Logarithmic Linear Independence and Gelfond–Schneider Corollaries

This module develops the two-logarithm linear independence criterion of Gelfond and Schneider on
the $\mathbb{Q}$-subspace `TauCeti.algebraicLogs` ($\mathcal{L} \subset \mathbb{C}$) of complex
logarithms of algebraic numbers, the multiplicative independence characterization for
$\mathbb{Q}$-linear independence of real logarithms of positive numbers, and classical
transcendence corollaries including Gelfond's constant $e^\pi$, Hilbert's constant $2^{\sqrt{2}}$,
quadratic irrational powers, real logarithmic quotients and base-$p$ logarithms of distinct primes,
and quotients of algebraic logarithms by $\pi$.

## Main declarations

- `TauCeti.transcendental_div_of_linearIndependent_algebraicLogs`,
  `TauCeti.linearIndependent_algebraic_pair_of_transcendental_div`,
  `TauCeti.tfae_linearIndependent_pair_algebraicLogs`: equivalence of $\mathbb{Q}$-linear
  independence, $\overline{\mathbb{Q}}$-linear independence (`integralClosure ℚ ℂ`), and
  transcendence of $\lambda_2 / \lambda_1$ over $\mathbb{Q}$ for logarithms
  $\lambda_1, \lambda_2 \in \mathcal{L}$ with $\lambda_1 \ne 0$.
- `TauCeti.linearIndependent_algebraic_pair_iff_rat`,
  `TauCeti.linearIndependent_algebraic_fin_two_iff_rat`: unconditional equivalence between linear
  independence over `integralClosure ℚ ℂ` and over `ℚ` for pairs in `TauCeti.algebraicLogs`.
- `Real.linearIndependent_rat_log_iff_prod_zpow`,
  `Real.linearIndependent_rat_log_of_prime`: multiplicative independence criterion for
  $\mathbb{Q}$-linear independence of real logarithms of positive families and specialization to
  injective families of prime numbers.
- `Complex.transcendental_rat_exp_mul_pi`, `Real.transcendental_rat_exp_mul_pi`,
  `Complex.transcendental_rat_exp_pi`, `Real.transcendental_rat_exp_pi`,
  `Real.irrational_exp_pi`: transcendence of $\exp(\beta \pi)$ and Gelfond's constant $e^\pi$,
  together with irrationality of $e^\pi$.
- `Real.transcendental_rat_natCast_rpow_sqrt`,
  `Real.transcendental_rat_two_rpow_sqrt_two`,
  `Real.transcendental_rat_sqrt_two_rpow_sqrt_two`: transcendence of $a^{\sqrt{d}}$ for integers
  $a \ge 2$ and nonsquare $d \in \mathbb{N}$, Hilbert's constant $2^{\sqrt{2}}$, and
  $\sqrt{2}^{\sqrt{2}}$.
- `Irrational.transcendental_rat_log_div_log`,
  `Real.exists_rat_or_transcendental_log_div_log`,
  `Real.log_div_log_mem_range_ratCast_iff`,
  `Real.transcendental_rat_log_prime_div_log_prime`,
  `Real.transcendental_rat_logb_prime`,
  `Real.transcendental_rat_log_three_div_log_two`: rational-or-transcendental dichotomy and
  multiplicative rationality criterion for $\log \beta / \log \alpha$, plus transcendence of
  $\log_p q = \log q / \log p$ for distinct primes $p \ne q$ and of $\log 3 / \log 2$.
- `Real.transcendental_rat_log_div_pi`,
  `TauCeti.linearIndependent_algebraic_pi_log`: transcendence of $\log \alpha / \pi$ over
  $\mathbb{Q}$ and linear independence of $(\pi, \log \alpha)$ over `integralClosure ℚ ℂ`.

## References

* Julia Slipantschuk, Oscar F. Bandtlow, Wolfram Just, *Non-periodic not everywhere dense
  trajectories in triangular billiards*, arXiv:2406.17734 (2024) (source licensed under CC BY
  4.0).
-/

public section

section Helpers

private lemma ofReal_log_mem_algebraicLogs_of_pos {x : ℝ} (hx0 : 0 < x) (hx : IsAlgebraic ℚ x) :
    (Real.log x : ℂ) ∈ TauCeti.algebraicLogs := by
  rw [TauCeti.mem_algebraicLogs, ← Complex.ofReal_exp, Real.exp_log hx0]
  exact hx.algebraMap

end Helpers

section TwoLogIndependence

namespace TauCeti

/-- If two logarithms $\lambda_1, \lambda_2 \in \mathcal{L}$ of algebraic numbers are linearly
independent over $\mathbb{Q}$, then their quotient $\lambda_2 / \lambda_1 \in \mathbb{C}$ is
transcendental over $\mathbb{Q}$. -/
theorem transcendental_div_of_linearIndependent_algebraicLogs {l₁ l₂ : ℂ}
    (hl₁ : l₁ ∈ algebraicLogs) (hl₂ : l₂ ∈ algebraicLogs)
    (hlin : LinearIndependent ℚ ![l₁, l₂]) :
    Transcendental ℚ (l₂ / l₁) := by
  have hl₁0 : l₁ ≠ 0 := by simpa using hlin.ne_zero (0 : Fin 2)
  have hirr : ∀ q : ℚ, l₂ / l₁ ≠ q := by
    intro q hq
    have hrel : ∑ i : Fin 2, (![-q, 1] i : ℚ) • (![l₁, l₂] i) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul,
        one_smul, Rat.smul_def]
      rw [(div_eq_iff hl₁0).mp hq]
      ring
    have h1 : (![-q, 1] : Fin 2 → ℚ) 1 = 0 := Fintype.linearIndependent_iff.mp hlin ![-q, 1] hrel 1
    exact one_ne_zero h1
  intro hβ
  have htrans := transcendental_exp_mul hl₁0 (mem_algebraicLogs.mp hl₁) hβ hirr
  rw [div_mul_cancel₀ l₂ hl₁0] at htrans
  exact htrans (mem_algebraicLogs.mp hl₂)

/-- If $\lambda_1 \in \mathbb{C}$ is nonzero and $\lambda_2 / \lambda_1 \in \mathbb{C}$ is
transcendental over $\mathbb{Q}$, then the pair $(\lambda_1, \lambda_2)$ is linearly independent
over the subfield `integralClosure ℚ ℂ` of complex algebraic numbers. -/
theorem linearIndependent_algebraic_pair_of_transcendental_div {l₁ l₂ : ℂ}
    (hl₁0 : l₁ ≠ 0) (htrans : Transcendental ℚ (l₂ / l₁)) :
    LinearIndependent (integralClosure ℚ ℂ) ![l₁, l₂] := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Subalgebra.smul_def, smul_eq_mul] at hc
  have hc1 : c 1 = 0 := by
    by_contra hc1_ne
    have hc1C : (c 1 : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hc1_ne
    have hdiv : l₂ / l₁ = -(c 0 : ℂ) * (c 1 : ℂ)⁻¹ := by
      rw [div_eq_iff hl₁0]
      apply mul_left_cancel₀ hc1C
      calc (c 1 : ℂ) * l₂
        _ = -(c 0 : ℂ) * l₁ := by linear_combination hc
        _ = -(c 0 : ℂ) * l₁ * ((c 1 : ℂ) * (c 1 : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ hc1C, mul_one]
        _ = (c 1 : ℂ) * (-(c 0 : ℂ) * (c 1 : ℂ)⁻¹ * l₁) := by ring
    exact htrans (hdiv ▸ ((c 0).property.isAlgebraic.neg.mul (c 1).property.isAlgebraic.inv))
  have hc0 : c 0 = 0 := by
    rw [hc1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hc
    exact Subtype.ext ((mul_eq_zero.mp hc).resolve_right hl₁0)
  exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩

/-- **Two-logarithm linear independence criterion of Gelfond–Schneider**: for two complex
logarithms $\lambda_1, \lambda_2 \in \mathcal{L}$ of algebraic numbers with $\lambda_1 \ne 0$, the
following are equivalent:
1. $(\lambda_1, \lambda_2)$ is linearly independent over $\mathbb{Q}$;
2. $(\lambda_1, \lambda_2)$ is linearly independent over `integralClosure ℚ ℂ`;
3. $\lambda_2 / \lambda_1$ is transcendental over $\mathbb{Q}$. -/
theorem tfae_linearIndependent_pair_algebraicLogs {l₁ l₂ : ℂ}
    (hl₁0 : l₁ ≠ 0) (hl₁ : l₁ ∈ algebraicLogs) (hl₂ : l₂ ∈ algebraicLogs) :
    List.TFAE
      [LinearIndependent ℚ ![l₁, l₂],
        LinearIndependent (integralClosure ℚ ℂ) ![l₁, l₂],
        Transcendental ℚ (l₂ / l₁)] := by
  tfae_have 1 → 3 := transcendental_div_of_linearIndependent_algebraicLogs hl₁ hl₂
  tfae_have 3 → 2 := linearIndependent_algebraic_pair_of_transcendental_div hl₁0
  tfae_have 2 → 1 := fun h ↦ h.restrict_scalars' ℚ
  tfae_finish

/-- Two logarithms $\lambda_1, \lambda_2 \in \mathcal{L}$ of algebraic numbers are linearly
independent over `integralClosure ℚ ℂ` if and only if they are linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_algebraic_pair_iff_rat {l₁ l₂ : ℂ}
    (hl₁ : l₁ ∈ algebraicLogs) (hl₂ : l₂ ∈ algebraicLogs) :
    LinearIndependent (integralClosure ℚ ℂ) ![l₁, l₂] ↔ LinearIndependent ℚ ![l₁, l₂] := by
  by_cases hl₁0 : l₁ = 0
  · subst hl₁0
    exact ⟨fun h ↦ False.elim (h.ne_zero (0 : Fin 2) rfl),
      fun h ↦ False.elim (h.ne_zero (0 : Fin 2) rfl)⟩
  · exact (tfae_linearIndependent_pair_algebraicLogs hl₁0 hl₁ hl₂).out 2 1

/-- An indexed pair $l : \mathrm{Fin}\,2 \to \mathbb{C}$ of logarithms in $\mathcal{L}$ is linearly
independent over `integralClosure ℚ ℂ` if and only if it is linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_algebraic_fin_two_iff_rat {l : Fin 2 → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) :
    LinearIndependent (integralClosure ℚ ℂ) l ↔ LinearIndependent ℚ l := by
  have heta : l = ![l 0, l 1] := by
    ext i
    fin_cases i <;> rfl
  rw [heta]
  exact linearIndependent_algebraic_pair_iff_rat (hl 0) (hl 1)

end TauCeti

namespace Real

/-- For any indexed family $(\alpha_i)_{i \in \iota}$ of positive real numbers, the family
$(\log \alpha_i)_{i \in \iota}$ is linearly independent over $\mathbb{Q}$ if and only if
$(\alpha_i)_{i \in \iota}$ is multiplicatively independent over $\mathbb{Z}$, i.e., every finitely
supported integer exponent family $m : \iota \to_0 \mathbb{Z}$ with
$\prod_{i \in m.\mathrm{support}} \alpha_i^{m_i} = 1$ vanishes identically. -/
theorem linearIndependent_rat_log_iff_prod_zpow {ι : Type*} {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    LinearIndependent ℚ (fun i ↦ Real.log (α i)) ↔
      ∀ m : ι →₀ ℤ, (∏ i ∈ m.support, α i ^ (m i)) = 1 → m = 0 := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff]
  refine forall_congr' fun m ↦ imp_congr_left ?_
  have hprod : Real.exp (Finsupp.linearCombination ℤ (fun i ↦ Real.log (α i)) m) =
      ∏ i ∈ m.support, α i ^ (m i) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, mul_comm, ← Real.rpow_def_of_pos (hα i), Real.rpow_intCast]
  rw [← Real.exp_eq_one_iff, hprod]

private lemma exists_dvd_of_prime_dvd_prod {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι)
    (f : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (hq.not_dvd_one (by simpa using hdvd))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul] at hdvd
    rcases hdvd with hfa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hrest
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private lemma false_of_prime_prod_pow_eq {ι : Type*} {p : ι → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {s : Finset ι} {c d : ι → ℕ}
    (hprod : ∏ i ∈ s, p i ^ c i = ∏ i ∈ s, p i ^ d i) {j : ι} (hj : j ∈ s)
    (hcj : c j ≠ 0) (hdj : d j = 0) :
    False := by
  have hdvd_lhs : p j ∣ ∏ i ∈ s, p i ^ c i :=
    dvd_trans (dvd_pow_self (p j) hcj) (Finset.dvd_prod_of_mem (fun i ↦ p i ^ c i) hj)
  rw [hprod] at hdvd_lhs
  obtain ⟨i, _, hdvd_pow⟩ := exists_dvd_of_prime_dvd_prod (hp j) s (fun i ↦ p i ^ d i) hdvd_lhs
  have hdi : d i ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hdvd_pow
    exact (hp j).not_dvd_one hdvd_pow
  have hij : j ≠ i := fun hji ↦ hdi (hji ▸ hdj)
  have hdvd_p : p j ∣ p i := (hp j).dvd_of_dvd_pow hdvd_pow
  exact hij (hinj ((Nat.prime_dvd_prime_iff_eq (hp j) (hp i)).mp hdvd_p))

/-- For any injective family $(p_i)_{i \in \iota}$ of prime numbers, the real logarithms
$(\log p_i)_{i \in \iota}$ are linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_rat_log_of_prime {ι : Type*} {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i ↦ Real.log (p i)) := by
  rw [linearIndependent_rat_log_iff_prod_zpow (fun i ↦ Nat.cast_pos.mpr (hp i).pos)]
  intro m hm
  let a : ι → ℕ := fun i ↦ (m i).toNat
  let b : ι → ℕ := fun i ↦ (-m i).toNat
  have hprodR : (∏ i ∈ m.support, (p i : ℝ) ^ b i) = ∏ i ∈ m.support, (p i : ℝ) ^ a i := by
    calc ∏ i ∈ m.support, (p i : ℝ) ^ b i
      _ = (∏ i ∈ m.support, (p i : ℝ) ^ (m i)) * ∏ i ∈ m.support, (p i : ℝ) ^ b i := by
        rw [hm, one_mul]
      _ = ∏ i ∈ m.support, ((p i : ℝ) ^ (m i) * (p i : ℝ) ^ b i) := Finset.prod_mul_distrib.symm
      _ = ∏ i ∈ m.support, (p i : ℝ) ^ a i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hp_ne : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
        have hab : m i + (b i : ℤ) = (a i : ℤ) := by
          simp only [a, b]
          omega
        rw [← zpow_natCast (p i : ℝ) (b i), ← zpow_add₀ hp_ne, hab, zpow_natCast]
  have hprod : ∏ i ∈ m.support, p i ^ b i = ∏ i ∈ m.support, p i ^ a i := by
    exact_mod_cast hprodR
  ext j
  simp only [FunLike.coe_zero, Pi.zero_apply]
  rcases lt_trichotomy (m j) 0 with hlt | heq | hgt
  · have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hlt.ne
    have hbj : b j ≠ 0 := by simp only [b]; omega
    have haj : a j = 0 := by simp only [a]; omega
    exact False.elim (false_of_prime_prod_pow_eq hp hinj hprod hj hbj haj)
  · exact heq
  · have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hgt.ne'
    have haj : a j ≠ 0 := by simp only [a]; omega
    have hbj : b j = 0 := by simp only [b]; omega
    exact False.elim (false_of_prime_prod_pow_eq hp hinj hprod.symm hj haj hbj)

end Real

end TwoLogIndependence

section ClassicalConstants

namespace Complex

/-- For every complex number $\beta \in \mathbb{C}$ algebraic over $\mathbb{Q}$ such that
$i \beta \notin \mathbb{Q}$, the complex exponential $\exp(\beta \pi)$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_exp_mul_pi {β : ℂ} (hβ : IsAlgebraic ℚ β)
    (hirr : ∀ q : ℚ, Complex.I * β ≠ q) :
    Transcendental ℚ (Complex.exp (β * Real.pi)) := by
  have hl_mem : -((Real.pi : ℂ) * Complex.I) ∈ TauCeti.algebraicLogs :=
    Submodule.neg_mem _ TauCeti.pi_mul_I_mem_algebraicLogs
  have hl0 : -((Real.pi : ℂ) * Complex.I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  have hmul : (Complex.I * β) * -((Real.pi : ℂ) * Complex.I) = β * Real.pi := by
    calc (Complex.I * β) * -((Real.pi : ℂ) * Complex.I)
      _ = -(Complex.I * Complex.I) * (β * Real.pi) := by ring
      _ = β * Real.pi := by rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [← hmul]
  exact TauCeti.transcendental_exp_mul hl0 (TauCeti.mem_algebraicLogs.mp hl_mem)
    ((Complex.isIntegral_I ℚ).isAlgebraic.mul hβ) hirr

/-- **Gelfond's constant in $\mathbb{C}$**: $\exp(\pi) \in \mathbb{C}$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_exp_pi : Transcendental ℚ (Complex.exp Real.pi) := by
  simpa using transcendental_rat_exp_mul_pi isAlgebraic_one fun q hq ↦ by
    have him := congr_arg Complex.im hq
    simp at him

end Complex

namespace Real

/-- For every nonzero real number $x \in \mathbb{R}$ algebraic over $\mathbb{Q}$, the real
exponential $\exp(x \pi)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_exp_mul_pi {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.exp (x * Real.pi)) := by
  rw [← transcendental_algebraMap_iff Complex.ofReal_injective]
  change Transcendental ℚ (Complex.ofReal (Real.exp (x * Real.pi)))
  rw [Complex.ofReal_exp, Complex.ofReal_mul]
  refine Complex.transcendental_rat_exp_mul_pi hx.algebraMap fun q hq ↦ hx0 ?_
  have him := congr_arg Complex.im hq
  simpa using him

/-- **Gelfond's constant**: $e^\pi = \exp(\pi) \in \mathbb{R}$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_exp_pi : Transcendental ℚ (Real.exp Real.pi) := by
  simpa using transcendental_rat_exp_mul_pi one_ne_zero isAlgebraic_one

/-- Gelfond's constant $e^\pi = \exp(\pi) \in \mathbb{R}$ is irrational. -/
theorem irrational_exp_pi : Irrational (Real.exp Real.pi) :=
  transcendental_rat_exp_pi.irrational

/-- For every natural number $a \ge 2$ and every nonsquare natural number $d$, the real power
$a^{\sqrt{d}} \in \mathbb{R}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_natCast_rpow_sqrt {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    Transcendental ℚ ((a : ℝ) ^ Real.sqrt d) := by
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt d) :=
    IsAlgebraic.of_pow two_pos (by
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]
      exact isAlgebraic_natCast d)
  have ha_pos : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_ne_one : (a : ℝ) ≠ 1 := by exact_mod_cast (by omega : a ≠ 1)
  exact TauCeti.transcendental_rpow (isAlgebraic_natCast a) hsqrt_alg ha_pos ha_ne_one
    (irrational_sqrt_natCast_iff.mpr hd)

/-- **Hilbert's constant**: $2^{\sqrt{2}} \in \mathbb{R}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_two_rpow_sqrt_two :
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) := by
  simpa using transcendental_rat_natCast_rpow_sqrt (le_rfl : 2 ≤ 2) Nat.prime_two.not_isSquare

/-- The real power $\sqrt{2}^{\sqrt{2}} \in \mathbb{R}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_sqrt_two_rpow_sqrt_two :
    Transcendental ℚ (Real.sqrt 2 ^ Real.sqrt 2) := by
  have hsqrt2_alg : IsAlgebraic ℚ (Real.sqrt 2) :=
    IsAlgebraic.of_pow two_pos (by
      rw [Real.sq_sqrt zero_le_two]
      exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  exact TauCeti.transcendental_rpow hsqrt2_alg hsqrt2_alg (Real.sqrt_pos.mpr zero_lt_two)
    irrational_sqrt_two.ne_one irrational_sqrt_two

/-- If $\alpha, \beta > 0$ are positive real numbers algebraic over $\mathbb{Q}$ with $\alpha \ne 1$
and $\log \beta / \log \alpha$ is irrational, then $\log \beta / \log \alpha$ is transcendental over
$\mathbb{Q}$. -/
theorem _root_.Irrational.transcendental_rat_log_div_log {α β : ℝ}
    (hirr : Irrational (Real.log β / Real.log α))
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hβ0 : 0 < β)
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    Transcendental ℚ (Real.log β / Real.log α) := by
  have hlogα : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα0 hα1
  have hl₁ : (Real.log α : ℂ) ∈ TauCeti.algebraicLogs := ofReal_log_mem_algebraicLogs_of_pos hα0 hα
  have hl₂ : (Real.log β : ℂ) ∈ TauCeti.algebraicLogs := ofReal_log_mem_algebraicLogs_of_pos hβ0 hβ
  have hlin : LinearIndependent ℚ ![(Real.log α : ℂ), (Real.log β : ℂ)] := by
    refine Fintype.linearIndependent_iff.mpr fun q hq ↦ ?_
    rw [Fin.sum_univ_two] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Rat.smul_def] at hq
    have hre : (q 0 : ℝ) * Real.log α + (q 1 : ℝ) * Real.log β = 0 := by
      simpa using congr_arg Complex.re hq
    have hq1 : q 1 = 0 := by
      by_contra hq1_ne
      have hq1R : (q 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq1_ne
      have hrat : Real.log β / Real.log α = ((-q 0 / q 1 : ℚ) : ℝ) := by
        push_cast
        rw [div_eq_div_iff hlogα hq1R]
        linear_combination hre
      exact hirr ⟨-q 0 / q 1, hrat.symm⟩
    have hq0 : q 0 = 0 := by
      rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hre
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hlogα)
    exact Fin.forall_fin_two.mpr ⟨hq0, hq1⟩
  have htransC := TauCeti.transcendental_div_of_linearIndependent_algebraicLogs hl₁ hl₂ hlin
  rw [← Complex.ofReal_div] at htransC
  exact (transcendental_algebraMap_iff Complex.ofReal_injective).mp htransC

/-- **Logarithmic quotient dichotomy**: for positive real numbers $\alpha, \beta > 0$ algebraic over
$\mathbb{Q}$ with $\alpha \ne 1$, the quotient $\log \beta / \log \alpha \in \mathbb{R}$ is either
rational or transcendental over $\mathbb{Q}$. -/
theorem exists_rat_or_transcendental_log_div_log {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hβ0 : 0 < β)
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    (∃ q : ℚ, Real.log β / Real.log α = q) ∨ Transcendental ℚ (Real.log β / Real.log α) := by
  by_cases hirr : Irrational (Real.log β / Real.log α)
  · exact Or.inr (hirr.transcendental_rat_log_div_log hα0 hα1 hβ0 hα hβ)
  · exact Or.inl (exists_rat_of_not_irrational hirr)

/-- For positive real numbers $\alpha, \beta > 0$ with $\alpha \ne 1$, the logarithmic quotient
$\log \beta / \log \alpha$ is rational if and only if there exist integers $m, n \in \mathbb{Z}$
with $n \ne 0$ such that $\beta^n = \alpha^m$. -/
theorem log_div_log_mem_range_ratCast_iff {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hβ0 : 0 < β) :
    (∃ q : ℚ, (q : ℝ) = Real.log β / Real.log α) ↔
      ∃ (m n : ℤ), n ≠ 0 ∧ β ^ n = α ^ m := by
  have hlogα : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα0 hα1
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.num, q.den, Nat.cast_ne_zero.mpr q.den_nz, ?_⟩
    have hdenR : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul : Real.log β * (q.den : ℝ) = Real.log α * (q.num : ℝ) := by
      rw [Rat.cast_def] at hq
      have h1 := (div_eq_div_iff hdenR hlogα).mp hq
      linear_combination -h1
    calc β ^ (q.den : ℤ)
      _ = Real.exp (Real.log β * ((q.den : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hβ0]
      _ = Real.exp (Real.log α * (q.num : ℝ)) := by
        rw [Int.cast_natCast, hmul]
      _ = α ^ q.num := by
        rw [← Real.rpow_def_of_pos hα0, Real.rpow_intCast]
  · rintro ⟨m, n, hn0, hpow⟩
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    have hlogs : (n : ℝ) * Real.log β = (m : ℝ) * Real.log α := by
      have h := congr_arg Real.log hpow
      simpa only [Real.log_zpow] using h
    refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
    push_cast
    rw [div_eq_div_iff hnR hlogα]
    linear_combination -hlogs

/-- For any two distinct prime numbers $p \ne q$, the real logarithmic quotient
$\log q / \log p \in \mathbb{R}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_log_prime_div_log_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Transcendental ℚ (Real.log q / Real.log p) := by
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne_one : (p : ℝ) ≠ 1 := Nat.cast_ne_one.mpr hp.ne_one
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlin : LinearIndependent ℚ (fun i : Fin 2 ↦ Real.log ((![p, q] i : ℕ) : ℝ)) := by
    refine linearIndependent_rat_log_of_prime (Fin.forall_fin_two.mpr ⟨hp, hq⟩) ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hpq hij)
    · exact False.elim (hpq hij.symm)
    · rfl
  have hirr : Irrational (Real.log q / Real.log p) := by
    rintro ⟨r, hr⟩
    have hlogp : Real.log p ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hp_pos hp_ne_one
    have hrel : ∑ i : Fin 2, (![-r, 1] i : ℚ) • Real.log ((![p, q] i : ℕ) : ℝ) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Rat.smul_def, Rat.cast_neg, Rat.cast_one, one_mul]
      rw [((eq_div_iff hlogp).mp hr).symm]
      ring
    have h1 : (![-r, 1] : Fin 2 → ℚ) 1 = 0 :=
      Fintype.linearIndependent_iff.mp hlin ![-r, 1] hrel 1
    exact one_ne_zero h1
  exact hirr.transcendental_rat_log_div_log hp_pos hp_ne_one hq_pos
    (isAlgebraic_natCast p) (isAlgebraic_natCast q)

/-- For any two distinct prime numbers $p \ne q$, the base-$p$ logarithm $\log_p q \in \mathbb{R}$
is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_logb_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Transcendental ℚ (Real.logb p q) := by
  rw [← Real.log_div_log]
  exact transcendental_rat_log_prime_div_log_prime hp hq hpq

/-- The real logarithmic quotient $\log 3 / \log 2$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_log_three_div_log_two :
    Transcendental ℚ (Real.log 3 / Real.log 2) := by
  simpa using transcendental_rat_log_prime_div_log_prime Nat.prime_two Nat.prime_three (by decide)

/-- For every positive real number $\alpha > 0$ algebraic over $\mathbb{Q}$ with $\alpha \ne 1$,
the real quotient $\log \alpha / \pi$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_log_div_pi {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Real.log α / Real.pi) := by
  have hlogα : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα0 hα1
  have hl₁ : (Real.pi : ℂ) * Complex.I ∈ TauCeti.algebraicLogs :=
    TauCeti.pi_mul_I_mem_algebraicLogs
  have hl₂ : (Real.log α : ℂ) ∈ TauCeti.algebraicLogs :=
    ofReal_log_mem_algebraicLogs_of_pos hα0 hα
  have hlin : LinearIndependent ℚ ![(Real.pi : ℂ) * Complex.I, (Real.log α : ℂ)] := by
    refine Fintype.linearIndependent_iff.mpr fun q hq ↦ ?_
    rw [Fin.sum_univ_two] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Rat.smul_def] at hq
    have him : (q 0 : ℝ) * Real.pi = 0 := by simpa using congr_arg Complex.im hq
    have hre : (q 1 : ℝ) * Real.log α = 0 := by simpa using congr_arg Complex.re hq
    have hq0 : q 0 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hq1 : q 1 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hlogα)
    exact Fin.forall_fin_two.mpr ⟨hq0, hq1⟩
  have htrans := TauCeti.transcendental_div_of_linearIndependent_algebraicLogs hl₁ hl₂ hlin
  intro halg
  have hpiI_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hdiv_eq : (Real.log α : ℂ) / ((Real.pi : ℂ) * Complex.I) =
      ((Real.log α / Real.pi : ℝ) : ℂ) * (-Complex.I) := by
    rw [div_eq_iff hpiI_ne, Complex.ofReal_div]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    symm
    calc (Real.log α : ℂ) / (Real.pi : ℂ) * (-Complex.I) * ((Real.pi : ℂ) * Complex.I)
      _ = ((Real.log α : ℂ) / (Real.pi : ℂ) * (Real.pi : ℂ)) *
          (-(Complex.I * Complex.I)) := by ring
      _ = (Real.log α : ℂ) := by
        rw [div_mul_cancel₀ _ hpiC, Complex.I_mul_I, neg_neg, mul_one]
  exact htrans (hdiv_eq ▸ (halg.algebraMap.mul (Complex.isIntegral_I ℚ).isAlgebraic.neg))

end Real

namespace TauCeti

/-- For every positive real number $\alpha > 0$ algebraic over $\mathbb{Q}$ with $\alpha \ne 1$,
the pair $(\pi, \log \alpha)$ in $\mathbb{C}$ is linearly independent over the subfield
`integralClosure ℚ ℂ` of complex algebraic numbers. -/
theorem linearIndependent_algebraic_pi_log {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hα : IsAlgebraic ℚ α) :
    LinearIndependent (integralClosure ℚ ℂ) ![(Real.pi : ℂ), (Real.log α : ℂ)] := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htrans : Transcendental ℚ ((Real.log α : ℂ) / (Real.pi : ℂ)) := by
    rw [← Complex.ofReal_div]
    exact (transcendental_algebraMap_iff Complex.ofReal_injective).mpr
      (Real.transcendental_rat_log_div_pi hα0 hα1 hα)
  exact linearIndependent_algebraic_pair_of_transcendental_div hpi0 htrans

end TauCeti

end ClassicalConstants
