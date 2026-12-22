module

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Basic
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import PaperLib.NumberTheory.Transcendental.ElementaryValues
import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.Analysis.SpecialFunctions.Exp.ExponentialPolynomial
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.NumberField.SiegelsLemma

/-!
# Lang's Six Exponentials Theorem

This module proves Lang's six exponentials theorem `Complex.sixExponentials`, asserting the six
exponentials property `Complex.SixExponentialsProperty` on $(\mathbb{C}, \exp)$ (independently
proved by Lang in 1966 and Ramachandra in 1968), together with algebraic base cases,
hypothesis-sharpness counterexamples, and classical transcendence and irrationality corollaries:

- **Proof of `Complex.sixExponentials`**: assuming for contradiction that all six exponentials
  $\exp(x_j y_k)$ are algebraic over $\mathbb{Q}$, we work in the number field
  $K = \mathbb{Q}(\{\exp(x_j y_k)\}) \subset \mathbb{C}$ of degree $d = [K : \mathbb{Q}]$,
  construct a nonzero auxiliary exponential sum $F(z) = \sum_{p} a_p \exp((\sum_j p_j x_j) z)$
  vanishing on $[0, M)^3$ via Siegel's lemma, prove via Vandermonde nonvanishing and Schwarz's
  lemma that $F$ cannot vanish on all of $\mathbb{N}^3$, and reach a contradiction at a minimal
  nonvanishing lattice box $[0, S]^3$ by comparing Schwarz's upper bound with Liouville's lower
  bound.
- **Algebraic base cases**: $(2 \times 3)$ transcendence when either factor is algebraic over
  $\mathbb{Q}$, derived directly from the algebraic two-exponentials theorem in
  `PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Basic`.
- **Hypothesis-sharpness counterexamples**: failure of the $(1 \times 3)$- and
  $(3 \times 1)$-exponentials properties, and explicit $(2 \times 3)$ matrices of algebraic
  exponentials when $\mathbb{Q}$-linear independence is dropped on either the row or the column
  tuple (even while preserving injectivity and nowhere-vanishing entries).
- **Consequences**: complex and real $(2 \times 3)$ and $(3 \times 2)$ formulations, rectangular
  $(r \times c)$-exponentials for all $r \ge 2, c \ge 3$ and $r \ge 3, c \ge 2$, impossibility of
  six simultaneous entries in `TauCeti.algebraicLogs`, irrational-multiple transcendence for three
  $\mathbb{Q}$-linearly independent logarithms of algebraic numbers, irrational real powers of
  algebraic and prime triples, and the classical transcendence and irrationality of at least one
  of $2^\beta, 3^\beta, 5^\beta$ for every irrational $\beta \in \mathbb{R}$.

## Main declarations

- `Complex.sixExponentials`: Lang's six exponentials theorem establishing
  `Complex.SixExponentialsProperty` (Lang 1966; Ramachandra 1968).
- `Complex.exists_transcendental_exp_mul_two_three_of_isAlgebraic_right`,
  `Complex.exists_transcendental_exp_mul_two_three_of_isAlgebraic_left`: algebraic base cases
  derived from the algebraic two-exponentials theorem.
- `Complex.not_hasMatrixExponentials_one_three`,
  `Complex.not_hasMatrixExponentials_three_one`,
  `Complex.exists_linearIndependent_right_all_algebraic_exp_mul_two_three`,
  `Complex.exists_linearIndependent_left_all_algebraic_exp_mul_two_three`: dimension- and
  hypothesis-sharpness counterexamples.
- `Complex.hasSixExponentials_expAddChar`,
  `Complex.exists_transcendental_exp_mul_two_three`,
  `Complex.exists_transcendental_exp_mul_three_two`,
  `Complex.exists_transcendental_exp_mul_of_card_two_three`,
  `Complex.exists_transcendental_exp_mul_of_card_three_two`,
  `Complex.hasMatrixExponentials_expAddChar_of_two_three`,
  `Complex.hasMatrixExponentials_expAddChar_of_three_two`,
  `Complex.not_forall_mem_algebraicLogs_two_three`,
  `Complex.exists_transcendental_cpow_of_linearIndependent_log`,
  `Real.exists_transcendental_exp_mul_two_three`,
  `Real.exists_transcendental_exp_mul_three_two`,
  `TauCeti.exists_transcendental_exp_mul_of_linearIndependent_algebraicLogs`,
  `Real.exists_transcendental_rpow_of_linearIndependent_log`,
  `Real.exists_transcendental_rpow_of_prod_zpow_ne_one`,
  `Real.exists_transcendental_prime_rpow`,
  `Real.exists_transcendental_prime_rpow_of_three_le`,
  `Real.exists_transcendental_two_three_five_rpow`,
  `Real.exists_irrational_two_three_five_rpow`,
  `Real.not_forall_mem_range_ratCast_two_three_five_rpow`: consequences of
  `Complex.sixExponentials`.
-/

section PrivateHelpers

private lemma linearIndependent_rat_ofReal {ι : Type*} {v : ι → ℝ}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (fun i ↦ (v i : ℂ)) :=
  hv.map' ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ)
    (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)

private lemma prime_two_three_five : ∀ k : Fin 3, (![2, 3, 5] k).Prime := by
  intro k
  fin_cases k
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five

private lemma injective_two_three_five : Function.Injective (![2, 3, 5] : Fin 3 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma linearIndependent_rat_log_two_three_five :
    LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ), (Real.log 5 : ℂ)] := by
  have hreal : LinearIndependent ℚ (fun k : Fin 3 ↦ Real.log ((![2, 3, 5] k : ℕ) : ℝ)) :=
    Real.linearIndependent_rat_log_of_prime prime_two_three_five injective_two_three_five
  have hC := linearIndependent_rat_ofReal hreal
  have heq : (fun k : Fin 3 ↦ (Real.log ((![2, 3, 5] k : ℕ) : ℝ) : ℂ)) =
      ![(Real.log 2 : ℂ), (Real.log 3 : ℂ), (Real.log 5 : ℂ)] := by
    ext k
    fin_cases k <;> simp
  rwa [heq] at hC

private lemma isAlgebraic_exp_natCast_mul_log {m n : ℕ} (hn : 0 < n) :
    IsAlgebraic ℚ (Complex.exp ((m : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
  rw [Complex.exp_natCast_mul, ← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr hn),
    Complex.ofReal_natCast]
  exact (isAlgebraic_natCast n).pow m

private lemma injective_sum_natCast_mul {n : ℕ} {v : Fin n → ℂ} (hv : LinearIndependent ℚ v) :
    Function.Injective (fun u : Fin n → ℕ ↦ ∑ k : Fin n, (u k : ℂ) * v k) := by
  intro u₁ u₂ h
  have hsum : ∑ k : Fin n, (((u₁ k : ℚ) - (u₂ k : ℚ)) • v k) = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hzero := Fintype.linearIndependent_iff.mp hv _ hsum
  ext k
  have hk : (u₁ k : ℚ) = (u₂ k : ℚ) := sub_eq_zero.mp (hzero k)
  exact_mod_cast hk

private lemma norm_sum_natCast_mul_le {n : ℕ} (v : Fin n → ℂ) {u : Fin n → ℕ} {B : ℕ}
    (hu : ∀ k, u k ≤ B) :
    ‖∑ k : Fin n, (u k : ℂ) * v k‖ ≤ (B : ℝ) * ∑ k : Fin n, ‖v k‖ := by
  calc ‖∑ k : Fin n, (u k : ℂ) * v k‖
      ≤ ∑ k : Fin n, ‖(u k : ℂ) * v k‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, (u k : ℝ) * ‖v k‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ k : Fin n, (B : ℝ) * ‖v k‖ :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hu k) (norm_nonneg _)
    _ = (B : ℝ) * ∑ k : Fin n, ‖v k‖ := (Finset.mul_sum _ _ _).symm

private lemma house_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Int.cast_one, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _))

private def sixExpMonomial {R : Type*} [CommSemiring R] (α : Fin 2 → Fin 3 → R)
    (p : Fin 2 → ℕ) (u : Fin 3 → ℕ) : R :=
  ∏ j : Fin 2, ∏ k : Fin 3, α j k ^ (p j * u k)

private lemma map_sixExpMonomial {R : Type*} [CommRing R] (σ : R →+* ℂ)
    {x : Fin 2 → ℂ} {y : Fin 3 → ℂ} {α : Fin 2 → Fin 3 → R}
    (hα : ∀ j k, σ (α j k) = Complex.exp (x j * y k))
    (p : Fin 2 → ℕ) (u : Fin 3 → ℕ) :
    σ (sixExpMonomial α p u) =
      Complex.exp ((∑ j : Fin 2, (p j : ℂ) * x j) * (∑ k : Fin 3, (u k : ℂ) * y k)) := by
  simp only [sixExpMonomial, map_prod, map_pow, hα, ← Complex.exp_natCast_mul, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma isIntegral_and_house_mul_sixExpMonomial {K : Type*} [Field K] [NumberField K]
    {α : Fin 2 → Fin 3 → K} {m : ℤ} {H : ℝ}
    (hint : ∀ j k, IsIntegral ℤ ((m : K) * α j k))
    (hmH : |(m : ℝ)| ≤ H) (hαH : ∀ j k, NumberField.house ((m : K) * α j k) ≤ H)
    {p : Fin 2 → ℕ} {u : Fin 3 → ℕ} {L B : ℕ}
    (hp : ∀ j, p j ≤ L) (hu : ∀ k, u k ≤ B) :
    IsIntegral ℤ ((m : K) ^ (6 * L * B) * sixExpMonomial α p u) ∧
      NumberField.house ((m : K) ^ (6 * L * B) * sixExpMonomial α p u) ≤ H ^ (6 * L * B) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hmH
  have hfac : (m : K) ^ (6 * L * B) * sixExpMonomial α p u =
      ∏ j : Fin 2, ∏ k : Fin 3,
        ((m : K) ^ (L * B - p j * u k) * ((m : K) * α j k) ^ (p j * u k)) := by
    have hpow : (m : K) ^ (6 * L * B) = ∏ _j : Fin 2, ∏ _k : Fin 3, (m : K) ^ (L * B) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      ring_nf
    rw [hpow, sixExpMonomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hle : p j * u k ≤ L * B := Nat.mul_le_mul (hp j) (hu k)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, Nat.add_sub_cancel_left, pow_add, mul_pow]
    ring
  rw [hfac]
  refine ⟨IsIntegral.prod _ fun j _ ↦ IsIntegral.prod _ fun k _ ↦
      ((isIntegral_intCast m).pow _).mul ((hint j k).pow _), ?_⟩
  have hterm (j : Fin 2) (k : Fin 3) :
      NumberField.house ((m : K) ^ (L * B - p j * u k) * ((m : K) * α j k) ^ (p j * u k)) ≤
        H ^ (L * B) := by
    have hle : p j * u k ≤ L * B := Nat.mul_le_mul (hp j) (hu k)
    calc NumberField.house ((m : K) ^ (L * B - p j * u k) * ((m : K) * α j k) ^ (p j * u k))
        ≤ NumberField.house ((m : K) ^ (L * B - p j * u k)) *
            NumberField.house (((m : K) * α j k) ^ (p j * u k)) :=
          NumberField.house_mul_le _ _
      _ = |(m : ℝ)| ^ (L * B - p j * u k) *
            NumberField.house ((m : K) * α j k) ^ (p j * u k) := by
          rw [NumberField.house_pow, NumberField.house_intCast, Int.cast_abs,
            NumberField.house_pow]
      _ ≤ H ^ (L * B - p j * u k) * H ^ (p j * u k) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hmH _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) (hαH j k) _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg hH0 _)
      _ = H ^ (L * B) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
  calc NumberField.house (∏ j : Fin 2, ∏ k : Fin 3,
          ((m : K) ^ (L * B - p j * u k) * ((m : K) * α j k) ^ (p j * u k)))
      ≤ ∏ j : Fin 2, NumberField.house (∏ k : Fin 3,
          ((m : K) ^ (L * B - p j * u k) * ((m : K) * α j k) ^ (p j * u k))) :=
        house_prod_le _ _
    _ ≤ ∏ j : Fin 2, ∏ k : Fin 3,
          NumberField.house ((m : K) ^ (L * B - p j * u k) * ((m : K) * α j k) ^ (p j * u k)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun j _ ↦ house_prod_le _ _
    _ ≤ ∏ _j : Fin 2, ∏ _k : Fin 3, H ^ (L * B) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ NumberField.house_nonneg _)
          fun j _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _)
            fun k _ ↦ hterm j k
    _ = H ^ (6 * L * B) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf

private lemma house_sixExpMonomial_le {K : Type*} [Field K] [NumberField K]
    {α : Fin 2 → Fin 3 → K} {H₀ : ℝ} (hH₀ : 1 ≤ H₀)
    (hα : ∀ j k, NumberField.house (α j k) ≤ H₀)
    {p : Fin 2 → ℕ} {u : Fin 3 → ℕ} {L B : ℕ}
    (hp : ∀ j, p j ≤ L) (hu : ∀ k, u k ≤ B) :
    NumberField.house (sixExpMonomial α p u) ≤ H₀ ^ (6 * L * B) := by
  have hterm (j : Fin 2) (k : Fin 3) :
      NumberField.house (α j k ^ (p j * u k)) ≤ H₀ ^ (L * B) := by
    rw [NumberField.house_pow]
    exact (pow_le_pow_left₀ (NumberField.house_nonneg _) (hα j k) _).trans
      (pow_le_pow_right₀ hH₀ (Nat.mul_le_mul (hp j) (hu k)))
  calc NumberField.house (sixExpMonomial α p u)
      ≤ ∏ j : Fin 2, NumberField.house (∏ k : Fin 3, α j k ^ (p j * u k)) :=
        house_prod_le _ _
    _ ≤ ∏ j : Fin 2, ∏ k : Fin 3, NumberField.house (α j k ^ (p j * u k)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun j _ ↦ house_prod_le _ _
    _ ≤ ∏ _j : Fin 2, ∏ _k : Fin 3, H₀ ^ (L * B) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ NumberField.house_nonneg _)
          fun j _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _)
            fun k _ ↦ hterm j k
    _ = H₀ ^ (6 * L * B) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf

private lemma exists_sixExp_auxiliary {K : Type*} [Field K] [NumberField K]
    (α : Fin 2 → Fin 3 → K) {m : ℤ} (hm : m ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hint : ∀ j k, IsIntegral ℤ ((m : K) * α j k))
    (hmH : |(m : ℝ)| ≤ H) (hαH : ∀ j k, NumberField.house ((m : K) * α j k) ≤ H)
    {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hcard : 2 * Module.finrank ℚ K * M ^ 3 ≤ L ^ 2) :
    ∃ a : (Fin 2 → Fin L) → ℤ, a ≠ 0 ∧
      (∀ p, |(a p : ℝ)| ≤ Real.exp ((4 + 6 * Real.log H) * L * M)) ∧
      ∀ u : Fin 3 → ℕ, (∀ k, u k < M) →
        ∑ p : Fin 2 → Fin L, (a p : K) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u = 0 := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hent (u : Fin 3 → Fin M) (p : Fin 2 → Fin L) :=
    isIntegral_and_house_mul_sixExpMonomial hint hmH hαH (L := L) (B := M)
      (fun j ↦ (p j).isLt.le) (fun k ↦ (u k).isLt.le)
  let aMat : Matrix (Fin 3 → Fin M) (Fin 2 → Fin L) (NumberField.RingOfIntegers K) :=
    fun u p ↦ ⟨(m : K) ^ (6 * L * M) *
      sixExpMonomial α (fun j ↦ (p j : ℕ)) (fun k ↦ (u k : ℕ)), (hent u p).1⟩
  have hA : 1 ≤ H ^ (6 * L * M) := one_le_pow₀ hH
  have hcard_lt : Module.finrank ℚ K * Fintype.card (Fin 3 → Fin M) <
      Fintype.card (Fin 2 → Fin L) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
    nlinarith
  obtain ⟨a, ha0, hax, hale⟩ :=
    NumberField.exists_ne_zero_int_vec_abs_le_of_house_le aMat hA hcard_lt
      (fun u p ↦ (hent u p).2)
  refine ⟨a, ha0, fun p ↦ (hale p).trans ?_, fun u hu ↦ ?_⟩
  · simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hbase : 1 ≤ 3 * ((L ^ 2 : ℕ) : ℝ) * H ^ (6 * L * M) := by
      have hL2 : (1 : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hL
      nlinarith
    have hexp_le : (Module.finrank ℚ K * (M ^ 3 : ℕ) : ℝ) /
        ((L ^ 2 : ℕ) - Module.finrank ℚ K * (M ^ 3 : ℕ)) ≤ 1 := by
      have h2 : (2 * (Module.finrank ℚ K * M ^ 3) : ℝ) ≤ (L ^ 2 : ℝ) := by
        exact_mod_cast (by nlinarith : 2 * (Module.finrank ℚ K * M ^ 3) ≤ L ^ 2)
      have hpos : (0 : ℝ) < (Module.finrank ℚ K * M ^ 3 : ℕ) := by
        have hM3 : 0 < M ^ 3 := pow_pos (by omega) 3
        exact_mod_cast Nat.mul_pos hd hM3
      push_cast at h2 hpos ⊢
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hpow_le : (3 * ((L ^ 2 : ℕ) : ℝ) * H ^ (6 * L * M)) ^
        ((Module.finrank ℚ K * (M ^ 3 : ℕ) : ℝ) /
          ((L ^ 2 : ℕ) - Module.finrank ℚ K * (M ^ 3 : ℕ))) ≤
        3 * ((L ^ 2 : ℕ) : ℝ) * H ^ (6 * L * M) :=
      (Real.rpow_le_rpow_of_exponent_le hbase hexp_le).trans_eq (Real.rpow_one _)
    refine hpow_le.trans ?_
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hLe : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
    have h3L2 : 3 * ((L ^ 2 : ℕ) : ℝ) ≤ Real.exp (4 * L * M) := by
      calc 3 * ((L ^ 2 : ℕ) : ℝ) = 3 * (L : ℝ) * L := by push_cast; ring
        _ ≤ Real.exp 2 * Real.exp L * Real.exp L := by gcongr
        _ = Real.exp (2 + 2 * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (4 * L * M) := Real.exp_le_exp.mpr (by nlinarith)
    have hHpow : H ^ (6 * L * M) = Real.exp (6 * Real.log H * L * M) := by
      have hHpos : 0 < H := by linarith
      rw [← Real.exp_log (pow_pos hHpos _), Real.log_pow]
      push_cast
      ring_nf
    calc 3 * ((L ^ 2 : ℕ) : ℝ) * H ^ (6 * L * M)
        ≤ Real.exp (4 * L * M) * Real.exp (6 * Real.log H * L * M) := by
          rw [hHpow]
          exact mul_le_mul_of_nonneg_right h3L2 (Real.exp_pos _).le
      _ = Real.exp ((4 + 6 * Real.log H) * L * M) := by
          rw [← Real.exp_add]
          ring_nf
  · let u' : Fin 3 → Fin M := fun k ↦ ⟨u k, hu k⟩
    have hrow := NumberField.sum_mul_intCast_eq_zero_of_mulVec_eq_zero hax u'
    have hm0 : (m : K) ^ (6 * L * M) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hm)
    refine (mul_eq_zero.mp ?_).resolve_left hm0
    rw [← hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (m : K) ^ (6 * L * M) * ((a p : K) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u) =
      ((m : K) ^ (6 * L * M) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u) * (a p : K)
    ring

private lemma norm_sixExpFn_le {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hy : LinearIndependent ℚ y) {L S : ℕ} (hS : 1 ≤ S)
    {a : (Fin 2 → Fin L) → ℤ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ p, |(a p : ℝ)| ≤ A)
    (hzero : ∀ u : Fin 3 → ℕ, (∀ k, u k < S) →
      ∑ p : Fin 2 → Fin L, (a p : ℂ) *
        Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) *
          (∑ k : Fin 3, (u k : ℂ) * y k)) = 0)
    {z : ℂ} (hz : ‖z‖ ≤ (1 + ∑ k : Fin 3, ‖y k‖) * S) :
    ‖∑ p : Fin 2 → Fin L, (a p : ℂ) *
        Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * z)‖ ≤
      (L : ℝ) ^ 2 * A *
        Real.exp (3 * Real.exp 1 * (∑ j : Fin 2, ‖x j‖) * (1 + ∑ k : Fin 3, ‖y k‖) * L * S -
          (S : ℝ) ^ 3) := by
  classical
  set c_x : ℝ := ∑ j : Fin 2, ‖x j‖
  set c_y : ℝ := 1 + ∑ k : Fin 3, ‖y k‖
  set R : ℝ := c_y * S
  set T : ℝ := 3 * Real.exp 1 * R
  have hc_y : 1 ≤ c_y := by
    have hsum : 0 ≤ ∑ k : Fin 3, ‖y k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hRpos : 0 < R := by positivity
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hRT : 3 * R ≤ T := by
    simp only [T]
    nlinarith
  set F : ℂ → ℂ := fun w ↦ ∑ p : Fin 2 → Fin L, (a p : ℂ) *
    Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * w)
  have hF_diff : Differentiable ℂ F := by fun_prop
  set Z : Finset ℂ := Finset.univ.image fun u : Fin 3 → Fin S ↦
    ∑ k : Fin 3, ((u k : ℕ) : ℂ) * y k
  have hZ_card : Z.card = S ^ 3 := by
    have hinj : Function.Injective (fun u : Fin 3 → Fin S ↦
        ∑ k : Fin 3, ((u k : ℕ) : ℂ) * y k) := by
      intro u₁ u₂ hu
      have hnat := injective_sum_natCast_mul hy hu
      ext k
      exact congrFun hnat k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
    simp
  have hk : ∀ w ∈ Z, ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt F w := by
    intro w hw
    simp only [Z, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨u, rfl⟩ := hw
    rw [Nat.cast_one, Order.one_le_iff_ne_zero, analyticOrderAt_ne_zero]
    exact ⟨hF_diff.analyticAt _, hzero (fun k ↦ (u k : ℕ)) (fun k ↦ (u k).isLt)⟩
  have hZR : (Z : Set ℂ) ⊆ Metric.closedBall 0 R := by
    intro w hw
    simp only [Finset.mem_coe, Z, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨u, rfl⟩ := hw
    rw [mem_closedBall_zero_iff]
    calc ‖∑ k : Fin 3, ((u k : ℕ) : ℂ) * y k‖
        ≤ (S : ℝ) * ∑ k : Fin 3, ‖y k‖ := norm_sum_natCast_mul_le y (fun k ↦ (u k).isLt.le)
      _ ≤ c_y * S := by simp only [c_y]; nlinarith
  have hM : ∀ w ∈ Metric.sphere (0 : ℂ) T,
      ‖F w‖ ≤ (L : ℝ) ^ 2 * A * Real.exp (3 * Real.exp 1 * c_x * c_y * L * S) := by
    intro w hw
    have hwT : ‖w‖ = T := mem_sphere_zero_iff_norm.mp hw
    have hterm (p : Fin 2 → Fin L) :
        ‖(a p : ℂ) * Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * w)‖ ≤
          A * Real.exp (3 * Real.exp 1 * c_x * c_y * L * S) := by
      rw [norm_mul, Complex.norm_intCast, Complex.norm_exp]
      have hre : ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * w).re ≤
          3 * Real.exp 1 * c_x * c_y * L * S := by
        calc ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * w).re
            ≤ ‖(∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * w‖ := Complex.re_le_norm _
          _ = ‖∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j‖ * T := by rw [norm_mul, hwT]
          _ ≤ ((L : ℝ) * c_x) * T :=
              mul_le_mul_of_nonneg_right
                (norm_sum_natCast_mul_le x (fun j ↦ (p j).isLt.le)) (by positivity)
          _ = 3 * Real.exp 1 * c_x * c_y * L * S := by simp only [T, R]; ring
      exact mul_le_mul (ha p) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hA
    calc ‖F w‖
        ≤ ∑ p : Fin 2 → Fin L,
            ‖(a p : ℂ) * Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * w)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p : Fin 2 → Fin L, A * Real.exp (3 * Real.exp 1 * c_x * c_y * L * S) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = (L : ℝ) ^ 2 * A * Real.exp (3 * Real.exp 1 * c_x * c_y * L * S) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hsch := TauCeti.norm_le_mul_three_mul_div_pow (f := F) (s := Z) (k := fun _ ↦ 1)
    (fun w _ ↦ hF_diff.analyticAt w) hk hZR hRT hM (mem_closedBall_zero_iff.mpr hz)
  have hratio : 3 * R / T = Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, div_eq_div_iff (by positivity) (Real.exp_pos 1).ne']
    simp only [T]
    ring
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hZ_card, hratio,
    ← Real.exp_natCast_mul, mul_neg_one] at hsch
  refine hsch.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  push_cast
  ring_nf

private lemma exists_lattice_ne_zero {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {L : ℕ} {a : (Fin 2 → Fin L) → ℤ} (ha0 : a ≠ 0) :
    ∃ u : Fin 3 → ℕ,
      ∑ p : Fin 2 → Fin L, (a p : ℂ) *
        Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) *
          (∑ k : Fin 3, (u k : ℂ) * y k)) ≠ 0 := by
  set F : ℂ → ℂ := fun z ↦ ∑ p : Fin 2 → Fin L, (a p : ℂ) *
    Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * z)
  have hF_ne : ∃ z₀ : ℂ, F z₀ ≠ 0 := by
    have hcoeff : ∃ p ∈ (Finset.univ : Finset (Fin 2 → Fin L)), (a p : ℂ) ≠ 0 := by
      have hp : ∃ p, a p ≠ 0 := by
        by_contra h
        push Not at h
        exact ha0 (funext h)
      obtain ⟨p, hp⟩ := hp
      exact ⟨p, Finset.mem_univ p, Int.cast_ne_zero.mpr hp⟩
    have hfreq : Set.InjOn (fun p : Fin 2 → Fin L ↦ ∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j)
        (Finset.univ : Finset (Fin 2 → Fin L)) := by
      intro p₁ _ p₂ _ hp
      have hnat := injective_sum_natCast_mul hx hp
      ext j
      exact congrFun hnat j
    obtain ⟨k, -, hdk⟩ := TauCeti.exists_lt_card_iteratedDeriv_sum_mul_cexp_ne_zero hfreq hcoeff 0
    by_contra hall
    push Not at hall
    have hFeq : (fun z ↦ ∑ p : Fin 2 → Fin L, (a p : ℂ) *
        Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * z)) = 0 := funext hall
    rw [hFeq, iteratedDeriv_const_zero] at hdk
    exact hdk rfl
  obtain ⟨z₀, hz₀⟩ := hF_ne
  by_contra hzero
  push Not at hzero
  set δ : ℝ := ‖F z₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr hz₀
  set A : ℝ := 1 + ∑ p : Fin 2 → Fin L, |(a p : ℝ)|
  have hA_nonneg : 0 ≤ A := by
    have hsum : 0 ≤ ∑ p : Fin 2 → Fin L, |(a p : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have haA : ∀ p, |(a p : ℝ)| ≤ A := fun p ↦ by
    have hle : |(a p : ℝ)| ≤ ∑ q : Fin 2 → Fin L, |(a q : ℝ)| :=
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (a q : ℝ)) (Finset.mem_univ p)
    linarith
  set c_x : ℝ := ∑ j : Fin 2, ‖x j‖
  set c_y : ℝ := 1 + ∑ k : Fin 3, ‖y k‖
  set C_F : ℝ := 3 * Real.exp 1 * c_x * c_y * L
  set K₁ : ℝ := (L : ℝ) ^ 2 * A
  have hc_y : 1 ≤ c_y := by
    have hsum : 0 ≤ ∑ k : Fin 3, ‖y k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hK₁ : 0 ≤ K₁ := by positivity
  set S : ℕ := ⌈‖z₀‖⌉₊ + ⌈C_F⌉₊ + ⌈K₁ / δ⌉₊ + 2
  have hS_ge2 : (2 : ℝ) ≤ S := by exact_mod_cast (by omega : 2 ≤ S)
  have hS_z₀ : ‖z₀‖ ≤ (S : ℝ) := by
    have h1 : ‖z₀‖ ≤ (⌈‖z₀‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖z₀‖⌉₊ : ℝ) ≤ S := by exact_mod_cast (by omega : ⌈‖z₀‖⌉₊ ≤ S)
    linarith
  have hS_CF : C_F ≤ S := by
    have h1 : C_F ≤ (⌈C_F⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈C_F⌉₊ : ℝ) ≤ S := by exact_mod_cast (by omega : ⌈C_F⌉₊ ≤ S)
    linarith
  have hS_K : K₁ / δ ≤ S := by
    have h1 : K₁ / δ ≤ (⌈K₁ / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K₁ / δ⌉₊ : ℝ) ≤ S := by exact_mod_cast (by omega : ⌈K₁ / δ⌉₊ ≤ S)
    linarith
  have hsch : δ ≤ K₁ * Real.exp (C_F * S - (S : ℝ) ^ 3) := by
    have h := norm_sixExpFn_le hy (by omega : 1 ≤ S) hA_nonneg haA
      (fun u _ ↦ hzero u) (by nlinarith : ‖z₀‖ ≤ c_y * S)
    simpa only [δ, K₁, C_F, c_x, c_y, F] using h
  have hdiff : K₁ / δ < Real.exp ((S : ℝ) ^ 3 - C_F * S) := by
    have hS2 : C_F + 1 ≤ (S : ℝ) ^ 2 := by nlinarith
    have hS3 : (S : ℝ) ≤ (S : ℝ) ^ 3 - C_F * S := by
      have hmul : (S : ℝ) * (C_F + 1) ≤ (S : ℝ) * (S : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hS2 (by linarith)
      have hcube : (S : ℝ) * (S : ℝ) ^ 2 = (S : ℝ) ^ 3 := by ring
      linarith
    linarith [Real.add_one_le_exp ((S : ℝ) ^ 3 - C_F * S)]
  have hlt : K₁ * Real.exp (C_F * S - (S : ℝ) ^ 3) < δ := by
    have hpos : 0 < δ * Real.exp (C_F * S - (S : ℝ) ^ 3) := mul_pos hδ (Real.exp_pos _)
    have hmul := mul_lt_mul_of_pos_right hdiff hpos
    have hlhs : K₁ / δ * (δ * Real.exp (C_F * S - (S : ℝ) ^ 3)) =
        K₁ * Real.exp (C_F * S - (S : ℝ) ^ 3) := by
      field_simp [hδ.ne']
    have hrhs : Real.exp ((S : ℝ) ^ 3 - C_F * S) * (δ * Real.exp (C_F * S - (S : ℝ) ^ 3)) = δ := by
      rw [mul_left_comm, ← Real.exp_add]
      have h0 : (S : ℝ) ^ 3 - C_F * S + (C_F * S - (S : ℝ) ^ 3) = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    linarith
  linarith

private lemma sixExponentials_of_numberField {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {α : Fin 2 → Fin 3 → K} (hσα : ∀ j k, σ (α j k) = Complex.exp (x j * y k)) : False := by
  classical
  set d : ℕ := Module.finrank ℚ K
  have hd : 1 ≤ d := Module.finrank_pos
  -- Common nonzero integer denominator `m` making all `m * α j k` algebraic integers.
  obtain ⟨m, hm, hmS⟩ :=
    exists_integral_multiples ℤ ℚ (Finset.univ.image fun q : Fin 2 × Fin 3 ↦ α q.1 q.2)
  have hm_int : ∀ j k, IsIntegral ℤ ((m : K) * α j k) := fun j k ↦ by
    have hmem : α j k ∈ Finset.univ.image (fun q : Fin 2 × Fin 3 ↦ α q.1 q.2) :=
      Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩
    simpa only [zsmul_eq_mul] using hmS (α j k) hmem
  -- Fixed constants depending only on `x`, `y`, `K`, `α`, and `m`.
  set H : ℝ := 1 + |(m : ℝ)| + ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house ((m : K) * α j k)
  have hH_ge1 : 1 ≤ H := by
    have hsum : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house ((m : K) * α j k) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
    linarith [abs_nonneg (m : ℝ)]
  have hmH : |(m : ℝ)| ≤ H := by
    have hsum : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house ((m : K) * α j k) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
    linarith
  have hαH : ∀ j k, NumberField.house ((m : K) * α j k) ≤ H := fun j k ↦ by
    have h1 : NumberField.house ((m : K) * α j k) ≤
        ∑ k' : Fin 3, NumberField.house ((m : K) * α j k') :=
      Finset.single_le_sum (f := fun k' : Fin 3 ↦ NumberField.house ((m : K) * α j k'))
        (fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k' : Fin 3, NumberField.house ((m : K) * α j k') ≤
        ∑ j' : Fin 2, ∑ k' : Fin 3, NumberField.house ((m : K) * α j' k') :=
      Finset.single_le_sum
        (f := fun j' : Fin 2 ↦ ∑ k' : Fin 3, NumberField.house ((m : K) * α j' k'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ j)
    linarith [abs_nonneg (m : ℝ)]
  set H₀ : ℝ := 1 + ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house (α j k)
  have hH₀_ge1 : 1 ≤ H₀ := by
    have hsum : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house (α j k) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
    linarith
  have hαH₀ : ∀ j k, NumberField.house (α j k) ≤ H₀ := fun j k ↦ by
    have h1 : NumberField.house (α j k) ≤ ∑ k' : Fin 3, NumberField.house (α j k') :=
      Finset.single_le_sum (f := fun k' : Fin 3 ↦ NumberField.house (α j k'))
        (fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k' : Fin 3, NumberField.house (α j k') ≤
        ∑ j' : Fin 2, ∑ k' : Fin 3, NumberField.house (α j' k') :=
      Finset.single_le_sum (f := fun j' : Fin 2 ↦ ∑ k' : Fin 3, NumberField.house (α j' k'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ j)
    linarith
  set c₁ : ℝ := 4 + 6 * Real.log H
  set c_m : ℝ := 6 * Real.log (max 1 |(m : ℝ)|)
  set c_B : ℝ := 2 + c₁ + 6 * Real.log H₀
  set c_x : ℝ := ∑ j : Fin 2, ‖x j‖
  set c_y : ℝ := 1 + ∑ k : Fin 3, ‖y k‖
  set c_A : ℝ := 2 + c₁ + 3 * Real.exp 1 * c_x * c_y
  set K_tot : ℝ := c_m + c_A + (d - 1 : ℕ) * (c_m + c_B)
  have hc₁_nonneg : 0 ≤ c₁ := by linarith [Real.log_nonneg hH_ge1]
  -- Choose polynomial parameters `M = t^2` and `L = 2 d t^3` with `t > 2 d K_tot`.
  set t : ℕ := ⌈2 * (d : ℝ) * K_tot⌉₊ + 1
  set M : ℕ := t ^ 2
  set L : ℕ := 2 * d * t ^ 3
  have ht_pos : 1 ≤ t := by omega
  have hM_pos : 1 ≤ M := one_le_pow₀ ht_pos
  have hL_pos : 1 ≤ L := by
    have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht_pos
    dsimp only [L]
    nlinarith
  have hcard : 2 * d * M ^ 3 ≤ L ^ 2 := by
    have hLHS : 2 * d * M ^ 3 = 2 * d * t ^ 6 := by simp only [M]; ring
    have hRHS : L ^ 2 = 4 * d ^ 2 * t ^ 6 := by simp only [L]; ring
    rw [hLHS, hRHS]
    nlinarith [Nat.one_le_pow 6 t ht_pos]
  -- Step 1: Siegel's lemma yields a nonzero auxiliary exponential sum vanishing on `[0, M)^3`.
  obtain ⟨a, ha0, ha_bound, hzero_M⟩ :=
    exists_sixExp_auxiliary α hm hH_ge1 hm_int hmH hαH hL_pos hM_pos hcard
  set F : ℂ → ℂ := fun z ↦ ∑ p : Fin 2 → Fin L, (a p : ℂ) *
    Complex.exp ((∑ j : Fin 2, ((p j : ℕ) : ℂ) * x j) * z)
  have hF_zero_M : ∀ u : Fin 3 → ℕ, (∀ k, u k < M) → F (∑ k : Fin 3, (u k : ℂ) * y k) = 0 := by
    intro u hu
    have hval := congrArg σ (hzero_M u hu)
    rw [map_zero, map_sum] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, map_intCast, map_sixExpMonomial σ hσα]
  -- Step 2: `F` does not vanish at every lattice point in `ℕ^3`.
  obtain ⟨u_ex, hu_ex⟩ := exists_lattice_ne_zero hx hy ha0
  have hP : ∃ S : ℕ, ∃ u : Fin 3 → ℕ, (∀ k, u k ≤ S) ∧
      F (∑ k : Fin 3, (u k : ℂ) * y k) ≠ 0 := by
    refine ⟨max (u_ex 0) (max (u_ex 1) (u_ex 2)), u_ex, fun k ↦ ?_, hu_ex⟩
    fin_cases k
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 3: Take the minimal box size `S` admitting a nonvanishing lattice point `u₀`.
  set S : ℕ := Nat.find hP
  obtain ⟨u₀, hu₀_le, hu₀_ne⟩ := Nat.find_spec hP
  have hMS : M ≤ S := by
    by_contra hlt
    exact hu₀_ne (hF_zero_M u₀ fun k ↦ lt_of_le_of_lt (hu₀_le k) (Nat.lt_of_not_le hlt))
  have hS_pos : 1 ≤ S := le_trans hM_pos hMS
  have hzero_S : ∀ u : Fin 3 → ℕ, (∀ k, u k < S) → F (∑ k : Fin 3, (u k : ℂ) * y k) = 0 := by
    intro u hu
    by_contra hne
    exact Nat.find_min hP (m := S - 1) (by omega) ⟨u, fun k ↦ by have := hu k; omega, hne⟩
  -- Step 4: Evaluate the corresponding element `y₀ ∈ K` and compare Schwarz vs. Liouville.
  set y₀ : K := ∑ p : Fin 2 → Fin L, (a p : K) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u₀
  have hσy₀ : σ y₀ = F (∑ k : Fin 3, (u₀ k : ℂ) * y k) := by
    simp only [y₀, F, map_sum, map_mul, map_intCast, map_sixExpMonomial σ hσα]
  have hy₀_int : IsIntegral ℤ ((m : K) ^ (6 * L * S) * y₀) := by
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun p _ ↦ ?_
    rw [show (m : K) ^ (6 * L * S) * ((a p : K) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u₀) =
        (a p : K) * ((m : K) ^ (6 * L * S) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u₀) by ring]
    exact (isIntegral_intCast _).mul
      (isIntegral_and_house_mul_sixExpMonomial hm_int hmH hαH (L := L) (B := S)
        (fun j ↦ (p j).isLt.le) hu₀_le).1
  have hL2_exp : (L : ℝ) ^ 2 ≤ Real.exp (2 * L * S) := by
    have hLe : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
    have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS_pos
    calc (L : ℝ) ^ 2 = (L : ℝ) * L := sq _
      _ ≤ Real.exp L * Real.exp L := by gcongr
      _ = Real.exp (2 * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * L * S) := Real.exp_le_exp.mpr (by nlinarith)
  have ha_S : ∀ p, |(a p : ℝ)| ≤ Real.exp (c₁ * L * S) := fun p ↦
    (ha_bound p).trans (Real.exp_le_exp.mpr (by
      have hMS' : (M : ℝ) ≤ S := by exact_mod_cast hMS
      have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      change c₁ * (L : ℝ) * M ≤ c₁ * (L : ℝ) * S
      exact mul_le_mul_of_nonneg_left hMS' (mul_nonneg hc₁_nonneg hL')))
  have hy₀_norm : ‖σ y₀‖ ≤ Real.exp (c_A * L * S - (S : ℝ) ^ 3) := by
    rw [hσy₀]
    have hzu₀ : ‖∑ k : Fin 3, (u₀ k : ℂ) * y k‖ ≤ c_y * S := by
      have h1 := norm_sum_natCast_mul_le y hu₀_le
      have hS' : (0 : ℝ) ≤ S := Nat.cast_nonneg S
      simp only [c_y]
      nlinarith
    have hsch := norm_sixExpFn_le hy hS_pos (Real.exp_pos _).le ha_S hzero_S hzu₀
    calc ‖F (∑ k : Fin 3, (u₀ k : ℂ) * y k)‖
        ≤ (L : ℝ) ^ 2 * Real.exp (c₁ * L * S) *
            Real.exp (3 * Real.exp 1 * c_x * c_y * L * S - (S : ℝ) ^ 3) := hsch
      _ ≤ Real.exp (2 * L * S) * Real.exp (c₁ * L * S) *
            Real.exp (3 * Real.exp 1 * c_x * c_y * L * S - (S : ℝ) ^ 3) := by
          gcongr
      _ = Real.exp (c_A * L * S - (S : ℝ) ^ 3) := by
          rw [← Real.exp_add, ← Real.exp_add]
          simp only [c_A]
          ring_nf
  have hy₀_house : NumberField.house y₀ ≤ Real.exp (c_B * L * S) := by
    have hH₀_pow : H₀ ^ (6 * L * S) = Real.exp (6 * Real.log H₀ * L * S) := by
      have hH₀_pos : 0 < H₀ := by linarith
      rw [← Real.exp_log (pow_pos hH₀_pos _), Real.log_pow]
      push_cast
      ring_nf
    calc NumberField.house y₀
        ≤ ∑ p : Fin 2 → Fin L,
            NumberField.house ((a p : K) * sixExpMonomial α (fun j ↦ (p j : ℕ)) u₀) :=
          NumberField.house_sum_le_sum_house _ _
      _ ≤ ∑ _p : Fin 2 → Fin L, Real.exp (c₁ * L * S) * H₀ ^ (6 * L * S) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          refine (NumberField.house_mul_le _ _).trans ?_
          rw [NumberField.house_intCast, Int.cast_abs]
          exact mul_le_mul (ha_S p)
            (house_sixExpMonomial_le hH₀_ge1 hαH₀ (fun j ↦ (p j).isLt.le) hu₀_le)
            (NumberField.house_nonneg _) (Real.exp_pos _).le
      _ = (L : ℝ) ^ 2 * Real.exp (c₁ * L * S) * H₀ ^ (6 * L * S) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Real.exp (2 * L * S) * Real.exp (c₁ * L * S) * Real.exp (6 * Real.log H₀ * L * S) := by
          rw [hH₀_pow]
          gcongr
      _ = Real.exp (c_B * L * S) := by
          rw [← Real.exp_add, ← Real.exp_add]
          simp only [c_B]
          ring_nf
  have hm_pow : |(m : ℝ)| ^ (6 * L * S) ≤ Real.exp (c_m * L * S) := by
    have hmax_pos : 0 < max 1 |(m : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc |(m : ℝ)| ^ (6 * L * S)
        ≤ (max 1 |(m : ℝ)|) ^ (6 * L * S) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
      _ = Real.exp (((6 * L * S : ℕ) : ℝ) * Real.log (max 1 |(m : ℝ)|)) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
      _ = Real.exp (c_m * L * S) := by
          simp only [c_m]
          push_cast
          ring_nf
  have hneg : c_m * L * S + (c_A * L * S - (S : ℝ) ^ 3) +
      (Module.finrank ℚ K - 1 : ℕ) * (c_m * L * S + c_B * L * S) < 0 := by
    have hrewrite : c_m * L * S + (c_A * L * S - (S : ℝ) ^ 3) +
        (d - 1 : ℕ) * (c_m * L * S + c_B * L * S) = K_tot * L * S - (S : ℝ) ^ 3 := by
      simp only [K_tot]
      ring
    change c_m * L * S + (c_A * L * S - (S : ℝ) ^ 3) +
        (d - 1 : ℕ) * (c_m * L * S + c_B * L * S) < 0
    rw [hrewrite]
    have ht_gt : 2 * (d : ℝ) * K_tot < (t : ℝ) := by
      have hceil : 2 * (d : ℝ) * K_tot ≤ (⌈2 * (d : ℝ) * K_tot⌉₊ : ℝ) := Nat.le_ceil _
      have ht_eq : (t : ℝ) = (⌈2 * (d : ℝ) * K_tot⌉₊ : ℝ) + 1 := by simp only [t]; push_cast; rfl
      linarith
    have ht_posR : (0 : ℝ) < t := by exact_mod_cast ht_pos
    have hS_posR : (0 : ℝ) < S := by exact_mod_cast hS_pos
    have hMS_R : (t : ℝ) ^ 2 ≤ (S : ℝ) := by
      have h : (M : ℝ) ≤ S := by exact_mod_cast hMS
      simpa only [M, Nat.cast_pow] using h
    have hKL : K_tot * (L : ℝ) < (S : ℝ) ^ 2 := by
      have hL_eq : (L : ℝ) = 2 * (d : ℝ) * (t : ℝ) ^ 3 := by simp only [L]; push_cast; ring
      have ht4_le : (t : ℝ) ^ 4 ≤ (S : ℝ) ^ 2 := by
        calc (t : ℝ) ^ 4 = ((t : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (S : ℝ) ^ 2 := by gcongr
      calc K_tot * (L : ℝ) = (2 * (d : ℝ) * K_tot) * (t : ℝ) ^ 3 := by rw [hL_eq]; ring
        _ < (t : ℝ) * (t : ℝ) ^ 3 := by gcongr
        _ = (t : ℝ) ^ 4 := by ring
        _ ≤ (S : ℝ) ^ 2 := ht4_le
    have hmul := mul_lt_mul_of_pos_right hKL hS_posR
    have hcube : (S : ℝ) ^ 2 * S = (S : ℝ) ^ 3 := by ring
    linarith
  have hy₀_zero : y₀ = 0 :=
    NumberField.eq_zero_of_norm_le_exp_of_house_le_exp σ hm hy₀_int hy₀_norm hy₀_house hm_pow hneg
  exact hu₀_ne (by rw [← hσy₀, hy₀_zero, map_zero])

end PrivateHelpers

@[expose] public section

/-! ### Lang's Six Exponentials Theorem -/

namespace Complex

/-- **Lang's six exponentials theorem**: for any $\mathbb{Q}$-linearly independent complex numbers
$x_0, x_1 \in \mathbb{C}$ and any $\mathbb{Q}$-linearly independent complex numbers
$y_0, y_1, y_2 \in \mathbb{C}$, at least one of the six exponentials
$\exp(x_j y_k)$ ($j \in \{0, 1\}$, $k \in \{0, 1, 2\}$) is transcendental over $\mathbb{Q}$.

References:
- S. Lang (1966), *Introduction to Transcendental Numbers*, Ch. II §1.
- K. Ramachandra (1968), *Contributions to the theory of transcendental numbers I*,
  Acta Arith. 14, 65–88. -/
theorem sixExponentials : SixExponentialsProperty := by
  rw [sixExponentialsProperty_iff, AddChar.hasSixExponentials_iff,
    AddChar.hasMatrixExponentials_iff]
  intro x y hx hy
  by_contra halg_neg
  simp only [expAddChar_apply, Transcendental, not_exists, not_not] at halg_neg
  let αC : Fin 2 → Fin 3 → ℂ := fun j k ↦ Complex.exp (x j * y k)
  set Gen : Set ℂ := {αC 0 0, αC 0 1, αC 0 2, αC 1 0, αC 1 1, αC 1 2}
  set K := IntermediateField.adjoin ℚ Gen
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin <| by
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (halg_neg 0 0).isIntegral
    · exact (halg_neg 0 1).isIntegral
    · exact (halg_neg 0 2).isIntegral
    · exact (halg_neg 1 0).isIntegral
    · exact (halg_neg 1 1).isIntegral
    · exact (halg_neg 1 2).isIntegral
  have : NumberField K := {}
  let α : Fin 2 → Fin 3 → K := fun j k ↦
    ⟨αC j k, IntermediateField.subset_adjoin ℚ Gen (by fin_cases j <;> fin_cases k <;> simp [Gen])⟩
  exact sixExponentials_of_numberField (algebraMap K ℂ) hx hy (α := α) (fun _ _ ↦ rfl)

/-! ### Algebraic Base Cases -/

/-- Base case of the six exponentials property when all three column entries
$y_0, y_1, y_2 \in \mathbb{C}$ are algebraic over $\mathbb{Q}$, proved directly from the algebraic
two-exponentials theorem `Complex.exists_transcendental_exp_mul_of_linearIndependent`. -/
theorem exists_transcendental_exp_mul_two_three_of_isAlgebraic_right
    {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hy_alg : ∀ k, IsAlgebraic ℚ (y k)) :
    ∃ (j : Fin 2) (k : Fin 3), Transcendental ℚ (Complex.exp (x j * y k)) := by
  have hy2 : LinearIndependent ℚ (y ∘ Fin.castLE (by omega : 2 ≤ 3)) :=
    hy.comp (Fin.castLE (by omega)) (Fin.castLE_injective _)
  obtain ⟨k, htr⟩ := exists_transcendental_exp_mul_of_linearIndependent
    (hx.ne_zero (0 : Fin 2)) (fun k ↦ hy_alg (Fin.castLE (by omega) k)) hy2
  exact ⟨0, Fin.castLE (by omega) k, htr⟩

/-- Base case of the six exponentials property when both row entries $x_0, x_1 \in \mathbb{C}$ are
algebraic over $\mathbb{Q}$, proved directly from the algebraic two-exponentials theorem
`Complex.exists_transcendental_exp_mul_of_linearIndependent`. -/
theorem exists_transcendental_exp_mul_two_three_of_isAlgebraic_left
    {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hx_alg : ∀ j, IsAlgebraic ℚ (x j)) :
    ∃ (j : Fin 2) (k : Fin 3), Transcendental ℚ (Complex.exp (x j * y k)) := by
  obtain ⟨j, htr⟩ := exists_transcendental_exp_mul_of_linearIndependent
    (hy.ne_zero (0 : Fin 3)) hx_alg hx
  exact ⟨j, 0, by rwa [mul_comm]⟩

/-! ### Dimension- and Hypothesis-Sharpness Counterexamples -/

/-- Dimension-sharpness counterexample: the $(1 \times 3)$-exponentials property fails on
$(\mathbb{C}, \exp)$, witnessed by $x = (\log 2)$ and $y = (1, \log 3 / \log 2, \log 5 / \log 2)$
whose three exponentials are $2, 3, 5$. -/
theorem not_hasMatrixExponentials_one_three : ¬ expAddChar.HasMatrixExponentials 1 3 := by
  rw [AddChar.hasMatrixExponentials_iff]
  push Not
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2C_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  let x : Fin 1 → ℂ := ![(Real.log 2 : ℂ)]
  let y : Fin 3 → ℂ :=
    ![(1 : ℂ), ((Real.log 3 / Real.log 2 : ℝ) : ℂ), ((Real.log 5 / Real.log 2 : ℝ) : ℂ)]
  refine ⟨x, y, LinearIndependent.of_subsingleton (0 : Fin 1) hlog2C_ne, ?_, ?_⟩
  · have hscale : LinearIndependent ℚ
        (fun k : Fin 3 ↦ (Real.log 2 : ℂ)⁻¹ *
          ![(Real.log 2 : ℂ), (Real.log 3 : ℂ), (Real.log 5 : ℂ)] k) :=
      linearIndependent_rat_log_two_three_five.map'
        (LinearMap.mulLeft ℚ (Real.log 2 : ℂ)⁻¹)
        (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (inv_ne_zero hlog2C_ne)))
    have hy_eq : (fun k : Fin 3 ↦ (Real.log 2 : ℂ)⁻¹ *
        ![(Real.log 2 : ℂ), (Real.log 3 : ℂ), (Real.log 5 : ℂ)] k) = y := by
      ext k
      fin_cases k
      · exact inv_mul_cancel₀ hlog2C_ne
      · simp [y, div_eq_inv_mul]
      · simp [y, div_eq_inv_mul]
    rwa [hy_eq] at hscale
  · intro j k
    fin_cases j
    fin_cases k
    · change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℂ) * 1))
      rw [mul_one]
      simpa using isAlgebraic_exp_natCast_mul_log (m := 1) (n := 2) (by omega)
    · change IsAlgebraic ℚ
        (Complex.exp ((Real.log 2 : ℂ) * ((Real.log 3 / Real.log 2 : ℝ) : ℂ)))
      have hprod : (Real.log 2 : ℂ) * ((Real.log 3 / Real.log 2 : ℝ) : ℂ) = (Real.log 3 : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hlog2_pos.ne']
      rw [hprod]
      simpa using isAlgebraic_exp_natCast_mul_log (m := 1) (n := 3) (by omega)
    · change IsAlgebraic ℚ
        (Complex.exp ((Real.log 2 : ℂ) * ((Real.log 5 / Real.log 2 : ℝ) : ℂ)))
      have hprod : (Real.log 2 : ℂ) * ((Real.log 5 / Real.log 2 : ℝ) : ℂ) = (Real.log 5 : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hlog2_pos.ne']
      rw [hprod]
      simpa using isAlgebraic_exp_natCast_mul_log (m := 1) (n := 5) (by omega)

/-- Dimension-sharpness counterexample: the $(3 \times 1)$-exponentials property fails on
$(\mathbb{C}, \exp)$. -/
theorem not_hasMatrixExponentials_three_one : ¬ expAddChar.HasMatrixExponentials 3 1 := by
  rw [AddChar.hasMatrixExponentials_comm]
  exact not_hasMatrixExponentials_one_three

/-- Hypothesis-sharpness counterexample: dropping $\mathbb{Q}$-linear independence of the row tuple
$x : \mathrm{Fin}\,2 \to \mathbb{C}$ refutes the six exponentials conclusion even when $x$ is
injective and nowhere zero and $y : \mathrm{Fin}\,3 \to \mathbb{C}$ is $\mathbb{Q}$-linearly
independent, witnessed by $x = (1, 2)$ and $y = (\log 2, \log 3, \log 5)$. -/
theorem exists_linearIndependent_right_all_algebraic_exp_mul_two_three :
    ∃ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ),
      Function.Injective x ∧ (∀ j, x j ≠ 0) ∧ LinearIndependent ℚ y ∧
        ∀ (j : Fin 2) (k : Fin 3), IsAlgebraic ℚ (Complex.exp (x j * y k)) := by
  refine ⟨![(1 : ℂ), 2], ![(Real.log 2 : ℂ), (Real.log 3 : ℂ), (Real.log 5 : ℂ)],
    ?_, ?_, linearIndependent_rat_log_two_three_five, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j <;> norm_num
  · intro j k
    fin_cases j <;> fin_cases k
    · simpa using isAlgebraic_exp_natCast_mul_log (m := 1) (n := 2) (by omega)
    · simpa using isAlgebraic_exp_natCast_mul_log (m := 1) (n := 3) (by omega)
    · simpa using isAlgebraic_exp_natCast_mul_log (m := 1) (n := 5) (by omega)
    · simpa using isAlgebraic_exp_natCast_mul_log (m := 2) (n := 2) (by omega)
    · simpa using isAlgebraic_exp_natCast_mul_log (m := 2) (n := 3) (by omega)
    · simpa using isAlgebraic_exp_natCast_mul_log (m := 2) (n := 5) (by omega)

/-- Hypothesis-sharpness counterexample: dropping $\mathbb{Q}$-linear independence of the column
tuple $y : \mathrm{Fin}\,3 \to \mathbb{C}$ refutes the six exponentials conclusion even when
$x : \mathrm{Fin}\,2 \to \mathbb{C}$ is $\mathbb{Q}$-linearly independent and $y$ is injective and
nowhere zero, witnessed by $x = (1, \log 3 / \log 2)$ and $y = (\log 2, 2\log 2, 3\log 2)$. -/
theorem exists_linearIndependent_left_all_algebraic_exp_mul_two_three :
    ∃ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ),
      LinearIndependent ℚ x ∧ Function.Injective y ∧ (∀ k, y k ≠ 0) ∧
        ∀ (j : Fin 2) (k : Fin 3), IsAlgebraic ℚ (Complex.exp (x j * y k)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2C_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  have hy_eq : ∀ k : Fin 3,
      ![(Real.log 2 : ℂ), 2 * (Real.log 2 : ℂ), 3 * (Real.log 2 : ℂ)] k =
        (((k : ℕ) + 1 : ℕ) : ℂ) * (Real.log 2 : ℂ) := by
    intro k
    fin_cases k <;> norm_num
  refine ⟨![(1 : ℂ), ((Real.log 3 / Real.log 2 : ℝ) : ℂ)],
    ![(Real.log 2 : ℂ), 2 * (Real.log 2 : ℂ), 3 * (Real.log 2 : ℂ)], ?_, ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff' one_ne_zero]
    intro q hq
    have hR : (q : ℝ) = Real.log 3 / Real.log 2 :=
      Complex.ofReal_injective (by simpa [Rat.smul_def] using hq)
    exact Real.transcendental_rat_log_three_div_log_two.irrational ⟨q, hR⟩
  · intro i j hij
    rw [hy_eq i, hy_eq j] at hij
    have hnat : (i : ℕ) + 1 = (j : ℕ) + 1 := by
      exact_mod_cast mul_right_cancel₀ hlog2C_ne hij
    exact Fin.ext (by omega)
  · intro k
    rw [hy_eq k]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlog2C_ne
  · intro j k
    rw [hy_eq k]
    fin_cases j
    · simpa using isAlgebraic_exp_natCast_mul_log (m := (k : ℕ) + 1) (n := 2) (by omega)
    · have hmul3 : ((Real.log 3 / Real.log 2 : ℝ) : ℂ) *
          ((((k : ℕ) + 1 : ℕ) : ℂ) * (Real.log 2 : ℂ)) =
          (((k : ℕ) + 1 : ℕ) : ℂ) * (Real.log 3 : ℂ) := by
        rw [Complex.ofReal_div]
        field_simp [hlog2C_ne]
      change IsAlgebraic ℚ (Complex.exp (((Real.log 3 / Real.log 2 : ℝ) : ℂ) *
        ((((k : ℕ) + 1 : ℕ) : ℂ) * (Real.log 2 : ℂ))))
      rw [hmul3]
      exact isAlgebraic_exp_natCast_mul_log (m := (k : ℕ) + 1) (n := 3) (by omega)

/-! ### Corollaries of Lang's Six Exponentials Theorem -/

/-- The complex exponential additive character `Complex.expAddChar` satisfies
`AddChar.HasSixExponentials`. -/
theorem hasSixExponentials_expAddChar : expAddChar.HasSixExponentials :=
  sixExponentialsProperty_iff.mp sixExponentials

/-- **Six exponentials theorem ($2 \times 3$ form in $\mathbb{C}$)**: for any $\mathbb{Q}$-linearly
independent $x : \mathrm{Fin}\,2 \to \mathbb{C}$ and $y : \mathrm{Fin}\,3 \to \mathbb{C}$, at least
one of the six exponentials $\exp(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_two_three {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (j : Fin 2) (k : Fin 3), Transcendental ℚ (Complex.exp (x j * y k)) := by
  simpa only [expAddChar_apply] using
    (AddChar.hasMatrixExponentials_iff.mp
      (AddChar.hasSixExponentials_iff.mp hasSixExponentials_expAddChar)) x y hx hy

/-- **Six exponentials theorem ($3 \times 2$ form in $\mathbb{C}$)**: for any $\mathbb{Q}$-linearly
independent $x : \mathrm{Fin}\,3 \to \mathbb{C}$ and $y : \mathrm{Fin}\,2 \to \mathbb{C}$, at least
one of the six exponentials $\exp(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_three_two {x : Fin 3 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (j : Fin 3) (k : Fin 2), Transcendental ℚ (Complex.exp (x j * y k)) := by
  obtain ⟨k, j, htr⟩ := exists_transcendental_exp_mul_two_three hy hx
  exact ⟨j, k, by rwa [mul_comm]⟩

/-- For all dimensions $r \ge 2$ and $c \ge 3$, the complex exponential character
`Complex.expAddChar` satisfies the $(r \times c)$-exponentials property. -/
theorem hasMatrixExponentials_expAddChar_of_two_three {r c : ℕ} (hr : 2 ≤ r) (hc : 3 ≤ c) :
    expAddChar.HasMatrixExponentials r c :=
  (AddChar.hasSixExponentials_iff.mp hasSixExponentials_expAddChar).mono hr hc

/-- For all dimensions $r \ge 3$ and $c \ge 2$, the complex exponential character
`Complex.expAddChar` satisfies the $(r \times c)$-exponentials property. -/
theorem hasMatrixExponentials_expAddChar_of_three_two {r c : ℕ} (hr : 3 ≤ r) (hc : 2 ≤ c) :
    expAddChar.HasMatrixExponentials r c :=
  (AddChar.hasMatrixExponentials_comm.mp
    (AddChar.hasSixExponentials_iff.mp hasSixExponentials_expAddChar)).mono hr hc

/-- For any $\mathbb{Q}$-linearly independent $x : \mathrm{Fin}\,2 \to \mathbb{C}$ and
$y : \mathrm{Fin}\,3 \to \mathbb{C}$, the six pairwise products $x_j y_k$ cannot all lie in the
$\mathbb{Q}$-subspace `TauCeti.algebraicLogs` of logarithms of algebraic numbers. -/
theorem not_forall_mem_algebraicLogs_two_three {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ¬ ∀ (j : Fin 2) (k : Fin 3), x j * y k ∈ TauCeti.algebraicLogs := by
  rw [← algebraicLogs_expAddChar]
  exact (AddChar.hasMatrixExponentials_iff_not_forall_mem_algebraicLogs.mp
    (AddChar.hasSixExponentials_iff.mp hasSixExponentials_expAddChar)) x y hx hy

end Complex

namespace Real

/-- **Six exponentials theorem ($2 \times 3$ form in $\mathbb{R}$)**: for any $\mathbb{Q}$-linearly
independent $x : \mathrm{Fin}\,2 \to \mathbb{R}$ and $y : \mathrm{Fin}\,3 \to \mathbb{R}$, at least
one of the six real exponentials $\exp(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_two_three {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (j : Fin 2) (k : Fin 3), Transcendental ℚ (Real.exp (x j * y k)) := by
  obtain ⟨j, k, htr⟩ := Complex.exists_transcendental_exp_mul_two_three
    (linearIndependent_rat_ofReal hx) (linearIndependent_rat_ofReal hy)
  refine ⟨j, k, (transcendental_algebraMap_iff Complex.ofReal_injective).mp ?_⟩
  simpa [Complex.ofReal_exp, Complex.ofReal_mul] using htr

/-- **Six exponentials theorem ($3 \times 2$ form in $\mathbb{R}$)**: for any $\mathbb{Q}$-linearly
independent $x : \mathrm{Fin}\,3 \to \mathbb{R}$ and $y : \mathrm{Fin}\,2 \to \mathbb{R}$, at least
one of the six real exponentials $\exp(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_three_two {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (j : Fin 3) (k : Fin 2), Transcendental ℚ (Real.exp (x j * y k)) := by
  obtain ⟨k, j, htr⟩ := exists_transcendental_exp_mul_two_three hy hx
  exact ⟨j, k, by rwa [mul_comm]⟩

end Real

namespace TauCeti

/-- For any three $\mathbb{Q}$-linearly independent complex logarithms
$l_0, l_1, l_2 \in \mathcal{L}$ of algebraic numbers and any non-rational $\beta \in \mathbb{C}
\setminus \mathbb{Q}$, at least one of the three exponentials $\exp(\beta l_k)$ is transcendental
over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_of_linearIndependent_algebraicLogs
    {l : Fin 3 → ℂ} {β : ℂ} (hl : ∀ k, l k ∈ TauCeti.algebraicLogs)
    (hli : LinearIndependent ℚ l) (hβ : ∀ q : ℚ, β ≠ q) :
    ∃ k : Fin 3, Transcendental ℚ (Complex.exp (β * l k)) := by
  have hx : LinearIndependent ℚ ![(1 : ℂ), β] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro q hq
    exact hβ q (by simpa [Rat.smul_def] using hq.symm)
  obtain ⟨j, k, htr⟩ := Complex.exists_transcendental_exp_mul_two_three hx hli
  fin_cases j
  · change Transcendental ℚ (Complex.exp (1 * l k)) at htr
    rw [one_mul] at htr
    exact False.elim (htr (TauCeti.mem_algebraicLogs.mp (hl k)))
  · exact ⟨k, htr⟩

end TauCeti

namespace Real

/-- For any three positive real algebraic numbers $\alpha_0, \alpha_1, \alpha_2 > 0$ whose real
logarithms are $\mathbb{Q}$-linearly independent and any irrational $\beta \in \mathbb{R}$, at
least one of the real powers $\alpha_0^\beta, \alpha_1^\beta, \alpha_2^\beta$ is transcendental
over $\mathbb{Q}$. -/
theorem exists_transcendental_rpow_of_linearIndependent_log
    {α : Fin 3 → ℝ} {β : ℝ} (hpos : ∀ k, 0 < α k) (halg : ∀ k, IsAlgebraic ℚ (α k))
    (hli : LinearIndependent ℚ (fun k ↦ Real.log (α k))) (hβ : Irrational β) :
    ∃ k : Fin 3, Transcendental ℚ ((α k) ^ β) := by
  have hl : ∀ k : Fin 3, (Real.log (α k) : ℂ) ∈ TauCeti.algebraicLogs := by
    intro k
    rw [TauCeti.mem_algebraicLogs, ← Complex.ofReal_exp, Real.exp_log (hpos k)]
    exact (halg k).algebraMap
  have hβC : ∀ q : ℚ, (β : ℂ) ≠ q := fun q hq ↦
    hβ ⟨q, Complex.ofReal_injective (by simpa using hq.symm)⟩
  obtain ⟨k, htr⟩ := TauCeti.exists_transcendental_exp_mul_of_linearIndependent_algebraicLogs
    hl (linearIndependent_rat_ofReal hli) hβC
  refine ⟨k, (transcendental_algebraMap_iff Complex.ofReal_injective).mp ?_⟩
  change Transcendental ℚ (((α k) ^ β : ℝ) : ℂ)
  have hpow : (((α k) ^ β : ℝ) : ℂ) = Complex.exp ((β : ℂ) * (Real.log (α k) : ℂ)) := by
    rw [Real.rpow_def_of_pos (hpos k), mul_comm, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [hpow]
  exact htr

/-- For any three distinct prime numbers $p_0, p_1, p_2$ and any irrational $\beta \in \mathbb{R}$,
at least one of the real powers $p_0^\beta, p_1^\beta, p_2^\beta$ is transcendental over
$\mathbb{Q}$. -/
theorem exists_transcendental_prime_rpow {p : Fin 3 → ℕ} {β : ℝ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) (hβ : Irrational β) :
    ∃ k : Fin 3, Transcendental ℚ ((p k : ℝ) ^ β) :=
  exists_transcendental_rpow_of_linearIndependent_log
    (fun k ↦ Nat.cast_pos.mpr (hp k).pos)
    (fun k ↦ isAlgebraic_natCast (p k))
    (linearIndependent_rat_log_of_prime hp hinj)
    hβ

/-- For every irrational real number $\beta \in \mathbb{R}$, at least one of $2^\beta$, $3^\beta$,
and $5^\beta$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_two_three_five_rpow {β : ℝ} (hβ : Irrational β) :
    Transcendental ℚ ((2 : ℝ) ^ β) ∨ Transcendental ℚ ((3 : ℝ) ^ β) ∨
      Transcendental ℚ ((5 : ℝ) ^ β) := by
  obtain ⟨k, htr⟩ := exists_transcendental_prime_rpow prime_two_three_five
    injective_two_three_five hβ
  fin_cases k
  · exact Or.inl (by simpa using htr)
  · exact Or.inr (Or.inl (by simpa using htr))
  · exact Or.inr (Or.inr (by simpa using htr))

/-- For every irrational real number $\beta \in \mathbb{R}$, at least one of $2^\beta$, $3^\beta$,
and $5^\beta$ is irrational. -/
theorem exists_irrational_two_three_five_rpow {β : ℝ} (hβ : Irrational β) :
    Irrational ((2 : ℝ) ^ β) ∨ Irrational ((3 : ℝ) ^ β) ∨ Irrational ((5 : ℝ) ^ β) := by
  rcases exists_transcendental_two_three_five_rpow hβ with h2 | h3 | h5
  · exact Or.inl h2.irrational
  · exact Or.inr (Or.inl h3.irrational)
  · exact Or.inr (Or.inr h5.irrational)

/-- For any three multiplicatively independent positive real algebraic numbers
$\alpha_0, \alpha_1, \alpha_2 > 0$ (meaning $\prod_k \alpha_k^{m_k} \ne 1$ for every nonzero
$m : \mathrm{Fin}\,3 \to \mathbb{Z}$) and any irrational $\beta \in \mathbb{R}$, at least one of
$\alpha_0^\beta, \alpha_1^\beta, \alpha_2^\beta$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_rpow_of_prod_zpow_ne_one {α : Fin 3 → ℝ} {β : ℝ}
    (hpos : ∀ k, 0 < α k) (halg : ∀ k, IsAlgebraic ℚ (α k))
    (hmul : ∀ m : Fin 3 → ℤ, m ≠ 0 → (∏ k : Fin 3, (α k) ^ (m k)) ≠ 1)
    (hβ : Irrational β) :
    ∃ k : Fin 3, Transcendental ℚ ((α k) ^ β) := by
  have hli : LinearIndependent ℚ (fun k ↦ Real.log (α k)) := by
    rw [Real.linearIndependent_rat_log_iff_prod_zpow hpos]
    intro m hm
    by_contra hm0
    have hfun : (fun k ↦ m k) ≠ 0 := fun h ↦ hm0 (Finsupp.ext (congrFun h))
    apply hmul (fun k ↦ m k) hfun
    rw [← hm]
    symm
    exact Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, zpow_zero]
  exact exists_transcendental_rpow_of_linearIndependent_log hpos halg hli hβ

/-- For any $n \ge 3$, any injective $n$-tuple $p : \mathrm{Fin}\,n \to \mathbb{N}$ of prime
numbers, and any irrational $\beta \in \mathbb{R}$, at least one of the real powers $(p_k)^\beta$
is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_prime_rpow_of_three_le {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℕ} {β : ℝ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) (hβ : Irrational β) :
    ∃ k : Fin n, Transcendental ℚ ((p k : ℝ) ^ β) := by
  obtain ⟨k, htr⟩ := exists_transcendental_prime_rpow (p := p ∘ Fin.castLE hn)
    (fun k ↦ hp (Fin.castLE hn k)) (hinj.comp (Fin.castLE_injective hn)) hβ
  exact ⟨Fin.castLE hn k, htr⟩

/-- For every irrational real number $\beta \in \mathbb{R}$, the three real powers $2^\beta$,
$3^\beta$, and $5^\beta$ cannot all be rational. -/
theorem not_forall_mem_range_ratCast_two_three_five_rpow {β : ℝ} (hβ : Irrational β) :
    ¬ (∀ k : Fin 3, ((![2, 3, 5] k : ℝ) ^ β) ∈ Set.range ((↑) : ℚ → ℝ)) := by
  intro hall
  rcases exists_irrational_two_three_five_rpow hβ with h2 | h3 | h5
  · exact h2 (by simpa using hall 0)
  · exact h3 (by simpa using hall 1)
  · exact h5 (by simpa using hall 2)

end Real

namespace Complex

/-- **Six exponentials theorem (general `Fintype` $(r \times c)$ form with $r \ge 2, c \ge 3$)**:
for any finite index types `ι` and `κ` with `2 ≤ Fintype.card ι` and `3 ≤ Fintype.card κ`, and any
$\mathbb{Q}$-linearly independent families $x : \iota \to \mathbb{C}$ and $y : \kappa \to
\mathbb{C}$, at least one exponential $\exp(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_of_card_two_three {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → ℂ} {y : κ → ℂ} (hι : 2 ≤ Fintype.card ι) (hκ : 3 ≤ Fintype.card κ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (j : ι) (k : κ), Transcendental ℚ (Complex.exp (x j * y k)) := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hx' : LinearIndependent ℚ (x ∘ eι.symm) := hx.comp eι.symm eι.symm.injective
  have hy' : LinearIndependent ℚ (y ∘ eκ.symm) := hy.comp eκ.symm eκ.symm.injective
  obtain ⟨j, k, htr⟩ := AddChar.hasMatrixExponentials_iff.mp
    (hasMatrixExponentials_expAddChar_of_two_three hι hκ) (x ∘ eι.symm) (y ∘ eκ.symm) hx' hy'
  exact ⟨eι.symm j, eκ.symm k, by simpa only [expAddChar_apply, Function.comp_apply] using htr⟩

/-- **Six exponentials theorem (general `Fintype` $(r \times c)$ form with $r \ge 3, c \ge 2$)**:
for any finite index types `ι` and `κ` with `3 ≤ Fintype.card ι` and `2 ≤ Fintype.card κ`, and any
$\mathbb{Q}$-linearly independent families $x : \iota \to \mathbb{C}$ and $y : \kappa \to
\mathbb{C}$, at least one exponential $\exp(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_of_card_three_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → ℂ} {y : κ → ℂ} (hι : 3 ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (j : ι) (k : κ), Transcendental ℚ (Complex.exp (x j * y k)) := by
  obtain ⟨k, j, htr⟩ := exists_transcendental_exp_mul_of_card_two_three hκ hι hy hx
  exact ⟨j, k, by rwa [mul_comm]⟩

/-- **Complex power form of the six exponentials theorem**: for any three nonzero complex algebraic
numbers $\alpha_0, \alpha_1, \alpha_2 \in \mathbb{C} \setminus \{0\}$ whose principal complex
logarithms are $\mathbb{Q}$-linearly independent and any $\beta \in \mathbb{C}$ with $(1, \beta)$
linearly independent over $\mathbb{Q}$, at least one complex power $\alpha_k^\beta$ is
transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_cpow_of_linearIndependent_log {α : Fin 3 → ℂ} {β : ℂ}
    (hα0 : ∀ k, α k ≠ 0) (halg : ∀ k, IsAlgebraic ℚ (α k))
    (hli : LinearIndependent ℚ (fun k ↦ Complex.log (α k)))
    (hβ : LinearIndependent ℚ ![(1 : ℂ), β]) :
    ∃ k : Fin 3, Transcendental ℚ ((α k) ^ β) := by
  have hl : ∀ k : Fin 3, Complex.log (α k) ∈ TauCeti.algebraicLogs := fun k ↦ by
    rw [TauCeti.mem_algebraicLogs, Complex.exp_log (hα0 k)]
    exact halg k
  have hβ_ne : ∀ q : ℚ, β ≠ q := by
    intro q hq
    exact (LinearIndependent.pair_iff' one_ne_zero).mp hβ q (by simpa [Rat.smul_def] using hq.symm)
  obtain ⟨k, htr⟩ := TauCeti.exists_transcendental_exp_mul_of_linearIndependent_algebraicLogs
    hl hli hβ_ne
  refine ⟨k, ?_⟩
  rwa [Complex.cpow_def_of_ne_zero (hα0 k), mul_comm]

end Complex
