module

public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues

/-!
# Quadratic Character Convolutions and Square-Support Corrections

This module provides reusable arithmetic identities and Dirichlet tail bounds for mean-square
asymptotics of binary quadratic forms under standard Lean axioms:

* `ModularForm.quadCharArith`: arithmetic function wrapper for `TauCeti.kroneckerSym D`.
* `ModularForm.quadSqCorr`: multiplicative correction factor supported on squares `m^2` and
  `p₀ * r^2` (`p₀ ∤ m, r`), satisfying the Euler-product identity
  `((ζ * χ_D).pmul (ζ * χ_D)) = ((ζ * ζ) * (χ_D ^ 2)) * quadSqCorr p₀`.
* `ModularForm.abs_sum_quadSqCorr_div_sub_le`: explicit `O(1 / √x)` convergence of
  `∑_{1 ≤ n ≤ x} quadSqCorr p₀ n / n` to `6 / (π^2 * (1 + 1 / p₀))` via Möbius inversion and
  `hasSum_zeta_two`.
* `ModularForm.sum_abs_quadSqCorr_div_le`, `ModularForm.sum_abs_quadSqCorr_mul_log_div_le`:
  uniform `O(1)` bounds on `∑_{1 ≤ n ≤ x} |quadSqCorr p₀ n| / n` and
  `∑_{1 ≤ n ≤ x} |quadSqCorr p₀ n| * (log n / n)`.

## Main declarations

* `ModularForm.quadCharArith`, `ModularForm.quadSqCorr`
* `ModularForm.pmul_zeta_mul_quadChar_eq`
* `ModularForm.abs_sum_quadSqCorr_div_sub_le`
* `ModularForm.sum_abs_quadSqCorr_div_le`, `ModularForm.sum_abs_quadSqCorr_mul_log_div_le`

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius Topology Real

namespace ModularForm

/-- Arithmetic function wrapper for the Kronecker symbol `TauCeti.kroneckerSym D`. -/
noncomputable def quadCharArith (D : ℤ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (TauCeti.kroneckerSym D (n : ℤ) : ℝ)
  map_zero' := rfl

theorem quadCharArith_def (D : ℤ) (n : ℕ) :
    quadCharArith D n = if n = 0 then 0 else (TauCeti.kroneckerSym D (n : ℤ) : ℝ) := rfl

theorem quadCharArith_apply (D : ℤ) {n : ℕ} (hn : n ≠ 0) :
    quadCharArith D n = (TauCeti.kroneckerSym D (n : ℤ) : ℝ) := by
  simp [quadCharArith, hn]

/-- The Kronecker arithmetic function `quadCharArith D` has absolute value at most `1`. -/
theorem abs_quadCharArith_le_one (D : ℤ) (n : ℕ) : |quadCharArith D n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [quadCharArith]
  rw [quadCharArith_apply D hn0]
  rcases TauCeti.kroneckerSym_trichotomy D (n : ℤ) with h | h | h <;> simp [h]

/-- For `D ≠ -1`, `quadCharArith D` is a multiplicative arithmetic function. -/
theorem isMultiplicative_quadCharArith {D : ℤ} (hD : D ≠ -1) :
    (quadCharArith D).IsMultiplicative := by
  refine ⟨by simp [quadCharArith], fun {m n} _ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [quadCharArith]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [quadCharArith]
  rw [quadCharArith_apply D (mul_ne_zero hm0 hn0), quadCharArith_apply D hm0,
    quadCharArith_apply D hn0]
  push_cast
  rw [TauCeti.kroneckerSym_mul_right_of_ne_neg_one hD (m : ℤ) (n : ℤ)]
  push_cast
  rfl

private theorem mul_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_nbij' (fun x ↦ x.1.factorization p) (fun i ↦ (p ^ i, p ^ (k - i)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxy, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨i, _, hxi⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hxy.symm⟩
    rw [hxi, hp.factorization_pow, Finsupp.single_eq_same]
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.mem_divisorsAntidiagonal, ← pow_add, Nat.add_sub_of_le hik]
    exact ⟨rfl, pow_ne_zero k hp.ne_zero⟩
  · intro x hx
    obtain ⟨hxy, hpk⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨i, hi, hxi⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hxy.symm⟩
    have hpi : x.1.factorization p = i := by
      rw [hxi, hp.factorization_pow, Finsupp.single_eq_same]
    rw [hpi, ← hxi]
    have hx10 : x.1 ≠ 0 := by intro h0; simp [h0] at hxy; exact hpk hxy.symm
    have hx2 : x.2 = p ^ (k - i) := by
      apply mul_left_cancel₀ hx10
      rw [hxy, hxi, ← pow_add, Nat.add_sub_of_le hi]
    exact Prod.ext rfl hx2.symm
  · intro i _; rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro x hx
    obtain ⟨hxy, hpk⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨i, hi, hxi⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hxy.symm⟩
    have hpi : x.1.factorization p = i := by
      rw [hxi, hp.factorization_pow, Finsupp.single_eq_same]
    rw [hpi, ← hxi]
    have hx10 : x.1 ≠ 0 := by intro h0; simp [h0] at hxy; exact hpk hxy.symm
    have hx2 : x.2 = p ^ (k - i) := by
      apply mul_left_cancel₀ hx10
      rw [hxy, hxi, ← pow_add, Nat.add_sub_of_le hi]
    rw [hx2]

/-- Multiplicative Euler-product correction factor at prime `p₀` relating `(ζ * χ_D)^2` to
`(ζ * ζ) * (χ_D * χ_D)`. -/
noncomputable def quadSqCorr (p₀ : ℕ) : ArithmeticFunction ℝ where
  toFun n :=
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      if p = p₀ then (if n.factorization p = 1 then -1 else 0)
      else if n.factorization p = 2 then -1 else 0
  map_zero' := rfl

theorem quadSqCorr_def (p₀ n : ℕ) :
    quadSqCorr p₀ n =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors,
        if p = p₀ then (if n.factorization p = 1 then -1 else 0)
        else if n.factorization p = 2 then -1 else 0 := rfl

/-- The square-support correction factor `quadSqCorr p₀` is multiplicative for every `p₀ : ℕ`. -/
theorem isMultiplicative_quadSqCorr (p₀ : ℕ) :
    (quadSqCorr p₀).IsMultiplicative := by
  refine ⟨by simp [quadSqCorr_def], fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [quadSqCorr_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [quadSqCorr_def]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [quadSqCorr_def, quadSqCorr_def, quadSqCorr_def, ite_eq_right hmn0, ite_eq_right hm0,
    ite_eq_right hn0, hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  have hfac_m (p : ℕ) (hp : p ∈ m.primeFactors) : (m * n).factorization p = m.factorization p := by
    have hp_not_n : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul hm0 hn0, add_apply,
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hp_not_n (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩),
      add_zero]
  have hfac_n (p : ℕ) (hp : p ∈ n.primeFactors) : (m * n).factorization p = n.factorization p := by
    have hp_not_m : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul hm0 hn0, add_apply,
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hp_not_m (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩),
      zero_add]
  congr 1
  · exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac_m p hp]
  · exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac_n p hp]

/-- Evaluation of `quadSqCorr p₀` on prime powers `p ^ e` (`e ≥ 1`). -/
theorem quadSqCorr_prime_pow (p₀ : ℕ) {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    quadSqCorr p₀ (p ^ e) =
      if p = p₀ then (if e = 1 then -1 else 0) else if e = 2 then -1 else 0 := by
  rw [quadSqCorr_def, ite_eq_right (pow_ne_zero e hp.ne_zero), Nat.primeFactors_pow p (by omega),
    hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- Uniform bound `|quadSqCorr p₀ n| ≤ 1` for all `p₀, n : ℕ`. -/
theorem abs_quadSqCorr_le_one (p₀ n : ℕ) : |quadSqCorr p₀ n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [quadSqCorr_def, ite_eq_right hn0, Finset.abs_prod]
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s,
      |if p = p₀ then (if n.factorization p = 1 then (-1 : ℝ) else 0)
        else if n.factorization p = 2 then -1 else 0| ≤ 1) →
      (∏ p ∈ s, |if p = p₀ then (if n.factorization p = 1 then (-1 : ℝ) else 0)
        else if n.factorization p = 2 then -1 else 0|) ≤ 1 := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha1 := hs a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∏ p ∈ s, |if p = p₀ then (if n.factorization p = 1 then (-1 : ℝ) else 0)
          else if n.factorization p = 2 then -1 else 0| :=
        Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      have hs1 := ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
      nlinarith [abs_nonneg (if a = p₀ then (if n.factorization a = 1 then (-1 : ℝ) else 0)
        else if n.factorization a = 2 then -1 else 0)]
  exact hprod n.primeFactors fun p _ ↦ by split_ifs <;> norm_num

private theorem quadSqCorr_sq_of_not_dvd {p₀ : ℕ} {m : ℕ} (hm0 : m ≠ 0)
    (hm : ¬ p₀ ∣ m) : quadSqCorr p₀ (m ^ 2) = (μ m : ℝ) := by
  rw [quadSqCorr_def, ite_eq_right (pow_ne_zero 2 hm0), Nat.primeFactors_pow m (by decide)]
  by_cases hsf : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    have hfac1 (p : ℕ) (hp : p ∈ m.primeFactors) : m.factorization p = 1 := by
      have hle := (Nat.squarefree_iff_factorization_le_one hm0).mp hsf p
      have hge : 1 ≤ m.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm0
          (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hprod : (∏ p ∈ m.primeFactors,
        if p = p₀ then (if (m ^ 2).factorization p = 1 then (-1 : ℝ) else 0)
        else if (m ^ 2).factorization p = 2 then -1 else 0) =
        ∏ _p ∈ m.primeFactors, (-1 : ℝ) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hne : p ≠ p₀ := fun h ↦ hm (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have hfac2 : (m ^ 2).factorization p = 2 := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hfac1 p hp]
      rw [ite_eq_right hne, ite_eq_left hfac2]
    have hcf : ArithmeticFunction.cardFactors m = m.primeFactors.card := by
      rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
      simp only [Finsupp.sum, Nat.support_factorization]
      calc ∑ p ∈ m.primeFactors, m.factorization p
          = ∑ _p ∈ m.primeFactors, 1 := Finset.sum_congr rfl hfac1
        _ = m.primeFactors.card := by simp
    rw [hprod, Finset.prod_const, hcf]
    push_cast
    rfl
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero]
    rw [Nat.squarefree_iff_factorization_le_one hm0] at hsf
    push Not at hsf
    obtain ⟨p, hp_gt⟩ := hsf
    have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸
        Finsupp.mem_support_iff.mpr (by omega : m.factorization p ≠ 0)),
        Nat.dvd_of_factorization_pos (by omega), hm0⟩
    refine Finset.prod_eq_zero hpm ?_
    have hne : p ≠ p₀ := fun h ↦ hm (h ▸ Nat.dvd_of_mem_primeFactors hpm)
    have hfac_ne2 : (m ^ 2).factorization p ≠ 2 := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]; omega
    rw [ite_eq_right hne, ite_eq_right hfac_ne2]

/-- Support decomposition of `quadSqCorr p₀ n` (`n ≥ 1`) into `μ(m)` at `n = m^2` (`p₀ ∤ m`) and
`-μ(r)` at `n = p₀ * r^2` (`p₀ ∤ r`). -/
theorem quadSqCorr_eq_ite_moebius {p₀ : ℕ} (hp₀ : p₀.Prime) {n : ℕ} (hn : 1 ≤ n) :
    quadSqCorr p₀ n =
      (if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
          (μ (Nat.sqrt n) : ℝ) else 0) +
        (if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
            n = p₀ * Nat.sqrt (n / p₀) ^ 2 then
          -(μ (Nat.sqrt (n / p₀)) : ℝ) else 0) := by
  have hn0 : n ≠ 0 := by omega
  by_cases h1 : 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2
  · have ⟨hm1, hm_nd, heq⟩ := h1
    have h2 : ¬ (1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
        n = p₀ * Nat.sqrt (n / p₀) ^ 2) := by
      rintro ⟨_, _, heq2⟩
      exact hm_nd (hp₀.dvd_of_dvd_pow ⟨Nat.sqrt (n / p₀) ^ 2, heq.symm.trans heq2⟩)
    rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    conv_lhs => rw [heq]
    exact quadSqCorr_sq_of_not_dvd (by omega) hm_nd
  · rw [ite_eq_right h1, zero_add]
    by_cases h2 : 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
        n = p₀ * Nat.sqrt (n / p₀) ^ 2
    · have ⟨hr1, hr_nd, heq2⟩ := h2
      rw [ite_eq_left h2]
      conv_lhs => rw [heq2]
      have hcop : p₀.Coprime (Nat.sqrt (n / p₀) ^ 2) :=
        (hp₀.coprime_iff_not_dvd.mpr hr_nd).pow_right 2
      have hp1 : quadSqCorr p₀ p₀ = -1 := by
        simpa using quadSqCorr_prime_pow p₀ hp₀ (le_rfl : 1 ≤ 1)
      rw [(isMultiplicative_quadSqCorr p₀).map_mul_of_coprime hcop, hp1,
        quadSqCorr_sq_of_not_dvd (by omega) hr_nd]
      ring
    · rw [ite_eq_right h2]
      by_contra hne0
      rw [quadSqCorr_def, ite_eq_right hn0] at hne0
      replace hne0 := Finset.prod_ne_zero_iff.mp hne0
      have hpow : ∀ p ∈ n.primeFactors,
          p = p₀ ∧ n.factorization p = 1 ∨ p ≠ p₀ ∧ n.factorization p = 2 := by
        intro p hp
        have hp_ne := hne0 p hp
        by_cases hpp : p = p₀
        · rw [ite_eq_left hpp] at hp_ne
          by_cases h1 : n.factorization p = 1
          · exact Or.inl ⟨hpp, h1⟩
          · simp [h1] at hp_ne
        · rw [ite_eq_right hpp] at hp_ne
          by_cases h2 : n.factorization p = 2
          · exact Or.inr ⟨hpp, h2⟩
          · simp [h2] at hp_ne
      have hdvd_mem (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hd : p₀ ∣ ∏ p ∈ s, p) :
          p₀ ∈ s := by
        induction s using Finset.induction with
        | empty => simp only [Finset.prod_empty] at hd; exact absurd hd hp₀.not_dvd_one
        | @insert a s has ih =>
          rw [Finset.prod_insert has] at hd
          rcases hp₀.dvd_mul.mp hd with ha | hs'
          · have ha_p := hs a (Finset.mem_insert_self a s)
            rw [(Nat.prime_dvd_prime_iff_eq hp₀ ha_p).mp ha]
            exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem
              (ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)) hs')
      by_cases hp₀_mem : p₀ ∈ n.primeFactors
      · let r := ∏ p ∈ n.primeFactors.erase p₀, p
        have hr1 : 1 ≤ r := Finset.prod_pos fun p hp ↦
          (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
        have hr_nd : ¬ p₀ ∣ r := fun hd ↦ (Finset.mem_erase.mp (hdvd_mem _ (fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) hd)).1 rfl
        have hmul := Nat.prod_factorization_pow_eq_self hn0
        have hnr : n = p₀ * r ^ 2 := by
          rw [← hmul]
          simp only [Finsupp.prod, Nat.support_factorization]
          rw [← Finset.mul_prod_erase n.primeFactors _ hp₀_mem]
          rcases hpow p₀ hp₀_mem with ⟨_, h1p⟩ | ⟨habs, _⟩
          · rw [h1p, pow_one]
            congr 1
            calc ∏ x ∈ n.primeFactors.erase p₀, x ^ n.factorization x
                = ∏ x ∈ n.primeFactors.erase p₀, x ^ 2 := by
                  refine Finset.prod_congr rfl fun p hp ↦ ?_
                  obtain ⟨hpp, hne⟩ := Finset.mem_erase.mp hp
                  rcases hpow p hne with ⟨rfl, _⟩ | ⟨_, h2p⟩
                  · exact absurd rfl hpp
                  · rw [h2p]
              _ = r ^ 2 := Finset.prod_pow _ _ _
          · exact absurd rfl habs
        rw [hnr, Nat.mul_div_cancel_left _ hp₀.pos, sq, Nat.sqrt_eq r, ← sq] at h2
        exact h2 ⟨hr1, hr_nd, rfl⟩
      · let m := ∏ p ∈ n.primeFactors, p
        have hm1 : 1 ≤ m := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
        have hm_nd : ¬ p₀ ∣ m := fun hd ↦ hp₀_mem
          (hdvd_mem _ (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hd)
        have hmul := Nat.prod_factorization_pow_eq_self hn0
        have hnm : n = m ^ 2 := by
          rw [← hmul]
          simp only [Finsupp.prod, Nat.support_factorization]
          calc ∏ p ∈ n.primeFactors, p ^ n.factorization p
              = ∏ p ∈ n.primeFactors, p ^ 2 := by
                refine Finset.prod_congr rfl fun p hp ↦ ?_
                rcases hpow p hp with ⟨rfl, _⟩ | ⟨_, h2p⟩
                · exact absurd hp hp₀_mem
                · rw [h2p]
            _ = m ^ 2 := Finset.prod_pow _ _ _
        rw [hnm, sq, Nat.sqrt_eq m, ← sq] at h1
        exact h1 ⟨hm1, hm_nd, rfl⟩

private theorem sum_range_pair_neg_one_pow (m : ℕ) :
    (∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (m - i)) =
      if Even m then ((m / 2 : ℕ) : ℝ) + 1 else 0 := by
  have hmid (k : ℕ) : (∑ i ∈ range (k + 1), ((i : ℝ) + 1) * (-1 : ℝ) ^ (k - i)) =
      ((k / 2 : ℕ) : ℝ) + 1 := by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hshift : (∑ i ∈ range (k + 1), ((i : ℝ) + 1) * (-1 : ℝ) ^ (k + 1 - i)) =
          - ∑ i ∈ range (k + 1), ((i : ℝ) + 1) * (-1 : ℝ) ^ (k - i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring
      rw [hshift, ihk]
      by_cases hk : Even k
      · obtain ⟨r, rfl⟩ := hk
        have h1 : (r + r) / 2 = r := by omega
        have h2 : (r + r + 1) / 2 = r := by omega
        rw [h1, h2]; push_cast; ring
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hk
        have h1 : (2 * r + 1) / 2 = r := by omega
        have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        rw [h1, h2]; push_cast; ring
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp; ring
    · have him := ih m (by omega)
      have hsplit : (∑ i ∈ range (m + 2 + 1),
          ((i : ℝ) + 1) * (((m + 2 - i : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (m + 2 - i)) =
          ∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1 + 2) * (-1 : ℝ) ^ (m - i) +
            (((m + 1 : ℕ) : ℝ) + 1) * 2 * (-1 : ℝ) + (((m + 2 : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_add, pow_zero, mul_one,
          show m + 2 - (m + 1) = 1 by omega, Nat.cast_one, one_add_one_eq_two, pow_one]
        congr 2
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show m + 2 - i = (m - i) + 2 by omega, pow_add,
          show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
        push_cast [Nat.cast_sub him']
        ring
      have hexpand : (∑ i ∈ range (m + 1),
          ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1 + 2) * (-1 : ℝ) ^ (m - i)) =
          (∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (m - i)) +
            2 * ∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (-1 : ℝ) ^ (m - i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit, hexpand, him, hmid m]
      by_cases hm : Even m
      · have hm2 : Even (m + 2) := by simpa [Nat.even_add] using hm
        rw [ite_eq_left hm, ite_eq_left hm2]
        obtain ⟨r, rfl⟩ := hm
        have hr1 : (r + r) / 2 = r := by omega
        have hr2 : (r + r + 2) / 2 = r + 1 := by omega
        rw [hr1, hr2]; push_cast; ring
      · have hm2 : ¬ Even (m + 2) := by simpa [Nat.even_add] using hm
        rw [ite_eq_right hm, ite_eq_right hm2]
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm
        have hr1 : (2 * r + 1) / 2 = r := by omega
        rw [hr1]; push_cast; ring

private theorem sum_range_pair_one (m : ℕ) :
    (∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1)) =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6 := by
  induction m with
  | zero => norm_num
  | succ m ihm =>
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_add, mul_one]
    have hstep : (∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (((m + 1 - i : ℕ) : ℝ) + 1)) =
        (∑ i ∈ range (m + 1), ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1)) +
          ∑ i ∈ range (m + 1), ((i : ℝ) + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 1 - i = (m - i) + 1 by omega]
      push_cast; ring
    have htri : (∑ i ∈ range (m + 1), ((i : ℝ) + 1)) = ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
      clear ihm hstep
      induction m with
      | zero => norm_num
      | succ k ihk => rw [Finset.sum_range_succ, ihk]; push_cast; ring
    rw [hstep, ihm, htri]
    push_cast
    ring

private theorem pmul_zeta_mul_quadChar_prime_pow {D : ℤ} {p₀ : ℕ} (hp₀ : p₀.Prime) (hDne : D ≠ -1)
    (hchar_p₀ : TauCeti.kroneckerSym D (p₀ : ℤ) = 0)
    (hchar_odd : ∀ {p : ℕ}, p.Prime → p ≠ p₀ →
      TauCeti.kroneckerSym D (p : ℤ) = 1 ∨ TauCeti.kroneckerSym D (p : ℤ) = -1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (((ζ : ArithmeticFunction ℝ) * quadCharArith D).pmul
        ((ζ : ArithmeticFunction ℝ) * quadCharArith D)) (p ^ k) =
      ((((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
        (quadCharArith D * quadCharArith D)) * quadSqCorr p₀) (p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [(isMultiplicative_quadCharArith hDne).map_one,
      (isMultiplicative_quadSqCorr p₀).map_one]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hχ0 : quadCharArith D 1 = 1 := (isMultiplicative_quadCharArith hDne).map_one
  have hχ_pow (i : ℕ) : quadCharArith D (p ^ i) = (quadCharArith D p) ^ i := by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [hχ0]
    · rw [quadCharArith_apply D (pow_ne_zero i hp.ne_zero), quadCharArith_apply D hp.ne_zero]
      push_cast
      rw [TauCeti.kroneckerSym_pow_right]
      push_cast
      rfl
  have hf_pk : ((ζ : ArithmeticFunction ℝ) * quadCharArith D) (p ^ k) =
      ∑ i ∈ range (k + 1), quadCharArith D p ^ i := by
    rw [mul_prime_pow _ _ hp k]
    calc ∑ i ∈ range (k + 1), (ζ : ArithmeticFunction ℝ) (p ^ i) * quadCharArith D (p ^ (k - i))
        = ∑ i ∈ range (k + 1), quadCharArith D p ^ (k - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
            ite_eq_right (pow_ne_zero i hp.ne_zero), Nat.cast_one, one_mul, hχ_pow]
      _ = ∑ i ∈ range (k + 1), quadCharArith D p ^ i := by
          simpa using Finset.sum_range_reflect (fun i ↦ quadCharArith D p ^ i) (k + 1)
  have hf_lhs : (((ζ : ArithmeticFunction ℝ) * quadCharArith D).pmul
      ((ζ : ArithmeticFunction ℝ) * quadCharArith D)) (p ^ k) =
      (∑ i ∈ range (k + 1), quadCharArith D p ^ i) ^ 2 := by
    rw [ArithmeticFunction.pmul_apply, hf_pk, sq]
  have hzz (m : ℕ) : ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) (p ^ m) =
      (m : ℝ) + 1 := by
    rw [mul_prime_pow _ _ hp m]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    have hterm (i : ℕ) (_ : i ∈ range (m + 1)) :
        ((if p ^ i = 0 then (0 : ℝ) else 1) * if p ^ (m - i) = 0 then 0 else 1) = 1 := by
      rw [ite_eq_right (pow_ne_zero i hp.ne_zero), ite_eq_right (pow_ne_zero (m - i) hp.ne_zero),
        one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hcc (m : ℕ) : (quadCharArith D * quadCharArith D) (p ^ m) =
      ((m : ℝ) + 1) * quadCharArith D p ^ m := by
    rw [mul_prime_pow _ _ hp m]
    have hterm (i : ℕ) (hi : i ∈ range (m + 1)) :
        quadCharArith D (p ^ i) * quadCharArith D (p ^ (m - i)) = quadCharArith D p ^ m := by
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hχ_pow i, hχ_pow (m - i), ← pow_add, Nat.add_sub_of_le him]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hzzcc (m : ℕ) : (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
      (quadCharArith D * quadCharArith D)) (p ^ m) =
      ∑ i ∈ range (m + 1),
        ((i : ℝ) + 1) * (((m - i : ℕ) : ℝ) + 1) * quadCharArith D p ^ (m - i) := by
    rw [mul_prime_pow _ _ hp m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hzz i, hcc (m - i)]; ring
  rw [hf_lhs, mul_prime_pow _ _ hp k]
  by_cases hpp : p = p₀
  · rw [hpp] at hzzcc
    rw [hpp]
    have hχp : quadCharArith D p₀ = 0 := by
      rw [quadCharArith_apply D hp₀.ne_zero, hchar_p₀, Int.cast_zero]
    have hsum_lhs : (∑ i ∈ range (k + 1), quadCharArith D p₀ ^ i) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, hχp]
      simp [Finset.sum_eq_zero]
    rw [hsum_lhs, one_pow]
    have hzzcc_p₀ (m : ℕ) : (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
        (quadCharArith D * quadCharArith D)) (p₀ ^ m) = (m : ℝ) + 1 := by
      rw [hzzcc m, Finset.sum_eq_single m]
      · simp [hχp]
      · intro j hj hjm
        have hjm' : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
        rw [hχp, zero_pow (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
    have hq_split : ∀ i ∈ range (k + 1),
        (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
          (quadCharArith D * quadCharArith D)) (p₀ ^ i) * quadSqCorr p₀ (p₀ ^ (k - i)) =
        if i = k then (k : ℝ) + 1 else if i + 1 = k then -((k : ℝ)) else 0 := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases eq_or_lt_of_le hik with rfl | hilt
      · simp [hzzcc_p₀, (isMultiplicative_quadSqCorr p₀).map_one]
      · have hki1 : 1 ≤ k - i := by omega
        rw [quadSqCorr_prime_pow p₀ hp₀ hki1, ite_eq_left rfl]
        by_cases hi1k : i + 1 = k
        · have hki : k - i = 1 := by omega
          rw [ite_eq_right (by omega : i ≠ k), ite_eq_left hi1k, hki, ite_eq_left rfl, hzzcc_p₀ i]
          have his : i = k - 1 := by omega
          subst his
          push_cast [Nat.cast_sub hk1]
          ring
        · have hki2 : k - i ≠ 1 := by omega
          rw [ite_eq_right (by omega : i ≠ k), ite_eq_right hi1k, ite_eq_right hki2, mul_zero]
    rw [Finset.sum_congr rfl hq_split]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    rw [Finset.sum_range_succ, ite_eq_left rfl, hk_eq, Finset.sum_range_succ]
    have hprev : (∑ i ∈ range (k - 1),
        if i = k - 1 + 1 then (((k - 1 + 1 : ℕ) : ℝ) + 1)
        else if i + 1 = k - 1 + 1 then -((k - 1 + 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < k - 1 := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast [Nat.cast_sub hk1] at hprev ⊢
    rw [hprev, zero_add, ite_eq_left rfl, ite_eq_right (by omega : k - 1 ≠ k - 1 + 1)]
    ring
  · have hq_split : ∀ i ∈ range (k + 1),
        (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
          (quadCharArith D * quadCharArith D)) (p ^ i) * quadSqCorr p₀ (p ^ (k - i)) =
        if i = k then
          (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
            (quadCharArith D * quadCharArith D)) (p ^ k)
        else if i + 2 = k then
          -((((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
            (quadCharArith D * quadCharArith D)) (p ^ i))
        else 0 := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases eq_or_lt_of_le hik with rfl | hilt
      · simp [(isMultiplicative_quadSqCorr p₀).map_one]
      · have hki1 : 1 ≤ k - i := by omega
        rw [quadSqCorr_prime_pow p₀ hp hki1, ite_eq_right hpp]
        by_cases hi2k : i + 2 = k
        · have hki : k - i = 2 := by omega
          rw [ite_eq_right (by omega : i ≠ k), ite_eq_left hi2k, hki, ite_eq_left rfl, mul_neg_one]
        · have hki2 : k - i ≠ 2 := by omega
          rw [ite_eq_right (by omega : i ≠ k), ite_eq_right hi2k, ite_eq_right hki2, mul_zero]
    rw [Finset.sum_congr rfl hq_split]
    rcases hchar_odd hp hpp with h1 | hm1
    · have hχp : quadCharArith D p = 1 := by
        rw [quadCharArith_apply D hp.ne_zero, h1, Int.cast_one]
      have hsum_lhs : (∑ i ∈ range (k + 1), quadCharArith D p ^ i) = (k : ℝ) + 1 := by
        simp [hχp]
      have hzzcc_1 (m : ℕ) : (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
          (quadCharArith D * quadCharArith D)) (p ^ m) =
          ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6 := by
        rw [hzzcc m]; simp only [hχp, one_pow, mul_one]; exact sum_range_pair_one m
      rw [hsum_lhs]
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [ite_eq_right (by omega : 0 ≠ 1),
          ite_eq_right (by omega : 0 + 2 ≠ 1), hzzcc_1]
        norm_num
      · rw [Finset.sum_range_succ, ite_eq_left rfl]
        have hprev : (∑ i ∈ range k,
            if i = k then (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
              (quadCharArith D * quadCharArith D)) (p ^ k)
            else if i + 2 = k then -((((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
              (quadCharArith D * quadCharArith D)) (p ^ i))
            else 0) =
            -((((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
              (quadCharArith D * quadCharArith D)) (p ^ (k - 2))) := by
          rw [Finset.sum_eq_single (k - 2)]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          · intro i hi _; have := Finset.mem_range.mp hi
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [hprev, hzzcc_1 k, hzzcc_1 (k - 2)]
        push_cast [Nat.cast_sub hk2]; ring
    · have hχp : quadCharArith D p = -1 := by
        rw [quadCharArith_apply D hp.ne_zero, hm1]; norm_num
      have hsum_lhs : (∑ i ∈ range (k + 1), quadCharArith D p ^ i) =
          if Even k then 1 else 0 := by
        rw [hχp]
        clear hq_split hk0 hk1 hf_pk hf_lhs
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          by_cases hm : Even m
          · have hsm : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
            rw [ite_eq_left hm, ite_eq_right hsm, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hsm)]
            ring
          · have hsm : Even (m + 1) := Nat.even_add_one.mpr hm
            rw [ite_eq_right hm, ite_eq_left hsm, Even.neg_one_pow hsm]
            ring
      have hzzcc_m1 (m : ℕ) : (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
          (quadCharArith D * quadCharArith D)) (p ^ m) =
          if Even m then ((m / 2 : ℕ) : ℝ) + 1 else 0 := by
        rw [hzzcc m]; simp only [hχp]; exact sum_range_pair_neg_one_pow m
      rw [hsum_lhs]
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [ite_eq_right (by omega : 0 ≠ 1),
          ite_eq_right (by omega : 0 + 2 ≠ 1), hzzcc_m1]
        norm_num
      · rw [Finset.sum_range_succ, ite_eq_left rfl]
        have hprev : (∑ i ∈ range k,
            if i = k then (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
              (quadCharArith D * quadCharArith D)) (p ^ k)
            else if i + 2 = k then -((((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
              (quadCharArith D * quadCharArith D)) (p ^ i))
            else 0) =
            -((((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
              (quadCharArith D * quadCharArith D)) (p ^ (k - 2))) := by
          rw [Finset.sum_eq_single (k - 2)]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          · intro i hi _; have := Finset.mem_range.mp hi
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [hprev, hzzcc_m1 k, hzzcc_m1 (k - 2)]
        by_cases hk_ev : Even k
        · have hk2_ev : Even (k - 2) := by
            obtain ⟨r, rfl⟩ := hk_ev; exact ⟨r - 1, by omega⟩
          rw [ite_eq_left hk_ev, ite_eq_left hk_ev, ite_eq_left hk2_ev, one_pow]
          obtain ⟨r, rfl⟩ := hk_ev
          have hr1 : (r + r) / 2 = r := by omega
          have hr2 : (r + r - 2) / 2 = r - 1 := by omega
          rw [hr1, hr2]; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
        · have hk2_nev : ¬ Even (k - 2) := by
            intro h; apply hk_ev; obtain ⟨r, hr⟩ := h; exact ⟨r + 1, by omega⟩
          rw [ite_eq_right hk_ev, ite_eq_right hk_ev, ite_eq_right hk2_nev]
          norm_num

/-- Pointwise-square convolution factorization `(ζ * χ_D)^2 = ((ζ * ζ) * (χ_D * χ_D)) * g_{p₀}`
for a quadratic Kronecker character ramified at a single prime `p₀`. -/
theorem pmul_zeta_mul_quadChar_eq {D : ℤ} {p₀ : ℕ} (hp₀ : p₀.Prime) (hDne : D ≠ -1)
    (hchar_p₀ : TauCeti.kroneckerSym D (p₀ : ℤ) = 0)
    (hchar_odd : ∀ {p : ℕ}, p.Prime → p ≠ p₀ →
      TauCeti.kroneckerSym D (p : ℤ) = 1 ∨ TauCeti.kroneckerSym D (p : ℤ) = -1) :
    (((ζ : ArithmeticFunction ℝ) * quadCharArith D).pmul
        ((ζ : ArithmeticFunction ℝ) * quadCharArith D)) =
      (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
        (quadCharArith D * quadCharArith D)) * quadSqCorr p₀ := by
  let f : ArithmeticFunction ℝ :=
    ((ζ : ArithmeticFunction ℝ) * quadCharArith D).pmul
      ((ζ : ArithmeticFunction ℝ) * quadCharArith D)
  let g : ArithmeticFunction ℝ :=
    (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
      (quadCharArith D * quadCharArith D)) * quadSqCorr p₀
  have hf_mult : f.IsMultiplicative :=
    ArithmeticFunction.IsMultiplicative.pmul
      (ArithmeticFunction.isMultiplicative_zeta.natCast.mul (isMultiplicative_quadCharArith hDne))
      (ArithmeticFunction.isMultiplicative_zeta.natCast.mul (isMultiplicative_quadCharArith hDne))
  have hg_mult : g.IsMultiplicative :=
    ((ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      ArithmeticFunction.isMultiplicative_zeta.natCast).mul
      ((isMultiplicative_quadCharArith hDne).mul
      (isMultiplicative_quadCharArith hDne))).mul (isMultiplicative_quadSqCorr p₀)
  exact (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f hf_mult g hg_mult).mpr
    fun p i hp ↦ pmul_zeta_mul_quadChar_prime_pow hp₀ hDne hchar_p₀ hchar_odd hp i

private theorem tsum_moebius_div_sq :
    ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 6 / π ^ 2 := by
  have hL := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius
    (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  have hz : LSeries (fun n : ℕ ↦ ((ζ n : ℕ) : ℂ)) 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
    rw [LSeries, ← hasSum_zeta_two.tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0]
  have hmu : LSeries (fun n : ℕ ↦ ((μ n : ℤ) : ℂ)) 2 =
      ((∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [LSeries.term_of_ne_zero hn0]
  have hre := congrArg Complex.re hL
  rw [hz, hmu, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hre
  have hpi : π ^ 2 / 6 ≠ 0 := by positivity
  have hinv : ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 1 / (π ^ 2 / 6) :=
    (eq_div_iff hpi).mpr (by linarith)
  rw [hinv]
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  field_simp

private theorem sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have hstrong : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1),
        Finset.Ico_add_one_right_eq_Icc]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) =
            1 / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; nlinarith
      linarith
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · exact (hstrong M (Nat.pos_of_ne_zero hM0)).trans
      (by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity])

private theorem sum_Ioc_inv_sq_le {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ m ∈ Ioc K N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hstep : ∀ m ∈ Ioc K N,
      (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    have hm_gt : K < m := (Finset.mem_Ioc.mp hm).1
    have hm1 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hdiff : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) =
        1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
      field_simp; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  have htele : ∑ m ∈ Ioc K N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
      1 / (K : ℝ) - 1 / (N : ℝ) := by
    clear hstep
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ih =>
      rw [Finset.sum_Ioc_succ_top hKN, ih, Nat.add_sub_cancel]
      ring
  calc ∑ m ∈ Ioc K N, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Ioc K N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := Finset.sum_le_sum hstep
    _ = 1 / (K : ℝ) - 1 / (N : ℝ) := htele
    _ ≤ 1 / (K : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- Quantitative $O_{p_0}(x^{-1/2})$ convergence of $\sum_{1 \le n \le \lfloor x \rfloor}
g_{p_0}(n) / n$ to $6 / (\pi^2 (1 + 1 / p_0))$ for prime $p_0$ and $x \ge 1$. -/
theorem abs_sum_quadSqCorr_div_sub_le {p₀ : ℕ} (hp₀ : p₀.Prime) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ) -
          6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))| ≤ C / √x := by
  classical
  let f_cop (m : ℕ) : ℝ := if p₀ ∣ m then 0 else (μ m : ℝ) / (m : ℝ) ^ 2
  have hf_abs (m : ℕ) : |f_cop m| ≤ 1 / (m : ℝ) ^ 2 := by
    dsimp [f_cop]
    split_ifs
    · simp
    · rw [abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
  have hsum_cop : Summable f_cop :=
    hasSum_zeta_two.summable.of_norm_bounded fun m ↦ by simpa [Real.norm_eq_abs] using hf_abs m
  have hsplit_N (N : ℕ) :
      (∑ m ∈ Icc 1 N, (μ m : ℝ) / (m : ℝ) ^ 2) =
        (∑ m ∈ Icc 1 N, f_cop m) - (1 / (p₀ : ℝ) ^ 2) * ∑ r ∈ Icc 1 (N / p₀), f_cop r := by
    have hsplit_part : (∑ m ∈ Icc 1 N, (μ m : ℝ) / (m : ℝ) ^ 2) =
        (∑ m ∈ Icc 1 N, f_cop m) +
          ∑ m ∈ (Icc 1 N).filter (fun m ↦ p₀ ∣ m), (μ m : ℝ) / (m : ℝ) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun m ↦ p₀ ∣ m)
        (fun m ↦ (μ m : ℝ) / (m : ℝ) ^ 2), add_comm]
      congr 1
      have hfilt : (∑ m ∈ (Icc 1 N).filter (fun m ↦ ¬ p₀ ∣ m), (μ m : ℝ) / (m : ℝ) ^ 2) =
          ∑ m ∈ Icc 1 N, f_cop m := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [f_cop]; split_ifs with h <;> simp
      exact hfilt
    have hmul_sum : (∑ m ∈ (Icc 1 N).filter (fun m ↦ p₀ ∣ m), (μ m : ℝ) / (m : ℝ) ^ 2) =
        -(1 / (p₀ : ℝ) ^ 2) * ∑ r ∈ Icc 1 (N / p₀), f_cop r := by
      have hbij : (∑ m ∈ (Icc 1 N).filter (fun m ↦ p₀ ∣ m), (μ m : ℝ) / (m : ℝ) ^ 2) =
          ∑ r ∈ Icc 1 (N / p₀), (μ (p₀ * r) : ℝ) / ((p₀ * r : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_nbij' (fun m ↦ m / p₀) (fun r ↦ p₀ * r) ?_ ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
          have hpm := (Finset.mem_filter.mp hm).2
          refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmN⟩
          exact Nat.div_pos (Nat.le_of_dvd hm1 hpm) hp₀.pos
        · intro r hr
          obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p₀ r⟩
          · exact Nat.mul_pos hp₀.pos hr1
          · exact (Nat.mul_le_mul_left p₀ hrN).trans (Nat.mul_div_le N p₀)
        · intro m hm; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
        · intro r _; exact Nat.mul_div_cancel_left r hp₀.pos
        · intro m hm; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [f_cop]
      by_cases hpr : p₀ ∣ r
      · rw [ite_eq_left hpr, mul_zero]
        have hsq : ¬ Squarefree (p₀ * r) := by
          intro hsf
          exact hp₀.ne_one (Nat.isUnit_iff.mp (hsf p₀ (mul_dvd_mul_left p₀ hpr)))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      · rw [ite_eq_right hpr]
        have hcop : p₀.Coprime r := hp₀.coprime_iff_not_dvd.mpr hpr
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp₀]
        push_cast; ring
    rw [hsplit_part, hmul_sum]; ring
  have hlim_all : Tendsto (fun N : ℕ ↦ ∑ m ∈ Icc 1 N, (μ m : ℝ) / (m : ℝ) ^ 2)
      atTop (𝓝 (6 / π ^ 2)) := by
    have h0 : Summable (fun m : ℕ ↦ (μ m : ℝ) / (m : ℝ) ^ 2) :=
      hasSum_zeta_two.summable.of_norm_bounded fun m ↦ by
        simp only [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))) (sq_nonneg _)
    have ht := (tendsto_add_atTop_iff_nat 1).mpr h0.hasSum.tendsto_sum_nat
    rw [tsum_moebius_div_sq] at ht
    refine ht.congr fun N ↦ ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    simp only [Nat.succ_eq_add_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, zero_add, Finset.Ico_add_one_right_eq_Icc]
  have hlim_cop : Tendsto (fun N : ℕ ↦ ∑ m ∈ Icc 1 N, f_cop m) atTop (𝓝 (∑' m : ℕ, f_cop m)) := by
    have ht := (tendsto_add_atTop_iff_nat 1).mpr hsum_cop.hasSum.tendsto_sum_nat
    refine ht.congr fun N ↦ ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    simp [f_cop, Finset.Ico_add_one_right_eq_Icc]
  have hlim_cop_div : Tendsto (fun N : ℕ ↦ ∑ r ∈ Icc 1 (N / p₀), f_cop r)
      atTop (𝓝 (∑' m : ℕ, f_cop m)) :=
    hlim_cop.comp (Nat.tendsto_div_const_atTop hp₀.ne_zero)
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      (∑ m ∈ Icc 1 N, f_cop m) - (1 / (p₀ : ℝ) ^ 2) * ∑ r ∈ Icc 1 (N / p₀), f_cop r)
      atTop (𝓝 ((1 - 1 / (p₀ : ℝ) ^ 2) * ∑' m : ℕ, f_cop m)) := by
    simpa [sub_mul, one_mul] using hlim_cop.sub (hlim_cop_div.const_mul _)
  have hp0_ge2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀.two_le
  have hp0_ne : 1 - 1 / (p₀ : ℝ) ^ 2 ≠ 0 := by
    have hsq4 : (4 : ℝ) ≤ (p₀ : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (p₀ : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq4
    linarith
  have hcop_val : ∑' m : ℕ, f_cop m = (6 / π ^ 2) / (1 - 1 / (p₀ : ℝ) ^ 2) := by
    have heq := tendsto_nhds_unique (hlim_all.congr hsplit_N) hlim_rhs
    exact eq_div_of_mul_eq hp0_ne (by linarith)
  have hL_eq : (1 - 1 / (p₀ : ℝ)) * ∑' m : ℕ, f_cop m = 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ))) := by
    rw [hcop_val]
    have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀.pos
    have hne : (1 + 1 / (p₀ : ℝ)) ≠ 0 := by positivity
    have hne2 : ((p₀ : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    field_simp
    ring
  have htail_cop (K : ℕ) (hK : 1 ≤ K) :
      |∑ m ∈ Icc 1 K, f_cop m - ∑' m : ℕ, f_cop m| ≤ 1 / (K : ℝ) := by
    have hlim_sub : Tendsto (fun N : ℕ ↦ ∑ m ∈ Ioc K N, f_cop m)
        atTop (𝓝 (∑' m : ℕ, f_cop m - ∑ m ∈ Icc 1 K, f_cop m)) := by
      have h := hlim_cop.sub_const (∑ m ∈ Icc 1 K, f_cop m)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop K] with N hKN
      have hpart : (∑ m ∈ Icc 1 N, f_cop m) =
          (∑ m ∈ Icc 1 K, f_cop m) + ∑ m ∈ Ioc K N, f_cop m := by
        rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
          ← Finset.Icc_add_one_left_eq_Ioc, ← Finset.Ico_add_one_right_eq_Icc]
        exact (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ N + 1)).symm
      linarith
    rw [abs_sub_comm]
    refine le_of_tendsto hlim_sub.abs ?_
    filter_upwards [eventually_ge_atTop K] with N hKN
    calc |∑ m ∈ Ioc K N, f_cop m|
        ≤ ∑ m ∈ Ioc K N, |f_cop m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ioc K N, (1 : ℝ) / (m : ℝ) ^ 2 := Finset.sum_le_sum fun m _ ↦ hf_abs m
      _ ≤ 1 / (K : ℝ) := sum_Ioc_inv_sq_le hK hKN
  refine ⟨((p₀ : ℝ) + 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * √(p₀ : ℝ) +
      4 * √(p₀ : ℝ) + 4, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀.pos
  by_cases hxp : x < (p₀ : ℝ)
  · have hsum_le : |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)| ≤ (p₀ : ℝ) := by
      have hle_p0 : ⌊x⌋₊ ≤ p₀ := Nat.floor_le_of_le hxp.le
      calc |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)|
          ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
            rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
            exact (abs_quadSqCorr_le_one p₀ n).trans hnR
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ (p₀ : ℝ) := by exact_mod_cast hle_p0
    have hL_nn : 0 ≤ 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ))) := by positivity
    have hsx_le : √x ≤ √(p₀ : ℝ) := Real.sqrt_le_sqrt hxp.le
    have h1_le : 1 ≤ √(p₀ : ℝ) / √x := (one_le_div (Real.sqrt_pos.mpr (by linarith))).mpr hsx_le
    calc |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ) - 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))|
        ≤ |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)| +
            |6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))| := abs_sub _ _
      _ ≤ (p₀ : ℝ) + 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ))) := by
          rw [abs_of_nonneg hL_nn]; linarith
      _ ≤ ((p₀ : ℝ) + 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * (√(p₀ : ℝ) / √x) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ ≤ (((p₀ : ℝ) + 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * √(p₀ : ℝ) + 4 * √(p₀ : ℝ) + 4) /
            √x := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have : 0 ≤ 4 * √(p₀ : ℝ) + 4 := by positivity
          linarith
  · push Not at hxp
    set K₁ : ℕ := ⌊√x⌋₊
    set K₂ : ℕ := ⌊√(x / (p₀ : ℝ))⌋₊
    have hK1 : 1 ≤ K₁ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hx)
    have hK2 : 1 ≤ K₂ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr ((one_le_div hp0_pos).mpr hxp))
    have hsplit_x : (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) =
        (∑ m ∈ Icc 1 K₁, f_cop m) - (1 / (p₀ : ℝ)) * ∑ r ∈ Icc 1 K₂, f_cop r := by
      have h1 : ∀ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ) =
          (if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
              (μ (Nat.sqrt n) : ℝ) / (n : ℝ) else 0) +
            (if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
                n = p₀ * Nat.sqrt (n / p₀) ^ 2 then
              -(μ (Nat.sqrt (n / p₀)) : ℝ) / (n : ℝ) else 0) := fun n hn ↦ by
        rw [quadSqCorr_eq_ite_moebius hp₀ (Finset.mem_Icc.mp hn).1, add_div, ite_div, zero_div,
          ite_div, zero_div]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have hsq_sum : (∑ n ∈ Icc 1 ⌊x⌋₊,
          if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
            (μ (Nat.sqrt n) : ℝ) / (n : ℝ) else 0) = ∑ m ∈ Icc 1 K₁, f_cop m := by
        rw [← Finset.sum_filter]
        have hfilt : (Icc 1 ⌊x⌋₊).filter
              (fun n ↦ 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2) =
            ((Icc 1 K₁).filter (fun m ↦ ¬ p₀ ∣ m)).image (fun m ↦ m ^ 2) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨_, hn_x⟩, hm1, hm_nd, heq⟩
            refine ⟨Nat.sqrt n, ⟨⟨hm1, Nat.le_floor ?_⟩, hm_nd⟩, heq.symm⟩
            refine Real.le_sqrt_of_sq_le ?_
            have hle : (n : ℝ) ≤ x := by exact_mod_cast (Nat.le_floor_iff hx0).mp hn_x
            have : (Nat.sqrt n : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast heq.symm
            linarith
          · rintro ⟨m, ⟨⟨hm1, hmK⟩, hm_nd⟩, rfl⟩
            refine ⟨⟨Nat.one_le_pow 2 m hm1, Nat.le_floor ?_⟩, ?_⟩
            · have hm_sx : (m : ℝ) ≤ √x :=
                (Nat.cast_le.mpr hmK).trans (Nat.floor_le (Real.sqrt_nonneg x))
              push_cast; nlinarith [Real.mul_self_sqrt hx0]
            · rw [sq, Nat.sqrt_eq m, ← sq]; exact ⟨hm1, hm_nd, rfl⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ Nat.pow_left_injective (by decide : 2 ≠ 0) h)]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [f_cop]; split_ifs with hd
        · rfl
        · rw [sq, Nat.sqrt_eq m]; push_cast; ring
      have hpsq_sum : (∑ n ∈ Icc 1 ⌊x⌋₊,
          if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
              n = p₀ * Nat.sqrt (n / p₀) ^ 2 then
            -(μ (Nat.sqrt (n / p₀)) : ℝ) / (n : ℝ) else 0) =
          -(1 / (p₀ : ℝ)) * ∑ r ∈ Icc 1 K₂, f_cop r := by
        rw [← Finset.sum_filter]
        have hfilt : (Icc 1 ⌊x⌋₊).filter
              (fun n ↦ 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
                n = p₀ * Nat.sqrt (n / p₀) ^ 2) =
            ((Icc 1 K₂).filter (fun r ↦ ¬ p₀ ∣ r)).image (fun r ↦ p₀ * r ^ 2) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨_, hn_x⟩, hr1, hr_nd, heq⟩
            refine ⟨Nat.sqrt (n / p₀), ⟨⟨hr1, Nat.le_floor ?_⟩, hr_nd⟩, heq.symm⟩
            have hle : (n : ℝ) ≤ x := by exact_mod_cast (Nat.le_floor_iff hx0).mp hn_x
            have heqR : (p₀ : ℝ) * (Nat.sqrt (n / p₀) : ℝ) ^ 2 = (n : ℝ) := by
              exact_mod_cast heq.symm
            exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hp0_pos).mpr (by linarith))
          · rintro ⟨r, ⟨⟨hr1, hrK⟩, hr_nd⟩, rfl⟩
            refine ⟨⟨Nat.mul_pos hp₀.pos (Nat.one_le_pow 2 r hr1), Nat.le_floor ?_⟩, ?_⟩
            · have hr_sx : (r : ℝ) ≤ √(x / (p₀ : ℝ)) :=
                (Nat.cast_le.mpr hrK).trans (Nat.floor_le (Real.sqrt_nonneg _))
              have hsq : (r : ℝ) ^ 2 ≤ x / (p₀ : ℝ) := by
                nlinarith [Real.mul_self_sqrt (div_nonneg hx0 hp0_pos.le)]
              have hmul : (p₀ : ℝ) * (r : ℝ) ^ 2 ≤ x := by
                linarith [(le_div_iff₀ hp0_pos).mp hsq]
              push_cast; exact hmul
            · rw [Nat.mul_div_cancel_left _ hp₀.pos, sq, Nat.sqrt_eq r, ← sq]
              exact ⟨hr1, hr_nd, rfl⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ h ↦
          Nat.pow_left_injective (by decide : 2 ≠ 0) (mul_left_cancel₀ hp₀.ne_zero h)),
          Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [f_cop]; split_ifs with hd
        · ring
        · rw [Nat.mul_div_cancel_left _ hp₀.pos, sq, Nat.sqrt_eq r]; push_cast; ring
      rw [hsq_sum, hpsq_sum]; ring
    rw [hsplit_x]
    conv_lhs => rw [← hL_eq]
    have hK1_lb : √x / 2 ≤ (K₁ : ℝ) := by
      have hsx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
      by_cases h2 : √x < 2
      · have h1 : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
        linarith
      · have := Nat.sub_one_lt_floor (√x); linarith
    have hK2_lb : √(x / (p₀ : ℝ)) / 2 ≤ (K₂ : ℝ) := by
      have hsxp1 : 1 ≤ √(x / (p₀ : ℝ)) := Real.one_le_sqrt.mpr ((one_le_div hp0_pos).mpr hxp)
      by_cases h2 : √(x / (p₀ : ℝ)) < 2
      · have h1 : (1 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK2
        linarith
      · have := Nat.sub_one_lt_floor (√(x / (p₀ : ℝ))); linarith
    have he1 : |∑ m ∈ Icc 1 K₁, f_cop m - ∑' m : ℕ, f_cop m| ≤ 2 / √x :=
      (htail_cop K₁ hK1).trans (by
        calc 1 / (K₁ : ℝ) ≤ 1 / (√x / 2) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hK1_lb
          _ = 2 / √x := by ring)
    have he2 : |∑ r ∈ Icc 1 K₂, f_cop r - ∑' m : ℕ, f_cop m| ≤ 2 * √(p₀ : ℝ) / √x :=
      (htail_cop K₂ hK2).trans (by
        calc 1 / (K₂ : ℝ) ≤ 1 / (√(x / (p₀ : ℝ)) / 2) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hK2_lb
          _ = 2 * √(p₀ : ℝ) / √x := by rw [Real.sqrt_div hx0]; field_simp)
    have hrew : ((∑ m ∈ Icc 1 K₁, f_cop m) - (1 / (p₀ : ℝ)) * ∑ r ∈ Icc 1 K₂, f_cop r) -
        (1 - 1 / (p₀ : ℝ)) * ∑' m : ℕ, f_cop m =
        (∑ m ∈ Icc 1 K₁, f_cop m - ∑' m : ℕ, f_cop m) -
          (1 / (p₀ : ℝ)) * (∑ r ∈ Icc 1 K₂, f_cop r - ∑' m : ℕ, f_cop m) := by ring
    rw [hrew]
    calc |(∑ m ∈ Icc 1 K₁, f_cop m - ∑' m : ℕ, f_cop m) -
          (1 / (p₀ : ℝ)) * (∑ r ∈ Icc 1 K₂, f_cop r - ∑' m : ℕ, f_cop m)|
        ≤ |∑ m ∈ Icc 1 K₁, f_cop m - ∑' m : ℕ, f_cop m| +
            |(1 / (p₀ : ℝ)) * (∑ r ∈ Icc 1 K₂, f_cop r - ∑' m : ℕ, f_cop m)| := abs_sub _ _
      _ = |∑ m ∈ Icc 1 K₁, f_cop m - ∑' m : ℕ, f_cop m| +
            (1 / (p₀ : ℝ)) * |∑ r ∈ Icc 1 K₂, f_cop r - ∑' m : ℕ, f_cop m| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hp0_pos)]
      _ ≤ 2 / √x + (1 / (p₀ : ℝ)) * (2 * √(p₀ : ℝ) / √x) := by gcongr
      _ ≤ 2 / √x + 1 * (2 * √(p₀ : ℝ) / √x) := by
          gcongr; exact div_le_one_of_le₀ (by exact_mod_cast hp₀.pos) hp0_pos.le
      _ = (2 + 2 * √(p₀ : ℝ)) / √x := by ring
      _ ≤ (((p₀ : ℝ) + 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * √(p₀ : ℝ) +
            4 * √(p₀ : ℝ) + 4) / √x := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have : 0 ≤ ((p₀ : ℝ) + 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * √(p₀ : ℝ) := by positivity
          have : 0 ≤ √(p₀ : ℝ) := Real.sqrt_nonneg _
          linarith

/-- Uniform absolute partial-sum bound $\sum_{1 \le n \le \lfloor x \rfloor} |g_{p_0}(n)| / n \le 4$
for prime $p_0$ and all $x \in \mathbb{R}$. -/
theorem sum_abs_quadSqCorr_div_le {p₀ : ℕ} (hp₀ : p₀.Prime) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| / (n : ℝ) ≤ 4 := by
  have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀.pos
  have h1 : ∀ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| / (n : ℝ) ≤
      (if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
          (1 : ℝ) / (n : ℝ) else 0) +
        (if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
            n = p₀ * Nat.sqrt (n / p₀) ^ 2 then (1 : ℝ) / (n : ℝ) else 0) := by
    intro n hn
    rw [quadSqCorr_eq_ite_moebius hp₀ (Finset.mem_Icc.mp hn).1]
    have hmu (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
    split_ifs
    · have hadd : |(μ (Nat.sqrt n) : ℝ) + -(μ (Nat.sqrt (n / p₀)) : ℝ)| ≤ 2 := by
        linarith [abs_add_le (μ (Nat.sqrt n) : ℝ) (-(μ (Nat.sqrt (n / p₀)) : ℝ)),
          abs_neg (μ (Nat.sqrt (n / p₀)) : ℝ), hmu (Nat.sqrt n), hmu (Nat.sqrt (n / p₀))]
      calc |(μ (Nat.sqrt n) : ℝ) + -(μ (Nat.sqrt (n / p₀)) : ℝ)| / (n : ℝ)
          ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right hadd (by positivity)
        _ = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
    · simp only [add_zero]
      exact div_le_div_of_nonneg_right (hmu _) (by positivity)
    · simp only [zero_add, abs_neg]
      exact div_le_div_of_nonneg_right (hmu _) (by positivity)
    · simp
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| / (n : ℝ)
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,
          ((if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
              (1 : ℝ) / (n : ℝ) else 0) +
            (if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
                n = p₀ * Nat.sqrt (n / p₀) ^ 2 then (1 : ℝ) / (n : ℝ) else 0)) :=
        Finset.sum_le_sum h1
    _ = (∑ n ∈ Icc 1 ⌊x⌋₊,
            if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
              (1 : ℝ) / (n : ℝ) else 0) +
          (∑ n ∈ Icc 1 ⌊x⌋₊,
            if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
                n = p₀ * Nat.sqrt (n / p₀) ^ 2 then (1 : ℝ) / (n : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ 2 + 2 := by
        refine add_le_add ?_ ?_
        · rw [← Finset.sum_filter]
          let S₁ := (Icc 1 ⌊x⌋₊).filter
            (fun n ↦ 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2)
          have hinj : ∀ a ∈ S₁, ∀ b ∈ S₁, Nat.sqrt a = Nat.sqrt b → a = b := by
            rintro a ha b hb heq
            have ha' := (Finset.mem_filter.mp ha).2.2.2
            have hb' := (Finset.mem_filter.mp hb).2.2.2
            rw [ha', hb', heq]
          calc ∑ n ∈ S₁, (1 : ℝ) / (n : ℝ)
              = ∑ n ∈ S₁, (1 : ℝ) / ((Nat.sqrt n : ℕ) : ℝ) ^ 2 := by
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                have hsq := (Finset.mem_filter.mp hn).2.2.2
                conv_lhs => rhs; rw [hsq]
                push_cast; rfl
            _ = ∑ m ∈ S₁.image Nat.sqrt, (1 : ℝ) / (m : ℝ) ^ 2 :=
                (Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) hinj).symm
            _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (m : ℝ) ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                  (fun _ _ _ ↦ by positivity)
                obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp hk
                rcases Finset.mem_filter.mp hn with ⟨hnIcc, hm1, _, hsq⟩
                have hn_le := (Finset.mem_Icc.mp hnIcc).2
                subst hnk
                have hle_sq : Nat.sqrt n ≤ Nat.sqrt n ^ 2 := Nat.le_self_pow (by decide) _
                exact Finset.mem_Icc.mpr ⟨hm1, (hle_sq.trans hsq.symm.le).trans hn_le⟩
            _ ≤ 2 := sum_inv_sq_le ⌊x⌋₊
        · rw [← Finset.sum_filter]
          let S₂ := (Icc 1 ⌊x⌋₊).filter
            (fun n ↦ 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
              n = p₀ * Nat.sqrt (n / p₀) ^ 2)
          have hinj : ∀ a ∈ S₂, ∀ b ∈ S₂, Nat.sqrt (a / p₀) = Nat.sqrt (b / p₀) → a = b := by
            rintro a ha b hb heq
            have ha' := (Finset.mem_filter.mp ha).2.2.2
            have hb' := (Finset.mem_filter.mp hb).2.2.2
            rw [ha', hb', heq]
          calc ∑ n ∈ S₂, (1 : ℝ) / (n : ℝ)
              ≤ ∑ n ∈ S₂, (1 : ℝ) / ((Nat.sqrt (n / p₀) : ℕ) : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                obtain ⟨_, hr1, _, hsq⟩ := Finset.mem_filter.mp hn
                conv_lhs => rhs; rw [hsq]
                refine one_div_le_one_div_of_le (by exact_mod_cast Nat.one_le_pow 2 _ hr1) ?_
                push_cast
                nlinarith [show (1 : ℝ) ≤ (p₀ : ℝ) by exact_mod_cast hp₀.one_le,
                  show (0 : ℝ) ≤ ((Nat.sqrt (n / p₀) : ℕ) : ℝ) ^ 2 by positivity]
            _ = ∑ r ∈ S₂.image (fun n ↦ Nat.sqrt (n / p₀)), (1 : ℝ) / (r : ℝ) ^ 2 :=
                (Finset.sum_image (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ) ^ 2) hinj).symm
            _ ≤ ∑ r ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (r : ℝ) ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                  (fun _ _ _ ↦ by positivity)
                obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp hk
                rcases Finset.mem_filter.mp hn with ⟨hnIcc, hr1, _, hsq⟩
                have hn_le := (Finset.mem_Icc.mp hnIcc).2
                subst hnk
                refine Finset.mem_Icc.mpr ⟨hr1, ?_⟩
                have hr_le : Nat.sqrt (n / p₀) ≤ Nat.sqrt (n / p₀) ^ 2 :=
                  Nat.le_self_pow (by decide) _
                have h2 : Nat.sqrt (n / p₀) ^ 2 ≤ p₀ * Nat.sqrt (n / p₀) ^ 2 :=
                  Nat.le_mul_of_pos_left _ hp₀.pos
                exact (hr_le.trans (h2.trans hsq.symm.le)).trans hn_le
            _ ≤ 2 := sum_inv_sq_le ⌊x⌋₊
    _ = 4 := by norm_num

/-- Log-weighted partial-sum bound $\sum_{1 \le n \le \lfloor x \rfloor} |g_{p_0}(n)|
(\log n) / n = O_{p_0}(1)$ for prime $p_0$ and $x \ge 0$. -/
theorem sum_abs_quadSqCorr_mul_log_div_le {p₀ : ℕ} (hp₀ : p₀.Prime) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| * (Real.log (n : ℝ) / (n : ℝ)) ≤ C := by
  have hsum74 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 7 / 4)
  have hlog4 (u : ℝ) (hu : 1 ≤ u) : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
    have hu0 : 0 < u := by linarith
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (1 / 4 : ℝ))
    rw [Real.log_rpow hu0] at h; linarith
  have hp0_ge1R : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀.one_le
  refine ⟨16 * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) + 2 * Real.log (p₀ : ℝ), fun x _ ↦ ?_⟩
  have h1 : ∀ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| * (Real.log (n : ℝ) / (n : ℝ)) ≤
      (if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
          Real.log (n : ℝ) / (n : ℝ) else 0) +
        (if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
            n = p₀ * Nat.sqrt (n / p₀) ^ 2 then
          Real.log (n : ℝ) / (n : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)
    rw [quadSqCorr_eq_ite_moebius hp₀ hn1]
    have hmu (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
    split_ifs
    · have hadd : |(μ (Nat.sqrt n) : ℝ) + -(μ (Nat.sqrt (n / p₀)) : ℝ)| ≤ 2 := by
        linarith [abs_add_le (μ (Nat.sqrt n) : ℝ) (-(μ (Nat.sqrt (n / p₀)) : ℝ)),
          abs_neg (μ (Nat.sqrt (n / p₀)) : ℝ), hmu (Nat.sqrt n), hmu (Nat.sqrt (n / p₀))]
      calc |(μ (Nat.sqrt n) : ℝ) + -(μ (Nat.sqrt (n / p₀)) : ℝ)| * (Real.log (n : ℝ) / (n : ℝ))
          ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hadd hlog_nn
        _ = Real.log (n : ℝ) / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ) := by ring
    · simp only [add_zero]
      exact mul_le_of_le_one_left hlog_nn (hmu _)
    · simp only [zero_add, abs_neg]
      exact mul_le_of_le_one_left hlog_nn (hmu _)
    · simp
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| * (Real.log (n : ℝ) / (n : ℝ))
      ≤ (∑ n ∈ Icc 1 ⌊x⌋₊,
            if 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2 then
              Real.log (n : ℝ) / (n : ℝ) else 0) +
          (∑ n ∈ Icc 1 ⌊x⌋₊,
            if 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
                n = p₀ * Nat.sqrt (n / p₀) ^ 2 then
              Real.log (n : ℝ) / (n : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum h1
    _ ≤ 8 * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) +
          (Real.log (p₀ : ℝ) * 2 + 8 * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ))) := by
        refine add_le_add ?_ ?_
        · rw [← Finset.sum_filter]
          let S₁ := (Icc 1 ⌊x⌋₊).filter
            (fun n ↦ 1 ≤ Nat.sqrt n ∧ ¬ p₀ ∣ Nat.sqrt n ∧ n = Nat.sqrt n ^ 2)
          have hinj : ∀ a ∈ S₁, ∀ b ∈ S₁, Nat.sqrt a = Nat.sqrt b → a = b := by
            rintro a ha b hb heq
            have ha' := (Finset.mem_filter.mp ha).2.2.2
            have hb' := (Finset.mem_filter.mp hb).2.2.2
            rw [ha', hb', heq]
          calc ∑ n ∈ S₁, Real.log (n : ℝ) / (n : ℝ)
              ≤ ∑ n ∈ S₁, 8 * ((1 : ℝ) / ((Nat.sqrt n : ℕ) : ℝ) ^ (7 / 4 : ℝ)) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                obtain ⟨_, hm1, _, hsq⟩ := Finset.mem_filter.mp hn
                set m : ℕ := Nat.sqrt n
                have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
                have hlog_m := hlog4 (m : ℝ) hmR
                have hpow : (m : ℝ) ^ (1 / 4 : ℝ) / (m : ℝ) ^ 2 =
                    (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ) := by
                  rw [← Real.rpow_two (m : ℝ), ← Real.rpow_sub hm_pos,
                    one_div ((m : ℝ) ^ (7 / 4 : ℝ)), ← Real.rpow_neg hm_pos.le]
                  congr 1; norm_num
                conv_lhs => rw [hsq]
                push_cast
                rw [Real.log_pow, Nat.cast_ofNat]
                calc 2 * Real.log (m : ℝ) / (m : ℝ) ^ 2
                    ≤ 2 * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) / (m : ℝ) ^ 2 := by gcongr
                  _ = 8 * ((m : ℝ) ^ (1 / 4 : ℝ) / (m : ℝ) ^ 2) := by ring
                  _ = 8 * ((1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) := by rw [hpow]
            _ = ∑ m ∈ S₁.image Nat.sqrt, 8 * ((1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) :=
                (Finset.sum_image
                  (f := fun m : ℕ ↦ 8 * ((1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ))) hinj).symm
            _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, 8 * ((1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                  (fun _ _ _ ↦ by positivity)
                obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp hk
                rcases Finset.mem_filter.mp hn with ⟨hnIcc, hm1, _, hsq⟩
                have hn_le := (Finset.mem_Icc.mp hnIcc).2
                subst hnk
                have hle_sq : Nat.sqrt n ≤ Nat.sqrt n ^ 2 := Nat.le_self_pow (by decide) _
                exact Finset.mem_Icc.mpr ⟨hm1, (hle_sq.trans hsq.symm.le).trans hn_le⟩
            _ = 8 * ∑ m ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ) := by rw [← Finset.mul_sum]
            _ ≤ 8 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ) := by
                gcongr; exact hsum74.sum_le_tsum (Icc 1 ⌊x⌋₊) fun _ _ ↦ by positivity
        · rw [← Finset.sum_filter]
          let S₂ := (Icc 1 ⌊x⌋₊).filter
            (fun n ↦ 1 ≤ Nat.sqrt (n / p₀) ∧ ¬ p₀ ∣ Nat.sqrt (n / p₀) ∧
              n = p₀ * Nat.sqrt (n / p₀) ^ 2)
          have hinj : ∀ a ∈ S₂, ∀ b ∈ S₂, Nat.sqrt (a / p₀) = Nat.sqrt (b / p₀) → a = b := by
            rintro a ha b hb heq
            have ha' := (Finset.mem_filter.mp ha).2.2.2
            have hb' := (Finset.mem_filter.mp hb).2.2.2
            rw [ha', hb', heq]
          calc ∑ n ∈ S₂, Real.log (n : ℝ) / (n : ℝ)
              ≤ ∑ n ∈ S₂,
                  (Real.log (p₀ : ℝ) * ((1 : ℝ) / ((Nat.sqrt (n / p₀) : ℕ) : ℝ) ^ 2) +
                    8 * ((1 : ℝ) / ((Nat.sqrt (n / p₀) : ℕ) : ℝ) ^ (7 / 4 : ℝ))) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                obtain ⟨_, hr1, _, hsq⟩ := Finset.mem_filter.mp hn
                set r : ℕ := Nat.sqrt (n / p₀)
                have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
                have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
                have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
                have hlog_r := hlog4 (r : ℝ) hrR
                have hpow : (r : ℝ) ^ (1 / 4 : ℝ) / (r : ℝ) ^ 2 =
                    (1 : ℝ) / (r : ℝ) ^ (7 / 4 : ℝ) := by
                  rw [← Real.rpow_two (r : ℝ), ← Real.rpow_sub hr_pos,
                    one_div ((r : ℝ) ^ (7 / 4 : ℝ)), ← Real.rpow_neg hr_pos.le]
                  congr 1; norm_num
                conv_lhs => rw [hsq]
                push_cast
                rw [Real.log_mul hp0_pos.ne' (pow_ne_zero 2 hr_pos.ne'), Real.log_pow,
                  Nat.cast_ofNat]
                have hden_le : (r : ℝ) ^ 2 ≤ (p₀ : ℝ) * (r : ℝ) ^ 2 :=
                  le_mul_of_one_le_left (by positivity) hp0_ge1R
                have hnum_nn : 0 ≤ Real.log (p₀ : ℝ) + 2 * Real.log (r : ℝ) :=
                  add_nonneg (Real.log_nonneg hp0_ge1R)
                    (mul_nonneg (by norm_num) (Real.log_nonneg hrR))
                calc (Real.log (p₀ : ℝ) + 2 * Real.log (r : ℝ)) / ((p₀ : ℝ) * (r : ℝ) ^ 2)
                    ≤ (Real.log (p₀ : ℝ) + 2 * Real.log (r : ℝ)) / (r : ℝ) ^ 2 :=
                      div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
                  _ ≤ (Real.log (p₀ : ℝ) + 2 * (4 * (r : ℝ) ^ (1 / 4 : ℝ))) / (r : ℝ) ^ 2 := by
                      gcongr
                  _ = Real.log (p₀ : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) +
                        8 * ((r : ℝ) ^ (1 / 4 : ℝ) / (r : ℝ) ^ 2) := by ring
                  _ = Real.log (p₀ : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) +
                        8 * ((1 : ℝ) / (r : ℝ) ^ (7 / 4 : ℝ)) := by rw [hpow]
            _ = ∑ r ∈ S₂.image (fun n ↦ Nat.sqrt (n / p₀)),
                  (Real.log (p₀ : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) +
                    8 * ((1 : ℝ) / (r : ℝ) ^ (7 / 4 : ℝ))) :=
                (Finset.sum_image (f := fun r : ℕ ↦
                  Real.log (p₀ : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) +
                    8 * ((1 : ℝ) / (r : ℝ) ^ (7 / 4 : ℝ))) hinj).symm
            _ ≤ ∑ r ∈ Icc 1 ⌊x⌋₊,
                  (Real.log (p₀ : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) +
                    8 * ((1 : ℝ) / (r : ℝ) ^ (7 / 4 : ℝ))) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                  (fun _ _ _ ↦ add_nonneg (mul_nonneg (Real.log_nonneg hp0_ge1R) (by positivity))
                    (by positivity))
                obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp hk
                rcases Finset.mem_filter.mp hn with ⟨hnIcc, hr1, _, hsq⟩
                have hn_le := (Finset.mem_Icc.mp hnIcc).2
                subst hnk
                refine Finset.mem_Icc.mpr ⟨hr1, ?_⟩
                exact ((Nat.le_self_pow (by decide) _).trans
                  (Nat.le_mul_of_pos_left _ hp₀.pos)).trans (hsq.symm.le.trans hn_le)
            _ = Real.log (p₀ : ℝ) * (∑ r ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (r : ℝ) ^ 2) +
                  8 * (∑ r ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (r : ℝ) ^ (7 / 4 : ℝ)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ Real.log (p₀ : ℝ) * 2 + 8 * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) := by
                refine add_le_add ?_ ?_
                · exact mul_le_mul_of_nonneg_left (sum_inv_sq_le ⌊x⌋₊) (Real.log_nonneg hp0_ge1R)
                · exact mul_le_mul_of_nonneg_left
                    (hsum74.sum_le_tsum (Icc 1 ⌊x⌋₊) fun _ _ ↦ by positivity) (by norm_num)
    _ = 16 * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (7 / 4 : ℝ)) + 2 * Real.log (p₀ : ℝ) := by ring

end ModularForm
