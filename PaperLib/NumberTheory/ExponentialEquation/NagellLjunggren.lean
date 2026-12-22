module

public import PaperLib.NumberTheory.LehmerSequence.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import PaperLib.NumberTheory.LehmerSequence.Cyclotomic
import PaperLib.NumberTheory.LehmerSequence.CyclotomicValuation
import PaperLib.NumberTheory.LehmerSequence.FermatRank
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The Nagell–Ljunggren Equation with Even Power Exponent and Odd Index

This module proves Ljunggren's 1943 theorem on the Nagell–Ljunggren Diophantine equation
$(X^m - 1)/(X - 1) = Y^n$ when $n$ is even and $m > 2$ is odd, together with the companion
Fermat quartic obstruction $x^4 + y^4 \ne 2 z^2$ (and $X^4 + 1 \ne 2 v^2$), in Lean with standard
axioms.

The argument proceeds in three parts:

1. **Elementary Pell descent and Lehmer pair construction**: for every integer $X \ge 2$, the
   positive integer solutions of $X u^2 - (X - 1) v^2 = 1$ descend via
   $(u', v') = ((2X - 1) u - 2(X - 1) v, (2X - 1) v - 2X u)$ to $(1, 1)$, showing that every
   solution has $u = \widetilde{v}_{2s + 1}(4X, 1)$ for some $s \in \mathbb{N}$. Moreover,
   $(\sqrt{X} + \sqrt{X - 1}, \sqrt{X} - \sqrt{X - 1}, 4X, 1)$ satisfies `IsLehmerPair`.
2. **Cyclotomic Lehmer proof of Ljunggren's odd-exponent theorem**: for $X > 1$, $Y > 1$, and
   odd $m > 2$ with $(X^m - 1)/(X - 1) = Y^2$, writing $m = 2k + 1$ gives
   $X (X^k)^2 = (X - 1) Y^2 + 1$, hence $X^k = \widetilde{v}_{2s + 1}(4X, 1)$. Small values
   $s \le 1$ yield only $(X, Y, m) = (3, 11, 5)$. For $M = 2s + 1 \ge 5$, the cyclotomic Lehmer
   factor $\phi_{2M}(4X, 1) \mid \widetilde{v}_M(4X, 1) = X^k$ satisfies
   $|\phi_{2M}| \ge (4(X - 1))^{\varphi(M) / 2}$, while every prime $q \mid \phi_{2M}$ divides $X$
   and hence has rank of appearance $\varrho(q) = 2q$; splitting into prime, higher prime-power,
   and non-prime-power $M$ eliminates all $s \ge 2$.
3. **Fermat's quartic obstruction**: algebraic reduction to Fermat's right triangle theorem
   $a^4 - b^4 \ne c^2$ (`Int.not_pow_four_sub_pow_four_eq_sq` in
   `PaperLib.NumberTheory.EulerBrick.PythagoreanProduct`) implies $x^4 + y^4 \ne 2 z^2$ for
   nonzero $x, y$ with $|x| \ne |y|$, and in particular $X^4 + 1 \ne 2 v^2$ for $|X| > 1$.

## Main declarations

* `Nat.pellLehmerZeta`, `Nat.pellLehmerEta`, `Nat.isLehmerPair_pell`: explicit Lehmer pair
  $(\sqrt{X} + \sqrt{X - 1}, \sqrt{X} - \sqrt{X - 1}, 4X, 1)$ for $X \ge 2$.
* `Nat.lehmerCompanionInt_four_mul_one_one`, `Nat.lehmerCompanionInt_four_mul_one_three`,
  `Nat.odd_lehmerCompanionInt_four_mul_one_odd`, `Nat.exists_eq_lehmerCompanionInt_of_pell`:
  initial values, oddness of odd-indexed companion terms, and Pell descent parametrization of
  $X u^2 = (X - 1) v^2 + 1$.
* `Nat.nagellLjunggren_sq_of_odd`, `Nat.nagellLjunggren_even_of_odd`: Ljunggren's classification
  $(X^m - 1)/(X - 1) = Y^n \iff (X, Y, m, n) = (3, 11, 5, 2)$ for $X > 1$, $Y > 1$, odd $m > 2$,
  and even $n > 1$.
* `Nat.nagellLjunggren_even_four_witness`: sharpness witness $(7^4 - 1)/(7 - 1) = 20^2$ showing
  that oddness of $m$ is necessary.
* `Int.pow_four_add_pow_four_ne_two_mul_sq`, `Nat.pow_four_add_pow_four_ne_two_mul_sq`,
  `Int.pow_four_add_one_ne_two_mul_sq`, `Nat.pow_four_add_one_ne_two_mul_sq`: Fermat's quartic
  obstruction $x^4 + y^4 \ne 2 z^2$ and $X^4 + 1 \ne 2 v^2$.

## References

* Maohua Le, Gökhan Soydan, *On the Ternary Purely Exponential Diophantine Equation
  $(ak)^x+(bk)^y=((a+b)k)^z$ with Prime Powers $a$ and $b$*, arXiv:2308.12094 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Pell Descent and Lehmer Pair Construction -/

section PellDescent

/-- Dominant real characteristic root $\zeta_X = \sqrt{X} + \sqrt{X - 1} \in \mathbb{C}$ associated
to the Pell equation $X u^2 - (X - 1) v^2 = 1$ for $X \ge 2$. -/
noncomputable def pellLehmerZeta (X : ℕ) : ℂ :=
  ((Real.sqrt X + Real.sqrt (X - 1 : ℕ) : ℝ) : ℂ)

/-- Definitional unfolding of `Nat.pellLehmerZeta`. -/
lemma pellLehmerZeta_def (X : ℕ) :
    pellLehmerZeta X = ((Real.sqrt X + Real.sqrt (X - 1 : ℕ) : ℝ) : ℂ) := rfl

/-- Conjugate real characteristic root $\eta_X = \sqrt{X} - \sqrt{X - 1} \in \mathbb{C}$ associated
to the Pell equation $X u^2 - (X - 1) v^2 = 1$ for $X \ge 2$. -/
noncomputable def pellLehmerEta (X : ℕ) : ℂ :=
  ((Real.sqrt X - Real.sqrt (X - 1 : ℕ) : ℝ) : ℂ)

/-- Definitional unfolding of `Nat.pellLehmerEta`. -/
lemma pellLehmerEta_def (X : ℕ) :
    pellLehmerEta X = ((Real.sqrt X - Real.sqrt (X - 1 : ℕ) : ℝ) : ℂ) := rfl

/-- For every integer $X \ge 2$, $(\sqrt{X} + \sqrt{X - 1}, \sqrt{X} - \sqrt{X - 1}, 4X, 1)$
satisfies `IsLehmerPair`. -/
theorem isLehmerPair_pell {X : ℕ} (hX : 2 ≤ X) :
    IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXm1_pos : (0 : ℝ) < ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have hXm1_cast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]
  have hsX_sq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hX_pos.le
  have hsXm1_sq : Real.sqrt ((X - 1 : ℕ) : ℝ) ^ 2 = (X : ℝ) - 1 := by
    rw [Real.sq_sqrt hXm1_pos.le, hXm1_cast]
  have hsX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hsXm1_pos : 0 < Real.sqrt ((X - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hXm1_pos
  have hsXm1_lt : Real.sqrt ((X - 1 : ℕ) : ℝ) < Real.sqrt (X : ℝ) :=
    Real.sqrt_lt_sqrt hXm1_pos.le (by rw [hXm1_cast]; linarith)
  have hzeta_norm : ‖pellLehmerZeta X‖ = Real.sqrt (X : ℝ) + Real.sqrt ((X - 1 : ℕ) : ℝ) := by
    rw [pellLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have heta_norm : ‖pellLehmerEta X‖ = Real.sqrt (X : ℝ) - Real.sqrt ((X - 1 : ℕ) : ℝ) := by
    rw [pellLehmerEta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨?_, ?_, by omega, by decide, ?_, by linarith, fun {m} hm hpow ↦ ?_⟩
  · rw [pellLehmerZeta_def, pellLehmerEta_def]
    exact_mod_cast (by nlinarith [hsX_sq] :
      (Real.sqrt (X : ℝ) + Real.sqrt ((X - 1 : ℕ) : ℝ) +
        (Real.sqrt (X : ℝ) - Real.sqrt ((X - 1 : ℕ) : ℝ))) ^ 2 = 4 * (X : ℝ))
  · rw [pellLehmerZeta_def, pellLehmerEta_def]
    exact_mod_cast (by nlinarith [hsX_sq, hsXm1_sq] :
      (Real.sqrt (X : ℝ) + Real.sqrt ((X - 1 : ℕ) : ℝ)) *
        (Real.sqrt (X : ℝ) - Real.sqrt ((X - 1 : ℕ) : ℝ)) = 1)
  · simp
  · have hnorm_div : 1 < ‖pellLehmerZeta X / pellLehmerEta X‖ := by
      rw [norm_div, hzeta_norm, heta_norm, one_lt_div (by linarith)]
      linarith
    have hnorm_pow : 1 < ‖(pellLehmerZeta X / pellLehmerEta X) ^ m‖ := by
      rw [norm_pow]
      exact one_lt_pow₀ hnorm_div (by omega)
    rw [hpow, norm_one] at hnorm_pow
    exact lt_irrefl 1 hnorm_pow

/-- Initial companion value $\widetilde{v}_1(4X, 1) = 1$. -/
@[simp, grind =]
theorem lehmerCompanionInt_four_mul_one_one (X : ℕ) :
    lehmerCompanionInt (4 * (X : ℤ)) 1 1 = 1 :=
  lehmerCompanionInt_one (4 * (X : ℤ)) 1

/-- Third companion value $\widetilde{v}_3(4X, 1) = 4X - 3$. -/
theorem lehmerCompanionInt_four_mul_one_three (X : ℕ) :
    lehmerCompanionInt (4 * (X : ℤ)) 1 3 = 4 * (X : ℤ) - 3 := by
  have h := lehmerCompanionInt_add_two_of_odd (4 * (X : ℤ)) 1 (n := 1) odd_one
  rw [lehmerCompanionInt_two, lehmerCompanionInt_one] at h
  linarith

private lemma lehmerCompanionInt_four_mul_one_step (X s : ℕ) :
    lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * (s + 2) + 1) =
      (4 * (X : ℤ) - 2) * lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * (s + 1) + 1) -
        lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * s + 1) := by
  have h1 := lehmerCompanionInt_add_two_of_even (4 * (X : ℤ)) 1 (n := 2 * s + 2) ⟨s + 1, by omega⟩
  have h2 := lehmerCompanionInt_add_two_of_odd (4 * (X : ℤ)) 1 (n := 2 * s + 1) ⟨s, rfl⟩
  have h3 := lehmerCompanionInt_add_two_of_odd (4 * (X : ℤ)) 1 (n := 2 * s + 3) ⟨s + 1, by omega⟩
  rw [show 2 * (s + 2) + 1 = 2 * s + 3 + 2 by omega,
    show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by omega]
  rw [show 2 * s + 2 + 2 = 2 * s + 3 + 1 by omega,
    show 2 * s + 2 + 1 = 2 * s + 1 + 2 by omega] at h1
  rw [show 2 * s + 1 + 1 = 2 * s + 2 by omega] at h2
  linarith

private lemma lehmerSeqInt_four_mul_one_step {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    lehmerSeqInt (4 * (X : ℤ)) 1 (2 * (s + 2) + 1) =
      (4 * (X : ℤ) - 2) * lehmerSeqInt (4 * (X : ℤ)) 1 (2 * (s + 1) + 1) -
        lehmerSeqInt (4 * (X : ℤ)) 1 (2 * s + 1) := by
  have hLP : IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 :=
    isLehmerPair_pell hX
  have h4 := @IsLehmerPair.lehmerSeqInt_add_four (pellLehmerZeta X) (pellLehmerEta X)
    (4 * (X : ℤ)) 1 hLP (2 * s + 1)
  rw [show 2 * s + 1 + 4 = 2 * (s + 2) + 1 by omega,
    show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at h4
  linarith

private lemma lehmerCompanionInt_and_seq_pell_step {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * (s + 1) + 1) =
        (2 * (X : ℤ) - 1) * lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * s + 1) +
          2 * ((X : ℤ) - 1) * lehmerSeqInt (4 * (X : ℤ)) 1 (2 * s + 1) ∧
      lehmerSeqInt (4 * (X : ℤ)) 1 (2 * (s + 1) + 1) =
        2 * (X : ℤ) * lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * s + 1) +
          (2 * (X : ℤ) - 1) * lehmerSeqInt (4 * (X : ℤ)) 1 (2 * s + 1) := by
  induction s with
  | zero =>
    have hv3 := lehmerCompanionInt_four_mul_one_three X
    have hu3 : lehmerSeqInt (4 * (X : ℤ)) 1 3 = 4 * (X : ℤ) - 1 := by simp
    simp only [mul_zero, zero_add, mul_one, lehmerCompanionInt_one, lehmerSeqInt_one, hv3, hu3]
    constructor <;> ring
  | succ s ih =>
    have hv_step := lehmerCompanionInt_four_mul_one_step X s
    have hu_step := lehmerSeqInt_four_mul_one_step hX s
    constructor
    · linear_combination hv_step + (2 * (X : ℤ) - 1) * ih.1 - 2 * ((X : ℤ) - 1) * ih.2
    · linear_combination hu_step - 2 * (X : ℤ) * ih.1 + (2 * (X : ℤ) - 1) * ih.2

/-- Every odd-indexed companion term $\widetilde{v}_{2s + 1}(4X, 1)$ is odd. -/
theorem odd_lehmerCompanionInt_four_mul_one_odd (X s : ℕ) :
    Odd (lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * s + 1)) := by
  suffices h : ∀ n : ℕ,
      Odd (lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * n + 1)) ∧
        Odd (lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * (n + 1) + 1)) from (h s).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [show 2 * (0 + 1) + 1 = 3 by decide, lehmerCompanionInt_four_mul_one_three]
    exact ⟨2 * (X : ℤ) - 2, by ring⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨a, ha⟩ := ih.1
    rw [lehmerCompanionInt_four_mul_one_step, ha]
    exact ⟨(2 * (X : ℤ) - 1) * lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * (n + 1) + 1) - a - 1,
      by ring⟩

/-- Elementary Pell descent: for $X \ge 2$, every positive integer solution $(u, v)$ of
$X u^2 = (X - 1) v^2 + 1$ satisfies $u = \widetilde{v}_{2s + 1}(4X, 1)$ and
$v = \widetilde{u}_{2s + 1}(4X, 1)$ for some $s \in \mathbb{N}$. -/
theorem exists_eq_lehmerCompanionInt_and_lehmerSeqInt_of_pell {X u v : ℕ} (hX : 2 ≤ X)
    (hu : 0 < u) (hv : 0 < v) (heq : X * u ^ 2 = (X - 1) * v ^ 2 + 1) :
    ∃ s : ℕ, (u : ℤ) = lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * s + 1) ∧
      (v : ℤ) = lehmerSeqInt (4 * (X : ℤ)) 1 (2 * s + 1) := by
  induction u using Nat.strong_induction_on generalizing v with
  | ind u ih =>
    have hX1 : (1 : ℤ) ≤ (X : ℤ) - 1 := by omega
    have heqZ : (X : ℤ) * (u : ℤ) ^ 2 - ((X : ℤ) - 1) * (v : ℤ) ^ 2 = 1 := by
      have hcast : ((X * u ^ 2 : ℕ) : ℤ) = (((X - 1) * v ^ 2 + 1 : ℕ) : ℤ) :=
        congrArg Nat.cast heq
      push_cast [Nat.cast_sub (by omega : 1 ≤ X)] at hcast
      linarith
    by_cases hu1 : u = 1
    · subst hu1
      have hv1 : v = 1 := by
        have hdiff : ((X : ℤ) - 1) * ((v : ℤ) ^ 2 - 1) = 0 := by linear_combination -heqZ
        have hv2 : (v : ℤ) ^ 2 = 1 := by
          rcases _root_.mul_eq_zero.mp hdiff with h0 | h0
          · omega
          · linarith
        nlinarith
      subst hv1
      exact ⟨0, by simp, by simp⟩
    · have hu_ge2 : (2 : ℤ) ≤ (u : ℤ) := by omega
      have huv : (u : ℤ) < (v : ℤ) := by
        have hdiff : ((X : ℤ) - 1) * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) = (u : ℤ) ^ 2 - 1 := by
          linear_combination -heqZ
        have hv2_gt : (u : ℤ) ^ 2 < (v : ℤ) ^ 2 := by nlinarith
        nlinarith
      let u' : ℤ := (2 * (X : ℤ) - 1) * (u : ℤ) - 2 * ((X : ℤ) - 1) * (v : ℤ)
      let v' : ℤ := (2 * (X : ℤ) - 1) * (v : ℤ) - 2 * (X : ℤ) * (u : ℤ)
      have hpell' : (X : ℤ) * u' ^ 2 - ((X : ℤ) - 1) * v' ^ 2 = 1 := by
        dsimp [u', v']; linear_combination heqZ
      have hu'_lt : u' < (u : ℤ) := by
        have hdiff : (u : ℤ) - u' = 2 * ((X : ℤ) - 1) * ((v : ℤ) - (u : ℤ)) := by
          dsimp [u']; ring
        nlinarith
      have hu'_pos : 0 < u' := by
        have hsq : ((2 * (X : ℤ) - 1) * (u : ℤ)) ^ 2 -
            (2 * ((X : ℤ) - 1) * (v : ℤ)) ^ 2 = (u : ℤ) ^ 2 + 4 * ((X : ℤ) - 1) := by
          linear_combination 4 * ((X : ℤ) - 1) * heqZ
        nlinarith
      have hv'_pos : 0 < v' := by
        have hsum : u' + v' = (v : ℤ) - (u : ℤ) := by dsimp [u', v']; ring
        have hdiff_sq : ((X : ℤ) - 1) * (v' ^ 2 - u' ^ 2) = u' ^ 2 - 1 := by
          linear_combination -hpell'
        nlinarith
      obtain ⟨un, hun⟩ := Int.eq_ofNat_of_zero_le hu'_pos.le
      obtain ⟨vn, hvn⟩ := Int.eq_ofNat_of_zero_le hv'_pos.le
      have hun_lt : un < u := by omega
      have hun_pos : 0 < un := by omega
      have hvn_pos : 0 < vn := by omega
      have hpell_nat : X * un ^ 2 = (X - 1) * vn ^ 2 + 1 := by
        rw [hun, hvn] at hpell'
        zify [show 1 ≤ X by omega]
        linarith
      obtain ⟨s, hs_u, hs_v⟩ := ih un hun_lt hun_pos hvn_pos hpell_nat
      obtain ⟨hstep_v, hstep_u⟩ := lehmerCompanionInt_and_seq_pell_step hX s
      refine ⟨s + 1, ?_, ?_⟩
      · rw [hstep_v, ← hs_u, ← hs_v, ← hun, ← hvn]
        dsimp [u', v']
        ring
      · rw [hstep_u, ← hs_u, ← hs_v, ← hun, ← hvn]
        dsimp [u', v']
        ring

/-- Elementary Pell descent parametrization of $u$: for $X \ge 2$, every positive integer solution
$(u, v)$ of $X u^2 = (X - 1) v^2 + 1$ satisfies $u = \widetilde{v}_{2s + 1}(4X, 1)$ for some
$s \in \mathbb{N}$. -/
theorem exists_eq_lehmerCompanionInt_of_pell {X u v : ℕ} (hX : 2 ≤ X)
    (hu : 0 < u) (hv : 0 < v) (heq : X * u ^ 2 = (X - 1) * v ^ 2 + 1) :
    ∃ s : ℕ, (u : ℤ) = lehmerCompanionInt (4 * (X : ℤ)) 1 (2 * s + 1) :=
  let ⟨s, hs, _⟩ := exists_eq_lehmerCompanionInt_and_lehmerSeqInt_of_pell hX hu hv heq
  ⟨s, hs⟩

end PellDescent

/-! ### 2. Cyclotomic Lehmer Proof of Ljunggren's Odd-Exponent Theorem -/

section LjunggrenOdd

private lemma lehmerCyclotomicInt_two_mul_dvd_companion {ζ η : ℂ} {c₁ c₂ : ℤ}
    [IsLehmerPair ζ η c₁ c₂] {M : ℕ} (hM_odd : Odd M) :
    lehmerCyclotomicInt c₁ c₂ (2 * M) ∣ lehmerCompanionInt c₁ c₂ M := by
  have hM_pos : 1 ≤ M := by obtain ⟨k, rfl⟩ := hM_odd; omega
  have hprod_2M := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η
    (c₁ := c₁) (c₂ := c₂) (n := 2 * M) (by omega)
  have hprod_M := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η
    (c₁ := c₁) (c₂ := c₂) (n := M) hM_pos
  have hdup := IsLehmerPair.lehmerSeqInt_two_mul ζ η (c₁ := c₁) (c₂ := c₂) M
  have hsplit : (2 * M).divisors = M.divisors ∪ M.divisors.image (2 * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, h2M_ne⟩
      by_cases h2d : 2 ∣ d
      · obtain ⟨e, rfl⟩ := h2d
        exact Or.inr ⟨e, ⟨(Nat.mul_dvd_mul_iff_left zero_lt_two).mp hd, by omega⟩, rfl⟩
      · have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
        exact Or.inl ⟨hcop.dvd_of_dvd_mul_left hd, by omega⟩
    · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
      · exact ⟨Nat.mul_dvd_mul_left 2 he, by omega⟩
  have hdisj : Disjoint M.divisors (M.divisors.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hdM hd2
    rw [Finset.mem_image] at hd2
    obtain ⟨e, _, rfl⟩ := hd2
    have h2M : 2 ∣ M := dvd_trans (dvd_mul_right 2 e) (Nat.dvd_of_mem_divisors hdM)
    exact Nat.not_even_iff_odd.mpr hM_odd (even_iff_two_dvd.mpr h2M)
  rw [hsplit, Finset.prod_union hdisj, hprod_M, hdup] at hprod_2M
  have hu_ne : lehmerSeqInt c₁ c₂ M ≠ 0 := IsLehmerPair.lehmerSeqInt_ne_zero ζ η hM_pos
  have hv_eq : lehmerCompanionInt c₁ c₂ M =
      ∏ d ∈ M.divisors.image (2 * ·), lehmerCyclotomicInt c₁ c₂ d :=
    mul_left_cancel₀ hu_ne hprod_2M.symm
  rw [hv_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Nat.mem_divisors_self M (by omega)))

private lemma card_Icc_coprime_eq_totient {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k)).card = k.totient := by
  have hbij : ((Finset.Icc 1 k).filter (fun h ↦ Nat.Coprime h k)).card =
      ((Finset.range k).filter (fun h ↦ Nat.Coprime k h)).card := by
    by_cases hk1 : k = 1
    · subst hk1; decide
    · refine Finset.card_bij (fun h _ ↦ h) ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter, Finset.mem_Icc] at hh
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨lt_of_le_of_ne hh.1.2 fun heq ↦ ?_, hh.2.symm⟩
        subst heq
        rw [Nat.coprime_self] at hh
        omega
      · intro _ _ _ _ heq; exact heq
      · intro h hh
        rw [Finset.mem_filter, Finset.mem_range] at hh
        refine ⟨h, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, hh.1.le⟩, hh.2.symm⟩
        by_contra h0
        have hzero : h = 0 := by omega
        subst hzero
        rw [Nat.coprime_zero_right] at hh
        omega
  rw [hbij, Nat.totient]

private lemma norm_lehmerCyclotomicInt_pell_ge {X M : ℕ} (hX : 3 ≤ X) (hM_odd : Odd M)
    (hM_ge : 5 ≤ M) :
    (4 * (X - 1)) ^ (M.totient / 2) ≤ (lehmerCyclotomicInt (4 * (X : ℤ)) 1 (2 * M)).natAbs := by
  have hLP : IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 :=
    isLehmerPair_pell (by omega)
  have hcast := @IsLehmerPair.cast_lehmerCyclotomicInt (pellLehmerZeta X) (pellLehmerEta X)
    (4 * (X : ℤ)) 1 hLP (2 * M) (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXm1_pos : (0 : ℝ) < ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have hsX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hsXm1_pos : 0 < Real.sqrt ((X - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hXm1_pos
  have hsXm1_lt : Real.sqrt ((X - 1 : ℕ) : ℝ) < Real.sqrt (X : ℝ) := by
    refine Real.sqrt_lt_sqrt hXm1_pos.le ?_
    rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]
    linarith
  have hzeta_norm : ‖pellLehmerZeta X‖ = Real.sqrt (X : ℝ) + Real.sqrt ((X - 1 : ℕ) : ℝ) := by
    rw [pellLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have heta_norm : ‖pellLehmerEta X‖ = Real.sqrt (X : ℝ) - Real.sqrt ((X - 1 : ℕ) : ℝ) := by
    rw [pellLehmerEta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hdiff : ‖pellLehmerZeta X‖ - ‖pellLehmerEta X‖ = 2 * Real.sqrt ((X - 1 : ℕ) : ℝ) := by
    rw [hzeta_norm, heta_norm]; ring
  have hfactor : ∀ h ∈ (Finset.Icc 1 (2 * M)).filter (fun h ↦ Nat.Coprime h (2 * M)),
      2 * Real.sqrt ((X - 1 : ℕ) : ℝ) ≤
        ‖pellLehmerZeta X -
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / ((2 * M : ℕ) : ℂ)) *
            pellLehmerEta X‖ := by
    intro h _
    have hexp_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / ((2 * M : ℕ) : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / ((2 * M : ℕ) : ℂ) =
          (((2 * Real.pi * (h : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    calc
      2 * Real.sqrt ((X - 1 : ℕ) : ℝ) = ‖pellLehmerZeta X‖ - ‖pellLehmerEta X‖ := hdiff.symm
      _ = ‖pellLehmerZeta X‖ -
            ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / ((2 * M : ℕ) : ℂ)) *
              pellLehmerEta X‖ := by rw [norm_mul, hexp_norm, one_mul]
      _ ≤ ‖pellLehmerZeta X -
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / ((2 * M : ℕ) : ℂ)) *
              pellLehmerEta X‖ := norm_sub_norm_le _ _
  have hnorm_ge :
      (2 * Real.sqrt ((X - 1 : ℕ) : ℝ)) ^ (2 * M).totient ≤
        ‖(lehmerCyclotomicInt (4 * (X : ℤ)) 1 (2 * M) : ℂ)‖ := by
    rw [hcast, lehmerCyclotomicComplex_def, norm_prod]
    calc
      (2 * Real.sqrt ((X - 1 : ℕ) : ℝ)) ^ (2 * M).totient
        = ∏ _h ∈ (Finset.Icc 1 (2 * M)).filter (fun h ↦ Nat.Coprime h (2 * M)),
            (2 * Real.sqrt ((X - 1 : ℕ) : ℝ)) := by
          rw [Finset.prod_const, card_Icc_coprime_eq_totient (by omega)]
      _ ≤ ∏ h ∈ (Finset.Icc 1 (2 * M)).filter (fun h ↦ Nat.Coprime h (2 * M)),
            ‖pellLehmerZeta X -
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / ((2 * M : ℕ) : ℂ)) *
                pellLehmerEta X‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun h hh ↦ hfactor h hh
  have htot_2M : (2 * M).totient = M.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hM_odd), Nat.totient_two, one_mul]
  have htot_even : Even M.totient := Nat.totient_even (by omega)
  have htot_eq : 2 * (M.totient / 2) = M.totient := by
    obtain ⟨t, ht⟩ := htot_even
    omega
  have hlhs_eq :
      (2 * Real.sqrt ((X - 1 : ℕ) : ℝ)) ^ (2 * M).totient =
        (((4 * (X - 1)) ^ (M.totient / 2) : ℕ) : ℝ) := by
    rw [htot_2M]
    conv_lhs => rw [← htot_eq, pow_mul]
    have hsq : (2 * Real.sqrt ((X - 1 : ℕ) : ℝ)) ^ 2 = ((4 * (X - 1) : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hXm1_pos.le]
      push_cast
      ring
    rw [hsq]
    push_cast
    rfl
  rw [hlhs_eq, Complex.norm_intCast] at hnorm_ge
  have hcast_abs :
      |(lehmerCyclotomicInt (4 * (X : ℤ)) 1 (2 * M) : ℝ)| =
        ((lehmerCyclotomicInt (4 * (X : ℤ)) 1 (2 * M)).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast_abs] at hnorm_ge
  exact_mod_cast hnorm_ge

private lemma pell_case_prime {X k p : ℕ} (hX : 3 ≤ X) (hk : 2 ≤ k) (hp : p.Prime)
    (hp_ge : 5 ≤ p)
    (hvp : ((X ^ k : ℕ) : ℤ) = lehmerCompanionInt (4 * (X : ℤ)) 1 p) : False := by
  have hLP : IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 :=
    isLehmerPair_pell (by omega)
  set s : ℕ := (p - 1) / 2
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp_odd; omega
  have hs_ge2 : 2 ≤ s := by omega
  have hbin := @IsLehmerPair.two_pow_mul_lehmerCompanionInt_odd (pellLehmerZeta X)
    (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP s
  rw [hp_eq] at hbin
  have hsum_eq :
      lehmerCompanionInt (4 * (X : ℤ)) 1 p =
        ∑ j ∈ Finset.range (s + 1),
          (p.choose (2 * j) : ℤ) * (X : ℤ) ^ (s - j) * ((X : ℤ) - 1) ^ j := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) (by decide : (2 : ℤ) ≠ 0))
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h4X : (4 * (X : ℤ)) ^ (s - j) = (2 : ℤ) ^ (2 * (s - j)) * (X : ℤ) ^ (s - j) := by
      rw [mul_pow, show (4 : ℤ) = 2 ^ 2 by decide, ← pow_mul]
    have h4Xm1 : (4 * (X : ℤ) - 4 * 1) ^ j = (2 : ℤ) ^ (2 * j) * ((X : ℤ) - 1) ^ j := by
      rw [show 4 * (X : ℤ) - 4 * 1 = 2 ^ 2 * ((X : ℤ) - 1) by ring, mul_pow, ← pow_mul]
    rw [h4X, h4Xm1]
    have hexp : (2 : ℤ) ^ (2 * (s - j)) * (2 : ℤ) ^ (2 * j) = (2 : ℤ) ^ (2 * s) := by
      rw [← pow_add, show 2 * (s - j) + 2 * j = 2 * s by omega]
    calc
      (p.choose (2 * j) : ℤ) * ((2 : ℤ) ^ (2 * (s - j)) * (X : ℤ) ^ (s - j)) *
          ((2 : ℤ) ^ (2 * j) * ((X : ℤ) - 1) ^ j)
        = ((2 : ℤ) ^ (2 * (s - j)) * (2 : ℤ) ^ (2 * j)) *
            ((p.choose (2 * j) : ℤ) * (X : ℤ) ^ (s - j) * ((X : ℤ) - 1) ^ j) := by ring
      _ = (2 : ℤ) ^ (2 * s) *
            ((p.choose (2 * j) : ℤ) * (X : ℤ) ^ (s - j) * ((X : ℤ) - 1) ^ j) := by rw [hexp]
  rw [← hvp] at hsum_eq
  have hsplit := Finset.sum_range_succ (fun j ↦
    (p.choose (2 * j) : ℤ) * (X : ℤ) ^ (s - j) * ((X : ℤ) - 1) ^ j) s
  rw [hsplit] at hsum_eq
  have hlast_choose : p.choose (2 * s) = p := by
    rw [show 2 * s = p - 1 by omega, Nat.choose_symm_of_eq_add (by omega : p = (p - 1) + 1),
      Nat.choose_one_right]
  rw [hlast_choose, Nat.sub_self, pow_zero, mul_one] at hsum_eq
  have hX_dvd_init : (X : ℤ) ∣ ∑ j ∈ Finset.range s,
      (p.choose (2 * j) : ℤ) * (X : ℤ) ^ (s - j) * ((X : ℤ) - 1) ^ j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hlt : j < s := Finset.mem_range.mp hj
    have hpow : (X : ℤ) ∣ (X : ℤ) ^ (s - j) := dvd_pow_self _ (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  have hX_dvd_lhs : (X : ℤ) ∣ ((X ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact dvd_pow_self _ (by omega)
  have hX_dvd_last : (X : ℤ) ∣ (p : ℤ) * ((X : ℤ) - 1) ^ s := by
    have hsub := _root_.dvd_sub hX_dvd_lhs hX_dvd_init
    rwa [hsum_eq, add_sub_cancel_left] at hsub
  have hX_cop_Xm1 : Nat.Coprime X (X - 1) := by
    rw [show X = (X - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hX_dvd_p : X ∣ p := by
    have hnat : X ∣ p * (X - 1) ^ s := by
      have hcast : ((X : ℤ)) ∣ ((p * (X - 1) ^ s : ℕ) : ℤ) := by
        simpa [Nat.cast_sub (by omega : 1 ≤ X)] using hX_dvd_last
      exact Int.natCast_dvd_natCast.mp hcast
    exact (hX_cop_Xm1.pow_right s).dvd_of_dvd_mul_right hnat
  have hXp : X = p := ((Nat.dvd_prime hp).mp hX_dvd_p).resolve_left (by omega)
  rw [hXp] at hsum_eq
  have hp2_dvd_lhs : ((p : ℤ) ^ 2) ∣ ((p ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow (p : ℤ) hk
  have hp2_dvd_init : ((p : ℤ) ^ 2) ∣ ∑ j ∈ Finset.range s,
      (p.choose (2 * j) : ℤ) * (p : ℤ) ^ (s - j) * ((p : ℤ) - 1) ^ j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hlt : j < s := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hpow : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (s - 0) := pow_dvd_pow (p : ℤ) (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
    · have hp_choose : (p : ℤ) ∣ (p.choose (2 * j) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
      have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ (s - j) := dvd_pow_self _ (by omega)
      have hp2_mul : (p : ℤ) ^ 2 ∣ (p.choose (2 * j) : ℤ) * (p : ℤ) ^ (s - j) := by
        rw [sq]
        exact mul_dvd_mul hp_choose hp_pow
      exact dvd_mul_of_dvd_left hp2_mul _
  have hp2_dvd_last : (p : ℤ) ^ 2 ∣ (p : ℤ) * ((p : ℤ) - 1) ^ s := by
    have hsub := _root_.dvd_sub hp2_dvd_lhs hp2_dvd_init
    rwa [hsum_eq, add_sub_cancel_left] at hsub
  have hp_dvd_pm1 : (p : ℤ) ∣ ((p : ℤ) - 1) ^ s := by
    rw [sq] at hp2_dvd_last
    exact (mul_dvd_mul_iff_left (by omega : (p : ℤ) ≠ 0)).mp hp2_dvd_last
  have hp_dvd_nat : p ∣ (p - 1) ^ s := by
    have hcast : (p : ℤ) ∣ (((p - 1) ^ s : ℕ) : ℤ) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ p)] using hp_dvd_pm1
    exact Int.natCast_dvd_natCast.mp hcast
  have hp_dvd_sub : p ∣ p - 1 := hp.dvd_of_dvd_pow hp_dvd_nat
  have hle := Nat.le_of_dvd (by omega) hp_dvd_sub
  omega

private lemma lehmerRank_pell_eq_two_mul {X q : ℕ} (hX : 3 ≤ X) (hX_odd : Odd X)
    (hq : q.Prime) (hqX : q ∣ X) :
    lehmerRank (4 * (X : ℤ)) 1 q = 2 * q := by
  have hLP : IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 :=
    isLehmerPair_pell (by omega)
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hX_odd (even_iff_two_dvd.mpr hqX)
  have hq_c1 : (q : ℤ) ∣ 4 * (X : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqX) 4
  have hq_ndisc : ¬ (q : ℤ) ∣ 4 * (X : ℤ) - 4 * 1 := by
    intro hdvd
    have hq_4 : (q : ℤ) ∣ 4 := by
      have hsub := _root_.dvd_sub hq_c1 hdvd
      simpa using hsub
    have hq_nat : q ∣ 4 := Int.natCast_dvd_natCast.mp hq_4
    have hq_dvd_2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by simpa using hq_nat)
    have hq_eq2 : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hq_dvd_2).resolve_left hq.ne_one
    exact hq_ne2 hq_eq2
  exact @IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1
    (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP q hq hq_ne2
    (Nat.coprime_one_right q) hq_ndisc hq_c1

private lemma pell_case_prime_pow {X k M p e : ℕ} (hX : 3 ≤ X) (hX_odd : Odd X)
    (hM_odd : Odd M) (hM_ge : 5 ≤ M) (hp : p.Prime) (he : 1 ≤ e) (hM_eq : M = p ^ (e + 1))
    (hvp : ((X ^ k : ℕ) : ℤ) = lehmerCompanionInt (4 * (X : ℤ)) 1 M) : False := by
  have hLP : IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 :=
    isLehmerPair_pell (by omega)
  set cphi : ℤ := lehmerCyclotomicInt (4 * (X : ℤ)) 1 (2 * M)
  have hcphi_ne : cphi ≠ 0 := @IsLehmerPair.lehmerCyclotomicInt_ne_zero
    (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP (2 * M)
  have hcphi_dvd_Xk : cphi ∣ ((X ^ k : ℕ) : ℤ) := by
    rw [hvp]
    exact @lehmerCyclotomicInt_two_mul_dvd_companion
      (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP M hM_odd
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2M : 2 ∣ M := by rw [hM_eq]; exact dvd_pow_self 2 (by omega)
    exact Nat.not_even_iff_odd.mpr hM_odd (even_iff_two_dvd.mpr h2M)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hprime_eq_p : ∀ q ∈ cphi.natAbs.primeFactors, q = p := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_cphi : (q : ℤ) ∣ cphi :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq_mem))
    have hq_dvd_Xk : q ∣ X ^ k := Int.natCast_dvd_natCast.mp (dvd_trans hq_dvd_cphi hcphi_dvd_Xk)
    have hq_dvd_X : q ∣ X := hq.dvd_of_dvd_pow hq_dvd_Xk
    have hrq : lehmerRank (4 * (X : ℤ)) 1 q = 2 * q :=
      lehmerRank_pell_eq_two_mul hX hX_odd hq hq_dvd_X
    have hrq_dvd : lehmerRank (4 * (X : ℤ)) 1 q ∣ 2 * M :=
      @IsLehmerPair.lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt
        (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP q (2 * M) hq hq_dvd_cphi
    rw [hrq] at hrq_dvd
    have hq_dvd_M : q ∣ M := (Nat.mul_dvd_mul_iff_left zero_lt_two).mp hrq_dvd
    rw [hM_eq] at hq_dvd_M
    exact ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_M)).resolve_left hq.ne_one
  have hcphi_le_p : cphi.natAbs ≤ p := by
    have hcphi_nat_ne : cphi.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcphi_ne
    by_cases hp_mem : p ∈ cphi.natAbs.primeFactors
    · have hpf_eq : cphi.natAbs.primeFactors = {p} := by
        ext q
        simp only [Finset.mem_singleton]
        exact ⟨fun hq ↦ hprime_eq_p q hq, fun hq ↦ hq ▸ hp_mem⟩
      have hp_dvd_cphi : (p : ℤ) ∣ cphi :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_mem))
      have hp_dvd_X : p ∣ X :=
        hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (dvd_trans hp_dvd_cphi hcphi_dvd_Xk))
      have hrp : lehmerRank (4 * (X : ℤ)) 1 p = 2 * p :=
        lehmerRank_pell_eq_two_mul hX hX_odd hp hp_dvd_X
      have h2M_eq : 2 * M = lehmerRank (4 * (X : ℤ)) 1 p * p ^ e := by
        rw [hrp, hM_eq, pow_succ']; ring
      have hval := @IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
        (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP p (p ^ e) hp hp_ne2
        (Nat.coprime_one_right p) (Nat.pow_pos hp.pos)
      rw [← h2M_eq] at hval
      have hpe_ne1 : p ^ e ≠ 1 := ne_of_gt (Nat.one_lt_pow (by omega) hp.one_lt)
      have hex_pe : ∃ a : ℕ, 1 ≤ a ∧ p ^ e = p ^ a := ⟨e, he, rfl⟩
      have hval1 : padicValInt p cphi = 1 := by
        simp only [hpe_ne1, ↓reduceIte] at hval
        simpa [cphi, hex_pe] using hval
      have hfac_p : cphi.natAbs.factorization p = 1 := by
        rw [Nat.factorization_def _ hp]
        simpa [padicValInt] using hval1
      have hprod := Nat.prod_factorization_pow_eq_self hcphi_nat_ne
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton, hfac_p,
        pow_one] at hprod
      omega
    · have hpf_empty : cphi.natAbs.primeFactors = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact hp_mem (hprime_eq_p q hq ▸ hq)
      have hprod := Nat.prod_factorization_pow_eq_self hcphi_nat_ne
      rw [Finsupp.prod, Nat.support_factorization, hpf_empty, Finset.prod_empty] at hprod
      omega
  have hlb := norm_lehmerCyclotomicInt_pell_ge hX hM_odd hM_ge
  have htot : M.totient = p ^ e * (p - 1) := by
    rw [hM_eq, Nat.totient_prime_pow hp (by omega), show e + 1 - 1 = e by omega]
  have hexp_ge : p ≤ M.totient / 2 := by
    have hpe : p ≤ p ^ e := Nat.le_self_pow (by omega) p
    have hpm1 : 2 ≤ p - 1 := by omega
    rw [htot]
    have h2p : 2 * p ≤ p ^ e * (p - 1) := by nlinarith
    omega
  have hpow_ge : 2 ^ p ≤ (4 * (X - 1)) ^ (M.totient / 2) :=
    le_trans (Nat.pow_le_pow_right (by decide) hexp_ge)
      (Nat.pow_le_pow_left (by omega) (M.totient / 2))
  have hp_lt_2pow : p < 2 ^ p := Nat.lt_two_pow_self
  omega

private lemma pell_case_not_prime_pow {X k M : ℕ} (hX : 3 ≤ X) (hX_odd : Odd X)
    (hM_odd : Odd M) (hM_ge : 5 ≤ M) (hnot : ¬ IsPrimePow M)
    (hvp : ((X ^ k : ℕ) : ℤ) = lehmerCompanionInt (4 * (X : ℤ)) 1 M) : False := by
  have hLP : IsLehmerPair (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 :=
    isLehmerPair_pell (by omega)
  set cphi : ℤ := lehmerCyclotomicInt (4 * (X : ℤ)) 1 (2 * M)
  have hcphi_ne : cphi ≠ 0 := @IsLehmerPair.lehmerCyclotomicInt_ne_zero
    (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP (2 * M)
  have hcphi_dvd_Xk : cphi ∣ ((X ^ k : ℕ) : ℤ) := by
    rw [hvp]
    exact @lehmerCyclotomicInt_two_mul_dvd_companion
      (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP M hM_odd
  have hpf_empty : cphi.natAbs.primeFactors = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_cphi : (q : ℤ) ∣ cphi :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq_mem))
    have hq_dvd_X : q ∣ X :=
      hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (dvd_trans hq_dvd_cphi hcphi_dvd_Xk))
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hX_odd (even_iff_two_dvd.mpr hq_dvd_X)
    have hrq : lehmerRank (4 * (X : ℤ)) 1 q = 2 * q :=
      lehmerRank_pell_eq_two_mul hX hX_odd hq hq_dvd_X
    have hrq_dvd : lehmerRank (4 * (X : ℤ)) 1 q ∣ 2 * M :=
      @IsLehmerPair.lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt
        (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP q (2 * M) hq hq_dvd_cphi
    rw [hrq] at hrq_dvd
    have hq_dvd_M : q ∣ M := (Nat.mul_dvd_mul_iff_left zero_lt_two).mp hrq_dvd
    obtain ⟨t, hMt⟩ := hq_dvd_M
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · omega
      · exact htp
    have ht_ne1 : t ≠ 1 := by
      rintro rfl
      rw [mul_one] at hMt
      exact hnot (hMt ▸ hq.isPrimePow)
    have ht_not_qpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ t = q ^ e := by
      rintro ⟨e, he, rfl⟩
      apply hnot
      rw [hMt, ← pow_succ']
      exact hq.isPrimePow.pow (by omega)
    have h2M_eq : 2 * M = lehmerRank (4 * (X : ℤ)) 1 q * t := by
      rw [hrq, hMt]; ring
    have hval := @IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
      (pellLehmerZeta X) (pellLehmerEta X) (4 * (X : ℤ)) 1 hLP q t hq hq_ne2
      (Nat.coprime_one_right q) ht_pos
    rw [← h2M_eq] at hval
    have hval0 : padicValInt q cphi = 0 := by
      simpa [cphi, ht_ne1, ht_not_qpow] using hval
    have : Fact q.Prime := ⟨hq⟩
    have hge1 : 1 ≤ padicValInt q cphi :=
      ((padicValInt_dvd_iff 1 cphi).mp (by simpa using hq_dvd_cphi)).resolve_left hcphi_ne
    omega
  have hcphi_eq1 : cphi.natAbs = 1 := by
    have hprod := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hcphi_ne)
    rw [Finsupp.prod, Nat.support_factorization, hpf_empty, Finset.prod_empty] at hprod
    exact hprod.symm
  have hlb := norm_lehmerCyclotomicInt_pell_ge hX hM_odd hM_ge
  have htot_ge2 : 2 ≤ M.totient := by
    have hpos : 0 < M.totient := Nat.totient_pos.mpr (by omega)
    have hev : Even M.totient := Nat.totient_even (by omega)
    obtain ⟨t, ht⟩ := hev
    omega
  have hpow_ge8 : 8 ≤ (4 * (X - 1)) ^ (M.totient / 2) :=
    le_trans (by omega : 8 ≤ 4 * (X - 1)) (Nat.le_self_pow (by omega) _)
  omega

/-- Ljunggren's odd-exponent theorem (1943) for squares: for integers $X > 1$, $Y > 1$, and odd
$m > 2$, we have $(X^m - 1)/(X - 1) = Y^2$ if and only if $(X, Y, m) = (3, 11, 5)$. -/
theorem nagellLjunggren_sq_of_odd {X Y m : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 2 < m)
    (hodd : Odd m) :
    (X ^ m - 1) / (X - 1) = Y ^ 2 ↔ X = 3 ∧ Y = 11 ∧ m = 5 := by
  constructor
  · intro heq
    have hdiv_dvd : X - 1 ∣ X ^ m - 1 := by
      simpa using Nat.sub_dvd_pow_sub_pow X 1 m
    have hXm_ge1 : 1 ≤ X ^ m := Nat.one_le_pow m X (by omega)
    have hmul : X ^ m - 1 = (X - 1) * Y ^ 2 := by
      rw [← heq, Nat.mul_div_cancel' hdiv_dvd]
    have hpow_eq : X ^ m = (X - 1) * Y ^ 2 + 1 := by omega
    obtain ⟨k, rfl⟩ := hodd
    have hk_ge1 : 1 ≤ k := by omega
    by_cases hk1 : k = 1
    · subst hk1
      have hquad : X ^ 2 + X + 1 = Y ^ 2 := by
        have hmul' : (X - 1) * (X ^ 2 + X + 1) = (X - 1) * Y ^ 2 := by
          zify [show 1 ≤ X by omega]
          have hpowZ : (X : ℤ) ^ 3 = ((X : ℤ) - 1) * (Y : ℤ) ^ 2 + 1 := by
            have hc : ((X ^ (2 * 1 + 1) : ℕ) : ℤ) = (((X - 1) * Y ^ 2 + 1 : ℕ) : ℤ) :=
              congrArg Nat.cast hpow_eq
            push_cast [Nat.cast_sub (by omega : 1 ≤ X)] at hc
            simpa using hc
          linear_combination hpowZ
        exact Nat.mul_left_cancel (by omega) hmul'
      have hlt1 : X ^ 2 < Y ^ 2 := by nlinarith
      have hlt2 : Y ^ 2 < (X + 1) ^ 2 := by nlinarith
      have h1 : X < Y := by nlinarith
      have h2 : Y < X + 1 := by nlinarith
      omega
    · have hk_ge2 : 2 ≤ k := by omega
      have hpell : X * (X ^ k) ^ 2 = (X - 1) * Y ^ 2 + 1 := by
        calc
          X * (X ^ k) ^ 2 = X ^ (2 * k + 1) := by ring
          _ = (X - 1) * Y ^ 2 + 1 := hpow_eq
      obtain ⟨s, hs⟩ := exists_eq_lehmerCompanionInt_of_pell (by omega)
        (Nat.pow_pos (by omega)) (by omega) hpell
      rcases s with _ | _ | s
      · simp only [mul_zero, zero_add, lehmerCompanionInt_one] at hs
        have hXk1 : X ^ k = 1 := by exact_mod_cast hs
        have hgt : 1 < X ^ k := Nat.one_lt_pow (by omega) hX
        omega
      · rw [show 2 * 1 + 1 = 3 by decide, lehmerCompanionInt_four_mul_one_three] at hs
        by_cases hk2 : k = 2
        · subst hk2
          have hX3 : X = 3 := by
            have hfac : ((X : ℤ) - 1) * ((X : ℤ) - 3) = 0 := by
              have hcast : (X : ℤ) ^ 2 = 4 * (X : ℤ) - 3 := by simpa using hs
              linear_combination hcast
            rcases _root_.mul_eq_zero.mp hfac with h1 | h3 <;> omega
          subst hX3
          have hY11 : Y = 11 := by nlinarith
          exact ⟨rfl, hY11, rfl⟩
        · exfalso
          have hk3 : 3 ≤ k := by omega
          have hXk_eq : X ^ k = 4 * X - 3 := by
            have hcast : ((X ^ k : ℕ) : ℤ) = 4 * (X : ℤ) - 3 := hs
            omega
          by_cases hX2 : X = 2
          · subst hX2
            have h8 : 8 ≤ 2 ^ k := by
              calc
                8 = 2 ^ 3 := by decide
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
            omega
          · have hX3 : 3 ≤ X := by omega
            have hge : X ^ 3 ≤ X ^ k := Nat.pow_le_pow_right (by omega) hk3
            have hX2_ge : 3 * X ≤ X ^ 2 := by nlinarith
            have hX3_gt : 4 * X - 3 < X ^ 3 := by
              have hX3_ge : 9 * X ≤ X ^ 3 := by nlinarith
              omega
            omega
      · exfalso
        set M : ℕ := 2 * (s + 2) + 1
        have hM_odd : Odd M := ⟨s + 2, rfl⟩
        have hM_ge : 5 ≤ M := by omega
        have hodd_v : Odd ((X ^ k : ℕ) : ℤ) :=
          hs ▸ odd_lehmerCompanionInt_four_mul_one_odd X (s + 2)
        have hX_odd : Odd X := by
          have hnat_odd : Odd (X ^ k) := by
            rw [Int.odd_iff] at hodd_v
            exact Nat.odd_iff.mpr (by omega)
          by_contra hnot_odd
          have hX_ev : Even X := Nat.not_odd_iff_even.mp hnot_odd
          have hXk_ev : Even (X ^ k) := hX_ev.pow_of_ne_zero (by omega)
          exact Nat.not_even_iff_odd.mpr hnat_odd hXk_ev
        have hX_ge3 : 3 ≤ X := by
          obtain ⟨t, ht⟩ := hX_odd
          omega
        by_cases hpp : IsPrimePow M
        · rw [isPrimePow_nat_iff] at hpp
          obtain ⟨p, n, hp, hn_pos, hpn⟩ := hpp
          rcases n with _ | _ | e
          · omega
          · rw [pow_one] at hpn
            subst hpn
            exact pell_case_prime hX_ge3 hk_ge2 hp hM_ge hs
          · exact pell_case_prime_pow (e := e + 1) hX_ge3 hX_odd hM_odd hM_ge hp (by omega)
              hpn.symm hs
        · exact pell_case_not_prime_pow hX_ge3 hX_odd hM_odd hM_ge hpp hs
  · rintro ⟨rfl, rfl, rfl⟩
    decide

/-- Ljunggren's odd-exponent theorem (1943) for even powers: for integers $X > 1$, $Y > 1$, odd
$m > 2$, and even $n > 1$, we have $(X^m - 1)/(X - 1) = Y^n$ if and only if
$(X, Y, m, n) = (3, 11, 5, 2)$. -/
theorem nagellLjunggren_even_of_odd {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 2 < m)
    (hn : 1 < n) (heven : 2 ∣ n) (hodd : Odd m) :
    (X ^ m - 1) / (X - 1) = Y ^ n ↔ X = 3 ∧ Y = 11 ∧ m = 5 ∧ n = 2 := by
  constructor
  · intro heq
    obtain ⟨r, rfl⟩ := heven
    have hr_pos : 1 ≤ r := by omega
    have hYr_gt1 : 1 < Y ^ r := Nat.one_lt_pow (by omega) hY
    have hsq : (X ^ m - 1) / (X - 1) = (Y ^ r) ^ 2 := by
      rw [heq, ← pow_mul, mul_comm]
    obtain ⟨rfl, hYr11, rfl⟩ := (nagellLjunggren_sq_of_odd hX hYr_gt1 hm hodd).mp hsq
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      have hY_le3 : Y ≤ 3 := by
        by_contra hY4
        have h16 : 4 ^ 2 ≤ Y ^ r := le_trans (Nat.pow_le_pow_left (by omega) 2)
          (Nat.pow_le_pow_right (by omega) hr2)
        omega
      interval_cases Y
      · have hle : r ≤ 3 := by
          by_contra hr4
          have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        interval_cases r <;> omega
      · have hle : r ≤ 2 := by
          by_contra hr3
          have : 3 ^ 3 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        interval_cases r; omega
    subst hr1
    rw [pow_one] at hYr11
    exact ⟨rfl, hYr11, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

/-- Sharpness witness showing that oddness of $m$ cannot be dropped from
`Nat.nagellLjunggren_sq_of_odd`: $(7^4 - 1)/(7 - 1) = 20^2$. -/
theorem nagellLjunggren_even_four_witness : (7 ^ 4 - 1) / (7 - 1) = 20 ^ 2 := by decide

end LjunggrenOdd

/-! ### 3. Fermat's Quartic Obstruction -/

section QuarticObstruction

/-- Fermat's quartic obstruction over $\mathbb{Z}$: if $x, y \in \mathbb{Z}$ are nonzero with
$|x| \ne |y|$, then $x^4 + y^4 \ne 2 z^2$ for every integer $z$. -/
theorem _root_.Int.pow_four_add_pow_four_ne_two_mul_sq {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : |x| ≠ |y|) : x ^ 4 + y ^ 4 ≠ 2 * z ^ 2 := by
  intro heq
  have hz : z ≠ 0 := by
    rintro rfl
    have hx4 : 0 < x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero 2 hx)
    have hy4 : 0 ≤ y ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact sq_nonneg _
    linarith
  have hc : z ^ 2 - y ^ 4 ≠ 0 := by
    intro h0
    have hxy4 : x ^ 4 = y ^ 4 := by linarith
    have habs : (|x| ^ 2) ^ 2 = (|y| ^ 2) ^ 2 := by
      simpa only [← pow_mul, sq_abs] using hxy4
    have habs2 : |x| ^ 2 = |y| ^ 2 := by nlinarith [sq_nonneg |x|, sq_nonneg |y|]
    exact hne (by nlinarith [abs_nonneg x, abs_nonneg y])
  have hfermat : z ^ 4 - (x * y) ^ 4 = (z ^ 2 - y ^ 4) ^ 2 := by
    have hx4 : x ^ 4 = 2 * z ^ 2 - y ^ 4 := by linarith
    calc
      z ^ 4 - (x * y) ^ 4 = z ^ 4 - x ^ 4 * y ^ 4 := by ring
      _ = z ^ 4 - (2 * z ^ 2 - y ^ 4) * y ^ 4 := by rw [hx4]
      _ = (z ^ 2 - y ^ 4) ^ 2 := by ring
  exact Int.not_pow_four_sub_pow_four_eq_sq hz (mul_ne_zero hx hy) hc hfermat

/-- Fermat's quartic obstruction for two positive integers $x \ne y$: $x^4 + y^4 \ne 2 z^2$
for every natural number $z$. -/
theorem pow_four_add_pow_four_ne_two_mul_sq {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x ^ 4 + y ^ 4 ≠ 2 * z ^ 2 := by
  intro heq
  have heqZ : (x : ℤ) ^ 4 + (y : ℤ) ^ 4 = 2 * (z : ℤ) ^ 2 := by exact_mod_cast heq
  exact Int.pow_four_add_pow_four_ne_two_mul_sq (by omega) (by omega) (by simpa using hne) heqZ

/-- Fermat's quartic obstruction $X^4 + 1 \ne 2 v^2$ over $\mathbb{Z}$ for $|X| > 1$. -/
theorem _root_.Int.pow_four_add_one_ne_two_mul_sq {X v : ℤ} (hX : 1 < |X|) :
    X ^ 4 + 1 ≠ 2 * v ^ 2 := by
  have hX0 : X ≠ 0 := by
    rintro rfl
    simp at hX
  have hne : |X| ≠ |(1 : ℤ)| := by
    rw [abs_one]
    exact ne_of_gt hX
  simpa using Int.pow_four_add_pow_four_ne_two_mul_sq (x := X) (y := 1) (z := v)
    hX0 one_ne_zero hne

/-- Fermat's quartic obstruction $X^4 + 1 \ne 2 v^2$ for every natural number $X > 1$. -/
theorem pow_four_add_one_ne_two_mul_sq {X v : ℕ} (hX : 1 < X) : X ^ 4 + 1 ≠ 2 * v ^ 2 := by
  simpa using pow_four_add_pow_four_ne_two_mul_sq (x := X) (y := 1) (z := v)
    (by omega) zero_lt_one (by omega)

end QuarticObstruction

end Nat

