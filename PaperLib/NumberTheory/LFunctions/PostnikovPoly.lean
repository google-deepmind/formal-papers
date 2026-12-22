module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Divisors

/-!
# Postnikov Polynomial Phase Representation for Prime-Power Dirichlet Characters

Establishes the elementary $p$-adic logarithm isomorphism on principal units
$U_\kappa = \{u \in (\mathbb{Z}/p^\gamma\mathbb{Z})^\times : u \equiv 1 \pmod{p^\kappa}\}$
and the resulting Postnikov polynomial phase representation for Dirichlet characters modulo
prime powers $p^\gamma$ (valid for all primes $p$, including $p = 2$, whenever $\kappa \ge 2$).

## Main declarations

* `DirichletCharacter.postnikovLcm`, `DirichletCharacter.postnikovLcm_def`,
  `DirichletCharacter.postnikovLcm_pos`, `DirichletCharacter.dvd_postnikovLcm`,
  `DirichletCharacter.pow_factorization_postnikovLcm_le`,
  `DirichletCharacter.factorization_postnikovLcm_le`: `lcm (1..K)` and its `p`-adic valuation.
* `DirichletCharacter.postnikovLogCoeff`, `DirichletCharacter.postnikovLogCoeff_def`,
  `DirichletCharacter.postnikovLog`, `DirichletCharacter.postnikovLog_def`,
  `DirichletCharacter.postnikovLog_zero`, `DirichletCharacter.postnikovLog_congr_mod`,
  `DirichletCharacter.postnikovLog_mul`, `DirichletCharacter.postnikovLog_top_layer`,
  `DirichletCharacter.postnikovLog_eq_zero_iff`:
  truncated `p`-adic logarithm modulo `p ^ (γ - κ)`, proved to be a homomorphism on principal
  units via an elementary univariate polynomial derivative identity in `ℚ[T]`.
* `DirichletCharacter.postnikovLogZMod`, `DirichletCharacter.postnikovLogZMod_def`,
  `DirichletCharacter.postnikovLogZMod_intCast`,
  `DirichletCharacter.postnikovLogZMod_bijective`: bijectivity on `ZMod (p ^ (γ - κ))`.
* `DirichletCharacter.exists_postnikov_principal_phase`,
  `DirichletCharacter.postnikovPhaseCoeff`, `DirichletCharacter.postnikovPhaseCoeff_def`,
  `DirichletCharacter.exists_postnikov_poly_phase`:
  Postnikov polynomial phase representation
  `χ (a + p^κ m) = χ a * exp (2 * π * I * ∑ j < K, postnikovPhaseCoeff p κ γ A a j * m ^ (j + 1))`
  with `¬ (p ∣ A)` whenever `χ.IsPrimitive`.
* `DirichletCharacter.postnikovPhaseCoeff_eq_div_prime_pow`: exact prime-power rational
  representation `b / p ^ e` with `e = (γ - κ) - (κ * j - (j + 1).factorization p)` and
  `Nat.Coprime b (p ^ e)`.
-/

@[expose] public section

open Complex Real Finset Polynomial

namespace DirichletCharacter

/-! ### Section 1: Elementary `p`-adic Valuation Bounds for `postnikovLcm` -/

/-- Least common multiple of `{1, ..., K}` (equals `1` for `K = 0`). -/
def postnikovLcm (K : ℕ) : ℕ :=
  (Finset.Icc 1 K).lcm id

/-- Definitional expansion of `DirichletCharacter.postnikovLcm`. -/
theorem postnikovLcm_def (K : ℕ) :
    postnikovLcm K = (Finset.Icc 1 K).lcm id :=
  rfl

/-- `postnikovLcm K` is always positive. -/
theorem postnikovLcm_pos (K : ℕ) : 0 < postnikovLcm K := by
  unfold postnikovLcm
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨j, hj, hj0⟩
  have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have h2 : j = 0 := hj0
  omega

/-- Every `j ∈ [1, K]` divides `postnikovLcm K`. -/
theorem dvd_postnikovLcm {K j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) : j ∣ postnikovLcm K :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj1, hjK⟩)

/-- For any `p` and `K ≥ 1`, `p ^ (postnikovLcm K).factorization p ≤ K`. -/
theorem pow_factorization_postnikovLcm_le {p K : ℕ} (hK : 1 ≤ K) :
    p ^ (postnikovLcm K).factorization p ≤ K := by
  set e := (postnikovLcm K).factorization p
  rcases eq_or_ne e 0 with he0 | he0
  · simpa [he0] using hK
  · by_contra hlt
    push Not at hlt
    have hdiv : ∀ j ∈ Finset.Icc 1 K, j.factorization p ≤ e - 1 := fun j hj ↦ by
      by_contra hge
      push Not at hge
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hdvd : p ^ e ∣ j := (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd j p)
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hfac_lcm : (postnikovLcm K).factorization p ≤ e - 1 := by
      suffices ∀ S : Finset ℕ, (∀ j ∈ S, 1 ≤ j ∧ j.factorization p ≤ e - 1) →
          (S.lcm id).factorization p ≤ e - 1 by
        exact this (Finset.Icc 1 K) fun j hj ↦ ⟨(Finset.mem_Icc.mp hj).1, hdiv j hj⟩
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hS
        rw [Finset.lcm_insert]
        have ha1 : 1 ≤ a := (hS a (Finset.mem_insert_self a s)).1
        have hs0 : s.lcm id ≠ 0 := by
          intro hz
          rw [Finset.lcm_eq_zero_iff] at hz
          rcases hz with ⟨b, hb, hb0⟩
          have hb1 : 1 ≤ b := (hS b (Finset.mem_insert_of_mem hb)).1
          have hb2 : b = 0 := hb0
          omega
        change (Nat.lcm a (s.lcm id)).factorization p ≤ e - 1
        rw [Nat.factorization_lcm (by omega) hs0, Finsupp.sup_apply]
        exact max_le (hS a (Finset.mem_insert_self a s)).2
          (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    omega

/-- For any prime `p` and `n ≥ 1`, `n.factorization p + 1 ≤ n`. -/
theorem factorization_add_one_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    n.factorization p + 1 ≤ n := by
  have h1 : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  have h2 : n.factorization p + 1 ≤ 2 ^ n.factorization p := by
    induction n.factorization p with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have h3 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
  omega

/-- For any prime `p` and `K ≥ 1`, `(postnikovLcm K).factorization p ≤ K - 1`. -/
theorem factorization_postnikovLcm_le {p K : ℕ} (hp : p.Prime) (hK : 1 ≤ K) :
    (postnikovLcm K).factorization p ≤ K - 1 := by
  have h1 := pow_factorization_postnikovLcm_le (p := p) hK
  have h2 : (postnikovLcm K).factorization p + 1 ≤ 2 ^ (postnikovLcm K).factorization p := by
    induction (postnikovLcm K).factorization p with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have h3 : 2 ^ (postnikovLcm K).factorization p ≤ p ^ (postnikovLcm K).factorization p :=
    Nat.pow_le_pow_left hp.two_le _
  omega

/-! ### Section 2: Elementary Univariate Polynomial Identity for Truncated Logarithm -/

/-- Truncated logarithm polynomial `∑_{j=1}^K (-1)^{j-1} X^j / j` over `ℚ`. -/
private noncomputable def truncLogRatPoly (K : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range K, Polynomial.C ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * Polynomial.X ^ (j + 1)

/-- Integer-cleared truncated logarithm polynomial
`L_K * ∑_{j=1}^K (-1)^{j-1} X^j / j ∈ ℤ[X]`. -/
private noncomputable def truncLogIntPoly (K : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range K,
    Polynomial.C ((-1 : ℤ) ^ j * ((postnikovLcm K / (j + 1) : ℕ) : ℤ)) * Polynomial.X ^ (j + 1)

private lemma truncLogIntPoly_map_rat (K : ℕ) :
    (truncLogIntPoly K).map (Int.castRingHom ℚ) =
      Polynomial.C (postnikovLcm K : ℚ) * truncLogRatPoly K := by
  unfold truncLogIntPoly truncLogRatPoly
  rw [Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK : j + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hdvd : j + 1 ∣ postnikovLcm K := dvd_postnikovLcm (Nat.succ_pos j) hjK
  have hq : ((postnikovLcm K / (j + 1) : ℕ) : ℚ) = (postnikovLcm K : ℚ) / ((j + 1 : ℕ) : ℚ) := by
    have hmul : (postnikovLcm K / (j + 1) : ℕ) * (j + 1) = postnikovLcm K :=
      Nat.div_mul_cancel hdvd
    have hj0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [eq_div_iff hj0]
    exact_mod_cast hmul
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  change (((-1 : ℤ) ^ j * ((postnikovLcm K / (j + 1) : ℕ) : ℤ) : ℤ) : ℚ) =
    (postnikovLcm K : ℚ) * ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ))
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hq]
  ring

private lemma derivative_truncLogRatPoly (K : ℕ) :
    Polynomial.derivative (truncLogRatPoly K) =
      ∑ j ∈ Finset.range K, (-Polynomial.X : Polynomial ℚ) ^ j := by
  unfold truncLogRatPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
    ← mul_assoc, ← Polynomial.C_mul]
  have hj0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hmul : (-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) = (-1 : ℚ) ^ j :=
    div_mul_cancel₀ _ hj0
  rw [hmul, show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by simp,
    mul_pow, ← Polynomial.C_pow]

/-- Univariate polynomial functional equation in `ℚ[T]`: for any `a, b : ℚ`, the polynomial
`L_K(a T + b T + a b T^2) - L_K(a T) - L_K(b T)` has vanishing coefficients in degrees `0..K`. -/
private lemma coeff_truncLogRatPoly_add_mul_eq_zero (K : ℕ) (a b : ℚ) :
    ∀ n ≤ K,
      ((truncLogRatPoly K).comp
          (Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) * Polynomial.X ^ 2) -
        (truncLogRatPoly K).comp (Polynomial.C a * Polynomial.X) -
        (truncLogRatPoly K).comp (Polynomial.C b * Polynomial.X)).coeff n = 0 := by
  set U : Polynomial ℚ :=
    Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) * Polynomial.X ^ 2
  set A : Polynomial ℚ := Polynomial.C a * Polynomial.X
  set B : Polynomial ℚ := Polynomial.C b * Polynomial.X
  set Q : Polynomial ℚ :=
    (truncLogRatPoly K).comp U - (truncLogRatPoly K).comp A - (truncLogRatPoly K).comp B
  have h1U : 1 + U = (1 + A) * (1 + B) := by
    dsimp only [U, A, B]
    rw [map_add, map_mul]
    ring
  have hdU : Polynomial.derivative U = Polynomial.C a * (1 + B) + Polynomial.C b * (1 + A) := by
    dsimp only [U, A, B]
    rw [map_add, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, map_add, map_mul]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hQ0 : Q.coeff 0 = 0 := by
    have hev0 : ∀ P : Polynomial ℚ, P.eval 0 = 0 → ((truncLogRatPoly K).comp P).eval 0 = 0 := by
      intro P hP
      rw [Polynomial.eval_comp, hP, truncLogRatPoly, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [zero_pow (Nat.succ_ne_zero j)]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_sub,
      hev0 U (by simp [U]), hev0 A (by simp [A]), hev0 B (by simp [B])]
    ring
  have hderiv : (1 + A) * (1 + B) * Polynomial.derivative Q =
      (-1 : Polynomial ℚ) ^ K *
        (Polynomial.C a * (1 + B) * (A ^ K - U ^ K) +
         Polynomial.C b * (1 + A) * (B ^ K - U ^ K)) := by
    have hdQ : Polynomial.derivative Q =
        Polynomial.derivative U * (Polynomial.derivative (truncLogRatPoly K)).comp U -
        Polynomial.C a * (Polynomial.derivative (truncLogRatPoly K)).comp A -
        Polynomial.C b * (Polynomial.derivative (truncLogRatPoly K)).comp B := by
      dsimp only [Q]
      rw [map_sub, map_sub, Polynomial.derivative_comp, Polynomial.derivative_comp,
        Polynomial.derivative_comp]
      have hdA : Polynomial.derivative A = Polynomial.C a := by
        dsimp only [A]; rw [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
      have hdB : Polynomial.derivative B = Polynomial.C b := by
        dsimp only [B]; rw [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
      rw [hdA, hdB]
    have hcomp_geom : ∀ P : Polynomial ℚ,
        (1 + P) * (Polynomial.derivative (truncLogRatPoly K)).comp P =
          1 - (-1 : Polynomial ℚ) ^ K * P ^ K := fun P ↦ by
      rw [derivative_truncLogRatPoly, Polynomial.sum_comp]
      have ht : ∀ j : ℕ, ((-Polynomial.X : Polynomial ℚ) ^ j).comp P = (-P) ^ j := fun j ↦ by
        rw [Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.X_comp]
      simp_rw [ht]
      have hg := geom_sum_mul (-P) K
      have h1 : -P - 1 = -(1 + P) := by ring
      rw [h1] at hg
      have h2 : (-P) ^ K = (-1 : Polynomial ℚ) ^ K * P ^ K := by rw [← neg_one_mul, mul_pow]
      rw [h2] at hg
      linear_combination -hg
    rw [hdQ, hdU]
    have h1 := hcomp_geom U
    have h2 := hcomp_geom A
    have h3 := hcomp_geom B
    rw [h1U] at h1
    linear_combination Polynomial.C a * (1 + B) * h1 + Polynomial.C b * (1 + A) * h1 -
      Polynomial.C a * (1 + B) * h2 - Polynomial.C b * (1 + A) * h3
  have hcoeff_R : ∀ m < K,
      ((1 + A) * (1 + B) * Polynomial.derivative Q).coeff m = 0 := by
    intro m hm
    rw [hderiv]
    have hX_dvd : Polynomial.X ^ K ∣
        (Polynomial.C a * (1 + B) * (A ^ K - U ^ K) +
         Polynomial.C b * (1 + A) * (B ^ K - U ^ K)) := by
      have hdA : Polynomial.X ^ K ∣ A ^ K := by
        dsimp only [A]; rw [mul_pow]; exact dvd_mul_left _ _
      have hdB : Polynomial.X ^ K ∣ B ^ K := by
        dsimp only [B]; rw [mul_pow]; exact dvd_mul_left _ _
      have hdU : Polynomial.X ^ K ∣ U ^ K := by
        have hX_U : Polynomial.X ∣ U := by
          refine ⟨Polynomial.C (a + b) + Polynomial.C (a * b) * Polynomial.X, ?_⟩
          dsimp only [U]; ring
        exact pow_dvd_pow_of_dvd hX_U K
      exact dvd_add (dvd_mul_of_dvd_right (dvd_sub hdA hdU) _)
        (dvd_mul_of_dvd_right (dvd_sub hdB hdU) _)
    rcases dvd_mul_of_dvd_right hX_dvd ((-1 : Polynomial ℚ) ^ K) with ⟨R, hR⟩
    rw [hR, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (not_le.mpr hm)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnK
    rcases n with _ | m
    · exact hQ0
    · have hmK : m < K := by omega
      have h0 := hcoeff_R m hmK
      have hAB : (1 + A) * (1 + B) = 1 + U := h1U.symm
      rw [hAB] at h0
      have hexpand : ((1 + U) * Polynomial.derivative Q).coeff m =
          (Polynomial.derivative Q).coeff m +
            (a + b) * (Polynomial.X * Polynomial.derivative Q).coeff m +
            (a * b) * (Polynomial.X ^ 2 * Polynomial.derivative Q).coeff m := by
        have h1 : (1 + U) * Polynomial.derivative Q =
            Polynomial.derivative Q +
              Polynomial.C (a + b) * (Polynomial.X * Polynomial.derivative Q) +
              Polynomial.C (a * b) * (Polynomial.X ^ 2 * Polynomial.derivative Q) := by
          dsimp only [U]; ring
        rw [h1, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      rw [hexpand] at h0
      have ht1 : (Polynomial.X * Polynomial.derivative Q).coeff m = 0 := by
        rcases m with _ | m'
        · simp
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
            ih (m' + 1) (by omega) (by omega)]
          simp
      have ht2 : (Polynomial.X ^ 2 * Polynomial.derivative Q).coeff m = 0 := by
        rcases m with _ | _ | m''
        · simp
        · rw [Polynomial.coeff_X_pow_mul']; simp
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ m'' + 2),
            show m'' + 2 - 2 = m'' by omega, Polynomial.coeff_derivative,
            ih (m'' + 1) (by omega) (by omega)]
          simp
      rw [ht1, ht2, mul_zero, mul_zero, add_zero, add_zero, Polynomial.coeff_derivative] at h0
      have hm_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h0).resolve_right hm_ne

/-- Integer polynomial congruence modulo `p ^ (κ * (K + 1))`. -/
private lemma eval_truncLogIntPoly_mul_modEq (p κ K : ℕ) (m n : ℤ) :
    (truncLogIntPoly K).eval ((p : ℤ) ^ κ * (m + n + (p : ℤ) ^ κ * m * n)) ≡
      (truncLogIntPoly K).eval ((p : ℤ) ^ κ * m) +
        (truncLogIntPoly K).eval ((p : ℤ) ^ κ * n) [ZMOD (p : ℤ) ^ (κ * (K + 1))] := by
  set U : Polynomial ℤ :=
    Polynomial.C (m + n) * Polynomial.X + Polynomial.C (m * n) * Polynomial.X ^ 2
  set A : Polynomial ℤ := Polynomial.C m * Polynomial.X
  set B : Polynomial ℤ := Polynomial.C n * Polynomial.X
  set Q : Polynomial ℤ :=
    (truncLogIntPoly K).comp U - (truncLogIntPoly K).comp A - (truncLogIntPoly K).comp B
  have hQ_coeff : ∀ d ≤ K, Q.coeff d = 0 := by
    intro d hd
    have hmap : Q.map (Int.castRingHom ℚ) = Polynomial.C (postnikovLcm K : ℚ) *
        ((truncLogRatPoly K).comp
            (Polynomial.C ((m : ℚ) + (n : ℚ)) * Polynomial.X +
              Polynomial.C ((m : ℚ) * (n : ℚ)) * Polynomial.X ^ 2) -
          (truncLogRatPoly K).comp (Polynomial.C (m : ℚ) * Polynomial.X) -
          (truncLogRatPoly K).comp (Polynomial.C (n : ℚ) * Polynomial.X)) := by
      dsimp only [Q]
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_comp,
        Polynomial.map_comp, truncLogIntPoly_map_rat, Polynomial.mul_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.C_comp]
      have hU : U.map (Int.castRingHom ℚ) =
          Polynomial.C ((m : ℚ) + (n : ℚ)) * Polynomial.X +
            Polynomial.C ((m : ℚ) * (n : ℚ)) * Polynomial.X ^ 2 := by
        dsimp only [U]; simp
      have hA : A.map (Int.castRingHom ℚ) = Polynomial.C (m : ℚ) * Polynomial.X := by
        dsimp only [A]; simp
      have hB : B.map (Int.castRingHom ℚ) = Polynomial.C (n : ℚ) * Polynomial.X := by
        dsimp only [B]; simp
      rw [hU, hA, hB]; ring
    have hc : (Q.map (Int.castRingHom ℚ)).coeff d = 0 := by
      rw [hmap, Polynomial.coeff_C_mul, coeff_truncLogRatPoly_add_mul_eq_zero K m n d hd, mul_zero]
    rw [Polynomial.coeff_map] at hc
    exact Int.cast_eq_zero.mp hc
  have hdvd : (p : ℤ) ^ (κ * (K + 1)) ∣ Q.eval ((p : ℤ) ^ κ) := by
    rw [Polynomial.eval_eq_sum]
    refine Finset.dvd_sum fun d _ ↦ ?_
    dsimp only
    by_cases hd : d ≤ K
    · rw [hQ_coeff d hd, zero_mul]; exact dvd_zero _
    · push Not at hd
      rw [← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (Nat.mul_le_mul_left κ hd)) _
  have hev : Q.eval ((p : ℤ) ^ κ) =
      (truncLogIntPoly K).eval ((p : ℤ) ^ κ * (m + n + (p : ℤ) ^ κ * m * n)) -
      ((truncLogIntPoly K).eval ((p : ℤ) ^ κ * m) +
        (truncLogIntPoly K).eval ((p : ℤ) ^ κ * n)) := by
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_comp,
      Polynomial.eval_comp]
    have hU : U.eval ((p : ℤ) ^ κ) = (p : ℤ) ^ κ * (m + n + (p : ℤ) ^ κ * m * n) := by
      dsimp only [U]; simp; ring
    have hA : A.eval ((p : ℤ) ^ κ) = (p : ℤ) ^ κ * m := by dsimp only [A]; simp; ring
    have hB : B.eval ((p : ℤ) ^ κ) = (p : ℤ) ^ κ * n := by dsimp only [B]; simp; ring
    rw [hU, hA, hB]; ring
  rw [hev] at hdvd
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

/-! ### Section 3: Truncated `p`-adic Logarithm on Principal Units `U_κ` -/

/-- For `j ≥ 1`, `j.factorization p ≤ κ * (j - 1)` when `κ ≥ 1` and `p` is prime. -/
theorem factorization_le_mul_pred {p κ j : ℕ} (hp : p.Prime) (hκ : 1 ≤ κ) (hj : 1 ≤ j) :
    j.factorization p ≤ κ * (j - 1) := by
  have h1 := factorization_add_one_le hp hj
  have h2 : j - 1 ≤ κ * (j - 1) := Nat.le_mul_of_pos_left _ hκ
  omega

/-- The `j`-th coefficient (`0 ≤ j < K`, corresponding to degree `j + 1`) of the truncated
`p`-adic logarithm in `ZMod (p ^ (γ - κ))`. -/
noncomputable def postnikovLogCoeff (p κ γ : ℕ) (j : ℕ) : ZMod (p ^ (γ - κ)) :=
  (-1 : ZMod (p ^ (γ - κ))) ^ j * ((ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹) *
    (p : ZMod (p ^ (γ - κ))) ^ (κ * j - (j + 1).factorization p)

/-- Definitional expansion of `DirichletCharacter.postnikovLogCoeff`. -/
theorem postnikovLogCoeff_def (p κ γ j : ℕ) :
    postnikovLogCoeff p κ γ j =
      (-1 : ZMod (p ^ (γ - κ))) ^ j * ((ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹) *
        (p : ZMod (p ^ (γ - κ))) ^ (κ * j - (j + 1).factorization p) :=
  rfl

/-- Truncated `p`-adic logarithm `ℤ → ZMod (p ^ (γ - κ))` on principal units
`1 + p ^ κ * m ∈ (ZMod (p ^ γ))ˣ`, evaluated as a degree-`K` polynomial in `m`. -/
noncomputable def postnikovLog (p κ γ K : ℕ) (m : ℤ) : ZMod (p ^ (γ - κ)) :=
  ∑ j ∈ Finset.range K, postnikovLogCoeff p κ γ j * (m : ZMod (p ^ (γ - κ))) ^ (j + 1)

/-- Definitional expansion of `DirichletCharacter.postnikovLog`. -/
theorem postnikovLog_def (p κ γ K : ℕ) (m : ℤ) :
    postnikovLog p κ γ K m =
      ∑ j ∈ Finset.range K, postnikovLogCoeff p κ γ j * (m : ZMod (p ^ (γ - κ))) ^ (j + 1) := rfl

/-- `postnikovLog` vanishes at `m = 0`. -/
@[simp]
theorem postnikovLog_zero (p κ γ K : ℕ) : postnikovLog p κ γ K 0 = 0 := by
  simp [postnikovLog]

/-- Exact relation between `truncLogIntPoly K (p ^ κ * m)` and `postnikovLog p κ γ K m`. -/
private lemma eval_truncLogIntPoly_eq_mul_postnikovLog {p κ γ K : ℕ}
    (hp : p.Prime) (hκ : 2 ≤ κ) (m : ℤ) :
    let L := postnikovLcm K
    let eL := L.factorization p
    (p : ℤ) ^ (κ + eL) ∣ (truncLogIntPoly K).eval ((p : ℤ) ^ κ * m) ∧
      (((truncLogIntPoly K).eval ((p : ℤ) ^ κ * m) / (p : ℤ) ^ (κ + eL) : ℤ) :
          ZMod (p ^ (γ - κ))) =
        (ordCompl[p] L : ZMod (p ^ (γ - κ))) * postnikovLog p κ γ K m := by
  intro L eL
  have hLpos : 0 < L := postnikovLcm_pos K
  have hLfac : L = ordCompl[p] L * p ^ eL := by
    simpa only [mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self L p).symm
  have hterm : ∀ j ∈ Finset.range K,
      (p : ℤ) ^ (κ + eL) ∣
        (-1 : ℤ) ^ j * ((L / (j + 1) : ℕ) : ℤ) * ((p : ℤ) ^ κ * m) ^ (j + 1) ∧
      (((-1 : ℤ) ^ j * ((L / (j + 1) : ℕ) : ℤ) * ((p : ℤ) ^ κ * m) ^ (j + 1) /
          (p : ℤ) ^ (κ + eL) : ℤ) : ZMod (p ^ (γ - κ))) =
        (ordCompl[p] L : ZMod (p ^ (γ - κ))) *
          (postnikovLogCoeff p κ γ j * (m : ZMod (p ^ (γ - κ))) ^ (j + 1)) := by
    intro j hj
    have hjK : j + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hdvd_L : j + 1 ∣ L := dvd_postnikovLcm (Nat.succ_pos j) hjK
    set ej := (j + 1).factorization p
    have hj_fac : ordCompl[p] (j + 1) * p ^ ej = j + 1 := by
      simpa only [mul_comm] using Nat.ordProj_mul_ordCompl_eq_self (j + 1) p
    have hej_le_eL : ej ≤ eL :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero j) hLpos.ne').mpr hdvd_L p
    have hfree_dvd : ordCompl[p] (j + 1) ∣ ordCompl[p] L := by
      have hcop : Nat.Coprime (ordCompl[p] (j + 1)) (p ^ eL) :=
        (Nat.coprime_ordCompl hp (Nat.succ_ne_zero j)).symm.pow_right eL
      refine hcop.dvd_of_dvd_mul_right ?_
      rw [← hLfac]
      exact (dvd_mul_right _ _).trans (by rw [hj_fac]; exact hdvd_L)
    have hq_nat : L / (j + 1) = (ordCompl[p] L / ordCompl[p] (j + 1)) * p ^ (eL - ej) := by
      have hj0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj0)
      rw [Nat.div_mul_cancel hdvd_L]
      symm
      calc (ordCompl[p] L / ordCompl[p] (j + 1)) * p ^ (eL - ej) * (j + 1)
          = (ordCompl[p] L / ordCompl[p] (j + 1)) * p ^ (eL - ej) *
              (ordCompl[p] (j + 1) * p ^ ej) := by rw [hj_fac]
        _ = ((ordCompl[p] L / ordCompl[p] (j + 1)) * ordCompl[p] (j + 1)) *
              (p ^ (eL - ej) * p ^ ej) := by ring
        _ = ordCompl[p] L * p ^ eL := by
              rw [Nat.div_mul_cancel hfree_dvd, ← pow_add, Nat.sub_add_cancel hej_le_eL]
        _ = L := hLfac.symm
    have hej_le_κj : ej ≤ κ * j := by
      have h1 := factorization_le_mul_pred (p := p) (κ := κ) (j := j + 1) hp (by omega)
        (Nat.succ_pos j)
      simpa only [Nat.add_sub_cancel] using h1
    have hexp_eq : (eL - ej) + κ * (j + 1) = (κ + eL) + (κ * j - ej) := by
      have hκj : κ * (j + 1) = κ * j + κ := by ring
      omega
    set qf : ℕ := ordCompl[p] L / ordCompl[p] (j + 1)
    have hval : (-1 : ℤ) ^ j * ((L / (j + 1) : ℕ) : ℤ) * ((p : ℤ) ^ κ * m) ^ (j + 1) =
        (p : ℤ) ^ (κ + eL) *
          ((-1 : ℤ) ^ j * (qf : ℤ) * (p : ℤ) ^ (κ * j - ej) * m ^ (j + 1)) := by
      rw [hq_nat, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
      have hp_eq : (p : ℤ) ^ (eL - ej) * (p : ℤ) ^ (κ * (j + 1)) =
          (p : ℤ) ^ (κ + eL) * (p : ℤ) ^ (κ * j - ej) := by
        rw [← pow_add, ← pow_add, hexp_eq]
      linear_combination (-1 : ℤ) ^ j * (qf : ℤ) * m ^ (j + 1) * hp_eq
    have hp_ne : (p : ℤ) ^ (κ + eL) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    refine ⟨⟨_, hval⟩, ?_⟩
    rw [hval, Int.mul_ediv_cancel_left _ hp_ne]
    have hunit : IsUnit (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ))) := by
      have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      exact (ZMod.isUnit_iff_coprime _ _).mpr
        ((Nat.coprime_ordCompl hp (Nat.succ_ne_zero j)).symm.pow_right _)
    have hdiv_cast : (qf : ZMod (p ^ (γ - κ))) =
        (ordCompl[p] L : ZMod (p ^ (γ - κ))) *
          (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ := by
      have hmul_z : (qf : ZMod (p ^ (γ - κ))) *
          (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ))) =
          (ordCompl[p] L : ZMod (p ^ (γ - κ))) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hfree_dvd]
      have hinv : (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ))) *
          (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hunit
      calc (qf : ZMod (p ^ (γ - κ)))
          = (qf : ZMod (p ^ (γ - κ))) *
              ((ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ))) *
                (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹) := by rw [hinv, mul_one]
        _ = ((qf : ZMod (p ^ (γ - κ))) *
              (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))) *
              (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ := by ring
        _ = (ordCompl[p] L : ZMod (p ^ (γ - κ))) *
              (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ := by rw [hmul_z]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      hdiv_cast, postnikovLogCoeff]
    ring
  have heval : (truncLogIntPoly K).eval ((p : ℤ) ^ κ * m) =
      ∑ j ∈ Finset.range K,
        (-1 : ℤ) ^ j * ((L / (j + 1) : ℕ) : ℤ) * ((p : ℤ) ^ κ * m) ^ (j + 1) := by
    unfold truncLogIntPoly
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [L]
  rw [heval]
  refine ⟨Finset.dvd_sum fun j hj ↦ (hterm j hj).1, ?_⟩
  have hsum_div : ∀ (S : Finset ℕ) (f : ℕ → ℤ) (d : ℤ), d ≠ 0 → (∀ j ∈ S, d ∣ f j) →
      (∑ j ∈ S, f j) / d = ∑ j ∈ S, f j / d := by
    intro S f d hd hfd
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Int.add_ediv_of_dvd_left (hfd a (Finset.mem_insert_self a s)),
        ih fun j hj ↦ hfd j (Finset.mem_insert_of_mem hj)]
  rw [hsum_div _ _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) fun j hj ↦ (hterm j hj).1,
    Int.cast_sum, postnikovLog, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ (hterm j hj).2

/-- **Homomorphism property of `postnikovLog`**: for prime `p`, `κ ≥ 2`, and
`γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)`, `postnikovLog` maps principal-unit
multiplication `(1 + p^κ m)(1 + p^κ n) = 1 + p^κ (m + n + p^κ m n)` to addition in
`ZMod (p ^ (γ - κ))`. -/
theorem postnikovLog_mul {p κ γ K : ℕ} (hp : p.Prime) (hκ : 2 ≤ κ)
    (hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)) (m n : ℤ) :
    postnikovLog p κ γ K (m + n + (p : ℤ) ^ κ * m * n) =
      postnikovLog p κ γ K m + postnikovLog p κ γ K n := by
  by_cases hκγ : κ ≤ γ
  · set L := postnikovLcm K
    set eL := L.factorization p
    have hLpos : 0 < L := postnikovLcm_pos K
    have h1 := eval_truncLogIntPoly_eq_mul_postnikovLog (γ := γ) (K := K) hp hκ
      (m + n + (p : ℤ) ^ κ * m * n)
    have h2 := eval_truncLogIntPoly_eq_mul_postnikovLog (γ := γ) (K := K) hp hκ m
    have h3 := eval_truncLogIntPoly_eq_mul_postnikovLog (γ := γ) (K := K) hp hκ n
    have hmod := eval_truncLogIntPoly_mul_modEq p κ K m n
    have hdvd_exp : (γ - κ) + (κ + eL) ≤ κ * (K + 1) := by omega
    have hdvd_full : (p : ℤ) ^ ((γ - κ) + (κ + eL)) ∣
        (truncLogIntPoly K).eval ((p : ℤ) ^ κ * (m + n + (p : ℤ) ^ κ * m * n)) -
        ((truncLogIntPoly K).eval ((p : ℤ) ^ κ * m) +
          (truncLogIntPoly K).eval ((p : ℤ) ^ κ * n)) :=
      (pow_dvd_pow (p : ℤ) hdvd_exp).trans (Int.modEq_iff_dvd.mp hmod.symm)
    set D : ℤ := (p : ℤ) ^ (κ + eL)
    have hD_ne : D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    rcases h1.1 with ⟨q1, hq1⟩
    rcases h2.1 with ⟨q2, hq2⟩
    rcases h3.1 with ⟨q3, hq3⟩
    have hq_dvd : (p : ℤ) ^ (γ - κ) ∣ q1 - (q2 + q3) := by
      rw [hq1, hq2, hq3, pow_add] at hdvd_full
      have : D * q1 - (D * q2 + D * q3) = (q1 - (q2 + q3)) * D := by ring
      rw [this] at hdvd_full
      exact (mul_dvd_mul_iff_right hD_ne).mp hdvd_full
    have hq_eq : (q1 : ZMod (p ^ (γ - κ))) =
        (q2 : ZMod (p ^ (γ - κ))) + (q3 : ZMod (p ^ (γ - κ))) := by
      have h0 : ((q1 - (q2 + q3) : ℤ) : ZMod (p ^ (γ - κ))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hq_dvd)
      push_cast at h0
      linear_combination h0
    have hq1' : (q1 : ZMod (p ^ (γ - κ))) =
        (ordCompl[p] L : ZMod (p ^ (γ - κ))) *
          postnikovLog p κ γ K (m + n + (p : ℤ) ^ κ * m * n) := by
      have := h1.2; rw [hq1, Int.mul_ediv_cancel_left _ hD_ne] at this; exact this
    have hq2' : (q2 : ZMod (p ^ (γ - κ))) =
        (ordCompl[p] L : ZMod (p ^ (γ - κ))) * postnikovLog p κ γ K m := by
      have := h2.2; rw [hq2, Int.mul_ediv_cancel_left _ hD_ne] at this; exact this
    have hq3' : (q3 : ZMod (p ^ (γ - κ))) =
        (ordCompl[p] L : ZMod (p ^ (γ - κ))) * postnikovLog p κ γ K n := by
      have := h3.2; rw [hq3, Int.mul_ediv_cancel_left _ hD_ne] at this; exact this
    rw [hq1', hq2', hq3', ← mul_add] at hq_eq
    have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hunit : IsUnit (ordCompl[p] L : ZMod (p ^ (γ - κ))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_ordCompl hp hLpos.ne').symm.pow_right _)
    exact hunit.mul_left_cancel hq_eq
  · have hsub : γ - κ = 0 := by omega
    have h1 : Subsingleton (ZMod (p ^ (γ - κ))) := by rw [hsub, pow_zero]; infer_instance
    exact Subsingleton.elim _ _

/-- `postnikovLog p κ γ K m` depends only on `m` modulo `p ^ (γ - κ)`. -/
theorem postnikovLog_congr_mod {p κ γ K : ℕ} {m₁ m₂ : ℤ}
    (h : (m₁ : ZMod (p ^ (γ - κ))) = (m₂ : ZMod (p ^ (γ - κ)))) :
    postnikovLog p κ γ K m₁ = postnikovLog p κ γ K m₂ := by
  simp only [postnikovLog, h]

/-- Evaluation of `postnikovLog` on the top subgroup `p ^ (γ - κ - 1) * u`: for `κ ≥ 2` and
`γ > κ`, all higher terms `j ≥ 1` vanish modulo `p ^ (γ - κ)`. -/
theorem postnikovLog_top_layer {p κ γ K : ℕ} (hp : p.Prime) (hκ : 2 ≤ κ) (hκγ : κ < γ)
    (hK : 1 ≤ K) (u : ℤ) :
    postnikovLog p κ γ K ((p : ℤ) ^ (γ - κ - 1) * u) =
      (((p : ℤ) ^ (γ - κ - 1) * u : ℤ) : ZMod (p ^ (γ - κ))) := by
  rw [postnikovLog, Finset.sum_eq_single 0]
  · simp [postnikovLogCoeff]
  · intro j _ hj0
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hfac := factorization_add_one_le (p := p) (n := j + 1) hp (Nat.succ_pos j)
    have hκj_ge : 2 * j ≤ κ * j := Nat.mul_le_mul_right j hκ
    have hexp_ge : γ - κ ≤ (κ * j - (j + 1).factorization p) + (γ - κ - 1) * (j + 1) := by
      have h1 : 1 ≤ κ * j - (j + 1).factorization p := by omega
      have h2 : γ - κ - 1 ≤ (γ - κ - 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
      omega
    have hp0 : (p : ZMod (p ^ (γ - κ))) ^
        ((κ * j - (j + 1).factorization p) + (γ - κ - 1) * (j + 1)) = 0 := by
      have hdvd : p ^ (γ - κ) ∣
          p ^ ((κ * j - (j + 1).factorization p) + (γ - κ - 1) * (j + 1)) :=
        pow_dvd_pow p hexp_ge
      simpa only [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [postnikovLogCoeff]
    push_cast
    rw [mul_pow, ← pow_mul]
    calc (-1 : ZMod (p ^ (γ - κ))) ^ j * (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ *
          (p : ZMod (p ^ (γ - κ))) ^ (κ * j - (j + 1).factorization p) *
          ((p : ZMod (p ^ (γ - κ))) ^ ((γ - κ - 1) * (j + 1)) *
            (u : ZMod (p ^ (γ - κ))) ^ (j + 1))
        = (-1 : ZMod (p ^ (γ - κ))) ^ j * (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ *
            (u : ZMod (p ^ (γ - κ))) ^ (j + 1) *
            (p : ZMod (p ^ (γ - κ))) ^
              ((κ * j - (j + 1).factorization p) + (γ - κ - 1) * (j + 1)) := by
          rw [pow_add]; ring
      _ = 0 := by rw [hp0, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr hK) h0

/-- **Injectivity on `ZMod (p ^ (γ - κ))`**: for `κ ≥ 2` and `K ≥ 1`, if
`postnikovLog p κ γ K m = 0` in `ZMod (p ^ (γ - κ))`, then `m ≡ 0 (mod p ^ (γ - κ))`. -/
theorem postnikovLog_eq_zero_iff {p κ γ K : ℕ} (hp : p.Prime) (hκ : 2 ≤ κ) (hK : 1 ≤ K)
    (m : ℤ) :
    postnikovLog p κ γ K m = 0 ↔ (m : ZMod (p ^ (γ - κ))) = 0 := by
  have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨fun h0 ↦ ?_, fun hm ↦ by
    rw [postnikovLog_congr_mod (m₂ := 0) (by simpa using hm), postnikovLog_zero]⟩
  have hstep : ∀ e : ℕ, e ≤ γ - κ → (p : ℤ) ^ e ∣ m := by
    intro e
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro he
      obtain ⟨m₀, rfl⟩ := ih (by omega)
      have hhigher : ∀ j ∈ Finset.range K, j ≠ 0 →
          (p : ZMod (p ^ (γ - κ))) ^ (e + 1) ∣
            postnikovLogCoeff p κ γ j *
              (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) ^ (j + 1) := by
        intro j _ hj0
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hfac := factorization_add_one_le (p := p) (n := j + 1) hp (Nat.succ_pos j)
        have hκj_ge : 2 * j ≤ κ * j := Nat.mul_le_mul_right j hκ
        have hexp : e + 1 ≤ (κ * j - (j + 1).factorization p) + e * (j + 1) := by
          have h1 : 1 ≤ κ * j - (j + 1).factorization p := by omega
          have h2 : e ≤ e * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
          omega
        rw [postnikovLogCoeff]
        push_cast
        rw [mul_pow, ← pow_mul]
        refine dvd_trans (pow_dvd_pow (p : ZMod (p ^ (γ - κ))) hexp) ?_
        rw [pow_add]
        exact ⟨(-1 : ZMod (p ^ (γ - κ))) ^ j * (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹ *
          (m₀ : ZMod (p ^ (γ - κ))) ^ (j + 1), by ring⟩
      have hrest_dvd : (p : ZMod (p ^ (γ - κ))) ^ (e + 1) ∣
          ∑ j ∈ (Finset.range K).erase 0,
            postnikovLogCoeff p κ γ j *
              (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) ^ (j + 1) :=
        Finset.dvd_sum fun j hj ↦ hhigher j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      have hsplit : postnikovLog p κ γ K ((p : ℤ) ^ e * m₀) =
          (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) +
            ∑ j ∈ (Finset.range K).erase 0,
              postnikovLogCoeff p κ γ j *
                (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) ^ (j + 1) := by
        rw [postnikovLog, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hK)]
        simp [postnikovLogCoeff]
      rw [hsplit] at h0
      have hdvd_z : (p : ZMod (p ^ (γ - κ))) ^ (e + 1) ∣
          (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) := by
        have : (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) =
            -(∑ j ∈ (Finset.range K).erase 0,
              postnikovLogCoeff p κ γ j *
                (((p : ℤ) ^ e * m₀ : ℤ) : ZMod (p ^ (γ - κ))) ^ (j + 1)) :=
          eq_neg_of_add_eq_zero_left h0
        rw [this]; exact dvd_neg.mpr hrest_dvd
      rcases hdvd_z with ⟨c, hc⟩
      have hcast : ((p : ℤ) ^ e * m₀ - (p : ℤ) ^ (e + 1) * (c.val : ℤ) : ℤ) ≡
          0 [ZMOD (p : ℤ) ^ (γ - κ)] := by
        rw [Int.modEq_zero_iff_dvd]
        have hz : (((p : ℤ) ^ e * m₀ - (p : ℤ) ^ (e + 1) * (c.val : ℤ) : ℤ) :
            ZMod (p ^ (γ - κ))) = 0 := by
          rw [Int.cast_sub, hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, sub_self]
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have h1 : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ e * m₀ - (p : ℤ) ^ (e + 1) * (c.val : ℤ) :=
        (pow_dvd_pow (p : ℤ) he).trans (Int.modEq_zero_iff_dvd.mp hcast)
      have h2 : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ (e + 1) * (c.val : ℤ) := dvd_mul_right _ _
      simpa using dvd_add h1 h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hstep (γ - κ) le_rfl)

/-! ### Section 4: Postnikov Polynomial Phase for Prime-Power Dirichlet Characters -/

/-- Additive-to-additive map `ZMod (p ^ (γ - κ)) → ZMod (p ^ (γ - κ))` induced by
`postnikovLog`. -/
noncomputable def postnikovLogZMod (p κ γ K : ℕ) (x : ZMod (p ^ (γ - κ))) :
    ZMod (p ^ (γ - κ)) :=
  postnikovLog p κ γ K (x.val : ℤ)

/-- Definitional expansion of `DirichletCharacter.postnikovLogZMod`. -/
theorem postnikovLogZMod_def (p κ γ K : ℕ) (x : ZMod (p ^ (γ - κ))) :
    postnikovLogZMod p κ γ K x = postnikovLog p κ γ K (x.val : ℤ) :=
  rfl

/-- `postnikovLogZMod` agrees with `postnikovLog` on all integer casts. -/
theorem postnikovLogZMod_intCast {p κ γ K : ℕ} (hp : p.Prime) (m : ℤ) :
    postnikovLogZMod p κ γ K (m : ZMod (p ^ (γ - κ))) = postnikovLog p κ γ K m := by
  have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine postnikovLog_congr_mod ?_
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- For prime `p`, `κ ≥ 2`, `K ≥ 1`, and `γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)`,
`postnikovLogZMod p κ γ K` is a bijection on `ZMod (p ^ (γ - κ))`. -/
theorem postnikovLogZMod_bijective {p κ γ K : ℕ} (hp : p.Prime) (hκ : 2 ≤ κ) (hK : 1 ≤ K)
    (hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)) :
    Function.Bijective (postnikovLogZMod p κ γ K) := by
  have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ γ) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
  by_cases hκγ : κ ≤ γ
  · have hcop_x : IsCoprime ((p ^ γ : ℕ) : ℤ) (1 + (p : ℤ) ^ κ * (x.val : ℤ)) := by
      have hcop_p : IsCoprime (p : ℤ) (1 + (p : ℤ) ^ κ * (x.val : ℤ)) := by
        refine ⟨-((p : ℤ) ^ (κ - 1) * (x.val : ℤ)), 1, ?_⟩
        have hpow : (p : ℤ) ^ (κ - 1) * (p : ℤ) = (p : ℤ) ^ κ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        linear_combination (x.val : ℤ) * (-hpow)
      simpa only [Nat.cast_pow] using hcop_p.pow_left
    have hunit_x : IsUnit ((1 + (p : ℤ) ^ κ * (x.val : ℤ) : ℤ) : ZMod (p ^ γ)) :=
      (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr hcop_x
    set ux : (ZMod (p ^ γ))ˣ := hunit_x.unit
    set w : ZMod (p ^ γ) :=
      ((1 + (p : ℤ) ^ κ * (y.val : ℤ) : ℤ) : ZMod (p ^ γ)) * (ux⁻¹ : (ZMod (p ^ γ))ˣ)
    have hdvd : p ^ κ ∣ p ^ γ := pow_dvd_pow p hκγ
    have hcast : (ZMod.castHom hdvd (ZMod (p ^ κ))) w = 1 := by
      have hux_c : (ZMod.castHom hdvd (ZMod (p ^ κ))) (ux : ZMod (p ^ γ)) = 1 := by
        have h1 : (ux : ZMod (p ^ γ)) =
            1 + ((p ^ κ : ℕ) : ZMod (p ^ γ)) * (x.val : ZMod (p ^ γ)) := by
          simp only [ux, IsUnit.unit_spec]
          push_cast; ring
        rw [h1, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      have hux_inv : (ZMod.castHom hdvd (ZMod (p ^ κ)))
          ((ux⁻¹ : (ZMod (p ^ γ))ˣ) : ZMod (p ^ γ)) = 1 := by
        have h1 : (ZMod.castHom hdvd (ZMod (p ^ κ))) ((ux : ZMod (p ^ γ)) *
            ((ux⁻¹ : (ZMod (p ^ γ))ˣ) : ZMod (p ^ γ))) = 1 := by
          rw [Units.mul_inv, map_one]
        rw [map_mul, hux_c, one_mul] at h1
        exact h1
      have hy_c : (ZMod.castHom hdvd (ZMod (p ^ κ)))
          ((1 + (p : ℤ) ^ κ * (y.val : ℤ) : ℤ) : ZMod (p ^ γ)) = 1 := by
        have h1 : ((1 + (p : ℤ) ^ κ * (y.val : ℤ) : ℤ) : ZMod (p ^ γ)) =
            1 + ((p ^ κ : ℕ) : ZMod (p ^ γ)) * (y.val : ZMod (p ^ γ)) := by push_cast; ring
        rw [h1, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      dsimp only [w]
      rw [map_mul, hy_c, hux_inv, mul_one]
    have hw_dvd : (p : ℤ) ^ κ ∣ (w.val : ℤ) - 1 := by
      have h0 : (((w.val : ℤ) - 1 : ℤ) : ZMod (p ^ κ)) = 0 := by
        push_cast
        have := hcast
        rw [← ZMod.natCast_zmod_val w, map_natCast] at this
        rw [this, sub_self]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rcases hw_dvd with ⟨z, hz⟩
    have hw_eq : w = ((1 + (p : ℤ) ^ κ * z : ℤ) : ZMod (p ^ γ)) := by
      have hz' : (w.val : ℤ) = 1 + (p : ℤ) ^ κ * z := by linarith
      rw [← ZMod.natCast_zmod_val w, ← Int.cast_natCast (w.val), hz']
    have hmul_zmod :
        ((1 + (p : ℤ) ^ κ * ((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z) : ℤ) :
          ZMod (p ^ γ)) = ((1 + (p : ℤ) ^ κ * (y.val : ℤ) : ℤ) : ZMod (p ^ γ)) := by
      have h1 : (1 + (p : ℤ) ^ κ * ((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z)) =
          (1 + (p : ℤ) ^ κ * (x.val : ℤ)) * (1 + (p : ℤ) ^ κ * z) := by ring
      have hux_val : (ux : ZMod (p ^ γ)) = ((1 + (p : ℤ) ^ κ * (x.val : ℤ) : ℤ) : ZMod (p ^ γ)) :=
        IsUnit.unit_spec hunit_x
      rw [h1, Int.cast_mul, ← hw_eq, ← hux_val]
      dsimp only [w]
      rw [mul_left_comm, Units.mul_inv, mul_one]
    have hdiff_mod : ((((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z) - (y.val : ℤ) : ℤ) :
        ZMod (p ^ (γ - κ))) = 0 := by
      have hdvd_γ : (p : ℤ) ^ γ ∣
          (1 + (p : ℤ) ^ κ * ((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z)) -
            (1 + (p : ℤ) ^ κ * (y.val : ℤ)) := by
        have h0 : (((1 + (p : ℤ) ^ κ * ((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z) -
            (1 + (p : ℤ) ^ κ * (y.val : ℤ)) : ℤ) : ZMod (p ^ γ))) = 0 := by
          rw [Int.cast_sub, hmul_zmod, sub_self]
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hfac : (1 + (p : ℤ) ^ κ * ((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z)) -
          (1 + (p : ℤ) ^ κ * (y.val : ℤ)) =
          (p : ℤ) ^ κ * (((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z) - (y.val : ℤ)) := by
        ring
      rw [hfac, show (p : ℤ) ^ γ = (p : ℤ) ^ κ * (p : ℤ) ^ (γ - κ) by
        rw [← pow_add, Nat.add_sub_cancel' hκγ]] at hdvd_γ
      have hdiv :=
        (mul_dvd_mul_iff_left (pow_ne_zero κ (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hdvd_γ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hdiv)
    have hlog_eq : postnikovLog p κ γ K ((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z) =
        postnikovLog p κ γ K (y.val : ℤ) := by
      refine postnikovLog_congr_mod ?_
      rw [Int.cast_sub] at hdiff_mod
      exact sub_eq_zero.mp hdiff_mod
    rw [postnikovLog_mul hp hκ hγK] at hlog_eq
    have hlog_z : postnikovLog p κ γ K z = 0 := by
      have hxy' : postnikovLog p κ γ K (x.val : ℤ) = postnikovLog p κ γ K (y.val : ℤ) := hxy
      rw [hxy'] at hlog_eq
      exact add_left_cancel (hlog_eq.trans (add_zero _).symm)
    have hz0 : (z : ZMod (p ^ (γ - κ))) = 0 := (postnikovLog_eq_zero_iff hp hκ hK z).mp hlog_z
    have hx_eq_y : (x.val : ZMod (p ^ (γ - κ))) = (y.val : ZMod (p ^ (γ - κ))) := by
      rw [Int.cast_sub] at hdiff_mod
      have hsum : (((x.val : ℤ) + z + (p : ℤ) ^ κ * (x.val : ℤ) * z : ℤ) :
          ZMod (p ^ (γ - κ))) = ((y.val : ℤ) : ZMod (p ^ (γ - κ))) := sub_eq_zero.mp hdiff_mod
      push_cast at hsum
      rw [hz0, add_zero, mul_zero, add_zero] at hsum
      exact hsum
    simpa only [ZMod.natCast_zmod_val] using hx_eq_y
  · have hsub : γ - κ = 0 := by omega
    have h1 : Subsingleton (ZMod (p ^ (γ - κ))) := by rw [hsub, pow_zero]; infer_instance
    exact Subsingleton.elim x y

/-- Every additive homomorphism `ZMod N → ℂ` sending `0 ↦ 1` and `x + y ↦ f x * f y` is of the
form `x ↦ exp (2 * π * I * (A * x.val) / N)` for some `A < N`. -/
private lemma exists_exp_of_zmod_add_char {N : ℕ} (hN : 0 < N) (f : ZMod N → ℂ)
    (hf0 : f 0 = 1) (hfadd : ∀ x y : ZMod N, f (x + y) = f x * f y) :
    ∃ A : ℕ, A < N ∧ ∀ x : ZMod N,
      f x = Complex.exp (2 * π * I * ((((A : ℝ) * (x.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hf_nat : ∀ k : ℕ, f (k : ZMod N) = (f 1) ^ k := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih => rw [Nat.cast_succ, hfadd, ih, pow_succ]
  have hf1_pow : (f 1) ^ N = 1 := by
    rw [← hf_nat N, ZMod.natCast_self, hf0]
  have hnorm1 : ‖f 1‖ = 1 := by
    have h1 : ‖f 1‖ ^ N = 1 := by rw [← norm_pow, hf1_pow, norm_one]
    have hpos : 0 ≤ ‖f 1‖ := norm_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖f 1‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt hpos hN.ne'
      rw [one_pow] at this; linarith
    · have : 1 ^ N < ‖f 1‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hN.ne'
      rw [one_pow] at this; linarith
  have hexp_arg : f 1 = Complex.exp (Complex.arg (f 1) * I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (f 1)
    rw [hnorm1, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  have hexpN : Complex.exp ((N : ℂ) * (Complex.arg (f 1) * I)) = 1 := by
    rw [Complex.exp_natCast_mul, ← hexp_arg, hf1_pow]
  rw [Complex.exp_eq_one_iff] at hexpN
  obtain ⟨k, hk⟩ := hexpN
  have hk_real : (N : ℝ) * Complex.arg (f 1) = (k : ℝ) * (2 * π) := by
    have him := congrArg Complex.im hk
    simp only [mul_re, mul_im, natCast_re, natCast_im, ofReal_re, ofReal_im, I_re, I_im,
      intCast_re, intCast_im, re_ofNat, im_ofNat, mul_zero, mul_one, zero_mul, add_zero,
      sub_zero] at him
    linarith
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : Complex.arg (f 1) = 2 * π * ((k : ℝ) / (N : ℝ)) := by
    field_simp [hN_ne]; linarith
  set A : ℕ := (k % (N : ℤ)).toNat
  have hA_lt : A < N := by
    have h1 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hN.ne')
    have h2 : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hN)
    omega
  refine ⟨A, hA_lt, fun x ↦ ?_⟩
  have hfx : f x = (f 1) ^ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact hf_nat x.val
  rw [hfx, hexp_arg, ← Complex.exp_natCast_mul, harg]
  have hdiv := Int.mul_ediv_add_emod k (N : ℤ)
  have hA_cast : (A : ℤ) = k % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hN.ne'))
  have hk_eq : (k : ℝ) = (N : ℝ) * ((k / (N : ℤ) : ℤ) : ℝ) + (A : ℝ) := by
    have : k = (N : ℤ) * (k / (N : ℤ)) + (A : ℤ) := by linarith
    exact_mod_cast this
  have hphase_r : (x.val : ℝ) * (2 * π * ((k : ℝ) / (N : ℝ))) =
      2 * π * (((A : ℝ) * (x.val : ℝ)) / (N : ℝ)) +
        (((x.val : ℤ) * (k / (N : ℤ)) : ℤ) : ℝ) * (2 * π) := by
    rw [hk_eq]; push_cast; field_simp [hN_ne]; ring
  have hphase : (x.val : ℂ) * ((2 * π * ((k : ℝ) / (N : ℝ)) : ℝ) * I) =
      2 * π * I * ((((A : ℝ) * (x.val : ℝ)) / (N : ℝ) : ℝ) : ℂ) +
        (((x.val : ℤ) * (k / (N : ℤ)) : ℤ) : ℂ) * (2 * π * I) := by
    have h1 := congrArg (fun r : ℝ ↦ (r : ℂ) * I) hphase_r
    push_cast at h1 ⊢
    linear_combination h1
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Principal-unit Postnikov phase theorem**: for prime `p`, `κ ≥ 2`, `γ > κ`, `K ≥ 1` with
`γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)`, every Dirichlet character
`χ : DirichletCharacter ℂ (p ^ γ)` admits `A < p ^ (γ - κ)` such that
`χ (1 + p ^ κ * m) = exp (2 * π * I * A * (postnikovLog p κ γ K m).val / p ^ (γ - κ))`
for all `m : ℤ`, with `¬ (p ∣ A)` whenever `χ.IsPrimitive`. -/
theorem exists_postnikov_principal_phase {p κ γ K : ℕ} (hp : p.Prime) (hκ : 2 ≤ κ) (hκγ : κ < γ)
    (hK : 1 ≤ K) (hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1))
    (χ : DirichletCharacter ℂ (p ^ γ)) :
    ∃ A : ℕ, A < p ^ (γ - κ) ∧
      (∀ m : ℤ,
        χ ((1 + (p : ℤ) ^ κ * m : ℤ) : ZMod (p ^ γ)) =
          Complex.exp (2 * π * I * ((((A : ℝ) * ((postnikovLog p κ γ K m).val : ℝ)) /
            ((p ^ (γ - κ) : ℕ) : ℝ) : ℝ) : ℂ))) ∧
      (χ.IsPrimitive → ¬ (p ∣ A)) := by
  have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ γ) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hbij := postnikovLogZMod_bijective (p := p) (κ := κ) (γ := γ) (K := K) hp hκ hK hγK
  let e : ZMod (p ^ (γ - κ)) ≃ ZMod (p ^ (γ - κ)) := Equiv.ofBijective _ hbij
  let g : ZMod (p ^ (γ - κ)) → ℂ := fun x ↦
    χ ((1 + (p : ℤ) ^ κ * ((e.symm x).val : ℤ) : ℤ) : ZMod (p ^ γ))
  have hg_of_m : ∀ m : ℤ,
      g (postnikovLog p κ γ K m) = χ ((1 + (p : ℤ) ^ κ * m : ℤ) : ZMod (p ^ γ)) := by
    intro m
    dsimp only [g]
    have hlog_eq : postnikovLog p κ γ K m = e (m : ZMod (p ^ (γ - κ))) :=
      (postnikovLogZMod_intCast hp m).symm
    rw [hlog_eq, Equiv.symm_apply_apply]
    congr 1
    have hdiff : ((m : ZMod (p ^ (γ - κ))).val : ℤ) ≡ m [ZMOD (p : ℤ) ^ (γ - κ)] := by
      rw [Int.modEq_iff_dvd]
      have hz : ((m - ((m : ZMod (p ^ (γ - κ))).val : ℤ) : ℤ) : ZMod (p ^ (γ - κ))) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hmul : (p : ℤ) ^ γ ∣
        (1 + (p : ℤ) ^ κ * ((m : ZMod (p ^ (γ - κ))).val : ℤ)) - (1 + (p : ℤ) ^ κ * m) := by
      have h1 : (1 + (p : ℤ) ^ κ * ((m : ZMod (p ^ (γ - κ))).val : ℤ)) -
          (1 + (p : ℤ) ^ κ * m) =
          (p : ℤ) ^ κ * (((m : ZMod (p ^ (γ - κ))).val : ℤ) - m) := by ring
      rw [h1, show (p : ℤ) ^ γ = (p : ℤ) ^ κ * (p : ℤ) ^ (γ - κ) by
        rw [← pow_add, Nat.add_sub_cancel' hκγ.le]]
      exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp hdiff.symm)
    have h0 : (((1 + (p : ℤ) ^ κ * ((m : ZMod (p ^ (γ - κ))).val : ℤ)) -
        (1 + (p : ℤ) ^ κ * m) : ℤ) : ZMod (p ^ γ)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hmul)
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  have hg0 : g 0 = 1 := by
    simpa [postnikovLog_zero] using hg_of_m 0
  have hgadd : ∀ x y : ZMod (p ^ (γ - κ)), g (x + y) = g x * g y := by
    intro x y
    set mx : ℤ := ((e.symm x).val : ℤ)
    set my : ℤ := ((e.symm y).val : ℤ)
    have hx : postnikovLog p κ γ K mx = x := e.apply_symm_apply x
    have hy : postnikovLog p κ γ K my = y := e.apply_symm_apply y
    rw [← hx, ← hy, ← postnikovLog_mul hp hκ hγK mx my, hg_of_m, hg_of_m, hg_of_m]
    have hprod : (1 + (p : ℤ) ^ κ * (mx + my + (p : ℤ) ^ κ * mx * my)) =
        (1 + (p : ℤ) ^ κ * mx) * (1 + (p : ℤ) ^ κ * my) := by ring
    rw [hprod, Int.cast_mul, map_mul]
  obtain ⟨A, hAlt, hA⟩ := exists_exp_of_zmod_add_char (pow_pos hp.pos (γ - κ)) g hg0 hgadd
  refine ⟨A, hAlt, fun m ↦ ?_, fun hprim hdvdA ↦ ?_⟩
  · rw [← hg_of_m m, hA]
  · have hdvd_prev : p ^ (γ - 1) ∣ p ^ γ := pow_dvd_pow p (Nat.sub_le γ 1)
    have hfac : χ.FactorsThrough (p ^ (γ - 1)) := by
      rw [factorsThrough_iff_ker_unitsMap hdvd_prev]
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      have hu_mod : ((u : ZMod (p ^ γ)).val : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ (γ - 1)] := by
        have hc : (ZMod.castHom hdvd_prev (ZMod (p ^ (γ - 1)))) (u : ZMod (p ^ γ)) = 1 := by
          have := congrArg Units.val hu
          simpa [ZMod.unitsMap_val] using this
        have h0 : ((((u : ZMod (p ^ γ)).val : ℤ) - 1 : ℤ) : ZMod (p ^ (γ - 1))) = 0 := by
          push_cast
          rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ γ)), map_natCast] at hc
          rw [hc, sub_self]
        exact (Int.modEq_iff_dvd.mpr
          (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)).symm
      rcases Int.modEq_iff_dvd.mp hu_mod.symm with ⟨t, ht⟩
      have hu_eq : (u : ZMod (p ^ γ)) =
          ((1 + (p : ℤ) ^ κ * ((p : ℤ) ^ (γ - κ - 1) * t) : ℤ) : ZMod (p ^ γ)) := by
        have ht' : ((u : ZMod (p ^ γ)).val : ℤ) =
            1 + (p : ℤ) ^ κ * ((p : ℤ) ^ (γ - κ - 1) * t) := by
          have hpow : (p : ℤ) ^ κ * (p : ℤ) ^ (γ - κ - 1) = (p : ℤ) ^ (γ - 1) := by
            rw [← pow_add, show κ + (γ - κ - 1) = γ - 1 by omega]
          linarith [show (p : ℤ) ^ κ * ((p : ℤ) ^ (γ - κ - 1) * t) =
            (p : ℤ) ^ (γ - 1) * t by rw [← mul_assoc, hpow]]
        rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ γ)), ← Int.cast_natCast, ht']
      have hχu : χ (u : ZMod (p ^ γ)) = 1 := by
        rw [hu_eq, ← hg_of_m, hA, postnikovLog_top_layer hp hκ hκγ hK t]
        rcases hdvdA with ⟨A₀, rfl⟩
        set z := (((p : ℤ) ^ (γ - κ - 1) * t : ℤ) : ZMod (p ^ (γ - κ)))
        have hz_dvd : p ^ (γ - κ - 1) ∣ z.val := by
          have h1 : (p : ℤ) ^ (γ - κ - 1) ∣ ((p : ℤ) ^ (γ - κ - 1) * t) := dvd_mul_right _ _
          have h2 : (p : ℤ) ^ (γ - κ - 1) ∣ (z.val : ℤ) - (p : ℤ) ^ (γ - κ - 1) * t := by
            have hz0 : (((z.val : ℤ) - (p : ℤ) ^ (γ - κ - 1) * t : ℤ) :
                ZMod (p ^ (γ - κ))) = 0 := by
              rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
            exact (pow_dvd_pow (p : ℤ) (Nat.sub_le (γ - κ) 1)).trans
              (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0)
          exact_mod_cast (by simpa using dvd_add h2 h1 : (p : ℤ) ^ (γ - κ - 1) ∣ (z.val : ℤ))
        rcases hz_dvd with ⟨r, hr⟩
        have hratio : (((p * A₀ : ℕ) : ℝ) * (z.val : ℝ)) / ((p ^ (γ - κ) : ℕ) : ℝ) =
            ((A₀ * r : ℕ) : ℝ) := by
          rw [hr, show γ - κ = (γ - κ - 1) + 1 by omega, pow_succ]
          push_cast
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hpow_ne : (p : ℝ) ^ (γ - κ - 1) ≠ 0 := pow_ne_zero _ hp_ne
          field_simp [hp_ne, hpow_ne]
        have hC : 2 * π * I *
            (((((p * A₀ : ℕ) : ℝ) * (z.val : ℝ)) / ((p ^ (γ - κ) : ℕ) : ℝ) : ℝ) : ℂ) =
            (((A₀ * r : ℕ) : ℤ) : ℂ) * (2 * π * I) := by
          rw [hratio]; push_cast; ring
        rw [hC]
        exact Complex.exp_int_mul_two_pi_mul_I (A₀ * r)
      exact Units.ext (by simpa [MulChar.coe_toUnitHom] using hχu)
    have hcond_le : χ.conductor ≤ p ^ (γ - 1) := Nat.sInf_le hfac
    rw [(isPrimitive_def χ).mp hprim] at hcond_le
    exact (Nat.pow_lt_pow_right hp.one_lt (by omega : γ - 1 < γ)).not_ge hcond_le

/-! ### Section 5: Explicit Rational Postnikov Phase Coefficients for `χ(a + p^κ m)` -/

/-- The `j`-th Postnikov real phase coefficient (degree `j + 1`) for `χ(a + p^κ m)` modulo `1`. -/
noncomputable def postnikovPhaseCoeff (p κ γ A : ℕ) (a : ℤ) (j : ℕ) : ℝ :=
  (((A : ZMod (p ^ (γ - κ))) * postnikovLogCoeff p κ γ j *
      ((a : ZMod (p ^ (γ - κ)))⁻¹) ^ (j + 1)).val : ℝ) / ((p ^ (γ - κ) : ℕ) : ℝ)

/-- Definitional expansion of `DirichletCharacter.postnikovPhaseCoeff`. -/
theorem postnikovPhaseCoeff_def (p κ γ A : ℕ) (a : ℤ) (j : ℕ) :
    postnikovPhaseCoeff p κ γ A a j =
      (((A : ZMod (p ^ (γ - κ))) * postnikovLogCoeff p κ γ j *
          ((a : ZMod (p ^ (γ - κ)))⁻¹) ^ (j + 1)).val : ℝ) / ((p ^ (γ - κ) : ℕ) : ℝ) :=
  rfl

/-- **Postnikov polynomial phase representation on arithmetic progressions `a + p^κ m`**:
for prime `p`, `κ ≥ 2`, `γ > κ`, `K ≥ 1` with
`γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)`, every `χ : DirichletCharacter ℂ (p ^ γ)`
admits `A < p ^ (γ - κ)` (with `¬ (p ∣ A)` when `χ.IsPrimitive`) such that for every `a, m : ℤ`
with `IsCoprime a (p : ℤ)`,
`χ (a + p^κ m) = χ a * exp (2 * π * I * ∑ j ∈ range K, postnikovPhaseCoeff p κ γ A a j * m^(j+1))`.
-/
theorem exists_postnikov_poly_phase {p κ γ K : ℕ} (hp : p.Prime) (hκ : 2 ≤ κ) (hκγ : κ < γ)
    (hK : 1 ≤ K) (hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1))
    (χ : DirichletCharacter ℂ (p ^ γ)) :
    ∃ A : ℕ, A < p ^ (γ - κ) ∧ (χ.IsPrimitive → ¬ (p ∣ A)) ∧
      ∀ (a m : ℤ), IsCoprime a (p : ℤ) →
        χ ((a + (p : ℤ) ^ κ * m : ℤ) : ZMod (p ^ γ)) =
          χ (a : ZMod (p ^ γ)) *
            Complex.exp (2 * π * I *
              ((∑ j ∈ Finset.range K,
                postnikovPhaseCoeff p κ γ A a j * (m : ℝ) ^ (j + 1) : ℝ) : ℂ)) := by
  have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ γ) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨A, hAlt, hphase, hprim⟩ := exists_postnikov_principal_phase hp hκ hκγ hK hγK χ
  refine ⟨A, hAlt, hprim, fun a m ha ↦ ?_⟩
  have ha_γ : IsUnit (a : ZMod (p ^ γ)) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
      (by simpa only [Nat.cast_pow] using ha.symm.pow_left)
  have ha_sub : IsUnit (a : ZMod (p ^ (γ - κ))) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
      (by simpa only [Nat.cast_pow] using ha.symm.pow_left)
  set ainv : ℤ := (((a : ZMod (p ^ γ))⁻¹).val : ℤ)
  have hainv_mul : ((a : ZMod (p ^ γ)) * (ainv : ZMod (p ^ γ))) = 1 := by
    simp only [ainv, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ha_γ
  have hsplit_arg : ((a + (p : ℤ) ^ κ * m : ℤ) : ZMod (p ^ γ)) =
      (a : ZMod (p ^ γ)) * ((1 + (p : ℤ) ^ κ * (ainv * m) : ℤ) : ZMod (p ^ γ)) := by
    push_cast
    rw [mul_add, mul_one]
    congr 1
    calc (p : ZMod (p ^ γ)) ^ κ * (m : ZMod (p ^ γ))
        = 1 * ((p : ZMod (p ^ γ)) ^ κ * (m : ZMod (p ^ γ))) := (one_mul _).symm
      _ = ((a : ZMod (p ^ γ)) * (ainv : ZMod (p ^ γ))) *
            ((p : ZMod (p ^ γ)) ^ κ * (m : ZMod (p ^ γ))) := by rw [hainv_mul]
      _ = (a : ZMod (p ^ γ)) * ((p : ZMod (p ^ γ)) ^ κ *
            ((ainv : ZMod (p ^ γ)) * (m : ZMod (p ^ γ)))) := by ring
  rw [hsplit_arg, map_mul, hphase (ainv * m)]
  congr 1
  have hainv_sub : (ainv : ZMod (p ^ (γ - κ))) = (a : ZMod (p ^ (γ - κ)))⁻¹ := by
    have hdvd : p ^ (γ - κ) ∣ p ^ γ := pow_dvd_pow p (Nat.sub_le γ κ)
    have hmul_sub : (a : ZMod (p ^ (γ - κ))) * (ainv : ZMod (p ^ (γ - κ))) = 1 := by
      have hc := congrArg (ZMod.castHom hdvd (ZMod (p ^ (γ - κ)))) hainv_mul
      simpa only [map_mul, map_intCast, map_one] using hc
    have hinv_l : (a : ZMod (p ^ (γ - κ)))⁻¹ * (a : ZMod (p ^ (γ - κ))) = 1 := by
      rw [mul_comm]; exact ZMod.mul_inv_of_unit _ ha_sub
    calc (ainv : ZMod (p ^ (γ - κ)))
        = ((a : ZMod (p ^ (γ - κ)))⁻¹ * (a : ZMod (p ^ (γ - κ)))) *
            (ainv : ZMod (p ^ (γ - κ))) := by rw [hinv_l, one_mul]
      _ = (a : ZMod (p ^ (γ - κ)))⁻¹ *
            ((a : ZMod (p ^ (γ - κ))) * (ainv : ZMod (p ^ (γ - κ)))) := by ring
      _ = (a : ZMod (p ^ (γ - κ)))⁻¹ := by rw [hmul_sub, mul_one]
  set M : ℕ := p ^ (γ - κ)
  have hM_pos : 0 < M := pow_pos hp.pos (γ - κ)
  set c : ℕ → ZMod M := fun j ↦
    (A : ZMod M) * postnikovLogCoeff p κ γ j * ((a : ZMod M)⁻¹) ^ (j + 1)
  have hsum_zmod : ((A : ZMod M) * postnikovLog p κ γ K (ainv * m)) =
      ∑ j ∈ Finset.range K, c j * (m : ZMod M) ^ (j + 1) := by
    rw [postnikovLog, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    rw [Int.cast_mul, mul_pow, hainv_sub]
    ring
  set num1 : ℤ := (A : ℤ) * ((postnikovLog p κ γ K (ainv * m)).val : ℤ)
  set num2 : ℤ := ∑ j ∈ Finset.range K, ((c j).val : ℤ) * m ^ (j + 1)
  have hnum_eq : ((num1 - num2 : ℤ) : ZMod M) = 0 := by
    rw [Int.cast_sub]
    have h1 : (num1 : ZMod M) = (A : ZMod M) * postnikovLog p κ γ K (ainv * m) := by
      simp [num1]
    have h2 : (num2 : ZMod M) = ∑ j ∈ Finset.range K, c j * (m : ZMod M) ^ (j + 1) := by
      simp [num2]
    rw [h1, h2, hsum_zmod, sub_self]
  obtain ⟨q, hq⟩ : (M : ℤ) ∣ num1 - num2 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum_eq
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hphase_diff :
      (((A : ℝ) * ((postnikovLog p κ γ K (ainv * m)).val : ℝ)) / (M : ℝ)) =
        (∑ j ∈ Finset.range K, postnikovPhaseCoeff p κ γ A a j * (m : ℝ) ^ (j + 1)) + (q : ℝ) := by
    have hnum_r : (num1 : ℝ) = (num2 : ℝ) + (M : ℝ) * (q : ℝ) := by
      have : num1 = num2 + (M : ℤ) * q := by linarith
      exact_mod_cast this
    have hsum_r : ∑ j ∈ Finset.range K, postnikovPhaseCoeff p κ γ A a j * (m : ℝ) ^ (j + 1) =
        (num2 : ℝ) / (M : ℝ) := by
      simp only [postnikovPhaseCoeff, c, M, num2, div_mul_eq_mul_div, ← Finset.sum_div]
      push_cast; rfl
    rw [hsum_r]
    have h1_r : (A : ℝ) * ((postnikovLog p κ γ K (ainv * m)).val : ℝ) = (num1 : ℝ) := by
      simp [num1]
    rw [h1_r, hnum_r]
    field_simp [hM_ne]
  have hC : 2 * π * I *
      ((((A : ℝ) * ((postnikovLog p κ γ K (ainv * m)).val : ℝ)) / (M : ℝ) : ℝ) : ℂ) =
      2 * π * I * ((∑ j ∈ Finset.range K,
          postnikovPhaseCoeff p κ γ A a j * (m : ℝ) ^ (j + 1) : ℝ) : ℂ) +
        (q : ℂ) * (2 * π * I) := by
    rw [hphase_diff]; push_cast; ring
  change Complex.exp (2 * π * I *
      ((((A : ℝ) * ((postnikovLog p κ γ K (ainv * m)).val : ℝ)) / (M : ℝ) : ℝ) : ℂ)) = _
  rw [hC, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Exact prime-power denominator of `postnikovPhaseCoeff`**:
when `¬ (p ∣ A)`, `IsCoprime a (p : ℤ)`, and `κ * j - (j + 1).factorization p < γ - κ`,
the `j`-th Postnikov phase coefficient `postnikovPhaseCoeff p κ γ A a j` equals `b / p ^ e`
with exact exponent `e = (γ - κ) - (κ * j - (j + 1).factorization p) ≥ 1` and
`Nat.Coprime b (p ^ e)`. -/
theorem postnikovPhaseCoeff_eq_div_prime_pow {p κ γ A j : ℕ} {a : ℤ}
    (hp : p.Prime) (hA : ¬ (p ∣ A)) (ha : IsCoprime a (p : ℤ))
    (hdeg : κ * j - (j + 1).factorization p < γ - κ) :
    let e := (γ - κ) - (κ * j - (j + 1).factorization p)
    ∃ b : ℕ, 0 < e ∧ Nat.Coprime b (p ^ e) ∧
      postnikovPhaseCoeff p κ γ A a j = (b : ℝ) / ((p ^ e : ℕ) : ℝ) := by
  intro e
  have he_pos : 0 < e := by omega
  have : NeZero (p ^ (γ - κ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set d : ℕ := κ * j - (j + 1).factorization p
  have hd_add : d + e = γ - κ := by omega
  let u : ZMod (p ^ (γ - κ)) :=
    (A : ZMod (p ^ (γ - κ))) * (-1 : ZMod (p ^ (γ - κ))) ^ j *
      ((ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹) *
      ((a : ZMod (p ^ (γ - κ)))⁻¹) ^ (j + 1)
  have hu_unit : IsUnit u := by
    have h1 : IsUnit (A : ZMod (p ^ (γ - κ))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hA).symm.pow_right _)
    have h2 : IsUnit ((-1 : ZMod (p ^ (γ - κ))) ^ j) := (isUnit_one.neg).pow j
    have h3 : IsUnit ((ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))⁻¹) := by
      have hf : IsUnit (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ))) :=
        (ZMod.isUnit_iff_coprime _ _).mpr
          ((Nat.coprime_ordCompl hp (Nat.succ_ne_zero j)).symm.pow_right _)
      exact IsUnit.of_mul_eq_one (ordCompl[p] (j + 1) : ZMod (p ^ (γ - κ)))
        (by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hf)
    have h4 : IsUnit (((a : ZMod (p ^ (γ - κ)))⁻¹) ^ (j + 1)) := by
      have ha_u : IsUnit (a : ZMod (p ^ (γ - κ))) :=
        (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
          (by simpa only [Nat.cast_pow] using ha.symm.pow_left)
      exact (IsUnit.of_mul_eq_one (a : ZMod (p ^ (γ - κ)))
        (by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ ha_u)).pow (j + 1)
    exact ((h1.mul h2).mul h3).mul h4
  have hval_eq :
      (A : ZMod (p ^ (γ - κ))) * postnikovLogCoeff p κ γ j *
          ((a : ZMod (p ^ (γ - κ)))⁻¹) ^ (j + 1) =
        u * (p : ZMod (p ^ (γ - κ))) ^ d := by
    dsimp only [u, postnikovLogCoeff, d]; ring
  let b : ℕ := u.val % p ^ e
  have hcop_u : Nat.Coprime u.val (p ^ (γ - κ)) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu_unit
  have hcop_b : Nat.Coprime b (p ^ e) := by
    have hcop_pe : Nat.Coprime u.val (p ^ e) :=
      hcop_u.coprime_dvd_right (pow_dvd_pow p (by omega))
    dsimp only [b]
    rw [Nat.Coprime, Nat.gcd_comm]
    have hrec : (p ^ e).gcd u.val = (u.val % p ^ e).gcd (p ^ e) := Nat.gcd_rec (p ^ e) u.val
    rw [Nat.gcd_comm, ← hrec]
    exact hcop_pe.symm
  have hval_prod : (u * (p : ZMod (p ^ (γ - κ))) ^ d).val = b * p ^ d := by
    have hcast : u * (p : ZMod (p ^ (γ - κ))) ^ d = ((b * p ^ d : ℕ) : ZMod (p ^ (γ - κ))) := by
      have hdiv := Nat.div_add_mod u.val (p ^ e)
      have h1 : (u.val : ZMod (p ^ (γ - κ))) * (p : ZMod (p ^ (γ - κ))) ^ d =
          (((p ^ e * (u.val / p ^ e) + b) * p ^ d : ℕ) : ZMod (p ^ (γ - κ))) := by
        dsimp only [b]; rw [hdiv]; push_cast; rfl
      rw [← ZMod.natCast_zmod_val u, h1, add_mul]
      have hmul0 : ((p ^ e * (u.val / p ^ e) * p ^ d : ℕ) : ZMod (p ^ (γ - κ))) = 0 := by
        refine (ZMod.natCast_eq_zero_iff _ _).mpr ?_
        have hpow_eq : p ^ e * p ^ d = p ^ (γ - κ) := by rw [← pow_add, add_comm, hd_add]
        exact ⟨u.val / p ^ e, by linear_combination (u.val / p ^ e) * hpow_eq⟩
      rw [Nat.cast_add, hmul0, zero_add]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hb_lt : b < p ^ e := Nat.mod_lt _ (pow_pos hp.pos e)
    calc b * p ^ d < p ^ e * p ^ d := Nat.mul_lt_mul_of_pos_right hb_lt (pow_pos hp.pos d)
      _ = p ^ (γ - κ) := by rw [← pow_add, add_comm, hd_add]
  refine ⟨b, he_pos, hcop_b, ?_⟩
  rw [postnikovPhaseCoeff, hval_eq, hval_prod]
  have hpow_eq : (p ^ (γ - κ) : ℕ) = p ^ d * p ^ e := by rw [← pow_add, hd_add]
  rw [hpow_eq]
  push_cast
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne_zero)
  field_simp [hpd_ne]

/-- When `γ - κ ≤ κ * j - (j + 1).factorization p`, `postnikovPhaseCoeff p κ γ A a j = 0`. -/
theorem postnikovPhaseCoeff_eq_zero {p κ γ A j : ℕ} {a : ℤ}
    (hdeg : γ - κ ≤ κ * j - (j + 1).factorization p) :
    postnikovPhaseCoeff p κ γ A a j = 0 := by
  have hpow0 : (p : ZMod (p ^ (γ - κ))) ^ (κ * j - (j + 1).factorization p) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hdeg)
  simp [postnikovPhaseCoeff, postnikovLogCoeff, hpow0]

end DirichletCharacter
