module

public import PaperLib.NumberTheory.ModularityLifting.RealCyclotomicUnits
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Truncated Exponential Homomorphism on Cyclotomic Integers

For an odd prime `p`, this module constructs the truncated polynomial ring
`TruncPoly p n := (ZMod p)[X] ⧸ (X^n)`, its logarithmic derivative `truncLogDeriv`,
the truncated exponential and Bernoulli polynomials `expPoly`, `expDivXPoly`, `bernoulliPoly`,
and the ring homomorphism `truncExpHom : 𝓞 (CyclotomicField p ℚ) →+* TruncPoly p (p - 1)`
sending `ζ_p ↦ expPoly p` whose kernel filtration matches the powers of `(ζ_p - 1)`.
-/

open scoped NumberField Polynomial
open NumberField IsCyclotomicExtension.Rat

@[expose] public section

namespace Iwasawa

/-! ### 1. Truncated Polynomial Ring and Logarithmic Derivative -/

/-- The truncated polynomial ring `(ZMod p)[X] / (X^n)`. -/
abbrev TruncPoly (p n : ℕ) :=
  Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ n}

/-- Canonical quotient map `(ZMod p)[X] →+* TruncPoly p n`. -/
noncomputable def truncMk (p n : ℕ) : Polynomial (ZMod p) →+* TruncPoly p n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ n})

lemma truncMk_eq_iff (p n : ℕ) (P Q : Polynomial (ZMod p)) :
    truncMk p n P = truncMk p n Q ↔ ∀ m < n, P.coeff m = Q.coeff m := by
  rw [truncMk, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

/-- Truncation projection `TruncPoly p n₂ →+* TruncPoly p n₁` for `n₁ ≤ n₂`. -/
noncomputable def truncCast (p n₁ n₂ : ℕ) (h : n₁ ≤ n₂) : TruncPoly p n₂ →+* TruncPoly p n₁ :=
  Ideal.Quotient.lift _ (truncMk p n₁) fun P hP ↦ by
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hP
    rw [← map_zero (truncMk p n₁), truncMk_eq_iff]
    intro m hm
    simpa using hP m (lt_of_lt_of_le hm h)

@[simp]
lemma truncCast_mk (p n₁ n₂ : ℕ) (h : n₁ ≤ n₂) (P : Polynomial (ZMod p)) :
    truncCast p n₁ n₂ h (truncMk p n₂ P) = truncMk p n₁ P := rfl

lemma truncCancelX (p n : ℕ) {x y : TruncPoly p (n + 1)}
    (h : truncMk p (n + 1) Polynomial.X * x = truncMk p (n + 1) Polynomial.X * y) :
    truncCast p n (n + 1) (Nat.le_succ n) x = truncCast p n (n + 1) (Nat.le_succ n) y := by
  induction x using Quotient.inductionOn with | _ P =>
  induction y using Quotient.inductionOn with | _ Q =>
  change truncMk p (n + 1) Polynomial.X * truncMk p (n + 1) P =
    truncMk p (n + 1) Polynomial.X * truncMk p (n + 1) Q at h
  rw [← map_mul, ← map_mul, truncMk_eq_iff] at h
  change truncMk p n P = truncMk p n Q
  rw [truncMk_eq_iff]
  intro m hm
  have hm' := h (m + 1) (Nat.succ_lt_succ hm)
  simpa [Polynomial.coeff_X_mul] using hm'

/-- Rescaling endomorphism `X ↦ c * X` on `TruncPoly p n`. -/
noncomputable def truncSubst (p n : ℕ) (c : ZMod p) : TruncPoly p n →+* TruncPoly p n :=
  Ideal.Quotient.lift _
    ((truncMk p n).comp (Polynomial.compRingHom (Polynomial.C c * Polynomial.X)))
    fun P hP ↦ by
      rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hP
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_compRingHom]
      rw [← map_zero (truncMk p n), truncMk_eq_iff]
      intro m hm
      rw [Polynomial.comp_C_mul_X_coeff, hP m hm, zero_mul, Polynomial.coeff_zero]

@[simp]
lemma truncSubst_mk (p n : ℕ) (c : ZMod p) (P : Polynomial (ZMod p)) :
    truncSubst p n c (truncMk p n P) = truncMk p n (P.comp (Polynomial.C c * Polynomial.X)) := rfl

lemma truncCast_subst (p n₁ n₂ : ℕ) (h : n₁ ≤ n₂) (c : ZMod p) (x : TruncPoly p n₂) :
    truncCast p n₁ n₂ h (truncSubst p n₂ c x) = truncSubst p n₁ c (truncCast p n₁ n₂ h x) := by
  induction x using Quotient.inductionOn with | _ P => rfl

/-- Formal derivative `TruncPoly p (n + 1) → TruncPoly p n`. -/
noncomputable def truncDeriv (p n : ℕ) : TruncPoly p (n + 1) → TruncPoly p n :=
  fun x ↦ Quotient.liftOn' x (fun (P : Polynomial (ZMod p)) ↦ truncMk p n P.derivative)
    fun P Q hPQ ↦ by
      have h : truncMk p (n + 1) P = truncMk p (n + 1) Q := Quotient.sound' hPQ
      rw [truncMk_eq_iff] at h ⊢
      intro m hm
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
        h (m + 1) (Nat.succ_lt_succ hm)]

@[simp]
lemma truncDeriv_mk (p n : ℕ) (P : Polynomial (ZMod p)) :
    truncDeriv p n (truncMk p (n + 1) P) = truncMk p n P.derivative := rfl

lemma truncDeriv_mul (p n : ℕ) (x y : TruncPoly p (n + 1)) :
    truncDeriv p n (x * y) =
      truncDeriv p n x * truncCast p n (n + 1) (Nat.le_succ n) y +
        truncCast p n (n + 1) (Nat.le_succ n) x * truncDeriv p n y := by
  induction x using Quotient.inductionOn with | _ P =>
  induction y using Quotient.inductionOn with | _ Q =>
  change truncDeriv p n (truncMk p (n + 1) (P * Q)) =
    truncDeriv p n (truncMk p (n + 1) P) *
      truncCast p n (n + 1) (Nat.le_succ n) (truncMk p (n + 1) Q) +
    truncCast p n (n + 1) (Nat.le_succ n) (truncMk p (n + 1) P) *
      truncDeriv p n (truncMk p (n + 1) Q)
  rw [truncDeriv_mk, truncDeriv_mk, truncDeriv_mk, truncCast_mk, truncCast_mk,
    Polynomial.derivative_mul, map_add, map_mul, map_mul]

lemma truncDeriv_subst (p n : ℕ) (c : ZMod p) (x : TruncPoly p (n + 1)) :
    truncDeriv p n (truncSubst p (n + 1) c x) =
      truncMk p n (Polynomial.C c) * truncSubst p n c (truncDeriv p n x) := by
  induction x using Quotient.inductionOn with | _ P =>
  change truncDeriv p n (truncSubst p (n + 1) c (truncMk p (n + 1) P)) =
    truncMk p n (Polynomial.C c) * truncSubst p n c (truncDeriv p n (truncMk p (n + 1) P))
  rw [truncSubst_mk, truncDeriv_mk, truncDeriv_mk, truncSubst_mk, ← map_mul, truncMk_eq_iff]
  intro m _
  rw [Polynomial.coeff_derivative, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_derivative, pow_succ']
  ring

/-- Logarithmic derivative `u ↦ u⁻¹ * u'` from `(TruncPoly p (n + 1))ˣ` to `TruncPoly p n`. -/
noncomputable def truncLogDeriv (p n : ℕ) (u : (TruncPoly p (n + 1))ˣ) : TruncPoly p n :=
  truncCast p n (n + 1) (Nat.le_succ n) ((u⁻¹ : (TruncPoly p (n + 1))ˣ) : TruncPoly p (n + 1)) *
    truncDeriv p n (u : TruncPoly p (n + 1))

lemma truncLogDeriv_mul (p n : ℕ) (u v : (TruncPoly p (n + 1))ˣ) :
    truncLogDeriv p n (u * v) = truncLogDeriv p n u + truncLogDeriv p n v := by
  let q := truncCast p n (n + 1) (Nat.le_succ n)
  dsimp only [truncLogDeriv]
  rw [Units.val_mul, mul_inv, Units.val_mul, map_mul, truncDeriv_mul, mul_add]
  have hu : q (u⁻¹ : (TruncPoly p (n + 1))ˣ) * q (u : TruncPoly p (n + 1)) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hv : q (v⁻¹ : (TruncPoly p (n + 1))ˣ) * q (v : TruncPoly p (n + 1)) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  calc q (u⁻¹ : (TruncPoly p (n + 1))ˣ) * q (v⁻¹ : (TruncPoly p (n + 1))ˣ) *
          (truncDeriv p n u * q v) +
        q (u⁻¹ : (TruncPoly p (n + 1))ˣ) * q (v⁻¹ : (TruncPoly p (n + 1))ˣ) *
          (q u * truncDeriv p n v)
      = (q (v⁻¹ : (TruncPoly p (n + 1))ˣ) * q v) *
          (q (u⁻¹ : (TruncPoly p (n + 1))ˣ) * truncDeriv p n u) +
        (q (u⁻¹ : (TruncPoly p (n + 1))ˣ) * q u) *
          (q (v⁻¹ : (TruncPoly p (n + 1))ˣ) * truncDeriv p n v) := by ring
    _ = q (u⁻¹ : (TruncPoly p (n + 1))ˣ) * truncDeriv p n u +
        q (v⁻¹ : (TruncPoly p (n + 1))ˣ) * truncDeriv p n v := by rw [hu, hv, one_mul, one_mul]

@[simp]
lemma truncLogDeriv_one (p n : ℕ) : truncLogDeriv p n 1 = 0 := by
  have h := truncLogDeriv_mul p n 1 1
  simp only [mul_one] at h
  exact (add_eq_left.mp h.symm)

lemma truncLogDeriv_pow (p n : ℕ) (u : (TruncPoly p (n + 1))ˣ) (m : ℕ) :
    truncLogDeriv p n (u ^ m) = (m : TruncPoly p n) * truncLogDeriv p n u := by
  induction m with
  | zero => simp [truncLogDeriv_one]
  | succ m ih =>
    rw [pow_succ, truncLogDeriv_mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma truncLogDeriv_prod {ι : Type*} (p n : ℕ) (s : Finset ι)
    (f : ι → (TruncPoly p (n + 1))ˣ) :
    truncLogDeriv p n (∏ i ∈ s, f i) = ∑ i ∈ s, truncLogDeriv p n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncLogDeriv_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, truncLogDeriv_mul, ih]

lemma truncLogDeriv_subst (p n : ℕ) (c : ZMod p) (u : (TruncPoly p (n + 1))ˣ) :
    truncLogDeriv p n (Units.map (truncSubst p (n + 1) c).toMonoidHom u) =
      truncMk p n (Polynomial.C c) * truncSubst p n c (truncLogDeriv p n u) := by
  dsimp only [truncLogDeriv]
  rw [← map_inv]
  change truncCast p n (n + 1) (Nat.le_succ n)
      (truncSubst p (n + 1) c ((u⁻¹ : (TruncPoly p (n + 1))ˣ) : TruncPoly p (n + 1))) *
      truncDeriv p n (truncSubst p (n + 1) c (u : TruncPoly p (n + 1))) = _
  rw [truncCast_subst, truncDeriv_subst, map_mul]
  ring

/-! ### 2. Truncated Exponential, Bernoulli Polynomial, and `ψ : 𝓞 K →+* TruncPoly p (p - 1)` -/

/-- The truncated exponential polynomial `∑_{n < p - 1} X^n / n!` over `ZMod p`. -/
noncomputable def expPoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ n ∈ Finset.range (p - 1), Polynomial.monomial n ((n.factorial : ZMod p)⁻¹)

/-- The truncated polynomial `(exp(X) - 1) / X = ∑_{n < p - 2} X^n / (n + 1)!` over `ZMod p`. -/
noncomputable def expDivXPoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ n ∈ Finset.range (p - 2), Polynomial.monomial n (((n + 1).factorial : ZMod p)⁻¹)

/-- The `n`-th Bernoulli number reduced modulo `p` in `ZMod p`. -/
noncomputable def bernoulliModP (p n : ℕ) : ZMod p :=
  ((bernoulli n).num : ZMod p) * ((bernoulli n).den : ZMod p)⁻¹

/-- The truncated Bernoulli generating polynomial `∑_{n < p - 2} (B_n / n!) X^n` over `ZMod p`. -/
noncomputable def bernoulliPoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ n ∈ Finset.range (p - 2),
    Polynomial.monomial n (bernoulliModP p n * (n.factorial : ZMod p)⁻¹)

lemma coeff_expPoly (p m : ℕ) :
    (expPoly p).coeff m = if m < p - 1 then (m.factorial : ZMod p)⁻¹ else 0 := by
  rw [expPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

lemma coeff_expDivXPoly (p m : ℕ) :
    (expDivXPoly p).coeff m = if m < p - 2 then (((m + 1).factorial : ZMod p)⁻¹) else 0 := by
  rw [expDivXPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

lemma coeff_bernoulliPoly (p m : ℕ) :
    (bernoulliPoly p).coeff m =
      if m < p - 2 then bernoulliModP p m * (m.factorial : ZMod p)⁻¹ else 0 := by
  rw [bernoulliPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

lemma expPoly_sub_one_eq_X_mul (p : ℕ) (hp3 : 3 ≤ p) :
    expPoly p - 1 = Polynomial.X * expDivXPoly p := by
  ext m
  rw [Polynomial.coeff_sub, coeff_expPoly]
  rcases m with _ | m
  · simp [show 0 < p - 1 by omega]
  · have h1 : (1 : Polynomial (ZMod p)).coeff (m + 1) = 0 := by simp [Polynomial.coeff_one]
    rw [h1, sub_zero, Polynomial.coeff_X_mul, coeff_expDivXPoly]
    have hiff : m + 1 < p - 1 ↔ m < p - 2 := by omega
    simp [hiff]

private lemma natCast_factorial_ne_zero {p n : ℕ} [hp : Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ n.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
  exact Nat.not_le.mpr hn ((Nat.Prime.dvd_factorial hp.out).mp hdvd)

lemma truncSubst_expPoly_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    truncSubst p (p - 1) a (truncMk p (p - 1) (expPoly p)) *
      truncSubst p (p - 1) b (truncMk p (p - 1) (expPoly p)) =
    truncSubst p (p - 1) (a + b) (truncMk p (p - 1) (expPoly p)) := by
  rw [truncSubst_mk, truncSubst_mk, truncSubst_mk, ← map_mul, truncMk_eq_iff]
  intro m hm
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.comp_C_mul_X_coeff, coeff_expPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  have hm_lt : m < p := by omega
  have hfac_ne : (m.factorial : ZMod p) ≠ 0 := natCast_factorial_ne_zero hm_lt
  apply mul_left_cancel₀ hfac_ne
  rw [Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj_lt : j < p - 1 := by omega
  have hmj_lt : m - j < p - 1 := by omega
  rw [Polynomial.comp_C_mul_X_coeff, Polynomial.comp_C_mul_X_coeff, coeff_expPoly, coeff_expPoly,
    ite_eq_left_iff.mpr (fun h ↦ absurd hj_lt h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hmj_lt h)]
  have hcho : (m.factorial : ZMod p) =
      (m.choose j : ZMod p) * (j.factorial : ZMod p) * ((m - j).factorial : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hj_le]
  have hj_ne : (j.factorial : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
  have hmj_ne : ((m - j).factorial : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
  calc (m.factorial : ZMod p) *
          ((j.factorial : ZMod p)⁻¹ * a ^ j * (((m - j).factorial : ZMod p)⁻¹ * b ^ (m - j)))
      = (m.choose j : ZMod p) * a ^ j * b ^ (m - j) *
          ((j.factorial : ZMod p) * (j.factorial : ZMod p)⁻¹) *
          (((m - j).factorial : ZMod p) * ((m - j).factorial : ZMod p)⁻¹) := by
        rw [hcho]; ring
    _ = a ^ j * b ^ (m - j) * (m.choose j : ZMod p) := by
        rw [mul_inv_cancel₀ hj_ne, mul_inv_cancel₀ hmj_ne]; ring

lemma truncExp_pow {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (truncMk p (p - 1) (expPoly p)) ^ a =
      truncSubst p (p - 1) (a : ZMod p) (truncMk p (p - 1) (expPoly p)) := by
  induction a with
  | zero =>
    rw [pow_zero, Nat.cast_zero, truncSubst_mk, ← map_one (truncMk p (p - 1)), truncMk_eq_iff]
    intro m hm
    rw [Polynomial.comp_C_mul_X_coeff, coeff_expPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    rcases m with _ | m
    · simp
    · simp [Polynomial.coeff_one, zero_pow (Nat.succ_ne_zero m)]
  | succ a ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    have h1 : truncMk p (p - 1) (expPoly p) =
        truncSubst p (p - 1) 1 (truncMk p (p - 1) (expPoly p)) := by
      rw [truncSubst_mk, truncMk_eq_iff]
      intro m _; rw [Polynomial.comp_C_mul_X_coeff, one_pow, mul_one]
    conv_lhs => arg 2; rw [h1]
    exact truncSubst_expPoly_mul (a : ZMod p) 1

private lemma not_dvd_den_bernoulli_of_lt {p n : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hn : n < p - 1) : ¬ p ∣ (bernoulli n).den := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hp.out.ne_one]
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [bernoulli_one]
    have hden : (-2⁻¹ : ℚ).den = 2 := by norm_num
    rw [hden]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd; omega
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨m, rfl⟩ := heven.exists_two_nsmul
    rw [two_nsmul, ← two_mul] at hn hn0 ⊢
    have hndvd : ¬ (p - 1) ∣ 2 * m := by
      intro hdvd
      have hm_pos : 0 < 2 * m := by omega
      exact Nat.not_lt.mpr (Nat.le_of_dvd hm_pos hdvd) hn
    rw [← Rat.padicValuation_le_one_iff]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    have hsub : bernoulli (2 * m) = (z : ℚ) -
        ∑ q ∈ Finset.range (2 * m + 2) with q.Prime ∧ (q - 1) ∣ 2 * m, (1 : ℚ) / q := by
      linarith
    rw [hsub]
    refine ((Rat.padicValuation p).map_sub _ _).trans (max_le ?_ ?_)
    · rw [Rat.padicValuation_le_one_iff]; simp [hp.out.ne_one]
    · refine (Rat.padicValuation p).map_sum_le fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨_, hq_prime, hq_dvd⟩
      have hqp : q ≠ p := fun heq ↦ hndvd (heq ▸ hq_dvd)
      rw [Rat.padicValuation_le_one_iff,
        show ((1 : ℚ) / q).den = q by simp [hq_prime.ne_zero]]
      exact fun hdvd ↦ hqp ((hq_prime.dvd_iff_eq hp.out.ne_one).mp hdvd)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp [hp.out.ne_one]

lemma expDivXPoly_mul_bernoulliPoly {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    truncMk p (p - 2) (expDivXPoly p) * truncMk p (p - 2) (bernoulliPoly p) = 1 := by
  rw [mul_comm, ← map_mul, ← map_one (truncMk p (p - 2)), truncMk_eq_iff]
  intro m hm
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hm1_lt : m + 1 < p := by omega
  have hfac_ne : ((m + 1).factorial : ZMod p) ≠ 0 := natCast_factorial_ne_zero hm1_lt
  apply mul_left_cancel₀ hfac_ne
  rw [Finset.mul_sum, Polynomial.coeff_one]
  -- Simplify LHS to `∑ j ∈ range (m + 1), ((m + 1).choose j : ZMod p) * bernoulliModP p j`.
  have hlhs :
      ∑ j ∈ Finset.range (m + 1),
        ((m + 1).factorial : ZMod p) *
          ((bernoulliPoly p).coeff j * (expDivXPoly p).coeff (m - j)) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ZMod p) * bernoulliModP p j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmj_lt : m - j < p - 2 := by omega
    have hj_lt : j < p - 2 := by omega
    rw [coeff_expDivXPoly, coeff_bernoulliPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmj_lt h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj_lt h)]
    have hsub : m + 1 - j = m - j + 1 := by omega
    have hcho : ((m + 1).factorial : ZMod p) =
        ((m + 1).choose j : ZMod p) * (j.factorial : ZMod p) *
          ((m - j + 1).factorial : ZMod p) := by
      rw [← hsub, ← Nat.cast_mul, ← Nat.cast_mul,
        Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)]
    have hj_ne : (j.factorial : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
    have hmj_ne : ((m - j + 1).factorial : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
    calc ((m + 1).factorial : ZMod p) *
            (bernoulliModP p j * (j.factorial : ZMod p)⁻¹ *
              ((m - j + 1).factorial : ZMod p)⁻¹)
        = ((m + 1).choose j : ZMod p) * bernoulliModP p j *
            ((j.factorial : ZMod p) * (j.factorial : ZMod p)⁻¹) *
            (((m - j + 1).factorial : ZMod p) * ((m - j + 1).factorial : ZMod p)⁻¹) := by
          rw [hcho]; ring
      _ = ((m + 1).choose j : ZMod p) * bernoulliModP p j := by
          rw [mul_inv_cancel₀ hj_ne, mul_inv_cancel₀ hmj_ne]; ring
  dsimp only
  rw [hlhs]
  -- Transfer `sum_bernoulli (m + 1)` from `ℚ` to `ZMod p` by clearing denominators.
  let D : ℕ := ∏ j ∈ Finset.range (m + 1), (bernoulli j).den
  have hD_ne : (D : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj_lt : j < p - 1 := by
      have := Finset.mem_range.mp hj; omega
    intro h0
    exact not_dvd_den_bernoulli_of_lt hp3 hj_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hsumQ := sum_bernoulli (m + 1)
  have hmulQ :
      ((∑ j ∈ Finset.range (m + 1),
        (((m + 1).choose j : ℤ) * ((D / (bernoulli j).den : ℕ) : ℤ) * (bernoulli j).num)) : ℚ) =
      (((D : ℤ) * if m = 0 then 1 else 0) : ℚ) := by
    have hrhs : (if m + 1 = 1 then (1 : ℚ) else 0) = if m = 0 then 1 else 0 := by
      rcases m with _ | m <;> simp
    rw [hrhs] at hsumQ
    rw [← hsumQ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdvd : (bernoulli j).den ∣ D := Finset.dvd_prod_of_mem _ hj
    have hdiv_cast : ((D / (bernoulli j).den : ℕ) : ℚ) * ((bernoulli j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : (bernoulli j : ℚ) = ((bernoulli j).num : ℚ) / ((bernoulli j).den : ℚ) :=
      (Rat.num_div_den (bernoulli j)).symm
    have hden_ne : ((bernoulli j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli j).den_nz
    conv_rhs => rw [hrat]
    calc ((m + 1).choose j : ℚ) * ((D / (bernoulli j).den : ℕ) : ℚ) * ((bernoulli j).num : ℚ)
        = (((D / (bernoulli j).den : ℕ) : ℚ) * ((bernoulli j).den : ℚ)) *
            (((m + 1).choose j : ℚ) * (((bernoulli j).num : ℚ) / ((bernoulli j).den : ℚ))) := by
          field_simp
      _ = (D : ℚ) * (((m + 1).choose j : ℚ) *
            (((bernoulli j).num : ℚ) / ((bernoulli j).den : ℚ))) := by
          rw [hdiv_cast]
  have hmulZ :
      (∑ j ∈ Finset.range (m + 1),
        (((m + 1).choose j : ℤ) * ((D / (bernoulli j).den : ℕ) : ℤ) * (bernoulli j).num)) =
      (D : ℤ) * if m = 0 then 1 else 0 := by
    exact_mod_cast hmulQ
  have hmulZp := congrArg (Int.cast (R := ZMod p)) hmulZ
  apply mul_left_cancel₀ hD_ne
  rw [Finset.mul_sum]
  have hterm :
      ∑ j ∈ Finset.range (m + 1), (D : ZMod p) * (((m + 1).choose j : ZMod p) * bernoulliModP p j) =
      ∑ j ∈ Finset.range (m + 1),
        (((m + 1).choose j : ZMod p) * ((D / (bernoulli j).den : ℕ) : ZMod p) *
          ((bernoulli j).num : ZMod p)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdvd : (bernoulli j).den ∣ D := Finset.dvd_prod_of_mem _ hj
    have hj_lt : j < p - 1 := by have := Finset.mem_range.mp hj; omega
    have hden_ne : ((bernoulli j).den : ZMod p) ≠ 0 := fun h0 ↦
      not_dvd_den_bernoulli_of_lt hp3 hj_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hD_eq : (D : ZMod p) =
        ((D / (bernoulli j).den : ℕ) : ZMod p) * ((bernoulli j).den : ZMod p) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    dsimp only [bernoulliModP]
    calc (D : ZMod p) * (((m + 1).choose j : ZMod p) *
            (((bernoulli j).num : ZMod p) * ((bernoulli j).den : ZMod p)⁻¹))
        = ((m + 1).choose j : ZMod p) * ((D / (bernoulli j).den : ℕ) : ZMod p) *
            ((bernoulli j).num : ZMod p) *
            (((bernoulli j).den : ZMod p) * ((bernoulli j).den : ZMod p)⁻¹) := by
          rw [hD_eq]; ring
      _ = _ := by rw [mul_inv_cancel₀ hden_ne, mul_one]
  rw [hterm]
  have hrhs_cast :
      (D : ZMod p) * (((m + 1).factorial : ZMod p) * if m = 0 then 1 else 0) =
      (D : ZMod p) * if m = 0 then 1 else 0 := by
    rcases m with _ | m <;> simp
  rw [hrhs_cast]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
    Int.cast_zero] at hmulZp
  exact hmulZp

lemma truncLogDeriv_expDivX {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (u : (TruncPoly p ((p - 3) + 1))ˣ)
    (hu : (u : TruncPoly p ((p - 3) + 1)) = truncMk p ((p - 3) + 1) (expDivXPoly p)) :
    truncLogDeriv p (p - 3) u =
      truncMk p (p - 3)
        (Polynomial.C (2 : ZMod p)⁻¹ +
          ∑ n ∈ Finset.Ico 2 (p - 2),
            Polynomial.monomial (n - 1) (bernoulliModP p n * (n.factorial : ZMod p)⁻¹)) := by
  have hp3 : 3 ≤ p := by omega
  let n0 := p - 3
  have hn0 : n0 + 1 = p - 2 := by omega
  have hinv : truncMk p (n0 + 1) (expDivXPoly p) * truncMk p (n0 + 1) (bernoulliPoly p) = 1 := by
    have h0 := expDivXPoly_mul_bernoulliPoly (p := p) hp3
    have hcast := congrArg (truncCast p (n0 + 1) (p - 2) (by omega)) h0
    simpa [map_mul, map_one, truncCast_mk] using hcast
  have hu_inv : ((u⁻¹ : (TruncPoly p (n0 + 1))ˣ) : TruncPoly p (n0 + 1)) =
      truncMk p (n0 + 1) (bernoulliPoly p) := by
    calc ((u⁻¹ : (TruncPoly p (n0 + 1))ˣ) : TruncPoly p (n0 + 1))
        = ((u⁻¹ : (TruncPoly p (n0 + 1))ˣ) : TruncPoly p (n0 + 1)) * 1 := (mul_one _).symm
      _ = ((u⁻¹ : (TruncPoly p (n0 + 1))ˣ) : TruncPoly p (n0 + 1)) *
            ((u : TruncPoly p (n0 + 1)) * truncMk p (n0 + 1) (bernoulliPoly p)) := by
          rw [hu, hinv]
      _ = (((u⁻¹ : (TruncPoly p (n0 + 1))ˣ) : TruncPoly p (n0 + 1)) *
            (u : TruncPoly p (n0 + 1))) * truncMk p (n0 + 1) (bernoulliPoly p) := by ring
      _ = truncMk p (n0 + 1) (bernoulliPoly p) := by rw [Units.inv_mul, one_mul]
  -- Differentiate `expPoly p - 1 = X * expDivXPoly p`.
  have hderiv_exp :
      truncMk p (n0 + 1) (expPoly p).derivative = truncMk p (n0 + 1) (expPoly p) := by
    rw [truncMk_eq_iff]
    intro m hm
    rw [Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m + 1 < p - 1) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m < p - 1) h),
      Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hm1_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (Nat.succ_pos m) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      omega
    calc ((m + 1 : ℕ) : ZMod p)⁻¹ * (m.factorial : ZMod p)⁻¹ * ((m : ZMod p) + 1)
        = (((m + 1 : ℕ) : ZMod p) * ((m + 1 : ℕ) : ZMod p)⁻¹) * (m.factorial : ZMod p)⁻¹ := by
          push_cast; ring
      _ = (m.factorial : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hm1_ne, one_mul]
  have hdiff_id : (expPoly p).derivative =
      expDivXPoly p + Polynomial.X * (expDivXPoly p).derivative := by
    have h1 := congrArg Polynomial.derivative (expPoly_sub_one_eq_X_mul p hp3)
    simpa [Polynomial.derivative_mul] using h1
  have hkey :
      truncMk p (n0 + 1) Polynomial.X *
          truncMk p (n0 + 1) ((bernoulliPoly p) * (expDivXPoly p).derivative) =
        truncMk p (n0 + 1) (bernoulliPoly p - 1 + Polynomial.X) := by
    have h1 :
        truncMk p (n0 + 1) (expDivXPoly p) +
          truncMk p (n0 + 1) Polynomial.X * truncMk p (n0 + 1) (expDivXPoly p).derivative =
        1 + truncMk p (n0 + 1) Polynomial.X * truncMk p (n0 + 1) (expDivXPoly p) := by
      rw [← map_mul, ← map_add, ← hdiff_id, hderiv_exp]
      have h2 := congrArg (truncMk p (n0 + 1)) (expPoly_sub_one_eq_X_mul p hp3)
      simp only [map_sub, map_one, map_mul] at h2
      linear_combination h2
    have hmul := congrArg (truncMk p (n0 + 1) (bernoulliPoly p) * ·) h1
    simp only [mul_add, mul_one] at hmul
    rw [mul_comm (truncMk p (n0 + 1) (bernoulliPoly p)) (truncMk p (n0 + 1) (expDivXPoly p)),
      hinv] at hmul
    have hX :
        truncMk p (n0 + 1) (bernoulliPoly p) *
            (truncMk p (n0 + 1) Polynomial.X * truncMk p (n0 + 1) (expDivXPoly p)) =
          truncMk p (n0 + 1) Polynomial.X := by
      calc _ = truncMk p (n0 + 1) Polynomial.X *
                (truncMk p (n0 + 1) (expDivXPoly p) * truncMk p (n0 + 1) (bernoulliPoly p)) := by
              ring
        _ = truncMk p (n0 + 1) Polynomial.X := by rw [hinv, mul_one]
    rw [hX] at hmul
    simp only [map_add, map_sub, map_one, map_mul]
    linear_combination hmul
  -- Factor out `X` from `bernoulliPoly p - 1 + X`.
  let Rpoly : Polynomial (ZMod p) :=
    Polynomial.C (2 : ZMod p)⁻¹ +
      ∑ n ∈ Finset.Ico 2 (p - 2),
        Polynomial.monomial (n - 1) (bernoulliModP p n * (n.factorial : ZMod p)⁻¹)
  have hfactor : bernoulliPoly p - 1 + Polynomial.X = Polynomial.X * Rpoly := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_bernoulliPoly]
    rcases m with _ | m
    · simp only [AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_zero, add_zero,
        Polynomial.coeff_X_mul_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < p - 2) h)]
      simp [bernoulliModP]
    · have h1 : (1 : Polynomial (ZMod p)).coeff (m + 1) = 0 := by simp [Polynomial.coeff_one]
      rw [Polynomial.coeff_X_mul, h1, sub_zero]
      rcases m with _ | m
      · simp only [zero_add, Polynomial.coeff_X_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 < p - 2) h)]
        have hsum0 : (∑ n ∈ Finset.Ico 2 (p - 2),
            Polynomial.monomial (n - 1) (bernoulliModP p n * (n.factorial : ZMod p)⁻¹)).coeff 0 =
            0 := by
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
          rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, hsum0, add_zero]
        have hb1 : bernoulliModP p 1 = -(2 : ZMod p)⁻¹ := by
          dsimp only [bernoulliModP]
          rw [bernoulli_one]
          have hnum : (-2⁻¹ : ℚ).num = -1 := by norm_num
          have hden : (-2⁻¹ : ℚ).den = 2 := by norm_num
          rw [hnum, hden]; simp
        have h2_ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
          omega
        rw [hb1]; simp only [Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
        apply mul_left_cancel₀ h2_ne
        rw [mul_add, mul_neg, mul_inv_cancel₀ h2_ne, mul_one]; ring
      · have hX0 : (Polynomial.X : Polynomial (ZMod p)).coeff (m + 1 + 1) = 0 := by
          rw [Polynomial.coeff_X, ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rw [hX0, add_zero, Polynomial.coeff_add, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add,
          Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial_apply]
        by_cases hlt : m + 2 < p - 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          rw [Finset.sum_eq_single (m + 2)]
          · simp
          · intro n hn hne
            have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
          · intro hmem
            exact absurd (Finset.mem_Ico.mpr ⟨by omega, hlt⟩) hmem
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
          symm
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hn_lt : n < p - 2 := (Finset.mem_Ico.mp hn).2
          have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hfactor] at hkey
  have hkey' :
      truncMk p (n0 + 1) Polynomial.X *
          truncMk p (n0 + 1) (bernoulliPoly p * (expDivXPoly p).derivative) =
        truncMk p (n0 + 1) Polynomial.X * truncMk p (n0 + 1) Rpoly := by
    simpa [map_mul] using hkey
  have hcancel := truncCancelX p n0 hkey'
  rw [truncCast_mk, truncCast_mk] at hcancel
  dsimp only [truncLogDeriv]
  rw [hu_inv, hu, truncDeriv_mk, truncCast_mk, ← map_mul]
  exact hcancel

/-- The truncated exponential ring homomorphism `𝓞 (CyclotomicField p ℚ) →+* TruncPoly p (p - 1)`
sending `ζ_p` to `expPoly p` modulo `X^(p - 1)`. -/
noncomputable def truncExpHom (p : ℕ) [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) :
    𝓞 (CyclotomicField p ℚ) →+* TruncPoly p (p - 1) :=
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasis
  let e : TruncPoly p (p - 1) := truncMk p (p - 1) (expPoly p)
  have hmin : minpoly ℤ pb.gen = Polynomial.cyclotomic p ℤ := by
    have hgen : pb.gen = hζ.toInteger := hζ.integralPowerBasis_gen
    rw [hgen]
    have h1 : minpoly ℤ hζ.toInteger = minpoly ℤ (IsCyclotomicExtension.zeta p ℚ K) :=
      (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
        NumberField.RingOfIntegers.coe_injective hζ.toInteger).symm
    exact h1.trans (Polynomial.cyclotomic_eq_minpoly hζ hp.out.pos).symm
  have haeval : Polynomial.aeval e (minpoly ℤ pb.gen) = 0 := by
    rw [hmin, Polynomial.cyclotomic_prime]
    have hsum_eq :
        Polynomial.aeval e (∑ i ∈ Finset.range p, (Polynomial.X : ℤ[X]) ^ i) =
          ∑ i ∈ Finset.range p, e ^ i := by
      simp [map_sum, map_pow]
    rw [hsum_eq]
    -- In `TruncPoly p (p - 1)`, `∑_{i < p} e^i = (e - 1)^(p - 1) = X^(p - 1) * F^(p - 1) = 0`.
    have hpoly_id : (∑ i ∈ Finset.range p, (Polynomial.X : (ZMod p)[X]) ^ i) =
        (Polynomial.X - 1) ^ (p - 1) := by
      apply mul_left_cancel₀ (show (Polynomial.X : (ZMod p)[X]) - 1 ≠ 0 from
        Polynomial.X_sub_C_ne_zero 1)
      have hgeom : (Polynomial.X - 1) * (∑ i ∈ Finset.range p, (Polynomial.X : (ZMod p)[X]) ^ i) =
          Polynomial.X ^ p - 1 := by
        simpa [mul_comm] using (geom_sum_mul (Polynomial.X : (ZMod p)[X]) p)
      rw [hgeom, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, sub_pow_char, one_pow]
    have hlhs : ∑ i ∈ Finset.range p, e ^ i = (e - 1) ^ (p - 1) := by
      let ev := Polynomial.eval₂RingHom ((truncMk p (p - 1)).comp Polynomial.C) e
      have h1 := congrArg ev hpoly_id
      have hevX : ev Polynomial.X = e := Polynomial.eval₂_X _ _
      simp only [map_sum, map_pow, map_sub, map_one, hevX] at h1
      exact h1
    rw [hlhs]
    have he_sub : e - 1 = truncMk p (p - 1) Polynomial.X * truncMk p (p - 1) (expDivXPoly p) := by
      dsimp only [e]
      rw [← map_one (truncMk p (p - 1)), ← map_sub, ← map_mul, expPoly_sub_one_eq_X_mul p hp3]
    rw [he_sub, mul_pow, ← map_pow]
    have hX0 : truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ (p - 1)) = 0 := by
      rw [truncMk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hX0, zero_mul]
  (pb.lift e haeval).toRingHom

@[simp]
lemma truncExpHom_zeta {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) :
    truncExpHom p hp3 (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger =
      truncMk p (p - 1) (expPoly p) := by
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  rw [← hζ.integralPowerBasis_gen]
  exact PowerBasis.lift_gen hζ.integralPowerBasis _ _

lemma truncExpHom_gal {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p)
    (σ : @AlgEquiv ℚ (CyclotomicField p ℚ) (CyclotomicField p ℚ)
      _ _ _ _ Algebra.toSMul Algebra.toSMul)
    (x : 𝓞 (CyclotomicField p ℚ)) :
    truncExpHom p hp3 (σ • x) =
      truncSubst p (p - 1) (galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p)
        (truncExpHom p hp3 x) := by
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let pb := hζ.integralPowerBasis
  let φ₁ : 𝓞 K →+* TruncPoly p (p - 1) :=
    (truncExpHom p hp3).comp (MulSemiringAction.toRingEquiv _ (𝓞 K) σ).toRingHom
  let φ₂ : 𝓞 K →+* TruncPoly p (p - 1) :=
    (truncSubst p (p - 1) (galEquivZMod p K σ : ZMod p)).comp (truncExpHom p hp3)
  have hmem : x ∈ Algebra.adjoin ℤ ({pb.gen} : Set (𝓞 K)) := by
    rw [pb.adjoin_gen_eq_top]; trivial
  change φ₁ x = φ₂ x
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    rw [hζ.integralPowerBasis_gen]
    have hσζ : (MulSemiringAction.toRingEquiv _ (𝓞 K) σ) hζ.toInteger =
        hζ.toInteger ^ ((galEquivZMod p K σ : ZMod p).val) := by
      apply NumberField.RingOfIntegers.coe_injective
      change σ (hζ.toInteger : K) = (hζ.toInteger : K) ^ ((galEquivZMod p K σ : ZMod p).val)
      exact galEquivZMod_apply_of_pow_eq p K σ hζ.pow_eq_one
    change truncExpHom p hp3 ((MulSemiringAction.toRingEquiv _ (𝓞 K) σ) hζ.toInteger) =
      truncSubst p (p - 1) (galEquivZMod p K σ : ZMod p) (truncExpHom p hp3 hζ.toInteger)
    rw [hσζ, map_pow, truncExpHom_zeta hp3, truncExp_pow, ZMod.natCast_zmod_val]
  · intro r
    simp only [eq_intCast, map_intCast]
  · intro y z _ _ hy hz
    rw [map_add, map_add, hy, hz]
  · intro y z _ _ hy hz
    rw [map_mul, map_mul, hy, hz]

lemma truncExpHom_ker_pow {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) :
    ∀ m ≤ p - 1, ∀ x : 𝓞 (CyclotomicField p ℚ),
      truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ m) ∣ truncExpHom p hp3 x →
        x ∈ Ideal.span {((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger -
          1) ^ m} := by
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let π : 𝓞 K := hζ.toInteger - 1
  -- Show `truncMk p (p - 1) (expDivXPoly p)` is a unit in `TruncPoly p (p - 1)`.
  have hF_unit : IsUnit (truncMk p (p - 1) (expDivXPoly p)) := by
    -- `expDivXPoly p = 1 + X * H`, and `(X * H)^(p - 1) = 0` in `TruncPoly p (p - 1)`.
    let y : TruncPoly p (p - 1) := truncMk p (p - 1) (expDivXPoly p - 1)
    have hy_nil : y ^ (p - 1) = 0 := by
      have hX_dvd : Polynomial.X ∣ expDivXPoly p - 1 := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
          coeff_expDivXPoly, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < p - 2) h)]
        simp
      obtain ⟨H, hH⟩ := hX_dvd
      change truncMk p (p - 1) (expDivXPoly p - 1) ^ (p - 1) = 0
      rw [hH, ← map_pow, mul_pow, map_mul]
      have hX0 : truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ (p - 1)) = 0 := by
        rw [truncMk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hX0, zero_mul]
    have h1y : truncMk p (p - 1) (expDivXPoly p) = 1 + y := by
      dsimp only [y]; rw [map_sub, map_one]; ring
    rw [h1y]
    exact IsNilpotent.isUnit_one_add ⟨p - 1, hy_nil⟩
  intro m
  induction m with
  | zero =>
    intro _ x _
    simp [Ideal.span_singleton_one]
  | succ m ih =>
    intro hm x hdvd
    have hm_le : m ≤ p - 1 := by omega
    have hdvd_m : truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ m) ∣ truncExpHom p hp3 x :=
      dvd_trans (by rw [pow_succ, map_mul]; exact dvd_mul_right _ _) hdvd
    have hx_m := ih hm_le x hdvd_m
    rw [Ideal.mem_span_singleton] at hx_m ⊢
    obtain ⟨y, rfl⟩ := hx_m
    rw [map_mul] at hdvd
    have hπ : truncExpHom p hp3 π =
        truncMk p (p - 1) Polynomial.X * truncMk p (p - 1) (expDivXPoly p) := by
      dsimp only [π]
      rw [map_sub, map_one, truncExpHom_zeta hp3, ← map_one (truncMk p (p - 1)), ← map_sub,
        ← map_mul, expPoly_sub_one_eq_X_mul p hp3]
    change truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ (m + 1)) ∣
      truncExpHom p hp3 (π ^ m) * truncExpHom p hp3 y at hdvd
    rw [map_pow (truncExpHom p hp3), hπ, mul_pow, ← map_pow] at hdvd
    have hF_pow_unit : IsUnit (truncMk p (p - 1) (expDivXPoly p) ^ m) := hF_unit.pow m
    obtain ⟨uF, huF⟩ := hF_pow_unit
    have hdvd_y : truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ (m + 1)) ∣
        truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ m) * truncExpHom p hp3 y := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q * (uF⁻¹ : (TruncPoly p (p - 1))ˣ), ?_⟩
      calc truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ m) * truncExpHom p hp3 y
          = (truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ m) *
              (uF : TruncPoly p (p - 1)) * truncExpHom p hp3 y) *
              (uF⁻¹ : (TruncPoly p (p - 1))ˣ) := by
            have h1 : (uF : TruncPoly p (p - 1)) * (uF⁻¹ : (TruncPoly p (p - 1))ˣ) = 1 :=
              Units.mul_inv uF
            linear_combination
              -(truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ m) * truncExpHom p hp3 y) * h1
        _ = (truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ (m + 1)) * q) *
              (uF⁻¹ : (TruncPoly p (p - 1))ˣ) := by
            rw [huF, hq]
        _ = _ := by ring
    -- Lift to `(ZMod p)[X]` to see that the constant term of `truncExpHom p hp3 y` is `0`.
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (truncExpHom p hp3 y)
    obtain ⟨Q, hQ⟩ := hdvd_y
    obtain ⟨R, hR⟩ := Ideal.Quotient.mk_surjective Q
    have hPQ : truncMk p (p - 1) (Polynomial.X ^ m * P) =
        truncMk p (p - 1) (Polynomial.X ^ (m + 1) * R) := by
      rw [map_mul, map_mul]
      exact (congrArg (truncMk p (p - 1) (Polynomial.X ^ m) * ·) hP).trans
        (hQ.trans (congrArg (truncMk p (p - 1) (Polynomial.X ^ (m + 1)) * ·) hR.symm))
    rw [truncMk_eq_iff] at hPQ
    have hP0 : P.coeff 0 = 0 := by
      have hm_eq := hPQ m (by omega)
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self,
        Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)] at hm_eq
      exact hm_eq
    -- Write `y = c₀ + π * y'` using `hζ.subOneIntegralPowerBasis`.
    let pb1 := hζ.subOneIntegralPowerBasis
    have hy_adjoin : y ∈ Algebra.adjoin ℤ ({π} : Set (𝓞 K)) := by
      have htop := pb1.adjoin_gen_eq_top
      have hgen : pb1.gen = π := by
        apply Subtype.ext
        exact congrArg Subtype.val hζ.subOneIntegralPowerBasis_gen
      rw [hgen] at htop
      rw [htop]; trivial
    obtain ⟨f, hf⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ π ▸ hy_adjoin
    have hf_decomp : ∃ (c₀ : ℤ) (y' : 𝓞 K), y = (c₀ : 𝓞 K) + π * y' := by
      refine ⟨f.coeff 0, Polynomial.aeval π f.divX, ?_⟩
      have h1 := (Polynomial.X_mul_divX_add f).symm
      have h2 := congrArg (Polynomial.aeval π) h1
      simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast] at h2
      change Polynomial.aeval π f = y at hf
      rw [← hf, h2, add_comm, map_intCast]
    obtain ⟨c₀, y', hy'⟩ := hf_decomp
    have hc0_mod : (c₀ : ZMod p) = 0 := by
      obtain ⟨Y', hY'⟩ := Ideal.Quotient.mk_surjective (truncExpHom p hp3 y')
      have hP' : truncMk p (p - 1) P = truncExpHom p hp3 y := hP
      have hY'' : truncMk p (p - 1) Y' = truncExpHom p hp3 y' := hY'
      have h1 : truncMk p (p - 1) P =
          truncMk p (p - 1) (Polynomial.C (c₀ : ZMod p) +
            Polynomial.X * (expDivXPoly p * Y')) := by
        rw [hP', hy', map_add, map_mul, map_intCast, hπ, map_add, map_mul, map_mul]
        have hcast : (c₀ : TruncPoly p (p - 1)) =
            truncMk p (p - 1) (Polynomial.C (c₀ : ZMod p)) := by
          simp [truncMk]
        rw [hcast, ← hY'']; ring
      rw [truncMk_eq_iff] at h1
      have h0 := h1 0 (by omega)
      rw [hP0, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        add_zero] at h0
      exact h0.symm
    have hp_dvd_c0 : (p : ℤ) ∣ c₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd c₀ p).mp hc0_mod
    obtain ⟨t, ht⟩ := hp_dvd_c0
    have hp_dvd_π : π ∣ (p : 𝓞 K) := by
      have hassoc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ
      have h1 : π ^ (p - 1) ∣ (p : 𝓞 K) := hassoc.dvd
      exact dvd_trans (dvd_pow_self π (by omega : p - 1 ≠ 0)) h1
    have hπ_dvd_y : π ∣ y := by
      rw [hy', ht, Int.cast_mul, Int.cast_natCast]
      exact dvd_add (dvd_mul_of_dvd_left hp_dvd_π _) (dvd_mul_right π y')
    obtain ⟨z, hz⟩ := hπ_dvd_y
    refine ⟨z, ?_⟩
    rw [hz, pow_succ]; ring


lemma truncMk_surjective (p n : ℕ) : Function.Surjective (truncMk p n) :=
  Ideal.Quotient.mk_surjective

lemma truncMk_X_pow_eq_zero_of_le (p n m : ℕ) (h : n ≤ m) :
    truncMk p n ((Polynomial.X : Polynomial (ZMod p)) ^ m) = 0 := by
  rw [truncMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ h

lemma truncLogDeriv_def (p n : ℕ) (u : (TruncPoly p (n + 1))ˣ) :
    truncLogDeriv p n u =
      truncCast p n (n + 1) (Nat.le_succ n)
          ((u⁻¹ : (TruncPoly p (n + 1))ˣ) : TruncPoly p (n + 1)) *
        truncDeriv p n (u : TruncPoly p (n + 1)) := by rfl

lemma bernoulliModP_eq_zero_of_dvd_num {p n : ℕ} (h : (p : ℤ) ∣ (bernoulli n).num) :
    bernoulliModP p n = 0 := by
  rw [bernoulliModP, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h, zero_mul]

end Iwasawa
