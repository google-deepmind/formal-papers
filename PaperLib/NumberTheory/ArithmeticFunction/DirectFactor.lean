/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Direct Factor Sets and Cohen's Generalized Möbius Inversion

Following E. Cohen (1959), a pair `(P, Q)` of sets of positive natural numbers forms a
**direct factor pair** if both are closed under coprime products and factors and every positive
integer `n` has a unique factorization `n = a * b` with `a ∈ P` and `b ∈ Q`.

Associated to `P` is the generalized Möbius function `μ_P(n) = ∑_{d ∣ n, d ∈ P} μ(n / d)`, which
in the Dirichlet convolution algebra is simply `1_P * μ`. Since `1_P * 1_Q = ζ`, associativity of
Dirichlet convolution immediately yields Cohen's orthogonality identity `μ_P * 1_Q = 1` and
generalized Möbius inversion `f = g * 1_Q ↔ g = f * μ_P`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Nat.IsDirectFactorPair`: predicate on `(P, Q : Set ℕ)` characterizing direct factor sets of
  positive integers.
- `ArithmeticFunction.setIndicator`: indicator arithmetic function of a set `S : Set ℕ` on positive
  integers (`1` on `S ∩ {n | 0 < n}`, `0` elsewhere).
- `ArithmeticFunction.directMoebius`: Cohen's generalized Möbius function
  `μ_P = setIndicator P * μ`.

## Main results

- `Nat.isDirectFactorPair_iff`, `Nat.IsDirectFactorPair.one_mem_left`,
  `Nat.IsDirectFactorPair.one_mem_right`, `Nat.IsDirectFactorPair.symm`: characterization, unit
  membership, and symmetry of direct factor pairs.
- `Nat.isDirectFactorPair_singleton_one_pos`, `Nat.isDirectFactorPair_pos_singleton_one`,
  `Nat.isDirectFactorPair_powTwo_odd`, `Nat.not_isDirectFactorPair_one_two_odd`: canonical direct
  factor pairs including `({1}, ℕ₊)` and `({2^k}, {n | Odd n})`, plus a non-instance counterexample
  on `{1, 2}` and odd numbers.
- `ArithmeticFunction.isMultiplicative_setIndicator_left`,
  `ArithmeticFunction.setIndicator_mul_setIndicator_eq_zeta`,
  `ArithmeticFunction.isMultiplicative_directMoebius`: multiplicativity and convolution
  factorization `1_P * 1_Q = ζ`.
- `ArithmeticFunction.directMoebius_mul_setIndicator_eq_one`,
  `ArithmeticFunction.setIndicator_mul_directMoebius_eq_one`,
  `ArithmeticFunction.sum_divisors_mem_directMoebius`,
  `ArithmeticFunction.eq_mul_setIndicator_iff_eq_mul_directMoebius`,
  `ArithmeticFunction.forall_sum_divisors_mem_iff_directMoebius`: Cohen's orthogonality identity
  and generalized Möbius inversion.
- `ArithmeticFunction.directMoebius_powTwo_apply`: explicit closed-form evaluation of `μ_P` for
  `P = {2^k}`.

## References

- E. Cohen, *A class of residue systems (mod r) and related arithmetical functions. I. A
  generalization of Möbius inversion*, Pacific J. Math. **9** (1959), 13–23,
  `doi:10.2140/pjm.1959.9.13`.
- E. Cohen, *Arithmetical functions associated with the unitary divisors of an integer*, Math. Z.
  **74** (1960), 66–80, `doi:10.1007/bf01180473`.
- P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer-Verlag, New York, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer-Verlag, Berlin–Heidelberg, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* Monu Kadyan, Bikash Bhattacharjya, *Integral Mixed Circulant Graphs*, arXiv:2106.01261 (2021)
  (source licensed under CC0 1.0).

## Tags

arithmetic function, direct factor, Möbius function, Dirichlet convolution, Cohen inversion
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Nat

/-- A pair `(P, Q)` of sets of positive integers is a **direct factor pair** (Cohen 1959) if
elements of `P` and `Q` are positive, both sets respect coprime products and factors, and every
positive integer factors uniquely as `a * b` with `a ∈ P` and `b ∈ Q`. -/
class IsDirectFactorPair (P Q : Set ℕ) : Prop where
  pos_left : ∀ {n : ℕ}, n ∈ P → 0 < n
  pos_right : ∀ {n : ℕ}, n ∈ Q → 0 < n
  mul_mem_left_iff :
    ∀ {m n : ℕ}, 0 < m → 0 < n → Nat.Coprime m n → (m * n ∈ P ↔ m ∈ P ∧ n ∈ P)
  mul_mem_right_iff :
    ∀ {m n : ℕ}, 0 < m → 0 < n → Nat.Coprime m n → (m * n ∈ Q ↔ m ∈ Q ∧ n ∈ Q)
  unique_factorization :
    ∀ {n : ℕ}, 0 < n → ∃! ab : ℕ × ℕ, ab.1 ∈ P ∧ ab.2 ∈ Q ∧ ab.1 * ab.2 = n

/-- Decomposition of `Nat.IsDirectFactorPair P Q` into its five defining axioms. -/
theorem isDirectFactorPair_iff (P Q : Set ℕ) :
    IsDirectFactorPair P Q ↔
      (∀ {n : ℕ}, n ∈ P → 0 < n) ∧
        (∀ {n : ℕ}, n ∈ Q → 0 < n) ∧
        (∀ {m n : ℕ}, 0 < m → 0 < n → Nat.Coprime m n → (m * n ∈ P ↔ m ∈ P ∧ n ∈ P)) ∧
        (∀ {m n : ℕ}, 0 < m → 0 < n → Nat.Coprime m n → (m * n ∈ Q ↔ m ∈ Q ∧ n ∈ Q)) ∧
        (∀ {n : ℕ}, 0 < n → ∃! ab : ℕ × ℕ, ab.1 ∈ P ∧ ab.2 ∈ Q ∧ ab.1 * ab.2 = n) :=
  ⟨fun h ↦ ⟨h.pos_left, h.pos_right, h.mul_mem_left_iff, h.mul_mem_right_iff,
      h.unique_factorization⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsDirectFactorPair

/-- In any direct factor pair `(P, Q)`, `1` belongs to `P`. -/
theorem one_mem_left (P Q : Set ℕ) [h : IsDirectFactorPair P Q] : 1 ∈ P := by
  obtain ⟨⟨a, b⟩, ⟨ha, _, hab⟩, _⟩ := h.unique_factorization one_pos
  have ha1 : a = 1 := (mul_eq_one.mp hab).1
  simpa [ha1] using ha

/-- In any direct factor pair `(P, Q)`, `1` belongs to `Q`. -/
theorem one_mem_right (P Q : Set ℕ) [h : IsDirectFactorPair P Q] : 1 ∈ Q := by
  obtain ⟨⟨a, b⟩, ⟨_, hb, hab⟩, _⟩ := h.unique_factorization one_pos
  have hb1 : b = 1 := (mul_eq_one.mp hab).2
  simpa [hb1] using hb

/-- Symmetry of `Nat.IsDirectFactorPair`: if `(P, Q)` is a direct factor pair, then `(Q, P)` is
as well. -/
theorem symm {P Q : Set ℕ} (h : IsDirectFactorPair P Q) : IsDirectFactorPair Q P where
  pos_left := h.pos_right
  pos_right := h.pos_left
  mul_mem_left_iff := h.mul_mem_right_iff
  mul_mem_right_iff := h.mul_mem_left_iff
  unique_factorization {n} hn := by
    obtain ⟨⟨a, b⟩, hab, huniq⟩ := h.unique_factorization hn
    refine ⟨(b, a), ⟨hab.2.1, hab.1, by simpa [mul_comm] using hab.2.2⟩, ?_⟩
    rintro ⟨b', a'⟩ ⟨hb', ha', hba'⟩
    have heq := huniq (a', b') ⟨ha', hb', by simpa [mul_comm] using hba'⟩
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

end IsDirectFactorPair

/-- The trivial direct factor pair `({1}, {n | 0 < n})`. -/
theorem isDirectFactorPair_singleton_one_pos :
    IsDirectFactorPair ({1} : Set ℕ) {n : ℕ | 0 < n} where
  pos_left := by rintro n rfl; exact one_pos
  pos_right := fun hn ↦ hn
  mul_mem_left_iff {_ _} _ _ _ := by
    simp only [Set.mem_singleton_iff, mul_eq_one]
  mul_mem_right_iff {m n} hm hn _ := by
    simp only [Set.mem_ofPred_eq, hm, hn, true_and, Nat.mul_pos hm hn]
  unique_factorization {n} hn := by
    refine ⟨(1, n), ⟨rfl, hn, one_mul n⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨rfl, _, h1⟩
    exact Prod.ext rfl (by simpa using h1)

/-- The dual trivial direct factor pair `({n | 0 < n}, {1})`. -/
theorem isDirectFactorPair_pos_singleton_one :
    IsDirectFactorPair {n : ℕ | 0 < n} ({1} : Set ℕ) :=
  isDirectFactorPair_singleton_one_pos.symm

private lemma mem_powTwo_of_dvd {a b : ℕ} (hdvd : a ∣ b)
    (hb : b ∈ {n : ℕ | ∃ k : ℕ, n = 2 ^ k}) :
    a ∈ {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, rfl⟩

private lemma odd_div_ordProj_two {n : ℕ} (hn : n ≠ 0) :
    Odd (n / 2 ^ (n.factorization 2)) :=
  Nat.not_even_iff_odd.mp fun h ↦
    Nat.not_dvd_ordCompl Nat.prime_two hn (even_iff_two_dvd.mp h)

private lemma coprime_two_of_odd {x : ℕ} (hx : Odd x) : Nat.Coprime 2 x :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h2x ↦
    Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2x) hx

/-- The powers of `2` and the odd natural numbers form a direct factor pair of `ℕ₊`. -/
theorem isDirectFactorPair_powTwo_odd :
    IsDirectFactorPair {n : ℕ | ∃ k : ℕ, n = 2 ^ k} {n : ℕ | Odd n} where
  pos_left := by rintro n ⟨k, rfl⟩; positivity
  pos_right := fun hn ↦ hn.pos
  mul_mem_left_iff {m n} _ _ _ := by
    refine ⟨fun hmn ↦ ⟨mem_powTwo_of_dvd (dvd_mul_right m n) hmn,
      mem_powTwo_of_dvd (dvd_mul_left n m) hmn⟩, ?_⟩
    rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a + b, (pow_add 2 a b).symm⟩
  mul_mem_right_iff {m n} _ _ _ := by
    simp only [Set.mem_ofPred_eq, Nat.odd_mul]
  unique_factorization {n} hn := by
    -- Step 1: Exhibit the 2-adic factorization `n = 2 ^ k * m` with `m` odd.
    let k := n.factorization 2
    let m := n / 2 ^ k
    have hpow_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have hm_odd : Odd m := odd_div_ordProj_two hn.ne'
    refine ⟨(2 ^ k, m), ⟨⟨k, rfl⟩, hm_odd, Nat.mul_div_cancel' hpow_dvd⟩, ?_⟩
    -- Step 2: Prove uniqueness by comparing 2-adic valuations.
    rintro ⟨a, b⟩ ⟨⟨j, rfl⟩, hb_odd, hab⟩
    dsimp only at hab hb_odd
    have hb_cop : Nat.Coprime 2 b := coprime_two_of_odd hb_odd
    have hj : j = k := by
      have hfac := congrArg (fun x ↦ x.factorization 2) hab.symm
      have hb_pos : 0 < b := (hb_odd : Odd b).pos
      rw [Nat.factorization_mul (pow_ne_zero j two_ne_zero) hb_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hb_cop),
        add_zero] at hfac
      exact hfac.symm
    have hb_eq : b = m := by
      have hmul : 2 ^ j * b = 2 ^ j * m :=
        hab.trans (by rw [hj]; exact (Nat.mul_div_cancel' hpow_dvd).symm)
      exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos j) hmul
    exact Prod.ext (by simp [hj]) hb_eq

/-- Negative sharpness witness: `{1, 2}` and the odd natural numbers do not form a direct factor
pair, because `4` has no factorization in `P × Q`. -/
theorem not_isDirectFactorPair_one_two_odd :
    ¬ IsDirectFactorPair ({1, 2} : Set ℕ) {n : ℕ | Odd n} := by
  intro h
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := h.unique_factorization (by decide : 0 < 4)
  rcases ha with rfl | rfl
  · rw [one_mul] at hab; subst hab; exact (by decide : ¬ Odd 4) hb
  · have hb2 : b = 2 := by omega
    subst hb2; exact (by decide : ¬ Odd 2) hb

end Nat

namespace ArithmeticFunction

/-- The integer-valued arithmetic indicator function of a set `S : Set ℕ`, taking the value `1`
on positive elements of `S` and `0` elsewhere. -/
@[expose]
noncomputable def setIndicator (S : Set ℕ) : ArithmeticFunction ℤ where
  toFun n := by classical exact if n ∈ S ∧ 0 < n then 1 else 0
  map_zero' := by simp

/-- Definitional unfolding of `ArithmeticFunction.setIndicator`. -/
theorem setIndicator_def (S : Set ℕ) :
    setIndicator S = ⟨fun n ↦ by classical exact if n ∈ S ∧ 0 < n then 1 else 0, by simp⟩ :=
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.setIndicator`. -/
@[simp, grind =]
theorem setIndicator_apply (S : Set ℕ) (n : ℕ) [Decidable (n ∈ S)] :
    setIndicator S n = if n ∈ S ∧ 0 < n then 1 else 0 := by
  classical
  simp [setIndicator]

/-- Characterization of when `setIndicator S n = 1`. -/
theorem setIndicator_apply_eq_one_iff (S : Set ℕ) {n : ℕ} :
    setIndicator S n = 1 ↔ n ∈ S ∧ 0 < n := by
  classical
  rw [setIndicator_apply]
  split_ifs with h <;> simp [h]

/-- Characterization of when `setIndicator S n = 0`. -/
theorem setIndicator_apply_eq_zero_iff (S : Set ℕ) {n : ℕ} :
    setIndicator S n = 0 ↔ ¬ (n ∈ S ∧ 0 < n) := by
  classical
  rw [setIndicator_apply]
  split_ifs with h <;> simp [h]

/-- The indicator of `{1}` is the Dirichlet identity `1`. -/
@[simp]
theorem setIndicator_singleton_one : setIndicator ({1} : Set ℕ) = 1 := by
  ext n
  classical
  rw [setIndicator_apply, ArithmeticFunction.one_apply]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [hn]

/-- The indicator of `Set.Ici 1` is the zeta arithmetic function `ζ`. -/
@[simp]
theorem setIndicator_Ici_one : setIndicator (Set.Ici 1) = (ζ : ArithmeticFunction ℤ) := by
  ext n
  classical
  rw [setIndicator_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    simp [hpos, Nat.succ_le_of_lt hpos, ArithmeticFunction.zeta_apply_ne hn]

/-- If `P` is the left component of a direct factor pair, `setIndicator P` is multiplicative. -/
theorem isMultiplicative_setIndicator_left (P Q : Set ℕ) [h : Nat.IsDirectFactorPair P Q] :
    (setIndicator P).IsMultiplicative := by
  classical
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [setIndicator_apply, Nat.IsDirectFactorPair.one_mem_left P Q],
    fun {m n} hm hn hcop ↦ ?_⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
  simp only [setIndicator_apply, hm_pos, hn_pos, hmn_pos, and_true,
    h.mul_mem_left_iff hm_pos hn_pos hcop]
  by_cases hmP : m ∈ P <;> by_cases hnP : n ∈ P <;> simp [hmP, hnP]

/-- If `(P, Q)` is a direct factor pair of `ℕ₊`, then `1_P * 1_Q = ζ` in `ArithmeticFunction ℤ`. -/
theorem setIndicator_mul_setIndicator_eq_zeta (P Q : Set ℕ) [h : Nat.IsDirectFactorPair P Q] :
    setIndicator P * setIndicator Q = (ζ : ArithmeticFunction ℤ) := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne hn, Nat.cast_one]
  obtain ⟨⟨a, b⟩, ⟨haP, hbQ, hab⟩, huniq⟩ := h.unique_factorization hpos
  have ha_pos : 0 < a := h.pos_left haP
  have hb_pos : 0 < b := h.pos_right hbQ
  have hmem : (a, b) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hab, hn⟩
  refine (Finset.sum_eq_single (a, b) ?_ fun hnot ↦ absurd hmem hnot).trans ?_
  · rintro ⟨x, y⟩ hxy hne
    rw [Nat.mem_divisorsAntidiagonal] at hxy
    by_cases hxP : x ∈ P <;> by_cases hyQ : y ∈ Q
    · exact False.elim (hne (huniq (x, y) ⟨hxP, hyQ, hxy.1⟩))
    · simp [setIndicator_apply, hyQ]
    · simp [setIndicator_apply, hxP]
    · simp [setIndicator_apply, hxP]
  · simp [setIndicator_apply, haP, ha_pos, hbQ, hb_pos]

/-- Cohen's generalized Möbius function associated to a subset `P ⊆ ℕ₊`, defined as
`μ_P = 1_P * μ` so that `μ_P(n) = ∑_{d ∣ n, d ∈ P} μ(n / d)`. -/
@[expose]
noncomputable def directMoebius (P : Set ℕ) : ArithmeticFunction ℤ :=
  setIndicator P * μ

/-- Definitional unfolding of `ArithmeticFunction.directMoebius`. -/
theorem directMoebius_def (P : Set ℕ) :
    directMoebius P = setIndicator P * μ := rfl

/-- Divisor-sum evaluation of `ArithmeticFunction.directMoebius`. -/
@[simp, grind =]
theorem directMoebius_apply (P : Set ℕ) (n : ℕ) [DecidablePred (· ∈ P)] :
    directMoebius P n = ∑ d ∈ n.divisors with d ∈ P, μ (n / d) := by
  classical
  rcases eq_or_ne n 0 with rfl | _
  · simp [directMoebius_def]
  rw [directMoebius_def, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b ↦ setIndicator P a * μ b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [setIndicator_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, hd_pos⟩ h1
  · simp

/-- For `P = {1}`, Cohen's generalized Möbius function reduces to the classical Möbius function
`μ`. -/
@[simp]
theorem directMoebius_singleton_one : directMoebius ({1} : Set ℕ) = μ := by
  rw [directMoebius_def, setIndicator_singleton_one, one_mul]

/-- For `P = Set.Ici 1`, Cohen's generalized Möbius function reduces to the Dirichlet identity
`1`. -/
@[simp]
theorem directMoebius_Ici_one : directMoebius (Set.Ici 1) = (1 : ArithmeticFunction ℤ) := by
  rw [directMoebius_def, setIndicator_Ici_one, coe_zeta_mul_moebius]

/-- For a direct factor pair `(P, Q)`, `directMoebius P` is multiplicative. -/
theorem isMultiplicative_directMoebius (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q] :
    (directMoebius P).IsMultiplicative := by
  rw [directMoebius_def]
  exact (isMultiplicative_setIndicator_left P Q).mul isMultiplicative_moebius

/-- **Cohen's orthogonality identity**: `μ_P * 1_Q = 1` in `ArithmeticFunction ℤ` for any direct
factor pair `(P, Q)`. -/
theorem directMoebius_mul_setIndicator_eq_one (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q] :
    directMoebius P * setIndicator Q = 1 := by
  rw [directMoebius_def, mul_assoc, mul_comm (μ : ArithmeticFunction ℤ) (setIndicator Q),
    ← mul_assoc, setIndicator_mul_setIndicator_eq_zeta P Q, coe_zeta_mul_moebius]

/-- Commuted **Cohen's orthogonality identity**: `1_Q * μ_P = 1`. -/
theorem setIndicator_mul_directMoebius_eq_one (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q] :
    setIndicator Q * directMoebius P = 1 := by
  rw [mul_comm, directMoebius_mul_setIndicator_eq_one P Q]

/-- Divisor-sum form of Cohen's orthogonality identity:
`∑_{d ∣ n, d ∈ Q} μ_P(n / d) = δ(n)` for every `n : ℕ`. -/
theorem sum_divisors_mem_directMoebius (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q]
    (n : ℕ) [DecidablePred (· ∈ Q)] :
    ∑ d ∈ n.divisors with d ∈ Q, directMoebius P (n / d) = if n = 1 then 1 else 0 := by
  classical
  have h1 := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    (setIndicator_mul_directMoebius_eq_one P Q)
  rw [ArithmeticFunction.one_apply] at h1
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b ↦ setIndicator Q a * directMoebius P b)] at h1
  rw [← h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  by_cases hdQ : d ∈ Q <;> simp [setIndicator_apply, hdQ, hd_pos]

/-- **Cohen's generalized Möbius inversion** in `ArithmeticFunction R` for any commutative ring
`R`: `f = g * 1_Q ↔ g = f * μ_P`. -/
theorem eq_mul_setIndicator_iff_eq_mul_directMoebius {R : Type*} [CommRing R]
    (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q] (f g : ArithmeticFunction R) :
    f = g * ((setIndicator Q : ArithmeticFunction ℤ) : ArithmeticFunction R) ↔
      g = f * ((directMoebius P : ArithmeticFunction ℤ) : ArithmeticFunction R) := by
  have hL : ((setIndicator Q : ArithmeticFunction ℤ) : ArithmeticFunction R) *
      ((directMoebius P : ArithmeticFunction ℤ) : ArithmeticFunction R) = 1 := by
    rw [← intCoe_mul, setIndicator_mul_directMoebius_eq_one P Q, intCoe_one]
  have hR : ((directMoebius P : ArithmeticFunction ℤ) : ArithmeticFunction R) *
      ((setIndicator Q : ArithmeticFunction ℤ) : ArithmeticFunction R) = 1 := by
    rw [← intCoe_mul, directMoebius_mul_setIndicator_eq_one P Q, intCoe_one]
  constructor <;> rintro rfl
  · rw [mul_assoc, hL, mul_one]
  · rw [mul_assoc, hR, mul_one]

/-- Pointwise divisor-sum form of **Cohen's generalized Möbius inversion** for arbitrary sequences
`f g : ℕ → R` over any commutative ring `R` (avoiding `ArithmeticFunction` zero-normalization):
`f n = ∑_{d ∣ n, d ∈ Q} g (n / d)` for all `n > 0` iff
`g n = ∑_{d ∣ n} f d * μ_P (n / d)` for all `n > 0`. -/
theorem forall_sum_divisors_mem_iff_directMoebius {R : Type*} [CommRing R]
    (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q] [DecidablePred (· ∈ Q)] (f g : ℕ → R) :
    (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors with d ∈ Q, g (n / d)) ↔
      (∀ n : ℕ, 0 < n → g n = ∑ d ∈ n.divisors, f d * (directMoebius P (n / d) : R)) := by
  classical
  -- Step 1: Pass to the zero-normalized arithmetic functions `F` and `G`.
  let F : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else f n, rfl⟩
  let G : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else g n, rfl⟩
  -- Step 2: Evaluate `(G * 1_Q) n` and `(F * μ_P) n` at `n ≠ 0` as finite divisor sums.
  have hGQ : ∀ {n : ℕ}, n ≠ 0 →
      (G * ((setIndicator Q : ArithmeticFunction ℤ) : ArithmeticFunction R)) n =
        ∑ d ∈ n.divisors with d ∈ Q, g (n / d) := by
    intro n hn
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
      (f := fun x y ↦ G x * (((setIndicator Q : ArithmeticFunction ℤ) : ArithmeticFunction R) y)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd_ne : n / d ≠ 0 :=
      right_ne_zero_of_mul ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm ▸ hn)
    by_cases hdQ : d ∈ Q <;> simp [G, hnd_ne, setIndicator_apply, hdQ, hd_pos]
  have hFP : ∀ {n : ℕ}, n ≠ 0 →
      (F * ((directMoebius P : ArithmeticFunction ℤ) : ArithmeticFunction R)) n =
        ∑ d ∈ n.divisors, f d * (directMoebius P (n / d) : R) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun x y ↦ F x * (((directMoebius P : ArithmeticFunction ℤ) : ArithmeticFunction R) y))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [F, hd_ne]
  -- Step 3: Translate both pointwise hypotheses to `ArithmeticFunction R` identities.
  have hF_sum : (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors with d ∈ Q, g (n / d)) ↔
      F = G * ((setIndicator Q : ArithmeticFunction ℤ) : ArithmeticFunction R) := by
    constructor
    · intro h
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F]
      · simp [F, hn, h n (Nat.pos_of_ne_zero hn), hGQ hn]
    · intro h n hn_pos
      have h' := congrArg (fun a : ArithmeticFunction R ↦ a n) h
      simpa [F, hn_pos.ne', hGQ hn_pos.ne'] using h'
  have hG_sum :
      (∀ n : ℕ, 0 < n → g n = ∑ d ∈ n.divisors, f d * (directMoebius P (n / d) : R)) ↔
        G = F * ((directMoebius P : ArithmeticFunction ℤ) : ArithmeticFunction R) := by
    constructor
    · intro h
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [G]
      · simp [G, hn, h n (Nat.pos_of_ne_zero hn), hFP hn]
    · intro h n hn_pos
      have h' := congrArg (fun a : ArithmeticFunction R ↦ a n) h
      simpa [G, hn_pos.ne', hFP hn_pos.ne'] using h'
  rw [hF_sum, hG_sum]
  exact eq_mul_setIndicator_iff_eq_mul_directMoebius P Q F G

/-- Closed-form evaluation of Cohen's generalized Möbius function `μ_P` for the powers-of-two
direct factor set `P = {2^k : k ≥ 0}`: `μ_P(n) = 0` when `n` is even, and `μ_P(n) = μ(n)` when
`n` is odd. -/
@[simp high, grind =]
theorem directMoebius_powTwo_apply (n : ℕ) :
    directMoebius {m : ℕ | ∃ k : ℕ, m = 2 ^ k} n = if Even n then 0 else μ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases heven : Even n
  · -- Step 1: Factor `n = 2 ^ k * u` with `k ≥ 1` and `u` odd.
    rw [ite_eq_left heven]
    obtain ⟨m, hm_eq⟩ := even_iff_two_dvd.mp heven
    rw [hm_eq, directMoebius_apply]
    have h2m_ne : 2 * m ≠ 0 := hm_eq ▸ hn
    let k := (2 * m).factorization 2
    let u := (2 * m) / 2 ^ k
    have hk_pos : 1 ≤ k :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2m_ne).mp (by simp)
    have hpow_dvd : 2 ^ k ∣ 2 * m := Nat.ordProj_dvd (2 * m) 2
    have h2m_eq : 2 * m = 2 ^ k * u := (Nat.mul_div_cancel' hpow_dvd).symm
    have hu_cop_two : Nat.Coprime 2 u := Nat.coprime_two_of_odd (Nat.odd_div_ordProj_two h2m_ne)
    -- Step 2: Identify the `P`-divisors of `2 * m` as `{2 ^ j | j ≤ k}`.
    have hfilter_eq :
        ((2 * m).divisors.filter fun d ↦ d ∈ {a : ℕ | ∃ k : ℕ, a = 2 ^ k}) =
          (Finset.range (k + 1)).image (fun j ↦ 2 ^ j) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_range,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hd_dvd, _⟩, j, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le
          ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2m_ne).mp hd_dvd), rfl⟩
      · rintro ⟨j, hj_lt, rfl⟩
        exact ⟨⟨(Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp hj_lt)).trans hpow_dvd, h2m_ne⟩, j, rfl⟩
    -- Step 3: Factor `μ(2^(k - j) * u) = μ(2^(k - j)) * μ(u)` and collapse the `j`-sum to `0`.
    rw [hfilter_eq, Finset.sum_image]
    · have hterm : ∀ j ∈ Finset.range (k + 1),
          (μ ((2 * m) / 2 ^ j) : ℤ) = (μ (2 ^ (k - j)) : ℤ) * (μ u : ℤ) := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdiv_eq : (2 * m) / 2 ^ j = 2 ^ (k - j) * u := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos two_pos j)
          rw [Nat.mul_div_cancel' ((Nat.pow_dvd_pow 2 hj_le).trans hpow_dvd), h2m_eq, ← mul_assoc,
            ← pow_add, Nat.add_sub_cancel' hj_le]
        rw [hdiv_eq, isMultiplicative_moebius.map_mul_of_coprime (hu_cop_two.pow_left (k - j))]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_pow : ∑ j ∈ Finset.range (k + 1), (μ (2 ^ (k - j)) : ℤ) = 0 := by
        obtain ⟨k0, hk0⟩ := Nat.exists_eq_add_of_le' hk_pos
        rw [hk0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
        · simp [moebius_apply_prime Nat.prime_two]
        · intro j hj
          have hj_lt : j < k0 := Finset.mem_range.mp hj
          have hne0 : k0 + 1 - j ≠ 0 := by omega
          have hne1 : k0 + 1 - j ≠ 1 := by omega
          simp [moebius_apply_prime_pow Nat.prime_two hne0, hne1]
      rw [hsum_pow, zero_mul]
    · intro a _ b _ hab
      exact Nat.pow_right_injective (by decide : 1 < 2) hab
  · -- Odd `n`: the unique `P`-divisor of `n` is `1`.
    rw [ite_eq_right heven, directMoebius_apply]
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hfilter_eq : (n.divisors.filter fun d ↦ d ∈ {m : ℕ | ∃ k : ℕ, m = 2 ^ k}) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hd_dvd, _⟩, j, rfl⟩
        rcases j with _ | j
        · simp
        · exfalso
          have h2n : 2 ∣ n := (dvd_mul_right 2 (2 ^ j)).trans (by simpa [pow_succ'] using hd_dvd)
          exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2n) hodd
      · rintro rfl
        exact ⟨⟨one_dvd n, hn⟩, 0, rfl⟩
    rw [hfilter_eq, Finset.sum_singleton, Nat.div_one]

end ArithmeticFunction
