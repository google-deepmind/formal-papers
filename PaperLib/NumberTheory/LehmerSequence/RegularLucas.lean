module

public import PaperLib.NumberTheory.LehmerSequence.LucasBridge

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Regular, Delta-Regular, and Defective Integer Lucas Sequences

This module develops non-degeneracy, regularity, $\Delta$-regularity ($P^2 - 4 Q \ne 0$), strong
divisibility, and $n$-defectiveness for integer Lucas sequences $(L_n(P, Q))_{n \ge 0}$ under
standard Lean axioms.

## Main declarations

* `LucasSequence.IsNonDegenerate`, `LucasSequence.IsRegular`, `LucasSequence.IsDeltaRegular`,
  `LucasSequence.IsDefective`: non-degeneracy, regularity, $\Delta$-regularity, and
  $n$-defectiveness of integer Lucas parameter pairs $(P, Q) \in \mathbb{Z}^2$.
* `LucasSequence.lucasSeqInt_four`, `LucasSequence.lucasSeqInt_six`,
  `LucasSequence.lucasSeqInt_neg_left`, `LucasSequence.lucasSeqInt_add_one`,
  `LucasSequence.lucasSeqInt_dvd_of_dvd`, `LucasSequence.IsRegular.gcd_lucasSeqInt`: closed forms at
  $n = 4, 6$, sign symmetry under $P \mapsto -P$, index-addition identity, index divisibility, and
  strong divisibility $\gcd(L_m, L_n) = |L_{\gcd(m, n)}|$.
* `LucasSequence.isDeltaRegular_iff_exists_isLucasPair`,
  `LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q`,
  `LucasSequence.IsDeltaRegular.isLucasPrimitiveDivisor_iff_lucasRank`,
  `LucasSequence.IsDeltaRegular.isDefective_iff_forall_prime_rank`: bridge between
  `LucasSequence.IsDeltaRegular` and `IsLucasPair`, $|Q| > 1$ criterion, and rank-of-appearance
  characterizations of primitive prime divisors and $n$-defectiveness.

## References

* Joaquim Cera Da Conceição, *Multinomial Catalan Numbers and Lucas Analogues*, arXiv:2410.04857
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LucasSequence

/-- Predicate asserting that integer Lucas parameters $(P, Q) \in \mathbb{Z}^2$ are
non-degenerate: $P \ne 0$, $Q \ne 0$, and $L_n(P, Q) \ne 0$ for every $n \ge 1$. -/
def IsNonDegenerate (P Q : ℤ) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → lucasSeqInt P Q n ≠ 0

lemma isNonDegenerate_def (P Q : ℤ) :
    IsNonDegenerate P Q = (P ≠ 0 ∧ Q ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → lucasSeqInt P Q n ≠ 0) := rfl

@[simp, grind =]
theorem isNonDegenerate_iff {P Q : ℤ} :
    IsNonDegenerate P Q ↔ P ≠ 0 ∧ Q ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → lucasSeqInt P Q n ≠ 0 :=
  Iff.rfl

/-- Predicate asserting that integer Lucas parameters $(P, Q) \in \mathbb{Z}^2$ are regular:
non-degenerate and coprime ($\mathrm{IsCoprime}\, P\, Q$). -/
def IsRegular (P Q : ℤ) : Prop :=
  IsNonDegenerate P Q ∧ IsCoprime P Q

lemma isRegular_def (P Q : ℤ) :
    IsRegular P Q = (IsNonDegenerate P Q ∧ IsCoprime P Q) := rfl

@[simp, grind =]
theorem isRegular_iff {P Q : ℤ} :
    IsRegular P Q ↔ IsNonDegenerate P Q ∧ IsCoprime P Q :=
  Iff.rfl

/-- Predicate asserting that integer Lucas parameters $(P, Q) \in \mathbb{Z}^2$ are
$\Delta$-regular: regular with nonzero discriminant $P^2 - 4 Q \ne 0$. -/
def IsDeltaRegular (P Q : ℤ) : Prop :=
  IsRegular P Q ∧ P ^ 2 - 4 * Q ≠ 0

lemma isDeltaRegular_def (P Q : ℤ) :
    IsDeltaRegular P Q = (IsRegular P Q ∧ P ^ 2 - 4 * Q ≠ 0) := rfl

@[simp, grind =]
theorem isDeltaRegular_iff {P Q : ℤ} :
    IsDeltaRegular P Q ↔ IsRegular P Q ∧ P ^ 2 - 4 * Q ≠ 0 :=
  Iff.rfl

/-- Predicate asserting that integer Lucas parameters $(P, Q)$ are $n$-defective, meaning that
$L_n(P, Q)$ admits no primitive prime divisor. -/
def IsDefective (P Q : ℤ) (n : ℕ) : Prop :=
  ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ

lemma isDefective_def (P Q : ℤ) (n : ℕ) :
    IsDefective P Q n = ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ := rfl

@[simp, grind =]
theorem isDefective_iff {P Q : ℤ} {n : ℕ} :
    IsDefective P Q n ↔ ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ :=
  Iff.rfl

/-- Evaluation $L_4(P, Q) = P(P^2 - 2 Q)$. -/
theorem lucasSeqInt_four (P Q : ℤ) : lucasSeqInt P Q 4 = P * (P ^ 2 - 2 * Q) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, lucasSeqInt_add_two, lucasSeqInt_three, lucasSeqInt_two]; ring

/-- Evaluation $L_5(P, Q) = P^4 - 3 P^2 Q + Q^2$. -/
theorem lucasSeqInt_five (P Q : ℤ) :
    lucasSeqInt P Q 5 = P ^ 4 - 3 * P ^ 2 * Q + Q ^ 2 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, lucasSeqInt_add_two, lucasSeqInt_four, lucasSeqInt_three]; ring

/-- Factorization $L_6(P, Q) = L_2(P, Q)\, L_3(P, Q)\, (P^2 - 3 Q)$. -/
theorem lucasSeqInt_six (P Q : ℤ) :
    lucasSeqInt P Q 6 = lucasSeqInt P Q 2 * lucasSeqInt P Q 3 * (P ^ 2 - 3 * Q) := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, lucasSeqInt_add_two, lucasSeqInt_five, lucasSeqInt_four,
    lucasSeqInt_two, lucasSeqInt_three]; ring

private lemma lucasSeqInt_neg_left_succ (P Q : ℤ) :
    ∀ m : ℕ, lucasSeqInt (-P) Q (m + 1) = (-1 : ℤ) ^ m * lucasSeqInt P Q (m + 1) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hl : lucasSeqInt (-P) Q (k + 2 + 1) =
        -P * lucasSeqInt (-P) Q (k + 1 + 1) - Q * lucasSeqInt (-P) Q (k + 1) := rfl
    have hr : lucasSeqInt P Q (k + 2 + 1) =
        P * lucasSeqInt P Q (k + 1 + 1) - Q * lucasSeqInt P Q (k + 1) := rfl
    rw [hl, hr, ih1, ih0, pow_succ (-1 : ℤ) (k + 1), pow_succ (-1 : ℤ) k]
    ring

/-- Sign symmetry $L_n(-P, Q) = (-1)^{n - 1} L_n(P, Q)$ for all $n \ge 1$. -/
theorem lucasSeqInt_neg_left (P Q : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    lucasSeqInt (-P) Q n = (-1 : ℤ) ^ (n - 1) * lucasSeqInt P Q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using lucasSeqInt_neg_left_succ P Q m

private lemma dvd_lucasSeqInt_neg_left_iff (d P Q : ℤ) (n : ℕ) :
    d ∣ lucasSeqInt (-P) Q n ↔ d ∣ lucasSeqInt P Q n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [lucasSeqInt_neg_left P Q hn]; exact (isUnit_one.neg.pow (n - 1)).dvd_mul_left

/-- Sign invariance of `IsNonDegenerate` under $P \mapsto -P$. -/
theorem isNonDegenerate_neg_left {P Q : ℤ} :
    IsNonDegenerate (-P) Q ↔ IsNonDegenerate P Q := by
  refine ⟨fun ⟨hP, hQ, hL⟩ ↦ ⟨neg_ne_zero.mp hP, hQ, fun n hn ↦ ?_⟩,
    fun ⟨hP, hQ, hL⟩ ↦ ⟨neg_ne_zero.mpr hP, hQ, fun n hn ↦ ?_⟩⟩
  · have h := hL n hn; rw [lucasSeqInt_neg_left P Q hn] at h; exact right_ne_zero_of_mul h
  · rw [lucasSeqInt_neg_left P Q hn]; exact mul_ne_zero (pow_ne_zero _ (by decide)) (hL n hn)

/-- Sign invariance of `IsRegular` under $P \mapsto -P$. -/
theorem isRegular_neg_left {P Q : ℤ} :
    IsRegular (-P) Q ↔ IsRegular P Q := by
  rw [isRegular_iff, isRegular_iff, isNonDegenerate_neg_left, IsCoprime.neg_left_iff]

/-- Sign invariance of `IsDeltaRegular` under $P \mapsto -P$. -/
theorem isDeltaRegular_neg_left {P Q : ℤ} :
    IsDeltaRegular (-P) Q ↔ IsDeltaRegular P Q := by
  rw [isDeltaRegular_iff, isDeltaRegular_iff, isRegular_neg_left, neg_sq]

/-- Sign invariance of `lucasRank` under $P \mapsto -P$. -/
theorem lucasRank_neg_left (P Q : ℤ) (n : ℕ) : lucasRank (-P) Q n = lucasRank P Q n := by
  simp only [lucasRank_def, dvd_lucasSeqInt_neg_left_iff]

/-- Sign invariance of `IsLucasPrimitiveDivisor` under $P \mapsto -P$. -/
theorem isLucasPrimitiveDivisor_neg_left {P Q : ℤ} {n ℓ : ℕ} :
    IsLucasPrimitiveDivisor (-P) Q n ℓ ↔ IsLucasPrimitiveDivisor P Q n ℓ := by
  simp only [isLucasPrimitiveDivisor_iff, dvd_lucasSeqInt_neg_left_iff, neg_sq]

/-- Sign invariance of `IsDefective` under $P \mapsto -P$. -/
theorem isDefective_neg_left {P Q : ℤ} {n : ℕ} :
    IsDefective (-P) Q n ↔ IsDefective P Q n := by
  simp only [isDefective_iff, isLucasPrimitiveDivisor_neg_left]

/-- Index-addition identity $L_{m + n + 1} = L_{m + 1} L_{n + 1} - Q L_m L_n$. -/
theorem lucasSeqInt_add_one (P Q : ℤ) (m n : ℕ) :
    lucasSeqInt P Q (m + n + 1) =
      lucasSeqInt P Q (m + 1) * lucasSeqInt P Q (n + 1) -
        Q * lucasSeqInt P Q m * lucasSeqInt P Q n := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show 1 + n + 1 = n + 2 by omega, lucasSeqInt_add_two, lucasSeqInt_two, lucasSeqInt_one]
    ring
  | more k ih0 ih1 =>
    have hl : lucasSeqInt P Q (k + 2 + n + 1) =
        P * lucasSeqInt P Q (k + 1 + n + 1) - Q * lucasSeqInt P Q (k + n + 1) := by
      rw [show k + 2 + n + 1 = (k + n + 1) + 2 by omega, lucasSeqInt_add_two,
        show k + n + 1 + 1 = k + 1 + n + 1 by omega]
    have hr : lucasSeqInt P Q (k + 2 + 1) =
        P * lucasSeqInt P Q (k + 2) - Q * lucasSeqInt P Q (k + 1) := rfl
    have hr2 : lucasSeqInt P Q (k + 2) =
        P * lucasSeqInt P Q (k + 1) - Q * lucasSeqInt P Q k := rfl
    rw [hl, hr, ih1, ih0, show k + 1 + 1 = k + 2 from rfl, hr2]
    ring

/-- Index divisibility: if $m \mid n$ in $\mathbb{N}$, then $L_m(P, Q) \mid L_n(P, Q)$ in
$\mathbb{Z}$. -/
theorem lucasSeqInt_dvd_of_dvd (P Q : ℤ) {m n : ℕ} (h : m ∣ n) :
    lucasSeqInt P Q m ∣ lucasSeqInt P Q n := by
  rcases h with ⟨q, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (d + 1) * (q + 1) = (d + 1) * q + d + 1 by ring,
        lucasSeqInt_add_one P Q ((d + 1) * q) d]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ih Q) _)

/-- Bridge characterization: $(P, Q)$ is $\Delta$-regular if and only if there exist complex
characteristic roots $(\gamma, \delta) \in \mathbb{C}^2$ forming an `IsLucasPair γ δ P Q`. -/
theorem isDeltaRegular_iff_exists_isLucasPair {P Q : ℤ} :
    IsDeltaRegular P Q ↔ ∃ γ δ : ℂ, IsLucasPair γ δ P Q := by
  refine ⟨fun ⟨⟨⟨hP, hQ, hL⟩, hcop⟩, hdisc⟩ ↦ ?_, fun ⟨γ, δ, hLP⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((P ^ 2 - 4 * Q : ℤ) : ℂ)
    let γ : ℂ := ((P : ℂ) + s) / 2
    let δ : ℂ := ((P : ℂ) - s) / 2
    have hadd : γ + δ = (P : ℂ) := by dsimp [γ, δ]; ring
    have hmul : γ * δ = (Q : ℂ) := by
      dsimp [γ, δ]
      have hs' : s * s = (P : ℂ) ^ 2 - 4 * (Q : ℂ) := by simpa using hs.symm
      linear_combination -hs' / 4
    have hsub : γ - δ = s := by dsimp [γ, δ]; ring
    have hs_ne : s ≠ 0 := fun hs0 ↦
      (Int.cast_ne_zero (α := ℂ)).mpr hdisc (by rw [hs, hs0, mul_zero])
    have hQ_ne : (Q : ℂ) ≠ 0 := (Int.cast_ne_zero (α := ℂ)).mpr hQ
    have hδ_ne : δ ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hQ_ne)
    refine ⟨γ, δ, hadd, hmul, hP, hQ, hcop, fun k hk hpow ↦ ?_⟩
    have hgk : γ ^ k = δ ^ k := by rwa [div_pow, div_eq_iff (pow_ne_zero k hδ_ne), one_mul] at hpow
    have hbin := sub_mul_cast_lucasSeqInt hadd hmul k
    rw [hsub, hgk, sub_self] at hbin
    exact hL k hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp hbin).resolve_left hs_ne))
  · refine ⟨⟨⟨hLP.P_ne_zero, hLP.Q_ne_zero, fun n hn ↦ hLP.lucasSeqInt_ne_zero γ δ hn⟩,
      hLP.coprime⟩, fun hdisc0 ↦ ?_⟩
    have hsq : (γ - δ) ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : ℂ) := by
      push_cast; linear_combination (γ + δ + (P : ℂ)) * hLP.add_eq - 4 * hLP.mul_eq
    rw [hdisc0, Int.cast_zero] at hsq
    exact hLP.gamma_ne_delta P Q (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Non-torsion criterion: whenever $P \ne 0$, $\mathrm{IsCoprime}\, P\, Q$, and $|Q| > 1$, the
Lucas parameter pair $(P, Q)$ is $\Delta$-regular. -/
theorem isDeltaRegular_of_one_lt_natAbs_Q {P Q : ℤ} (hP : P ≠ 0) (hcop : IsCoprime P Q)
    (hQ : 1 < Q.natAbs) : IsDeltaRegular P Q := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((P ^ 2 - 4 * Q : ℤ) : ℂ)
  let γ : ℂ := ((P : ℂ) + s) / 2
  let δ : ℂ := ((P : ℂ) - s) / 2
  have hadd : γ + δ = (P : ℂ) := by dsimp [γ, δ]; ring
  have hmul : γ * δ = (Q : ℂ) := by
    dsimp [γ, δ]
    have hs' : s * s = (P : ℂ) ^ 2 - 4 * (Q : ℂ) := by simpa using hs.symm
    linear_combination -hs' / 4
  exact isDeltaRegular_iff_exists_isLucasPair.mpr
    ⟨γ, δ, isLucasPair_of_one_lt_natAbs_Q hadd hmul hP hcop hQ⟩

private lemma isCoprime_lucasSeqInt_Q_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) :
    ∀ m : ℕ, 1 ≤ m → IsCoprime (lucasSeqInt P Q m) Q := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => rw [show 0 + 1 = 1 from rfl, lucasSeqInt_one]; exact isCoprime_one_left
  | succ k ih =>
    rcases k with _ | k
    · simpa [lucasSeqInt_two] using hcop
    · rw [show k + 1 + 1 + 1 = (k + 1) + 2 from rfl, lucasSeqInt_add_two, sub_eq_add_neg,
        show -(Q * lucasSeqInt P Q (k + 1)) = (-lucasSeqInt P Q (k + 1)) * Q by ring]
      exact (hcop.mul_left (ih (Nat.succ_pos _))).add_mul_right_left (-lucasSeqInt P Q (k + 1))

private lemma isCoprime_lucasSeqInt_succ_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) :
    ∀ m : ℕ, IsCoprime (lucasSeqInt P Q (m + 1)) (lucasSeqInt P Q m)
  | 0 => by rw [lucasSeqInt_one]; exact isCoprime_one_left
  | m + 1 => by
    have ih := isCoprime_lucasSeqInt_succ_of_isCoprime hcop m
    have hcopQ := isCoprime_lucasSeqInt_Q_of_isCoprime hcop (m + 1) (Nat.succ_pos _)
    have hmul : IsCoprime (-Q * lucasSeqInt P Q m) (lucasSeqInt P Q (m + 1)) :=
      ((hcopQ.neg_right).mul_right ih).symm
    rw [show lucasSeqInt P Q (m + 2) =
      -Q * lucasSeqInt P Q m + lucasSeqInt P Q (m + 1) * P by rw [lucasSeqInt_add_two]; ring]
    exact hmul.add_mul_left_left P

private lemma gcd_lucasSeqInt_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) (m n : ℕ) :
    Int.gcd (lucasSeqInt P Q m) (lucasSeqInt P Q n) =
      (lucasSeqInt P Q (Nat.gcd m n)).natAbs := by
  suffices hmain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      Int.gcd (lucasSeqInt P Q a) (lucasSeqInt P Q b) =
        (lucasSeqInt P Q (Nat.gcd a b)).natAbs from
    hmain (m + n) m n rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    have step : ∀ x y : ℕ, x + y = s → y < x →
        Int.gcd (lucasSeqInt P Q x) (lucasSeqInt P Q y) =
          (lucasSeqInt P Q (Nat.gcd x y)).natAbs := by
      intro x y hxy hlt
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp [Int.gcd_def]
      · set r : ℕ := x - y
        have hlin : lucasSeqInt P Q x =
            lucasSeqInt P Q (r + 1) * lucasSeqInt P Q y +
              (-Q * lucasSeqInt P Q (y - 1)) * lucasSeqInt P Q r := by
          rw [show x = (y - 1) + r + 1 by omega, lucasSeqInt_add_one P Q (y - 1) r,
            show y - 1 + 1 = y by omega]; ring
        have hcop_step : IsCoprime (lucasSeqInt P Q y) (-Q * lucasSeqInt P Q (y - 1)) := by
          have h2 : IsCoprime (lucasSeqInt P Q y) (lucasSeqInt P Q (y - 1)) := by
            simpa [show y - 1 + 1 = y by omega] using
              isCoprime_lucasSeqInt_succ_of_isCoprime hcop (y - 1)
          exact (isCoprime_lucasSeqInt_Q_of_isCoprime hcop y hy).neg_right.mul_right h2
        have hgcd_int :
            Int.gcd (lucasSeqInt P Q x) (lucasSeqInt P Q y) =
              Int.gcd (lucasSeqInt P Q r) (lucasSeqInt P Q y) := by
          refine Nat.dvd_antisymm (Int.ofNat_dvd.mp ?_) (Int.ofNat_dvd.mp ?_)
          · have hsub : (Int.gcd (lucasSeqInt P Q x) (lucasSeqInt P Q y) : ℤ) ∣
                (-Q * lucasSeqInt P Q (y - 1)) * lucasSeqInt P Q r := by
              rw [show (-Q * lucasSeqInt P Q (y - 1)) * lucasSeqInt P Q r =
                lucasSeqInt P Q x - lucasSeqInt P Q (r + 1) * lucasSeqInt P Q y by linarith]
              exact dvd_sub (Int.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
            obtain ⟨q, hq⟩ := Int.gcd_dvd_right (lucasSeqInt P Q x) (lucasSeqInt P Q y)
            have hcop_g : IsCoprime (Int.gcd (lucasSeqInt P Q x) (lucasSeqInt P Q y) : ℤ)
                (-Q * lucasSeqInt P Q (y - 1)) :=
              (hq ▸ hcop_step).of_mul_left_left
            exact Int.dvd_coe_gcd (hcop_g.dvd_of_dvd_mul_left hsub) (Int.gcd_dvd_right _ _)
          · refine Int.dvd_coe_gcd ?_ (Int.gcd_dvd_right _ _)
            rw [hlin]
            exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        have hgcd_idx : Nat.gcd x y = Nat.gcd r y := by
          rw [show x = y * 1 + r by omega, Nat.gcd_mul_left_add_left]
        rw [hgcd_int, ih (r + y) (by omega) r y rfl, hgcd_idx]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [Int.gcd_comm, Nat.gcd_comm]; exact step b a (by omega) hlt
    · simp
    · exact step a b hab hgt

/-- Strong divisibility for any regular integer Lucas sequence:
$\gcd(L_m(P, Q), L_n(P, Q)) = |L_{\gcd(m, n)}(P, Q)|$ for all $m, n \in \mathbb{N}$. -/
theorem IsRegular.gcd_lucasSeqInt {P Q : ℤ} (hU : IsRegular P Q) (m n : ℕ) :
    Int.gcd (lucasSeqInt P Q m) (lucasSeqInt P Q n) =
      (lucasSeqInt P Q (Nat.gcd m n)).natAbs :=
  gcd_lucasSeqInt_of_isCoprime hU.2 m n

/-- Rank characterization of primitive prime divisors for a $\Delta$-regular Lucas sequence at
index $n \ge 1$: $\ell$ is a primitive prime divisor of $L_n(P, Q)$ if and only if $\ell$ is prime,
$\ell \nmid P^2 - 4 Q$, and $m_\ell(P, Q) = n$. -/
theorem IsDeltaRegular.isLucasPrimitiveDivisor_iff_lucasRank {P Q : ℤ}
    (hU : IsDeltaRegular P Q) {n ℓ : ℕ} (hn : 1 ≤ n) :
    IsLucasPrimitiveDivisor P Q n ℓ ↔
      ℓ.Prime ∧ ¬ (ℓ : ℤ) ∣ (P ^ 2 - 4 * Q) ∧ lucasRank P Q ℓ = n := by
  obtain ⟨γ, δ, hLP⟩ := isDeltaRegular_iff_exists_isLucasPair.mp hU
  refine ⟨fun hprim ↦ ⟨hprim.1, hprim.2.2.1, hLP.lucasRank_eq_of_isLucasPrimitiveDivisor γ δ hn
    hprim⟩, fun ⟨hℓ, hdisc, hrank⟩ ↦ ?_⟩
  have hℓQ : ¬ (ℓ : ℤ) ∣ Q := fun hQ ↦ by
    rw [lucasRank_eq_zero_of_dvd_Q hℓ hQ] at hrank; omega
  have hdvd_iff := hLP.dvd_lucasSeqInt_iff γ δ hℓ hℓQ
  refine ⟨hℓ, (hdvd_iff n).mpr (hrank ▸ dvd_rfl), hdisc, fun k hk hlt hkdvd ↦ ?_⟩
  have hle := Nat.le_of_dvd hk ((hdvd_iff k).mp hkdvd)
  omega

/-- Rank characterization of $n$-defectiveness ($n \ge 1$) for a $\Delta$-regular Lucas sequence:
$(P, Q)$ is $n$-defective if and only if $m_p(P, Q) \ne n$ for every prime $p \nmid P^2 - 4 Q$. -/
theorem IsDeltaRegular.isDefective_iff_forall_prime_rank {P Q : ℤ}
    (hU : IsDeltaRegular P Q) {n : ℕ} (hn : 1 ≤ n) :
    IsDefective P Q n ↔
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (P ^ 2 - 4 * Q) → lucasRank P Q p ≠ n := by
  rw [isDefective_iff]
  simp only [hU.isLucasPrimitiveDivisor_iff_lucasRank hn]
  push Not; rfl

/-- The Fibonacci parameter pair $(P, Q) = (1, -1)$ is $\Delta$-regular. -/
theorem isDeltaRegular_fib : IsDeltaRegular 1 (-1) :=
  isDeltaRegular_iff_exists_isLucasPair.mpr ⟨fibLehmerZeta, fibLehmerEta, inferInstance⟩

/-- The Pell parameter pair $(P, Q) = (2, -1)$ is $\Delta$-regular. -/
theorem isDeltaRegular_pell : IsDeltaRegular 2 (-1) :=
  isDeltaRegular_iff_exists_isLucasPair.mpr ⟨_, _, isLucasPair_pell⟩

/-- The parameter pair $(P, Q) = (1, 1)$ is degenerate since $L_3(1, 1) = 0$. -/
theorem not_isNonDegenerate_one_one : ¬ IsNonDegenerate 1 1 := fun ⟨_, _, hL⟩ ↦
  hL 3 (by decide) (by rw [lucasSeqInt_three]; norm_num)

end LucasSequence
