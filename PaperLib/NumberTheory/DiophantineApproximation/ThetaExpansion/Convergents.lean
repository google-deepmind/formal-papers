module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic

/-!
# $\theta$-Continuants, M\"obius Cylinder Maps, and Sensitivity Estimates

This module develops the algebraic and analytic theory of $\theta$-continuants $P_n(\theta; a)$ and
$Q_n(\theta; a)$ for 1-based digit sequences $a : \mathbb{N} \to \mathbb{N}$ ($a_1, a_2, \dots$),
the associated M\"obius cylinder maps $\psi_n(\theta; a; y)$, the continuant determinant identity,
positivity and monotonicity properties, exponential lower bounds, and two-sided multiplicative
sensitivity bounds under digit deletion via $2 \times 2$ continuant matrices.

## Main declarations

* `ThetaExpansion.convNum`, `ThetaExpansion.convNumPrev`, `ThetaExpansion.convDen`,
  `ThetaExpansion.convDenPrev`: numerator and denominator continuants $P_n, P_{n-1}, Q_n, Q_{n-1}$
  for $\theta \in \mathbb{R}$ and 1-based digit sequences $a : \mathbb{N} \to \mathbb{N}$, with
  unfolding equations and prefix congruence lemmas (`convNum_congr`, `convNumPrev_congr`,
  `convDen_congr`, `convDenPrev_congr`).
* `ThetaExpansion.convNum_mul_convDenPrev_sub`: the continuant determinant identity
  $P_n Q_{n-1} - P_{n-1} Q_n = (-1)^{n+1}$.
* `ThetaExpansion.convDen_pos`, `ThetaExpansion.convDenPrev_nonneg`,
  `ThetaExpansion.convNum_nonneg`, `ThetaExpansion.convNumPrev_nonneg`,
  `ThetaExpansion.convDenPrev_le_mul_convDen`, `ThetaExpansion.convDen_le_mul_convDenPrev`,
  `ThetaExpansion.convDen_le_mul_convDenPrev_of_sq`: positivity, nonnegativity, and adjacent
  continuant ratio bounds.
* `ThetaExpansion.mobiusEval`: the M\"obius cylinder map
  $\psi_n(\theta; a; y) = (P_n + y P_{n-1}) / (Q_n + y Q_{n-1})$, together with
  `ThetaExpansion.mobiusEval_succ`, `ThetaExpansion.abs_mobiusEval_sub`,
  `ThetaExpansion.mobiusEval_strictMono_of_even`,
  `ThetaExpansion.mobiusEval_strictAnti_of_odd`.
* `ThetaExpansion.omitIndex`, `ThetaExpansion.stepMat`, `ThetaExpansion.wordMat`: digit deletion
  and $2 \times 2$ continuant matrix products.
* `ThetaExpansion.exponential_growth`, `ThetaExpansion.convDen_omit_bounds`: exponential lower
  bound $Q_n \ge (m + 1)^{(n-1)/2}$ and two-sided sensitivity bounds on
  $Q_n / Q_{n-1}^{\mathrm{omit}\,k}$.

## References

* Andreas Rusu, Gabriela Ileana Sebe, *Hausdorff Dimension of Growth Rate Level Sets in
  $θ$-expansions*, arXiv:2604.00587 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ThetaExpansion

/-! ### Continuant Definitions and Basic Recurrences -/

/-- Numerator continuant $P_n(\theta; a)$ for $\theta \in \mathbb{R}$ and a 1-based digit sequence
$a : \mathbb{N} \to \mathbb{N}$, satisfying $P_0 = 0$, $P_1 = 1$, and
$P_{n+2} = a_{n+2}\theta P_{n+1} + P_n$. -/
def convNum (θ : ℝ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (a (n + 2) : ℝ) * θ * convNum θ a (n + 1) + convNum θ a n

/-- Shifted numerator continuant $P_{n-1}(\theta; a)$ for $n \ge 0$, with $P_{-1} = 1$. -/
def convNumPrev (θ : ℝ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => convNum θ a n

/-- Denominator continuant $Q_n(\theta; a)$ for $\theta \in \mathbb{R}$ and a 1-based digit sequence
$a : \mathbb{N} \to \mathbb{N}$, satisfying $Q_0 = 1$, $Q_1 = a_1\theta$, and
$Q_{n+2} = a_{n+2}\theta Q_{n+1} + Q_n$. -/
def convDen (θ : ℝ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => (a 1 : ℝ) * θ
  | n + 2 => (a (n + 2) : ℝ) * θ * convDen θ a (n + 1) + convDen θ a n

/-- Shifted denominator continuant $Q_{n-1}(\theta; a)$ for $n \ge 0$, with $Q_{-1} = 0$. -/
def convDenPrev (θ : ℝ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => convDen θ a n

@[simp]
theorem convNum_zero (θ : ℝ) (a : ℕ → ℕ) : convNum θ a 0 = 0 := rfl

@[simp]
theorem convNum_one (θ : ℝ) (a : ℕ → ℕ) : convNum θ a 1 = 1 := rfl

@[simp]
theorem convNumPrev_zero (θ : ℝ) (a : ℕ → ℕ) : convNumPrev θ a 0 = 1 := rfl

@[simp]
theorem convNumPrev_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convNumPrev θ a (n + 1) = convNum θ a n := rfl

@[simp]
theorem convNum_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convNum θ a (n + 1) = (a (n + 1) : ℝ) * θ * convNum θ a n + convNumPrev θ a n := by
  cases n
  · simp [convNum]
  · rfl

@[simp]
theorem convDen_zero (θ : ℝ) (a : ℕ → ℕ) : convDen θ a 0 = 1 := rfl

@[simp]
theorem convDen_one (θ : ℝ) (a : ℕ → ℕ) : convDen θ a 1 = (a 1 : ℝ) * θ := rfl

@[simp]
theorem convDenPrev_zero (θ : ℝ) (a : ℕ → ℕ) : convDenPrev θ a 0 = 0 := rfl

@[simp]
theorem convDenPrev_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convDenPrev θ a (n + 1) = convDen θ a n := rfl

@[simp]
theorem convDen_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convDen θ a (n + 1) = (a (n + 1) : ℝ) * θ * convDen θ a n + convDenPrev θ a n := by
  cases n
  · simp [convDen]
  · rfl

private lemma convNum_rec_pair (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    (@Nat.rec (fun _ ↦ ℝ × ℝ) (0, 1)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) n).1 =
      convNum θ a n ∧
    (@Nat.rec (fun _ ↦ ℝ × ℝ) (0, 1)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) n).2 =
      convNum θ a (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change (a (k + 2) : ℝ) * θ *
        (@Nat.rec (fun _ ↦ ℝ × ℝ) (0, 1)
          (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) k).2 +
      (@Nat.rec (fun _ ↦ ℝ × ℝ) (0, 1)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) k).1 =
      convNum θ a (k + 2)
    rw [ih.1, ih.2]
    rfl

private lemma convDen_rec_pair (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    (@Nat.rec (fun _ ↦ ℝ × ℝ) (1, (a 1 : ℝ) * θ)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) n).1 =
      convDen θ a n ∧
    (@Nat.rec (fun _ ↦ ℝ × ℝ) (1, (a 1 : ℝ) * θ)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) n).2 =
      convDen θ a (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change (a (k + 2) : ℝ) * θ *
        (@Nat.rec (fun _ ↦ ℝ × ℝ) (1, (a 1 : ℝ) * θ)
          (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) k).2 +
      (@Nat.rec (fun _ ↦ ℝ × ℝ) (1, (a 1 : ℝ) * θ)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) k).1 =
      convDen θ a (k + 2)
    rw [ih.1, ih.2]
    rfl

/-- Definitional recursor characterization of `convNum`. -/
theorem convNum_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convNum θ a n =
      (@Nat.rec (fun _ ↦ ℝ × ℝ) (0, 1)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) n).1 :=
  (convNum_rec_pair θ a n).1.symm

/-- Definitional cases characterization of `convNumPrev`. -/
theorem convNumPrev_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convNumPrev θ a n = @Nat.casesOn (fun _ ↦ ℝ) n 1 (convNum θ a) := by
  cases n <;> rfl

/-- Definitional recursor characterization of `convDen`. -/
theorem convDen_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convDen θ a n =
      (@Nat.rec (fun _ ↦ ℝ × ℝ) (1, (a 1 : ℝ) * θ)
        (fun k p ↦ (p.2, (a (k + 2) : ℝ) * θ * p.2 + p.1)) n).1 :=
  (convDen_rec_pair θ a n).1.symm

/-- Definitional cases characterization of `convDenPrev`. -/
theorem convDenPrev_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convDenPrev θ a n = @Nat.casesOn (fun _ ↦ ℝ) n 0 (convDen θ a) := by
  cases n <;> rfl

private lemma convNum_pair_congr (θ : ℝ) {a b : ℕ → ℕ} :
    ∀ n : ℕ, (∀ i, 1 ≤ i → i ≤ n → a i = b i) →
      convNum θ a n = convNum θ b n ∧ convNumPrev θ a n = convNumPrev θ b n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, h => by
    obtain ⟨ih_num, ih_prev⟩ :=
      convNum_pair_congr θ n (fun i hi1 hin ↦ h i hi1 (Nat.le_succ_of_le hin))
    have ha : a (n + 1) = b (n + 1) := h (n + 1) (Nat.succ_pos n) le_rfl
    refine ⟨?_, ih_num⟩
    simp only [convNum_succ, ih_num, ih_prev, ha]

private lemma convDen_pair_congr (θ : ℝ) {a b : ℕ → ℕ} :
    ∀ n : ℕ, (∀ i, 1 ≤ i → i ≤ n → a i = b i) →
      convDen θ a n = convDen θ b n ∧ convDenPrev θ a n = convDenPrev θ b n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, h => by
    obtain ⟨ih_den, ih_prev⟩ :=
      convDen_pair_congr θ n (fun i hi1 hin ↦ h i hi1 (Nat.le_succ_of_le hin))
    have ha : a (n + 1) = b (n + 1) := h (n + 1) (Nat.succ_pos n) le_rfl
    refine ⟨?_, ih_den⟩
    simp only [convDen_succ, ih_den, ih_prev, ha]

/-- Congruence of `convNum θ a n` under agreement of digits on $\{1, \dots, n\}$. -/
theorem convNum_congr (θ : ℝ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    convNum θ a n = convNum θ b n :=
  (convNum_pair_congr θ n h).1

/-- Congruence of `convNumPrev θ a n` under agreement of digits on $\{1, \dots, n\}$. -/
theorem convNumPrev_congr (θ : ℝ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    convNumPrev θ a n = convNumPrev θ b n :=
  (convNum_pair_congr θ n h).2

/-- Congruence of `convDen θ a n` under agreement of digits on $\{1, \dots, n\}$. -/
theorem convDen_congr (θ : ℝ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    convDen θ a n = convDen θ b n :=
  (convDen_pair_congr θ n h).1

/-- Congruence of `convDenPrev θ a n` under agreement of digits on $\{1, \dots, n\}$. -/
theorem convDenPrev_congr (θ : ℝ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    convDenPrev θ a n = convDenPrev θ b n :=
  (convDen_pair_congr θ n h).2

/-! ### Determinant Identity, Positivity, and Continuant Ratio Bounds -/

/-- Determinant identity for $\theta$-continuants: $P_n Q_{n-1} - P_{n-1} Q_n = (-1)^{n+1}$. -/
theorem convNum_mul_convDenPrev_sub (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    convNum θ a n * convDenPrev θ a n - convNumPrev θ a n * convDen θ a n =
      (-1 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [convNum_succ, convDenPrev_succ, convNumPrev_succ, convDen_succ]
    calc
      ((a (n + 1) : ℝ) * θ * convNum θ a n + convNumPrev θ a n) * convDen θ a n -
          convNum θ a n * ((a (n + 1) : ℝ) * θ * convDen θ a n + convDenPrev θ a n)
        = -(convNum θ a n * convDenPrev θ a n - convNumPrev θ a n * convDen θ a n) := by ring
      _ = -((-1 : ℝ) ^ (n + 1)) := by rw [ih]
      _ = (-1 : ℝ) ^ (n + 1 + 1) := by ring

private lemma convDen_nonneg_pair {θ : ℝ} (hθ0 : 0 < θ) (a : ℕ → ℕ) :
    ∀ n : ℕ, 0 ≤ convDen θ a n ∧ 0 ≤ convDenPrev θ a n
  | 0 => ⟨zero_le_one, le_rfl⟩
  | n + 1 => by
    obtain ⟨hq_nn, hqp_nn⟩ := convDen_nonneg_pair hθ0 a n
    refine ⟨?_, hq_nn⟩
    simp only [convDen_succ]
    have ha_nn : (0 : ℝ) ≤ (a (n + 1) : ℝ) := Nat.cast_nonneg _
    have hθ_nn : 0 ≤ θ := hθ0.le
    positivity

private lemma convDen_pos_pair {θ : ℝ} (hθ0 : 0 < θ) (a : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) →
      0 < convDen θ a n ∧ 0 ≤ convDenPrev θ a n
  | 0, _ => ⟨zero_lt_one, le_rfl⟩
  | n + 1, ha => by
    obtain ⟨hq_pos, hqp_nn⟩ :=
      convDen_pos_pair hθ0 a n (fun i hi1 hin ↦ ha i hi1 (Nat.le_succ_of_le hin))
    have ha1 : 1 ≤ a (n + 1) := ha (n + 1) (Nat.succ_pos n) le_rfl
    have ha_pos : (0 : ℝ) < (a (n + 1) : ℝ) := Nat.cast_pos.mpr ha1
    refine ⟨?_, hq_pos.le⟩
    simp only [convDen_succ]
    positivity

/-- Positivity of denominator continuants $Q_n(\theta; a) > 0$ when $\theta > 0$ and all digits
$a_1, \dots, a_n$ are at least $1$. -/
theorem convDen_pos {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) : 0 < convDen θ a n :=
  (convDen_pos_pair hθ0 a n ha).1

/-- Nonnegativity of shifted denominator continuants $Q_{n-1}(\theta; a) \ge 0$ when $\theta > 0$
and $a_1, \dots, a_n \ge 1$. -/
theorem convDenPrev_nonneg {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) : 0 ≤ convDenPrev θ a n :=
  (convDen_pos_pair hθ0 a n ha).2

private lemma convNum_nonneg_pair {θ : ℝ} (hθ0 : 0 < θ) (a : ℕ → ℕ) :
    ∀ n : ℕ, 0 ≤ convNum θ a n ∧ 0 ≤ convNumPrev θ a n
  | 0 => ⟨le_rfl, zero_le_one⟩
  | n + 1 => by
    obtain ⟨hp_nn, hpp_nn⟩ := convNum_nonneg_pair hθ0 a n
    refine ⟨?_, hp_nn⟩
    simp only [convNum_succ]
    have ha_nn : (0 : ℝ) ≤ (a (n + 1) : ℝ) := Nat.cast_nonneg _
    have hθ_nn : 0 ≤ θ := hθ0.le
    positivity

/-- Nonnegativity of numerator continuants $P_n(\theta; a) \ge 0$ for $\theta > 0$. -/
theorem convNum_nonneg {θ : ℝ} (hθ0 : 0 < θ) (n : ℕ) (a : ℕ → ℕ) :
    0 ≤ convNum θ a n :=
  (convNum_nonneg_pair hθ0 a n).1

/-- Nonnegativity of shifted numerator continuants $P_{n-1}(\theta; a) \ge 0$ for $\theta > 0$. -/
theorem convNumPrev_nonneg {θ : ℝ} (hθ0 : 0 < θ) (n : ℕ) (a : ℕ → ℕ) :
    0 ≤ convNumPrev θ a n :=
  (convNum_nonneg_pair hθ0 a n).2

private lemma convDenPrev_le_mul_convDen_of_one_le_mul_sq {θ : ℝ} (hθ0 : 0 < θ) (a : ℕ → ℕ) :
    ∀ n : ℕ, (n ≠ 0 → 1 ≤ (a n : ℝ) * θ ^ 2) → convDenPrev θ a n ≤ θ * convDen θ a n
  | 0, _ => by
    simp only [convDenPrev_zero, convDen_zero, mul_one]
    exact hθ0.le
  | k + 1, hk => by
    simp only [convDenPrev_succ, convDen_succ]
    have hsq : 1 ≤ (a (k + 1) : ℝ) * θ ^ 2 := hk (Nat.succ_ne_zero k)
    obtain ⟨hq_nn, hqp_nn⟩ := convDen_nonneg_pair hθ0 a k
    calc
      convDen θ a k = 1 * convDen θ a k := (one_mul _).symm
      _ ≤ ((a (k + 1) : ℝ) * θ ^ 2) * convDen θ a k := by gcongr
      _ ≤ ((a (k + 1) : ℝ) * θ ^ 2) * convDen θ a k + θ * convDenPrev θ a k := by
        have hθ_nn : 0 ≤ θ := hθ0.le
        linarith [mul_nonneg hθ_nn hqp_nn]
      _ = θ * ((a (k + 1) : ℝ) * θ * convDen θ a k + convDenPrev θ a k) := by ring

/-- Adjacent denominator continuant bound $Q_{n-1}(\theta; a) \le \theta Q_n(\theta; a)$ when
$\theta > 0$, $\theta^2 = 1/m$ with $m > 0$, and $a_1, \dots, a_n \ge m$. -/
theorem convDenPrev_le_mul_convDen {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    convDenPrev θ a n ≤ θ * convDen θ a n := by
  refine convDenPrev_le_mul_convDen_of_one_le_mul_sq hθ0 a n (fun hn ↦ ?_)
  have hmn : (m : ℝ) ≤ (a n : ℝ) := Nat.cast_le.mpr (ha n (Nat.pos_of_ne_zero hn) le_rfl)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hθ2_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
  calc
    (1 : ℝ) = (m : ℝ) * (1 / (m : ℝ)) := (mul_one_div_cancel hm_ne).symm
    _ = (m : ℝ) * θ ^ 2 := by rw [hθm]
    _ ≤ (a n : ℝ) * θ ^ 2 := by gcongr

/-- General upper ratio bound $Q_n(\theta; a) \le (M + 1)\theta Q_{n-1}(\theta; a)$ for $n \ge 1$
when $\theta > 0$, $a_i \theta^2 \ge 1$ for $1 \le i < n$, and $a_i \le M$ for $1 \le i \le n$. -/
theorem convDen_le_mul_convDenPrev_of_sq {θ : ℝ} (hθ0 : 0 < θ) {M : ℕ}
    {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha_low : ∀ i, 1 ≤ i → i < n → 1 ≤ (a i : ℝ) * θ ^ 2)
    (haM : ∀ i, 1 ≤ i → i ≤ n → a i ≤ M) :
    convDen θ a n ≤ ((M : ℝ) + 1) * θ * convDen θ a (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel, convDen_succ]
  have hprev : convDenPrev θ a k ≤ θ * convDen θ a k :=
    convDenPrev_le_mul_convDen_of_one_le_mul_sq hθ0 a k
      (fun hk ↦ ha_low k (Nat.pos_of_ne_zero hk) (Nat.lt_succ_self k))
  have haM_k : (a (k + 1) : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (haM (k + 1) (Nat.succ_pos k) le_rfl)
  obtain ⟨hq_nn, _⟩ := convDen_nonneg_pair hθ0 a k
  have hθ_nn : 0 ≤ θ := hθ0.le
  calc
    (a (k + 1) : ℝ) * θ * convDen θ a k + convDenPrev θ a k
      ≤ (M : ℝ) * θ * convDen θ a k + θ * convDen θ a k := by gcongr
    _ = ((M : ℝ) + 1) * θ * convDen θ a k := by ring

/-- Upper ratio bound $Q_n(\theta; a) \le (M + 1)\theta Q_{n-1}(\theta; a)$ for $n \ge 1$ when
$\theta > 0$, $\theta^2 = 1/m$ with $m > 0$, and $m \le a_i \le M$ for $1 \le i \le n$. -/
theorem convDen_le_mul_convDenPrev {θ : ℝ} (hθ0 : 0 < θ) {m M : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ham : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (haM : ∀ i, 1 ≤ i → i ≤ n → a i ≤ M) :
    convDen θ a n ≤ ((M : ℝ) + 1) * θ * convDen θ a (n - 1) := by
  refine convDen_le_mul_convDenPrev_of_sq hθ0 hn (fun i hi1 hin ↦ ?_) haM
  have hmi : (m : ℝ) ≤ (a i : ℝ) := Nat.cast_le.mpr (ham i hi1 hin.le)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hθ2_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
  calc
    (1 : ℝ) = (m : ℝ) * (1 / (m : ℝ)) := (mul_one_div_cancel hm_ne).symm
    _ = (m : ℝ) * θ ^ 2 := by rw [hθm]
    _ ≤ (a i : ℝ) * θ ^ 2 := by gcongr

/-! ### M\"obius Cylinder Maps -/

/-- M\"obius cylinder map $\psi_n(\theta; a; y) = (P_n + y P_{n-1}) / (Q_n + y Q_{n-1})$. -/
noncomputable def mobiusEval (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) (y : ℝ) : ℝ :=
  (convNum θ a n + y * convNumPrev θ a n) / (convDen θ a n + y * convDenPrev θ a n)

/-- Definitional unfolding of `mobiusEval`. -/
theorem mobiusEval_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) (y : ℝ) :
    mobiusEval θ a n y =
      (convNum θ a n + y * convNumPrev θ a n) / (convDen θ a n + y * convDenPrev θ a n) :=
  rfl

@[simp]
theorem mobiusEval_zero (θ : ℝ) (a : ℕ → ℕ) (y : ℝ) : mobiusEval θ a 0 y = y := by
  simp [mobiusEval]

/-- One-step shift identity for M\"obius cylinder maps:
$\psi_{n+1}(\theta; a; y) = \psi_n(\theta; a; (a_{n+1}\theta + y)^{-1})$ when
$a_{n+1}\theta + y > 0$. -/
theorem mobiusEval_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) {y : ℝ}
    (hy : 0 < (a (n + 1) : ℝ) * θ + y) :
    mobiusEval θ a (n + 1) y = mobiusEval θ a n (1 / ((a (n + 1) : ℝ) * θ + y)) := by
  set t : ℝ := (a (n + 1) : ℝ) * θ + y
  have ht : t ≠ 0 := hy.ne'
  simp only [mobiusEval_def, convNum_succ, convNumPrev_succ, convDen_succ, convDenPrev_succ]
  have hnum : (a (n + 1) : ℝ) * θ * convNum θ a n + convNumPrev θ a n + y * convNum θ a n =
      t * (convNum θ a n + 1 / t * convNumPrev θ a n) := by
    calc
      (a (n + 1) : ℝ) * θ * convNum θ a n + convNumPrev θ a n + y * convNum θ a n
        = t * convNum θ a n + 1 * convNumPrev θ a n := by
          simp only [t]
          ring
      _ = t * convNum θ a n + t * (1 / t) * convNumPrev θ a n := by
          rw [mul_one_div_cancel ht]
      _ = t * (convNum θ a n + 1 / t * convNumPrev θ a n) := by ring
  have hden : (a (n + 1) : ℝ) * θ * convDen θ a n + convDenPrev θ a n + y * convDen θ a n =
      t * (convDen θ a n + 1 / t * convDenPrev θ a n) := by
    calc
      (a (n + 1) : ℝ) * θ * convDen θ a n + convDenPrev θ a n + y * convDen θ a n
        = t * convDen θ a n + 1 * convDenPrev θ a n := by
          simp only [t]
          ring
      _ = t * convDen θ a n + t * (1 / t) * convDenPrev θ a n := by
          rw [mul_one_div_cancel ht]
      _ = t * (convDen θ a n + 1 / t * convDenPrev θ a n) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ ht]

/-- Congruence of `mobiusEval θ a n y` under agreement of digits on $\{1, \dots, n\}$. -/
theorem mobiusEval_congr (θ : ℝ) {a b : ℕ → ℕ} {n : ℕ} (y : ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    mobiusEval θ a n y = mobiusEval θ b n y := by
  simp only [mobiusEval_def, convNum_congr θ h, convNumPrev_congr θ h,
    convDen_congr θ h, convDenPrev_congr θ h]

private lemma mobiusEval_sub_eq {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    mobiusEval θ a n y₁ - mobiusEval θ a n y₂ =
      (y₂ - y₁) * (-1 : ℝ) ^ (n + 1) /
        ((convDen θ a n + y₁ * convDenPrev θ a n) *
          (convDen θ a n + y₂ * convDenPrev θ a n)) := by
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha
  have hd₁ : 0 < convDen θ a n + y₁ * convDenPrev θ a n := by positivity
  have hd₂ : 0 < convDen θ a n + y₂ * convDenPrev θ a n := by positivity
  simp only [mobiusEval_def]
  rw [div_sub_div _ _ hd₁.ne' hd₂.ne']
  have hdet := convNum_mul_convDenPrev_sub θ a n
  have hnum :
      (convNum θ a n + y₁ * convNumPrev θ a n) * (convDen θ a n + y₂ * convDenPrev θ a n) -
        (convDen θ a n + y₁ * convDenPrev θ a n) * (convNum θ a n + y₂ * convNumPrev θ a n)
      = (y₂ - y₁) * (convNum θ a n * convDenPrev θ a n - convNumPrev θ a n * convDen θ a n) := by
    ring
  rw [hnum, hdet]

/-- Exact distance formula for M\"obius cylinder images of nonnegative points $y_1, y_2 \ge 0$. -/
theorem abs_mobiusEval_sub {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    |mobiusEval θ a n y₁ - mobiusEval θ a n y₂| =
      |y₁ - y₂| /
        ((convDen θ a n + y₁ * convDenPrev θ a n) *
          (convDen θ a n + y₂ * convDenPrev θ a n)) := by
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha
  have hden_pos : 0 < (convDen θ a n + y₁ * convDenPrev θ a n) *
      (convDen θ a n + y₂ * convDenPrev θ a n) := by positivity
  rw [mobiusEval_sub_eq hθ0 ha hy₁ hy₂, abs_div, abs_mul, abs_neg_one_pow, mul_one,
    abs_sub_comm y₂ y₁, abs_of_pos hden_pos]

/-- Strict monotonicity of $\psi_n(\theta; a; \cdot)$ on $[0, \infty)$ when $n$ is even. -/
theorem mobiusEval_strictMono_of_even {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (hn : Even n) (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    mobiusEval θ a n y₁ < mobiusEval θ a n y₂ := by
  have hy₂ : 0 ≤ y₂ := hy₁.trans hy.le
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha
  have hden_pos : 0 < (convDen θ a n + y₂ * convDenPrev θ a n) *
      (convDen θ a n + y₁ * convDenPrev θ a n) := by positivity
  have hpow : (-1 : ℝ) ^ (n + 1) = -1 := (hn.add_one).neg_one_pow
  have hsub : 0 < mobiusEval θ a n y₂ - mobiusEval θ a n y₁ := by
    rw [mobiusEval_sub_eq hθ0 ha hy₂ hy₁, hpow]
    have hnum_pos : 0 < (y₁ - y₂) * (-1 : ℝ) := by linarith
    exact div_pos hnum_pos hden_pos
  linarith

/-- Strict antitonicity of $\psi_n(\theta; a; \cdot)$ on $[0, \infty)$ when $n$ is odd. -/
theorem mobiusEval_strictAnti_of_odd {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (hn : Odd n) (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    mobiusEval θ a n y₂ < mobiusEval θ a n y₁ := by
  have hy₂ : 0 ≤ y₂ := hy₁.trans hy.le
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha
  have hden_pos : 0 < (convDen θ a n + y₁ * convDenPrev θ a n) *
      (convDen θ a n + y₂ * convDenPrev θ a n) := by positivity
  have hpow : (-1 : ℝ) ^ (n + 1) = 1 := (hn.add_one).neg_one_pow
  have hsub : 0 < mobiusEval θ a n y₁ - mobiusEval θ a n y₂ := by
    rw [mobiusEval_sub_eq hθ0 ha hy₁ hy₂, hpow, mul_one]
    exact div_pos (sub_pos.mpr hy) hden_pos
  linarith

/-! ### Continuant Matrices, Exponential Growth, and Sensitivity Bounds -/

/-- Sequence obtained by deleting index $k$ from $a : \mathbb{N} \to \mathbb{N}$. -/
def omitIndex (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  fun i ↦ if i < k then a i else a (i + 1)

/-- Definitional unfolding of `omitIndex`. -/
theorem omitIndex_def (a : ℕ → ℕ) (k : ℕ) :
    omitIndex a k = fun i ↦ if i < k then a i else a (i + 1) :=
  rfl

@[simp]
theorem omitIndex_lt {a : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    omitIndex a k i = a i := by
  simp [omitIndex, hi]

@[simp]
theorem omitIndex_ge {a : ℕ → ℕ} {k i : ℕ} (hi : k ≤ i) :
    omitIndex a k i = a (i + 1) := by
  simp [omitIndex, Nat.not_lt.mpr hi]

/-- Elementary $2 \times 2$ continuant step matrix
$M(d) = \begin{pmatrix} d\theta & 1 \\ 1 & 0 \end{pmatrix}$. -/
def stepMat (θ : ℝ) (d : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(d : ℝ) * θ, 1], ![1, 0]]

/-- Definitional unfolding of `stepMat`. -/
theorem stepMat_def (θ : ℝ) (d : ℕ) :
    stepMat θ d = Matrix.of ![![(d : ℝ) * θ, 1], ![1, 0]] :=
  rfl

@[simp]
theorem stepMat_apply_00 (θ : ℝ) (d : ℕ) : stepMat θ d 0 0 = (d : ℝ) * θ := rfl

@[simp]
theorem stepMat_apply_01 (θ : ℝ) (d : ℕ) : stepMat θ d 0 1 = 1 := rfl

@[simp]
theorem stepMat_apply_10 (θ : ℝ) (d : ℕ) : stepMat θ d 1 0 = 1 := rfl

@[simp]
theorem stepMat_apply_11 (θ : ℝ) (d : ℕ) : stepMat θ d 1 1 = 0 := rfl

@[simp]
theorem stepMat_transpose (θ : ℝ) (d : ℕ) :
    Matrix.transpose (stepMat θ d) = stepMat θ d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Left-to-right product $M(a_1) M(a_2) \cdots M(a_n)$ of continuant step matrices. -/
def wordMat (θ : ℝ) (a : ℕ → ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => wordMat θ a n * stepMat θ (a (n + 1))

/-- Definitional recursor characterization of `wordMat`. -/
theorem wordMat_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a n = Nat.rec 1 (fun k M ↦ M * stepMat θ (a (k + 1))) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [wordMat, ih]

@[simp]
theorem wordMat_zero (θ : ℝ) (a : ℕ → ℕ) : wordMat θ a 0 = 1 := rfl

@[simp]
theorem wordMat_succ (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a (n + 1) = wordMat θ a n * stepMat θ (a (n + 1)) := rfl

/-- Explicit continuant matrix representation
$W_n(\theta; a) = \begin{pmatrix} Q_n & Q_{n-1} \\ P_n & P_{n-1} \end{pmatrix}$. -/
theorem wordMat_eq_matrix (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a n = Matrix.of
      ![![convDen θ a n, convDenPrev θ a n],
        ![convNum θ a n, convNumPrev θ a n]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [wordMat_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_assoc]

@[simp]
theorem wordMat_apply_00 (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a n 0 0 = convDen θ a n := by
  rw [wordMat_eq_matrix]
  rfl

@[simp]
theorem wordMat_apply_01 (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a n 0 1 = convDenPrev θ a n := by
  rw [wordMat_eq_matrix]
  rfl

@[simp]
theorem wordMat_apply_10 (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a n 1 0 = convNum θ a n := by
  rw [wordMat_eq_matrix]
  rfl

@[simp]
theorem wordMat_apply_11 (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    wordMat θ a n 1 1 = convNumPrev θ a n := by
  rw [wordMat_eq_matrix]
  rfl

private lemma wordMat_congr (θ : ℝ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    wordMat θ a n = wordMat θ b n := by
  rw [wordMat_eq_matrix, wordMat_eq_matrix,
    convDen_congr θ h, convDenPrev_congr θ h, convNum_congr θ h, convNumPrev_congr θ h]

private lemma wordMat_add (θ : ℝ) (a : ℕ → ℕ) (r s : ℕ) :
    wordMat θ a (r + s) = wordMat θ a r * wordMat θ (fun i ↦ a (r + i)) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, wordMat_succ, ih, wordMat_succ, Matrix.mul_assoc, Nat.add_assoc]

private lemma stepMat_mul_wordMat (θ : ℝ) (d₀ : ℕ) (c : ℕ → ℕ) (s : ℕ) :
    stepMat θ d₀ * wordMat θ c s =
      wordMat θ (fun i ↦ if i ≤ 1 then d₀ else c (i - 1)) (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [wordMat_succ, ← Matrix.mul_assoc, ih, wordMat_succ]
    have hge : ¬(s + 2 ≤ 1) := by omega
    simp [hge]

private lemma wordMat_transpose (θ : ℝ) (b : ℕ → ℕ) (s : ℕ) :
    Matrix.transpose (wordMat θ b s) = wordMat θ (fun i ↦ b (s + 1 - i)) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [wordMat_succ, Matrix.transpose_mul, stepMat_transpose, ih, stepMat_mul_wordMat]
    refine wordMat_congr θ (fun i hi1 his ↦ ?_)
    split_ifs with hi
    · have hi_eq : i = 1 := by omega
      subst hi_eq
      rfl
    · have hsub : s + 1 - (i - 1) = s + 2 - i := by omega
      rw [hsub]

private lemma one_le_mul_of_sq_eq_one_div {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) : 1 ≤ (m : ℝ) * θ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm0
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hsq : (1 : ℝ) ^ 2 ≤ ((m : ℝ) * θ) ^ 2 := by
    calc
      (1 : ℝ) ^ 2 = 1 := one_pow 2
      _ ≤ (m : ℝ) := hm1
      _ = (m : ℝ) ^ 2 * (1 / (m : ℝ)) := by
        rw [sq, mul_assoc, mul_one_div_cancel hm_ne, mul_one]
      _ = ((m : ℝ) * θ) ^ 2 := by
        rw [← hθm]
        ring
  have hnn : 0 ≤ (m : ℝ) * θ := by positivity
  exact (sq_le_sq₀ zero_le_one hnn).mp hsq

private lemma convDen_add_two_ge {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (a : ℕ → ℕ) (j : ℕ)
    (hj1 : m ≤ a (j + 1)) (hj2 : m ≤ a (j + 2)) :
    ((m : ℝ) + 1) * convDen θ a j ≤ convDen θ a (j + 2) := by
  obtain ⟨hq_nn, hqp_nn⟩ := convDen_nonneg_pair hθ0 a j
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have h1 : (m : ℝ) ≤ (a (j + 1) : ℝ) := Nat.cast_le.mpr hj1
  have h2 : (m : ℝ) ≤ (a (j + 2) : ℝ) := Nat.cast_le.mpr hj2
  have hθ_nn : 0 ≤ θ := hθ0.le
  change ((m : ℝ) + 1) * convDen θ a j ≤
    (a (j + 2) : ℝ) * θ * convDen θ a (j + 1) + convDen θ a j
  rw [convDen_succ]
  calc
    ((m : ℝ) + 1) * convDen θ a j
      = ((m : ℝ) ^ 2 * (1 / (m : ℝ)) + 1) * convDen θ a j := by
        rw [sq, mul_assoc, mul_one_div_cancel hm_ne, mul_one]
    _ = ((m : ℝ) * θ) * ((m : ℝ) * θ * convDen θ a j) + convDen θ a j := by
        rw [← hθm]
        ring
    _ ≤ ((a (j + 2) : ℝ) * θ) * ((a (j + 1) : ℝ) * θ * convDen θ a j) + convDen θ a j := by
        gcongr
    _ ≤ ((a (j + 2) : ℝ) * θ) * ((a (j + 1) : ℝ) * θ * convDen θ a j + convDenPrev θ a j) +
          convDen θ a j := by
        have hmul_nn : 0 ≤ (a (j + 2) : ℝ) * θ * convDenPrev θ a j := by positivity
        linarith

private lemma pow_div_two_le_convDen {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (a : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i, 1 ≤ i → i ≤ n → m ≤ a i) →
      ((m : ℝ) + 1) ^ (n / 2) ≤ convDen θ a n
  | 0, _ => by simp
  | 1, ha => by
    rw [show (1 : ℕ) / 2 = 0 from rfl, pow_zero, convDen_one]
    have hm1 : (m : ℝ) ≤ (a 1 : ℝ) := Nat.cast_le.mpr (ha 1 le_rfl le_rfl)
    calc
      (1 : ℝ) ≤ (m : ℝ) * θ := one_le_mul_of_sq_eq_one_div hθ0 hm0 hθm
      _ ≤ (a 1 : ℝ) * θ := by gcongr
  | j + 2, ha => by
    have ih := pow_div_two_le_convDen hθ0 hm0 hθm a j
      (fun i hi1 hij ↦ ha i hi1 (by omega))
    have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
    rw [hdiv, pow_succ']
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc
      ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (j / 2)
        ≤ ((m : ℝ) + 1) * convDen θ a j := by gcongr
      _ ≤ convDen θ a (j + 2) :=
        convDen_add_two_ge hθ0 hm0 hθm a j
          (ha (j + 1) (by omega) (by omega)) (ha (j + 2) (by omega) le_rfl)

/-- Exponential lower bound on denominator continuants:
$Q_n(\theta; a) \ge (m + 1)^{(n - 1)/2}$ for $n \ge 1$ when $\theta > 0$, $\theta^2 = 1/m$ with
$m > 0$, and $a_1, \dots, a_n \ge m$. -/
theorem exponential_growth {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    ((m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) ≤ convDen θ a n := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hexp_nat : n - 1 ≤ 2 * (n / 2) := by omega
  have hexp_real : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := Nat.cast_le.mpr hexp_nat
    rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  calc
    ((m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)
      ≤ ((m : ℝ) + 1) ^ ((n / 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 hexp_real
    _ = ((m : ℝ) + 1) ^ (n / 2) := Real.rpow_natCast ((m : ℝ) + 1) (n / 2)
    _ ≤ convDen θ a n := pow_div_two_le_convDen hθ0 hm0 hθm a n ha

/-- Two-sided multiplicative sensitivity bounds for deleting the $k$-th digit when $m \ge 2$:
$\frac{(a_k + m)\theta}{2} \le \frac{Q_n(\theta; a)}{Q_{n-1}(\theta; \mathrm{omit}_k(a))}
\le (a_k + m)\theta$. -/
theorem convDen_omit_bounds {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm2 : 2 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    ((a k + m : ℕ) : ℝ) * θ / 2 ≤
        convDen θ a n / convDen θ (omitIndex a k) (n - 1) ∧
      convDen θ a n / convDen θ (omitIndex a k) (n - 1) ≤
        ((a k + m : ℕ) : ℝ) * θ := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  obtain ⟨s, hs⟩ : ∃ s, n = r + 1 + s := ⟨n - (r + 1), by omega⟩
  subst hs
  have hn_sub : r + 1 + s - 1 = r + s := by omega
  rw [hn_sub]
  let b : ℕ → ℕ := fun i ↦ a (r + 1 + i)
  let A : Matrix (Fin 2) (Fin 2) ℝ := wordMat θ a r
  let B : Matrix (Fin 2) (Fin 2) ℝ := wordMat θ b s
  have hW_full : wordMat θ a (r + 1 + s) = A * stepMat θ (a (r + 1)) * B := by
    rw [wordMat_add, wordMat_succ]
  have hA_omit : wordMat θ (omitIndex a (r + 1)) r = A :=
    wordMat_congr θ (fun i hi1 hir ↦ omitIndex_lt (by omega))
  have hB_omit : wordMat θ (fun i ↦ omitIndex a (r + 1) (r + i)) s = B :=
    wordMat_congr θ (fun i hi1 his ↦ by
      rw [omitIndex_ge (by omega)]
      have hidx : r + i + 1 = r + 1 + i := by omega
      rw [hidx])
  have hW_omit : wordMat θ (omitIndex a (r + 1)) (r + s) = A * B := by
    rw [wordMat_add, hA_omit, hB_omit]
  have hQ_full : convDen θ a (r + 1 + s) =
      (a (r + 1) : ℝ) * θ * (A 0 0) * (B 0 0) + (A 0 0) * (B 1 0) + (A 0 1) * (B 0 0) := by
    rw [← wordMat_apply_00, hW_full]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stepMat_apply_00, stepMat_apply_01,
      stepMat_apply_10, stepMat_apply_11]
    ring
  have hQ_omit : convDen θ (omitIndex a (r + 1)) (r + s) =
      (A 0 0) * (B 0 0) + (A 0 1) * (B 1 0) := by
    rw [← wordMat_apply_00, hW_omit]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  set u₁ : ℝ := A 0 0
  set u₂ : ℝ := A 0 1
  set v₁ : ℝ := B 0 0
  set v₂ : ℝ := B 1 0
  have haA : ∀ i, 1 ≤ i → i ≤ r → m ≤ a i := fun i hi1 hir ↦ ha i hi1 (by omega)
  have haA1 : ∀ i, 1 ≤ i → i ≤ r → 1 ≤ a i := fun i hi1 hir ↦ hm1.trans (haA i hi1 hir)
  have haB : ∀ i, 1 ≤ i → i ≤ s → m ≤ b i := fun i hi1 his ↦ ha (r + 1 + i) (by omega) (by omega)
  have haB1 : ∀ i, 1 ≤ i → i ≤ s → 1 ≤ b i := fun i hi1 his ↦ hm1.trans (haB i hi1 his)
  have hu₁_pos : 0 < u₁ := by
    simpa [u₁, A] using convDen_pos hθ0 haA1
  have hu₂_nn : 0 ≤ u₂ := by
    simpa [u₂, A] using convDenPrev_nonneg hθ0 haA1
  have hu₂_le : u₂ ≤ θ * u₁ := by
    simpa [u₁, u₂, A] using convDenPrev_le_mul_convDen hθ0 hm0 hθm haA
  have hv₁_pos : 0 < v₁ := by
    simpa [v₁, B] using convDen_pos hθ0 haB1
  let bRev : ℕ → ℕ := fun i ↦ b (s + 1 - i)
  have haBRev : ∀ i, 1 ≤ i → i ≤ s → m ≤ bRev i :=
    fun i hi1 his ↦ haB (s + 1 - i) (by omega) (by omega)
  have haBRev1 : ∀ i, 1 ≤ i → i ≤ s → 1 ≤ bRev i :=
    fun i hi1 his ↦ hm1.trans (haBRev i hi1 his)
  have hv₁_eq : v₁ = convDen θ bRev s := by
    have h00 : B 0 0 = Matrix.transpose B 0 0 := rfl
    rw [show v₁ = B 0 0 from rfl, h00, wordMat_transpose]
    exact wordMat_apply_00 θ bRev s
  have hv₂_eq : v₂ = convDenPrev θ bRev s := by
    have h10 : B 1 0 = Matrix.transpose B 0 1 := rfl
    rw [show v₂ = B 1 0 from rfl, h10, wordMat_transpose]
    exact wordMat_apply_01 θ bRev s
  have hv₂_nn : 0 ≤ v₂ := by
    rw [hv₂_eq]
    exact convDenPrev_nonneg hθ0 haBRev1
  have hv₂_le : v₂ ≤ θ * v₁ := by
    rw [hv₂_eq, hv₁_eq]
    exact convDenPrev_le_mul_convDen hθ0 hm0 hθm haBRev
  have hden_pos : 0 < u₁ * v₁ + u₂ * v₂ := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by
    rw [hθm, mul_one_div_cancel hm_ne]
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
  have hak_ge_m : (m : ℝ) ≤ (a (r + 1) : ℝ) :=
    Nat.cast_le.mpr (ha (r + 1) (Nat.succ_pos r) (by omega))
  rw [hQ_full, hQ_omit, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ ((a (r + 1) : ℝ) - (m : ℝ)) * θ * (u₁ * v₁ - u₂ * v₂) := by
      have huv_le : u₂ * v₂ ≤ u₁ * v₁ := by
        calc
          u₂ * v₂ ≤ (θ * u₁) * (θ * v₁) := by gcongr
          _ = θ ^ 2 * (u₁ * v₁) := by ring
          _ = (1 / (m : ℝ)) * (u₁ * v₁) := by rw [hθm]
          _ ≤ 1 * (u₁ * v₁) := by
            have hinv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            gcongr
          _ = u₁ * v₁ := one_mul _
      have hdiff_ak : 0 ≤ (a (r + 1) : ℝ) - (m : ℝ) := sub_nonneg.mpr hak_ge_m
      have hdiff_uv : 0 ≤ u₁ * v₁ - u₂ * v₂ := sub_nonneg.mpr huv_le
      have hθ_nn : 0 ≤ θ := hθ0.le
      positivity
    have h2 : 0 ≤ 2 * (u₁ * v₂ - (m : ℝ) * θ * u₂ * v₂) := by
      have hm_uv : (m : ℝ) * θ * u₂ * v₂ ≤ u₁ * v₂ := by
        calc
          (m : ℝ) * θ * u₂ * v₂ ≤ (m : ℝ) * θ * (θ * u₁) * v₂ := by gcongr
          _ = ((m : ℝ) * θ ^ 2) * (u₁ * v₂) := by ring
          _ = u₁ * v₂ := by rw [hm_sq, one_mul]
      linarith
    have h3 : 0 ≤ 2 * u₂ * v₁ := by positivity
    rw [Nat.cast_add]
    linarith
  · have huv1 : u₁ * v₂ ≤ θ * u₁ * v₁ := by
      calc
        u₁ * v₂ ≤ u₁ * (θ * v₁) := by gcongr
        _ = θ * u₁ * v₁ := by ring
    have huv2 : u₂ * v₁ ≤ θ * u₁ * v₁ := by
      calc
        u₂ * v₁ ≤ (θ * u₁) * v₁ := by gcongr
        _ = θ * u₁ * v₁ := by ring
    have hm_uv1 : 2 * (θ * u₁ * v₁) ≤ (m : ℝ) * (θ * u₁ * v₁) := by
      have hθuv_nn : 0 ≤ θ * u₁ * v₁ := by positivity
      exact mul_le_mul_of_nonneg_right hm_ge2 hθuv_nn
    have hrem_nn : 0 ≤ ((a (r + 1) : ℝ) + (m : ℝ)) * θ * u₂ * v₂ := by positivity
    rw [Nat.cast_add]
    linarith

end ThetaExpansion

end
