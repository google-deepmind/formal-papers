module

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Discrete Polarization and Explicit, Implicit, and Lagged Discrete Grönwall Bounds

This module establishes discrete polarization identities, elementary quadratic absorption bounds,
and explicit, implicit, and lagged-dissipation discrete Bihari–Grönwall–Bellman energy inequalities
on sequences and uniform time meshes (both under implicit step-size bounds $a \Delta t \le 1/2$ and
unconditionally under linear $\sqrt{E_n}$ forcing on $\Delta t = T / N$).

## Main declarations

- `sub_mul_self_eq_half`, `two_mul_sub_mul_self_eq`, `mul_le_quarter_sq_add_sq`,
  `sq_add_le_two_mul_sq`: discrete polarization identities and elementary quadratic inequalities.
- `prod_one_add_eq_one_add_sum`, `add_sum_mul_prod_one_add_eq`, `prod_one_add_le_exp_sum`,
  `discrete_gronwall_prod`, `discrete_gronwall_exp_sum`, `discrete_gronwall_pow`,
  `discrete_gronwall_exp`, `discrete_gronwall_time_mesh`, `discrete_gronwall_affine_exp`,
  `discrete_gronwall_step_affine_pow`, `discrete_gronwall_step_affine_exp`:
  telescoping product identities and variable-weight, constant-weight, time-mesh, affine-forcing,
  and stepwise affine Duhamel explicit discrete Grönwall inequalities.
- `sum_Icc_one_eq_sum_range_add`, `implicit_step_absorb`, `implicit_discrete_gronwall_pow`,
  `implicit_discrete_gronwall_exp`: index splitting, single-step absorption, and power and
  exponential implicit discrete Grönwall inequalities on finite time meshes.
- `sum_Icc_sub_pred_add_lagged_eq`, `implicit_lagged_energy_gronwall_le`,
  `implicit_lagged_dissipation_sum_le`, `implicit_lagged_diss_only_sum_le`,
  `implicit_lagged_quad_sum_le`, `unconditional_uniform_grid_energy_gronwall_le`,
  `unconditional_uniform_grid_dissipation_sum_le`, `unconditional_uniform_grid_diss_only_sum_le`,
  `unconditional_uniform_grid_quad_sum_le`: lagged-dissipation discrete energy Grönwall bounds
  under $a \Delta t \le 1/2$ and unconditional uniform-grid $\Delta t = T / N$ energy and
  cumulative dissipation bounds under linear $\sqrt{E_n}$ forcing.
- `discrete_gronwall_nonneg_forcing_exp_sum`,
  `discrete_gronwall_nonneg_forcing_exp_sum_of_le`: discrete Grönwall inequalities with
  non-negative cumulative dissipation and forcing sums.
-/

@[expose] public section

section ExplicitDiscreteGronwall

/-- In any field $R$ of characteristic zero, for all $a, b \in R$, the discrete polarization
identity $(a - b) a = \frac{1}{2}(a^2 - b^2 + (a - b)^2)$ holds. -/
theorem sub_mul_self_eq_half {R : Type*} [Field R] [CharZero R] (a b : R) :
    (a - b) * a = (1 / 2 : R) * (a ^ 2 - b ^ 2 + (a - b) ^ 2) := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  field_simp [h2]
  ring

/-- In any commutative ring $R$, for all $a, b \in R$, the scaled discrete polarization identity
$2 a (a - b) = a^2 - b^2 + (a - b)^2$ holds. -/
theorem two_mul_sub_mul_self_eq {R : Type*} [CommRing R] (a b : R) :
    2 * a * (a - b) = a ^ 2 - b ^ 2 + (a - b) ^ 2 := by
  ring

/-- In any linear ordered field $R$, for all $a, b \in R$, Young's inequality with weight $1/2$
yields $a b \le \frac{1}{4} a^2 + b^2$. -/
theorem mul_le_quarter_sq_add_sq {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) : a * b ≤ (1 / 4 : R) * a ^ 2 + b ^ 2 := by
  have hsq : 0 ≤ ((1 / 2 : R) * a - b) ^ 2 := sq_nonneg ((1 / 2 : R) * a - b)
  have hexp : ((1 / 2 : R) * a - b) ^ 2 = (1 / 4 : R) * a ^ 2 + b ^ 2 - a * b := by ring
  linarith

/-- In any linear ordered commutative ring $R$, for all $a, b \in R$, the quadratic inequality
$(a + b)^2 \le 2 a^2 + 2 b^2$ holds. -/
theorem sq_add_le_two_mul_sq {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith [sq_nonneg (a - b)]

/-- In any commutative semiring $R$, for any sequence $\beta : \mathbb{N} \to R$ and
$j \in \mathbb{N}$, the finite product satisfies
$\prod_{m=0}^{j-1} (1 + \beta_m) = 1 + \sum_{i=0}^{j-1} \beta_i \prod_{m=0}^{i-1} (1 + \beta_m)$. -/
lemma prod_one_add_eq_one_add_sum {R : Type*} [CommSemiring R] (β : ℕ → R) (j : ℕ) :
    ∏ m ∈ Finset.range j, (1 + β m) =
      1 + ∑ i ∈ Finset.range j, β i * ∏ m ∈ Finset.range i, (1 + β m) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, add_zero]
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih]
    ring

/-- In any commutative semiring $R$, for any $A \in R$, $\beta : \mathbb{N} \to R$, and
$j \in \mathbb{N}$, one has
$A + \sum_{i=0}^{j-1} \beta_i \bigl(A \prod_{m=0}^{i-1} (1 + \beta_m)\bigr) =
  A \prod_{m=0}^{j-1} (1 + \beta_m)$. -/
lemma add_sum_mul_prod_one_add_eq {R : Type*} [CommSemiring R] (A : R) (β : ℕ → R) (j : ℕ) :
    A + ∑ i ∈ Finset.range j, β i * (A * ∏ m ∈ Finset.range i, (1 + β m)) =
      A * ∏ m ∈ Finset.range j, (1 + β m) := by
  rw [prod_one_add_eq_one_add_sum, mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Let $u, \beta : \mathbb{N} \to \mathbb{R}$, $A \in \mathbb{R}$, and $j \in \mathbb{N}$. If
$\beta_i \ge 0$ for all $i < j$ and $u_n \le A + \sum_{i=0}^{n-1} \beta_i u_i$ for all $n \le j$,
then $u_j \le A \prod_{i=0}^{j-1} (1 + \beta_i)$. -/
theorem discrete_gronwall_prod {u β : ℕ → ℝ} {A : ℝ} {j : ℕ}
    (hβ : ∀ i < j, 0 ≤ β i)
    (hu : ∀ n ≤ j, u n ≤ A + ∑ i ∈ Finset.range n, β i * u i) :
    u j ≤ A * ∏ i ∈ Finset.range j, (1 + β i) := by
  suffices h : ∀ n ≤ j, u n ≤ A * ∏ i ∈ Finset.range n, (1 + β i) from h j le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnj
    calc
      u n ≤ A + ∑ i ∈ Finset.range n, β i * u i := hu n hnj
      _ ≤ A + ∑ i ∈ Finset.range n, β i * (A * ∏ m ∈ Finset.range i, (1 + β m)) := by
        gcongr with i hi
        · exact hβ i (lt_of_lt_of_le (Finset.mem_range.mp hi) hnj)
        · exact ih i (Finset.mem_range.mp hi)
            (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hnj))
      _ = A * ∏ i ∈ Finset.range n, (1 + β i) := add_sum_mul_prod_one_add_eq A β n

/-- Let $\beta : \mathbb{N} \to \mathbb{R}$ and $j \in \mathbb{N}$. If $\beta_i \ge 0$ for all
$i < j$, then $\prod_{i=0}^{j-1} (1 + \beta_i) \le \exp\bigl(\sum_{i=0}^{j-1} \beta_i\bigr)$. -/
lemma prod_one_add_le_exp_sum {β : ℕ → ℝ} {j : ℕ} (hβ : ∀ i < j, 0 ≤ β i) :
    ∏ i ∈ Finset.range j, (1 + β i) ≤ Real.exp (∑ i ∈ Finset.range j, β i) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, Real.exp_zero, le_rfl]
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have ih' := ih fun i hi ↦ hβ i (Nat.lt_succ_of_lt hi)
    have hβj : 0 ≤ 1 + β j := by linarith [hβ j (Nat.lt_succ_self j)]
    have hexp : 1 + β j ≤ Real.exp (β j) := by linarith [Real.add_one_le_exp (β j)]
    exact mul_le_mul ih' hexp hβj (Real.exp_nonneg _)

/-- Let $u, \beta : \mathbb{N} \to \mathbb{R}$, $A \in \mathbb{R}$, and $j \in \mathbb{N}$. If
$A \ge 0$, $\beta_i \ge 0$ for all $i < j$, and $u_n \le A + \sum_{i=0}^{n-1} \beta_i u_i$ for all
$n \le j$, then $u_j \le A \exp\bigl(\sum_{i=0}^{j-1} \beta_i\bigr)$. -/
theorem discrete_gronwall_exp_sum {u β : ℕ → ℝ} {A : ℝ} {j : ℕ}
    (hA : 0 ≤ A) (hβ : ∀ i < j, 0 ≤ β i)
    (hu : ∀ n ≤ j, u n ≤ A + ∑ i ∈ Finset.range n, β i * u i) :
    u j ≤ A * Real.exp (∑ i ∈ Finset.range j, β i) := by
  calc
    u j ≤ A * ∏ i ∈ Finset.range j, (1 + β i) := discrete_gronwall_prod hβ hu
    _ ≤ A * Real.exp (∑ i ∈ Finset.range j, β i) :=
      mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum hβ) hA

/-- Let $u : \mathbb{N} \to \mathbb{R}$, $A, B \in \mathbb{R}$, and $j \in \mathbb{N}$. If $B \ge 0$
and $u_n \le A + B \sum_{i=0}^{n-1} u_i$ for all $n \le j$, then $u_j \le A (1 + B)^j$. -/
theorem discrete_gronwall_pow {u : ℕ → ℝ} {A B : ℝ} {j : ℕ}
    (hB : 0 ≤ B)
    (hu : ∀ n ≤ j, u n ≤ A + B * ∑ i ∈ Finset.range n, u i) :
    u j ≤ A * (1 + B) ^ j := by
  have hprod := discrete_gronwall_prod (β := fun _ ↦ B) (fun _ _ ↦ hB) fun n hn ↦ by
    rw [← Finset.mul_sum]
    exact hu n hn
  rwa [Finset.prod_const, Finset.card_range] at hprod

/-- Let $u : \mathbb{N} \to \mathbb{R}$, $A, B \in \mathbb{R}$, and $j \in \mathbb{N}$. If
$A \ge 0$, $B \ge 0$, and $u_n \le A + B \sum_{i=0}^{n-1} u_i$ for all $n \le j$, then
$u_j \le A \exp(B j)$. -/
theorem discrete_gronwall_exp {u : ℕ → ℝ} {A B : ℝ} {j : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ n ≤ j, u n ≤ A + B * ∑ i ∈ Finset.range n, u i) :
    u j ≤ A * Real.exp (B * j) := by
  have hexp := discrete_gronwall_exp_sum (β := fun _ ↦ B) hA (fun _ _ ↦ hB) fun n hn ↦ by
    rw [← Finset.mul_sum]
    exact hu n hn
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (j : ℝ) B] at hexp

/-- Let $u : \mathbb{N} \to \mathbb{R}$, $A, c, k \in \mathbb{R}$, and $j, J \in \mathbb{N}$. If
$A \ge 0$, $c \ge 0$, $k \ge 0$, $j \le J$, and $u_n \le A + c k \sum_{i=0}^{n-1} u_i$ for all
$n \le j$, then $u_j \le A \exp(c J k)$. -/
theorem discrete_gronwall_time_mesh {u : ℕ → ℝ} {A c k : ℝ} {j J : ℕ}
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hk : 0 ≤ k) (hjJ : j ≤ J)
    (hu : ∀ n ≤ j, u n ≤ A + c * k * ∑ i ∈ Finset.range n, u i) :
    u j ≤ A * Real.exp (c * (J * k)) := by
  have h1 := discrete_gronwall_exp hA (mul_nonneg hc hk) hu
  have hjle : (j : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hjJ
  have hexp : Real.exp (c * k * j) ≤ Real.exp (c * (J * k)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc hk]
  exact h1.trans (mul_le_mul_of_nonneg_left hexp hA)

/-- Let $u, a : \mathbb{N} \to \mathbb{R}$, $A, B \in \mathbb{R}$, and $j \in \mathbb{N}$. If
$A \ge 0$, $B \ge 0$, $a_i \ge 0$ for all $i < j$, and
$u_n \le A + \sum_{i=0}^{n-1} a_i + B \sum_{i=0}^{n-1} u_i$ for all $n \le j$, then
$u_j \le \bigl(A + \sum_{i=0}^{j-1} a_i\bigr) \exp(B j)$. -/
theorem discrete_gronwall_affine_exp {u a : ℕ → ℝ} {A B : ℝ} {j : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i < j, 0 ≤ a i)
    (hu : ∀ n ≤ j, u n ≤ A + (∑ i ∈ Finset.range n, a i) + B * ∑ i ∈ Finset.range n, u i) :
    u j ≤ (A + ∑ i ∈ Finset.range j, a i) * Real.exp (B * j) := by
  have hAsum : 0 ≤ A + ∑ i ∈ Finset.range j, a i := by
    linarith [Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_range.mp hi)]
  refine discrete_gronwall_exp hAsum hB fun n hn ↦ ?_
  have hsub : ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range j, a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun i hi _ ↦
      ha i (Finset.mem_range.mp hi)
  linarith [hu n hn]

private lemma step_affine_extend {E : ℕ → ℝ} {a b : ℝ} {M : ℕ}
    (hstep : ∀ k < M, E (k + 1) ≤ (1 + a) * E k + b) (k : ℕ) :
    (if k + 1 ≤ M then E (k + 1) else (1 + a) ^ (k + 1 - M) * E M) ≤
      (1 + a) * (if k ≤ M then E k else (1 + a) ^ (k - M) * E M) +
        (if k < M then b else 0) := by
  by_cases hk : k < M
  · have hk1 : k + 1 ≤ M := hk
    have hk0 : k ≤ M := hk.le
    simp only [hk, hk1, hk0, ↓reduceIte]
    exact hstep k hk
  · have hk1 : ¬ k + 1 ≤ M := by omega
    by_cases hkeq : k = M
    · subst hkeq
      simp only [le_rfl, lt_self_iff_false, hk1, ↓reduceIte, Nat.add_sub_cancel_left, pow_one,
        add_zero, le_rfl]
    · have hk0 : ¬ k ≤ M := by omega
      have hsub : k + 1 - M = (k - M) + 1 := by omega
      simp only [hk, hk1, hk0, ↓reduceIte, hsub, pow_succ', add_zero, mul_assoc, le_rfl]

/-- Let $E : \mathbb{N} \to \mathbb{R}$, $a, b \in \mathbb{R}$, and $M \in \mathbb{N}$. If
$0 \le 1 + a$ and $E_{k+1} \le (1 + a) E_k + b$ for all $k < M$, then for every $m \le M$,
$E_m \le (1 + a)^m E_0 + b \sum_{j=0}^{m-1} (1 + a)^j$. -/
theorem discrete_gronwall_step_affine_pow {E : ℕ → ℝ} {a b : ℝ} {M : ℕ}
    (ha : 0 ≤ 1 + a) (hstep : ∀ k < M, E (k + 1) ≤ (1 + a) * E k + b) (m : ℕ) (hmM : m ≤ M) :
    E m ≤ (1 + a) ^ m * E 0 + b * ∑ j ∈ Finset.range m, (1 + a) ^ j := by
  let E' : ℕ → ℝ := fun k ↦ if k ≤ M then E k else (1 + a) ^ (k - M) * E M
  let b' : ℕ → ℝ := fun k ↦ if k < M then b else 0
  have hprod := discrete_gronwall_prod_general (u := E') (b := b') (c := fun _ ↦ 1 + a) (n₀ := 0)
    (fun k _ ↦ step_affine_extend hstep k) (fun _ _ ↦ ha) (Nat.zero_le m)
  have hEm : E' m = E m := ite_eq_left hmM
  have hE0 : E' 0 = E 0 := ite_eq_left (Nat.zero_le M)
  have hsum : ∑ k ∈ Finset.Ico 0 m, b' k * ∏ _ ∈ Finset.Ico (k + 1) m, (1 + a) =
      b * ∑ j ∈ Finset.range m, (1 + a) ^ j := by
    rw [Nat.Ico_zero_eq_range, Finset.mul_sum,
      ← Finset.sum_range_reflect (fun j ↦ b * (1 + a) ^ j) m]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hkM : k < M := lt_of_lt_of_le hkm hmM
    simp only [b', hkM, ↓reduceIte, Finset.prod_const, Nat.card_Ico]
    congr 2
    omega
  rw [hEm, hE0, Finset.prod_const, Nat.card_Ico, Nat.sub_zero, mul_comm (E 0), hsum] at hprod
  exact hprod

/-- Let $E : \mathbb{N} \to \mathbb{R}$, $a, b \in \mathbb{R}$, and $M \in \mathbb{N}$. If
$E_0 \ge 0$, $a \ge 0$, $b \ge 0$, and $E_{k+1} \le (1 + a) E_k + b$ for all $k < M$, then for
every $m \le M$, $E_m \le \exp(m a) (E_0 + m b)$. -/
theorem discrete_gronwall_step_affine_exp {E : ℕ → ℝ} {a b : ℝ} {M : ℕ}
    (hE0 : 0 ≤ E 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ k < M, E (k + 1) ≤ (1 + a) * E k + b) (m : ℕ) (hmM : m ≤ M) :
    E m ≤ Real.exp ((m : ℝ) * a) * (E 0 + (m : ℝ) * b) := by
  let E' : ℕ → ℝ := fun k ↦ if k ≤ M then E k else (1 + a) ^ (k - M) * E M
  let b' : ℕ → ℝ := fun k ↦ if k < M then b else 0
  have hgron := discrete_gronwall (u := E') (b := b') (c := fun _ ↦ a) (n₀ := 0)
    (by simpa [E'] using hE0) (fun k _ ↦ step_affine_extend hstep k) (fun _ _ ↦ ha)
    (fun k _ ↦ by dsimp only [b']; split_ifs <;> linarith) (Nat.zero_le m)
  have hEm : E' m = E m := ite_eq_left hmM
  have hE0' : E' 0 = E 0 := ite_eq_left (Nat.zero_le M)
  have hb_sum : ∑ k ∈ Finset.Ico 0 m, b' k = (m : ℝ) * b := by
    calc ∑ k ∈ Finset.Ico 0 m, b' k
        = ∑ _ ∈ Finset.Ico 0 m, b := Finset.sum_congr rfl fun k hk ↦
            ite_eq_left (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hmM)
      _ = (m : ℝ) * b := by simp [nsmul_eq_mul]
  have ha_sum : ∑ _ ∈ Finset.Ico 0 m, a = (m : ℝ) * a := by simp [nsmul_eq_mul]
  rw [hEm, hE0', hb_sum, ha_sum, mul_comm] at hgron
  exact hgron

end ExplicitDiscreteGronwall

section ImplicitDiscreteGronwall

/-- In any additive commutative monoid $M$, for any sequence $A : \mathbb{N} \to M$ and any
integer $n \ge 1$, the finite sum $\sum_{i=1}^n A_i$ equals $\sum_{r=0}^{n-2} A_{r+1} + A_n$. -/
lemma sum_Icc_one_eq_sum_range_add {M : Type*} [AddCommMonoid M] (A : ℕ → M) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, A i = (∑ r ∈ Finset.range (n - 1), A (r + 1)) + A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Finset.sum_Icc_succ_top (by omega), ← Finset.Ico_succ_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.succ_eq_add_one, add_comm 1]

/-- Let $A : \mathbb{N} \to \mathbb{R}$, $B, \alpha \in \mathbb{R}$, and $n \in \mathbb{N}$. If
$0 \le A_n$, $\alpha \le \frac{1}{2}$, and
$A_n \le B + \alpha \bigl(\sum_{r=0}^{n-2} A_{r+1} + A_n\bigr)$, then
$A_n \le 2 B + 2 \alpha \sum_{r=0}^{n-2} A_{r+1}$. -/
lemma implicit_step_absorb {A : ℕ → ℝ} {B α : ℝ} {n : ℕ}
    (hAn : 0 ≤ A n) (hα : α ≤ 1 / 2)
    (hineq : A n ≤ B + α * ((∑ r ∈ Finset.range (n - 1), A (r + 1)) + A n)) :
    A n ≤ 2 * B + 2 * α * ∑ r ∈ Finset.range (n - 1), A (r + 1) := by
  have h1 : (1 - α) * A n ≤ B + α * ∑ r ∈ Finset.range (n - 1), A (r + 1) := by linarith
  have h2 : (1 / 2 : ℝ) * A n ≤ (1 - α) * A n := by nlinarith
  linarith

/-- Let $A, \mathcal{R} : \mathbb{N} \to \mathbb{R}$ satisfy $A_i \ge 0$ for all $i \in \mathbb{N}$
and $\mathcal{R}_i \le \mathcal{R}_j$ for all $1 \le i \le j \le J$. If $C_0 \ge 0$, $C_1 \ge 0$,
and $k \ge 0$ satisfy $C_1 k \le \frac{1}{2}$ and
$A_n \le C_0 \mathcal{R}_n + C_1 k \sum_{i=1}^n A_i$ for all $1 \le n \le J$, then for every
$1 \le m \le J$, one has $A_m \le 2 C_0 \mathcal{R}_m (1 + 2 C_1 k)^{m - 1}$. -/
theorem implicit_discrete_gronwall_pow {A R : ℕ → ℝ} {C₀ C₁ k : ℝ} {m J : ℕ}
    (hA : ∀ i, 0 ≤ A i) (hRmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → R i ≤ R j)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hk : 0 ≤ k) (hstep : C₁ * k ≤ 1 / 2)
    (hineq : ∀ n, 1 ≤ n → n ≤ J → A n ≤ C₀ * R n + C₁ * k * ∑ i ∈ Finset.Icc 1 n, A i)
    (hm1 : 1 ≤ m) (hmJ : m ≤ J) :
    A m ≤ 2 * C₀ * R m * (1 + 2 * (C₁ * k)) ^ (m - 1) := by
  have hv : ∀ l ≤ m - 1, A (l + 1) ≤
      2 * C₀ * R m + 2 * (C₁ * k) * ∑ r ∈ Finset.range l, A (r + 1) := by
    intro l hl
    have hl1 : 1 ≤ l + 1 := by omega
    have hlm : l + 1 ≤ m := by omega
    have hraw := hineq (l + 1) hl1 (hlm.trans hmJ)
    rw [sum_Icc_one_eq_sum_range_add A hl1] at hraw
    have hsub : l + 1 - 1 = l := rfl
    rw [hsub] at hraw
    have hRl : C₀ * R (l + 1) ≤ C₀ * R m :=
      mul_le_mul_of_nonneg_left (hRmono (l + 1) m hl1 hlm hmJ) hC₀
    have hraw' : A (l + 1) ≤ C₀ * R m +
        (C₁ * k) * ((∑ r ∈ Finset.range l, A (r + 1)) + A (l + 1)) := by linarith
    have habs := implicit_step_absorb (n := l + 1) (hA (l + 1)) hstep hraw'
    rwa [hsub, ← mul_assoc 2 C₀ (R m)] at habs
  have hgron := discrete_gronwall_pow (u := fun l ↦ A (l + 1))
    (A := 2 * C₀ * R m) (B := 2 * (C₁ * k)) (j := m - 1) (by positivity) hv
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  rwa [hm_eq] at hgron

/-- Let $A, \mathcal{R} : \mathbb{N} \to \mathbb{R}$ satisfy $A_i \ge 0$ for all $i \in \mathbb{N}$,
$\mathcal{R}_1 \ge 0$, and $\mathcal{R}_i \le \mathcal{R}_j$ for all $1 \le i \le j \le J$. If
$C_0 \ge 0$, $C_1 \ge 0$, and $k \ge 0$ satisfy $C_1 k \le \frac{1}{2}$ and
$A_n \le C_0 \mathcal{R}_n + C_1 k \sum_{i=1}^n A_i$ for all $1 \le n \le J$, then for every
$1 \le m \le J$, one has $A_m \le 2 C_0 \exp(2 C_1 k J) \mathcal{R}_m$. -/
theorem implicit_discrete_gronwall_exp {A R : ℕ → ℝ} {C₀ C₁ k : ℝ} {m J : ℕ}
    (hA : ∀ i, 0 ≤ A i) (hR1 : 0 ≤ R 1)
    (hRmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → R i ≤ R j)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hk : 0 ≤ k) (hstep : C₁ * k ≤ 1 / 2)
    (hineq : ∀ n, 1 ≤ n → n ≤ J → A n ≤ C₀ * R n + C₁ * k * ∑ i ∈ Finset.Icc 1 n, A i)
    (hm1 : 1 ≤ m) (hmJ : m ≤ J) :
    A m ≤ 2 * C₀ * Real.exp (2 * C₁ * k * J) * R m := by
  have hpow := implicit_discrete_gronwall_pow hA hRmono hC₀ hC₁ hk hstep hineq hm1 hmJ
  have hRm : 0 ≤ R m := hR1.trans (hRmono 1 m le_rfl hm1 hmJ)
  have hbase : 1 + 2 * (C₁ * k) ≤ Real.exp (2 * (C₁ * k)) := by
    linarith [Real.add_one_le_exp (2 * (C₁ * k))]
  have hpow_exp : (1 + 2 * (C₁ * k)) ^ (m - 1) ≤ Real.exp (2 * C₁ * k * J) := by
    calc
      (1 + 2 * (C₁ * k)) ^ (m - 1) ≤ Real.exp (2 * (C₁ * k)) ^ (m - 1) :=
        pow_le_pow_left₀ (by positivity) hbase (m - 1)
      _ = Real.exp ((m - 1 : ℕ) * (2 * (C₁ * k))) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (2 * C₁ * k * J) := by
        apply Real.exp_le_exp.mpr
        have hmle : ((m - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Nat.sub_le m 1).trans hmJ
        nlinarith [mul_nonneg hC₁ hk]
  calc
    A m ≤ 2 * C₀ * R m * (1 + 2 * (C₁ * k)) ^ (m - 1) := hpow
    _ ≤ 2 * C₀ * R m * Real.exp (2 * C₁ * k * J) :=
      mul_le_mul_of_nonneg_left hpow_exp (by positivity)
    _ = 2 * C₀ * Real.exp (2 * C₁ * k * J) * R m := by ring

end ImplicitDiscreteGronwall

section ImplicitLaggedEnergyGronwall

/-- In any commutative ring $R$, exact telescoping identity on $\{1, \dots, m + 1\}$ for a
backward difference plus a damped lagged dissipation term:
$\sum_{n=1}^{m+1} ((E_n - E_{n-1}) + (Q_n - \alpha Q_{n-1})) =
E_{m+1} - E_0 + (1 - \alpha) \sum_{n=1}^m Q_n + Q_{m+1} - \alpha Q_0$. -/
lemma sum_Icc_sub_pred_add_lagged_eq {R : Type*} [CommRing R] (E Q : ℕ → R) (α : R) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 (m + 1), ((E n - E (n - 1)) + (Q n - α * Q (n - 1))) =
      E (m + 1) - E 0 + (1 - α) * (∑ n ∈ Finset.Icc 1 m, Q n) + Q (m + 1) - α * Q 0 := by
  induction m with
  | zero =>
    have h1 : Finset.Icc 1 1 = {1} := rfl
    have h0 : Finset.Icc 1 0 = ∅ := by simp
    rw [h1, h0, Finset.sum_singleton, Finset.sum_empty]
    ring
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub]
    ring

private lemma sum_Icc_pred_eq_add_sum (E : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 (m + 1), E (n - 1) = E 0 + ∑ n ∈ Finset.Icc 1 m, E n := by
  have h := sum_Icc_sub_pred_add_lagged_eq (fun _ ↦ (0 : ℝ)) E 1 m
  simp only [sub_self, zero_add, one_mul, Finset.sum_sub_distrib] at h
  have hsum1 : ∑ n ∈ Finset.Icc 1 (m + 1), E n = E (m + 1) + ∑ n ∈ Finset.Icc 1 m, E n := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring
  linarith

private lemma energy_dissipation_sum_le_of_step {E D Q R : ℕ → ℝ} {a b Δt α : ℝ} {N : ℕ}
    (hb : 0 ≤ b) (hΔt : 0 ≤ Δt) (hα0 : 0 ≤ α)
    (hE : ∀ n, 0 ≤ E n) (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        a * Δt * E n + b * Δt * E (n - 1) + α * Q (n - 1) + R n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    E m + (∑ n ∈ Finset.Icc 1 m, D n) + (1 - α) * (∑ n ∈ Finset.Icc 1 m, Q n) ≤
      (1 + b * Δt) * E 0 + α * Q 0 + (∑ n ∈ Finset.Icc 1 N, R n) +
        (a + b) * Δt * ∑ n ∈ Finset.Icc 1 m, E n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1)
  have hsum_step : ∑ n ∈ Finset.Icc 1 (k + 1),
        ((E n - E (n - 1)) + (Q n - α * Q (n - 1)) + D n) ≤
      ∑ n ∈ Finset.Icc 1 (k + 1), (a * Δt * E n + b * Δt * E (n - 1) + R n) :=
    Finset.sum_le_sum fun n hn ↦ by linarith [hstep n (Finset.Icc_subset_Icc_right hmN hn)]
  rw [Finset.sum_add_distrib, sum_Icc_sub_pred_add_lagged_eq, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_step
  have hlag_E : ∑ n ∈ Finset.Icc 1 (k + 1), E (n - 1) ≤ E 0 + ∑ n ∈ Finset.Icc 1 (k + 1), E n := by
    rw [sum_Icc_pred_eq_add_sum, Finset.sum_Icc_succ_top (by omega)]
    linarith [hE (k + 1)]
  have hR_le : ∑ n ∈ Finset.Icc 1 (k + 1), R n ≤ ∑ n ∈ Finset.Icc 1 N, R n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN) fun n hn _ ↦ hR n hn
  have hb_mul := mul_le_mul_of_nonneg_left hlag_E (mul_nonneg hb hΔt)
  have hQ_split : (1 - α) * ∑ n ∈ Finset.Icc 1 (k + 1), Q n =
      (1 - α) * (∑ n ∈ Finset.Icc 1 k, Q n) + (1 - α) * Q (k + 1) := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring
  nlinarith [hQ (k + 1)]

/-- **Implicit-explicit lagged-dissipation discrete Grönwall energy bound**: if sequences
$E, D, Q, R : \mathbb{N} \to \mathbb{R}$ satisfy $a, b, \Delta t \ge 0$, $0 \le \alpha \le 1$,
implicit step-size condition $a \Delta t \le \frac{1}{2}$, $E_n, Q_n \ge 0$ for all
$n \in \mathbb{N}$, $D_n, R_n \ge 0$ for $1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le a \Delta t E_n + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then for every $1 \le m \le N$,
$E_m \le 2 \exp\bigl(2 (a + b) \Delta t N\bigr)
\bigl((1 + b \Delta t) E_0 + \alpha Q_0 + \sum_{n=1}^N R_n\bigr)$. -/
theorem implicit_lagged_energy_gronwall_le {E D Q R : ℕ → ℝ} {a b Δt α : ℝ} {m N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔt : 0 ≤ Δt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hstep_a : a * Δt ≤ 1 / 2)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        a * Δt * E n + b * Δt * E (n - 1) + α * Q (n - 1) + R n)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    E m ≤ 2 * Real.exp (2 * (a + b) * Δt * N) *
      ((1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n) := by
  let B₀ := (1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n
  have hB₀ : 0 ≤ B₀ := by
    have hR0 := Finset.sum_nonneg hR
    have hE0 := hE 0
    have hQ0 := hQ 0
    positivity
  have hv : ∀ l ≤ m - 1,
      E (l + 1) ≤ 2 * B₀ + 2 * ((a + b) * Δt) * ∑ r ∈ Finset.range l, E (r + 1) := by
    intro l hl
    have hl1 : 1 ≤ l + 1 := by omega
    have hlN : l + 1 ≤ N := (by omega : l + 1 ≤ m).trans hmN
    have hsum_step : ∑ n ∈ Finset.Icc 1 (l + 1),
          ((E n - E (n - 1)) + (Q n - α * Q (n - 1)) + D n) ≤
        ∑ n ∈ Finset.Icc 1 (l + 1), (a * Δt * E n + b * Δt * E (n - 1) + R n) :=
      Finset.sum_le_sum fun n hn ↦ by linarith [hstep n (Finset.Icc_subset_Icc_right hlN hn)]
    rw [Finset.sum_add_distrib, sum_Icc_sub_pred_add_lagged_eq, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Icc_one_eq_sum_range_add E hl1, sum_Icc_pred_eq_add_sum E l] at hsum_step
    have hsub : l + 1 - 1 = l := rfl
    rw [hsub] at hsum_step
    have hbij : ∑ n ∈ Finset.Icc 1 l, E n = ∑ r ∈ Finset.range l, E (r + 1) := by
      have h := sum_Icc_one_eq_sum_range_add E hl1
      rw [hsub, Finset.sum_Icc_succ_top (by omega)] at h
      linarith
    rw [hbij] at hsum_step
    have hDl : 0 ≤ ∑ n ∈ Finset.Icc 1 (l + 1), D n :=
      Finset.sum_nonneg fun n hn ↦ hD n (Finset.Icc_subset_Icc_right hlN hn)
    have hQl : 0 ≤ (1 - α) * ∑ n ∈ Finset.Icc 1 l, Q n :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun n _ ↦ hQ n)
    have hRl : ∑ n ∈ Finset.Icc 1 (l + 1), R n ≤ ∑ n ∈ Finset.Icc 1 N, R n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hlN) fun n hn _ ↦ hR n hn
    have h1ma : (1 / 2 : ℝ) * E (l + 1) ≤ (1 - a * Δt) * E (l + 1) := by nlinarith [hE (l + 1)]
    have hraw : (1 - a * Δt) * E (l + 1) ≤
        B₀ + (a + b) * Δt * ∑ r ∈ Finset.range l, E (r + 1) := by
      dsimp [B₀]
      linarith [hQ (l + 1)]
    linarith
  have hgron := discrete_gronwall_exp (u := fun l ↦ E (l + 1))
    (A := 2 * B₀) (B := 2 * ((a + b) * Δt)) (j := m - 1) (by positivity) (by positivity) hv
  rw [Nat.sub_add_cancel hm1] at hgron
  have hexp : Real.exp (2 * ((a + b) * Δt) * (m - 1 : ℕ)) ≤ Real.exp (2 * (a + b) * Δt * N) := by
    apply Real.exp_le_exp.mpr
    have hmle : ((m - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sub_le m 1).trans hmN
    nlinarith [mul_nonneg (add_nonneg ha hb) hΔt]
  refine (hgron.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)

/-- If sequences $E, D, Q, R : \mathbb{N} \to \mathbb{R}$ satisfy $a, b, \Delta t \ge 0$,
$0 \le \alpha \le 1$, $a \Delta t \le \frac{1}{2}$, $E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$,
$D_n, R_n \ge 0$ for $1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le a \Delta t E_n + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then
$E_N + \sum_{n=1}^N D_n + (1 - \alpha) \sum_{n=1}^N Q_n \le
\bigl(1 + 2 (a + b) \Delta t N \exp(2 (a + b) \Delta t N)\bigr)
\bigl((1 + b \Delta t) E_0 + \alpha Q_0 + \sum_{n=1}^N R_n\bigr)$. -/
theorem implicit_lagged_dissipation_sum_le {E D Q R : ℕ → ℝ} {a b Δt α : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔt : 0 ≤ Δt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hstep_a : a * Δt ≤ 1 / 2)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        a * Δt * E n + b * Δt * E (n - 1) + α * Q (n - 1) + R n) :
    E N + (∑ n ∈ Finset.Icc 1 N, D n) + (1 - α) * (∑ n ∈ Finset.Icc 1 N, Q n) ≤
      (1 + 2 * (a + b) * Δt * N * Real.exp (2 * (a + b) * Δt * N)) *
        ((1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n) := by
  let B₀ := (1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hIcc : Finset.Icc 1 0 = ∅ := by simp
    rw [hIcc, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, one_mul]
    linarith [mul_nonneg (mul_nonneg hb hΔt) (hE 0), mul_nonneg hα0 (hQ 0)]
  · have hsum := energy_dissipation_sum_le_of_step hb hΔt hα0 hE hQ hR hstep hNpos le_rfl
    have hsumE : ∑ n ∈ Finset.Icc 1 N, E n ≤
        (N : ℝ) * (2 * Real.exp (2 * (a + b) * Δt * N) * B₀) := by
      calc
        ∑ n ∈ Finset.Icc 1 N, E n ≤
            ∑ _ ∈ Finset.Icc 1 N, (2 * Real.exp (2 * (a + b) * Δt * N) * B₀) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          exact implicit_lagged_energy_gronwall_le ha hb hΔt hα0 hα1 hstep_a hE hD hQ hR hstep
            hn.1 hn.2
        _ = (N : ℝ) * (2 * Real.exp (2 * (a + b) * Δt * N) * B₀) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hab_mul := mul_le_mul_of_nonneg_left hsumE (mul_nonneg (add_nonneg ha hb) hΔt)
    calc
      E N + (∑ n ∈ Finset.Icc 1 N, D n) + (1 - α) * (∑ n ∈ Finset.Icc 1 N, Q n) ≤
          B₀ + (a + b) * Δt * ∑ n ∈ Finset.Icc 1 N, E n := hsum
      _ ≤ B₀ + (a + b) * Δt * ((N : ℝ) * (2 * Real.exp (2 * (a + b) * Δt * N) * B₀)) := by linarith
      _ = (1 + 2 * (a + b) * Δt * N * Real.exp (2 * (a + b) * Δt * N)) * B₀ := by ring

/-- If sequences $E, D, Q, R : \mathbb{N} \to \mathbb{R}$ satisfy $a, b, \Delta t \ge 0$,
$0 \le \alpha \le 1$, $a \Delta t \le \frac{1}{2}$, $E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$,
$D_n, R_n \ge 0$ for $1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le a \Delta t E_n + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then
$\sum_{n=1}^N D_n \le \bigl(1 + 2 (a + b) \Delta t N \exp(2 (a + b) \Delta t N)\bigr)
\bigl((1 + b \Delta t) E_0 + \alpha Q_0 + \sum_{n=1}^N R_n\bigr)$. -/
theorem implicit_lagged_diss_only_sum_le {E D Q R : ℕ → ℝ} {a b Δt α : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔt : 0 ≤ Δt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hstep_a : a * Δt ≤ 1 / 2)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        a * Δt * E n + b * Δt * E (n - 1) + α * Q (n - 1) + R n) :
    ∑ n ∈ Finset.Icc 1 N, D n ≤
      (1 + 2 * (a + b) * Δt * N * Real.exp (2 * (a + b) * Δt * N)) *
        ((1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n) := by
  have hsum := implicit_lagged_dissipation_sum_le ha hb hΔt hα0 hα1 hstep_a hE hD hQ hR hstep
  have hQN : 0 ≤ (1 - α) * ∑ n ∈ Finset.Icc 1 N, Q n :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun n _ ↦ hQ n)
  linarith [hE N]

/-- If sequences $E, D, Q, R : \mathbb{N} \to \mathbb{R}$ satisfy $a, b, \Delta t \ge 0$,
$0 \le \alpha < 1$, $a \Delta t \le \frac{1}{2}$, $E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$,
$D_n, R_n \ge 0$ for $1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le a \Delta t E_n + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then
$\sum_{n=1}^N Q_n \le (1 - \alpha)^{-1}
\bigl(1 + 2 (a + b) \Delta t N \exp(2 (a + b) \Delta t N)\bigr)
\bigl((1 + b \Delta t) E_0 + \alpha Q_0 + \sum_{n=1}^N R_n\bigr)$. -/
theorem implicit_lagged_quad_sum_le {E D Q R : ℕ → ℝ} {a b Δt α : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔt : 0 ≤ Δt) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hstep_a : a * Δt ≤ 1 / 2)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        a * Δt * E n + b * Δt * E (n - 1) + α * Q (n - 1) + R n) :
    ∑ n ∈ Finset.Icc 1 N, Q n ≤
      (1 - α)⁻¹ * (1 + 2 * (a + b) * Δt * N * Real.exp (2 * (a + b) * Δt * N)) *
        ((1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n) := by
  have hsum := implicit_lagged_dissipation_sum_le ha hb hΔt hα0 hα1.le hstep_a hE hD hQ hR hstep
  have hsub_pos : 0 < 1 - α := by linarith
  have hle : (1 - α) * ∑ n ∈ Finset.Icc 1 N, Q n ≤
      (1 + 2 * (a + b) * Δt * N * Real.exp (2 * (a + b) * Δt * N)) *
        ((1 + b * Δt) * E 0 + α * Q 0 + ∑ n ∈ Finset.Icc 1 N, R n) := by
    linarith [hE N, Finset.sum_nonneg hD]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsub_pos.le)
  rwa [inv_mul_cancel_left₀ hsub_pos.ne', ← mul_assoc] at hmul

end ImplicitLaggedEnergyGronwall

section UnconditionalUniformGridGronwall

private lemma mul_sqrt_le_inv_four_mul_add_mul_sq {T E G : ℝ} (hT : 0 < T) (hE : 0 ≤ E) :
    G * Real.sqrt E ≤ (4 * T)⁻¹ * E + T * G ^ 2 := by
  have hy := mul_le_quarter_sq_add_sq ((Real.sqrt T)⁻¹ * Real.sqrt E) (Real.sqrt T * G)
  have hsqrtT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsqrtE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hlhs : ((Real.sqrt T)⁻¹ * Real.sqrt E) * (Real.sqrt T * G) = G * Real.sqrt E := by
    field_simp [hsqrtT_ne]
  have hrhs1 : (1 / 4 : ℝ) * ((Real.sqrt T)⁻¹ * Real.sqrt E) ^ 2 = (4 * T)⁻¹ * E := by
    rw [mul_pow, inv_pow, hsqrtT, hsqrtE]
    ring
  have hrhs2 : (Real.sqrt T * G) ^ 2 = T * G ^ 2 := by rw [mul_pow, hsqrtT]
  linarith

private lemma uniform_grid_reduction {E D Q G R : ℕ → ℝ} {T b α : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 1 ≤ N) (hb : 0 ≤ b) (hα1 : α ≤ 1)
    (hE : ∀ n, 0 ≤ E n) (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        (T / N) * G n * Real.sqrt (E n) + b * (T / N) * E (n - 1) + α * Q (n - 1) + R n) :
    (0 ≤ T / N) ∧ ((4 * T)⁻¹ * (T / N) ≤ 1 / 2) ∧
      (2 * ((4 * T)⁻¹ + b) * (T / N) * N = 1 / 2 + 2 * b * T) ∧
      (∀ n ∈ Finset.Icc 1 N, 0 ≤ T * (T / N) * G n ^ 2 + R n) ∧
      (∀ n ∈ Finset.Icc 1 N,
        E n - E (n - 1) + D n + Q n ≤
          (4 * T)⁻¹ * (T / N) * E n + b * (T / N) * E (n - 1) + α * Q (n - 1) +
            (T * (T / N) * G n ^ 2 + R n)) ∧
      ((1 + b * (T / N)) * E 0 + α * Q 0 +
          ∑ n ∈ Finset.Icc 1 N, (T * (T / N) * G n ^ 2 + R n) ≤
        max (1 + b * T) T *
          (E 0 + Q 0 + (T / N) * (∑ n ∈ Finset.Icc 1 N, G n ^ 2) + ∑ n ∈ Finset.Icc 1 N, R n)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΔt_pos : 0 < T / (N : ℝ) := div_pos hT hNpos
  have hΔt_le_T : T / (N : ℝ) ≤ T := div_le_self hT.le hN1
  have hΔt_mul_N : T / (N : ℝ) * N = T := div_mul_cancel₀ T hNpos.ne'
  have hc : (4 * T)⁻¹ * T = (1 / 4 : ℝ) := by field_simp [hT.ne']
  refine ⟨hΔt_pos.le, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hΔt_le_T (by positivity : 0 ≤ (4 * T)⁻¹)]
  · calc
      2 * ((4 * T)⁻¹ + b) * (T / N) * N = 2 * ((4 * T)⁻¹ + b) * (T / N * N) := by ring
      _ = 2 * ((4 * T)⁻¹ * T) + 2 * b * T := by
        rw [hΔt_mul_N]
        ring
      _ = 1 / 2 + 2 * b * T := by
        rw [hc]
        ring
  · intro n hn
    have hRn := hR n hn
    positivity
  · intro n hn
    linarith [hstep n hn, mul_le_mul_of_nonneg_left
      (mul_sqrt_le_inv_four_mul_add_mul_sq hT (hE n) (G := G n)) hΔt_pos.le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hM1 : 1 + b * (T / N) ≤ max (1 + b * T) T :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hΔt_le_T hb) 1).trans (le_max_left _ _)
    have hMT : T ≤ max (1 + b * T) T := le_max_right _ _
    have hM1_one : 1 ≤ max (1 + b * T) T :=
      (le_add_of_nonneg_right (mul_nonneg hb hT.le)).trans (le_max_left _ _)
    have h3 : T * (T / N) * ∑ n ∈ Finset.Icc 1 N, G n ^ 2 ≤
        max (1 + b * T) T * ((T / N) * ∑ n ∈ Finset.Icc 1 N, G n ^ 2) := by
      rw [mul_assoc T (T / N)]
      exact mul_le_mul_of_nonneg_right hMT
        (mul_nonneg hΔt_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h4 : ∑ n ∈ Finset.Icc 1 N, R n ≤ max (1 + b * T) T * ∑ n ∈ Finset.Icc 1 N, R n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM1_one (Finset.sum_nonneg hR)
    linarith [mul_le_mul_of_nonneg_right hM1 (hE 0),
      mul_le_mul_of_nonneg_right (hα1.trans hM1_one) (hQ 0)]

/-- **Unconditional uniform-grid linear-forcing discrete energy Grönwall bound**: on a uniform
partition $\Delta t = T / N$ of $[0, T]$ with $T > 0$ and $1 \le N$ (with zero smallness
restriction on $\Delta t$), if sequences $E, D, Q, G, R : \mathbb{N} \to \mathbb{R}$ satisfy
$b \ge 0$, $0 \le \alpha \le 1$, $E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$, $D_n, R_n \ge 0$ for
$1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le \Delta t G_n \sqrt{E_n} + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then for every $1 \le m \le N$,
$E_m \le 2 \exp\bigl(\frac{1}{2} + 2 b T\bigr) \max(1 + b T, T)
\bigl(E_0 + Q_0 + \Delta t \sum_{n=1}^N G_n^2 + \sum_{n=1}^N R_n\bigr)$. -/
theorem unconditional_uniform_grid_energy_gronwall_le {E D Q G R : ℕ → ℝ} {T b α : ℝ} {m N : ℕ}
    (hT : 0 < T) (hN : 1 ≤ N) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        (T / N) * G n * Real.sqrt (E n) + b * (T / N) * E (n - 1) + α * Q (n - 1) + R n)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    E m ≤ 2 * Real.exp (1 / 2 + 2 * b * T) * max (1 + b * T) T *
      (E 0 + Q 0 + (T / N) * (∑ n ∈ Finset.Icc 1 N, G n ^ 2) + ∑ n ∈ Finset.Icc 1 N, R n) := by
  obtain ⟨hΔt, ha_step, hexp_eq, hR', hstep', hdata⟩ :=
    uniform_grid_reduction hT hN hb hα1 hE hQ hR hstep
  have hgron := implicit_lagged_energy_gronwall_le (by positivity) hb hΔt hα0 hα1 ha_step
    hE hD hQ hR' hstep' hm1 hmN
  rw [hexp_eq] at hgron
  exact (hgron.trans (mul_le_mul_of_nonneg_left hdata (by positivity))).trans_eq (by ring)

/-- **Unconditional uniform-grid cumulative dissipation discrete energy Grönwall bound**: on a
uniform partition $\Delta t = T / N$ of $[0, T]$ with $T > 0$ and $1 \le N$ (with zero smallness
restriction on $\Delta t$), if sequences $E, D, Q, G, R : \mathbb{N} \to \mathbb{R}$ satisfy
$b \ge 0$, $0 \le \alpha \le 1$, $E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$, $D_n, R_n \ge 0$ for
$1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le \Delta t G_n \sqrt{E_n} + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then
$E_N + \sum_{n=1}^N D_n + (1 - \alpha) \sum_{n=1}^N Q_n \le
\bigl(1 + (\frac{1}{2} + 2 b T) \exp(\frac{1}{2} + 2 b T)\bigr) \max(1 + b T, T)
\bigl(E_0 + Q_0 + \Delta t \sum_{n=1}^N G_n^2 + \sum_{n=1}^N R_n\bigr)$. -/
theorem unconditional_uniform_grid_dissipation_sum_le {E D Q G R : ℕ → ℝ} {T b α : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 1 ≤ N) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        (T / N) * G n * Real.sqrt (E n) + b * (T / N) * E (n - 1) + α * Q (n - 1) + R n) :
    E N + (∑ n ∈ Finset.Icc 1 N, D n) + (1 - α) * (∑ n ∈ Finset.Icc 1 N, Q n) ≤
      (1 + (1 / 2 + 2 * b * T) * Real.exp (1 / 2 + 2 * b * T)) * max (1 + b * T) T *
        (E 0 + Q 0 + (T / N) * (∑ n ∈ Finset.Icc 1 N, G n ^ 2) +
          ∑ n ∈ Finset.Icc 1 N, R n) := by
  obtain ⟨hΔt, ha_step, hexp_eq, hR', hstep', hdata⟩ :=
    uniform_grid_reduction hT hN hb hα1 hE hQ hR hstep
  have hsum := implicit_lagged_dissipation_sum_le (by positivity) hb hΔt hα0 hα1 ha_step
    hE hD hQ hR' hstep'
  rw [hexp_eq] at hsum
  have hpref : 0 ≤ 1 + (1 / 2 + 2 * b * T) * Real.exp (1 / 2 + 2 * b * T) := by positivity
  exact (hsum.trans (mul_le_mul_of_nonneg_left hdata hpref)).trans_eq (by ring)

/-- On a uniform partition $\Delta t = T / N$ of $[0, T]$ with $T > 0$ and $1 \le N$, if sequences
$E, D, Q, G, R : \mathbb{N} \to \mathbb{R}$ satisfy $b \ge 0$, $0 \le \alpha \le 1$,
$E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$, $D_n, R_n \ge 0$ for $1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le \Delta t G_n \sqrt{E_n} + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then
$\sum_{n=1}^N D_n \le
\bigl(1 + (\frac{1}{2} + 2 b T) \exp(\frac{1}{2} + 2 b T)\bigr) \max(1 + b T, T)
\bigl(E_0 + Q_0 + \Delta t \sum_{n=1}^N G_n^2 + \sum_{n=1}^N R_n\bigr)$. -/
theorem unconditional_uniform_grid_diss_only_sum_le {E D Q G R : ℕ → ℝ} {T b α : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 1 ≤ N) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        (T / N) * G n * Real.sqrt (E n) + b * (T / N) * E (n - 1) + α * Q (n - 1) + R n) :
    ∑ n ∈ Finset.Icc 1 N, D n ≤
      (1 + (1 / 2 + 2 * b * T) * Real.exp (1 / 2 + 2 * b * T)) * max (1 + b * T) T *
        (E 0 + Q 0 + (T / N) * (∑ n ∈ Finset.Icc 1 N, G n ^ 2) +
          ∑ n ∈ Finset.Icc 1 N, R n) := by
  have hsum := unconditional_uniform_grid_dissipation_sum_le hT hN hb hα0 hα1 hE hD hQ hR hstep
  have hQN : 0 ≤ (1 - α) * ∑ n ∈ Finset.Icc 1 N, Q n :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun n _ ↦ hQ n)
  linarith [hE N]

/-- On a uniform partition $\Delta t = T / N$ of $[0, T]$ with $T > 0$ and $1 \le N$, if sequences
$E, D, Q, G, R : \mathbb{N} \to \mathbb{R}$ satisfy $b \ge 0$, $0 \le \alpha < 1$,
$E_n, Q_n \ge 0$ for all $n \in \mathbb{N}$, $D_n, R_n \ge 0$ for $1 \le n \le N$, and
$E_n - E_{n-1} + D_n + Q_n \le \Delta t G_n \sqrt{E_n} + b \Delta t E_{n-1} + \alpha Q_{n-1} + R_n$
for $1 \le n \le N$, then
$\sum_{n=1}^N Q_n \le (1 - \alpha)^{-1}
\bigl(1 + (\frac{1}{2} + 2 b T) \exp(\frac{1}{2} + 2 b T)\bigr) \max(1 + b T, T)
\bigl(E_0 + Q_0 + \Delta t \sum_{n=1}^N G_n^2 + \sum_{n=1}^N R_n\bigr)$. -/
theorem unconditional_uniform_grid_quad_sum_le {E D Q G R : ℕ → ℝ} {T b α : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 1 ≤ N) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n ∈ Finset.Icc 1 N, 0 ≤ D n)
    (hQ : ∀ n, 0 ≤ Q n) (hR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ R n)
    (hstep : ∀ n ∈ Finset.Icc 1 N,
      E n - E (n - 1) + D n + Q n ≤
        (T / N) * G n * Real.sqrt (E n) + b * (T / N) * E (n - 1) + α * Q (n - 1) + R n) :
    ∑ n ∈ Finset.Icc 1 N, Q n ≤
      (1 - α)⁻¹ *
        ((1 + (1 / 2 + 2 * b * T) * Real.exp (1 / 2 + 2 * b * T)) * max (1 + b * T) T) *
        (E 0 + Q 0 + (T / N) * (∑ n ∈ Finset.Icc 1 N, G n ^ 2) +
          ∑ n ∈ Finset.Icc 1 N, R n) := by
  have hsum := unconditional_uniform_grid_dissipation_sum_le hT hN hb hα0 hα1.le hE hD hQ hR hstep
  have hsub_pos : 0 < 1 - α := by linarith
  have hle : (1 - α) * ∑ n ∈ Finset.Icc 1 N, Q n ≤
      (1 + (1 / 2 + 2 * b * T) * Real.exp (1 / 2 + 2 * b * T)) * max (1 + b * T) T *
        (E 0 + Q 0 + (T / N) * (∑ n ∈ Finset.Icc 1 N, G n ^ 2) +
          ∑ n ∈ Finset.Icc 1 N, R n) := by
    linarith [hE N, Finset.sum_nonneg hD]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsub_pos.le)
  rwa [inv_mul_cancel_left₀ hsub_pos.ne', ← mul_assoc] at hmul

end UnconditionalUniformGridGronwall

section NonnegForcingDiscreteGronwall

private lemma discrete_gronwall_nonneg_forcing_exp_sum_aux {a b c d : ℕ → ℝ} {τ C A₀ : ℝ}
    (hτ : 0 ≤ τ) (hCA₀ : C ≤ A₀) (hA₀ : 0 ≤ A₀) (ha0 : a 0 ≤ A₀)
    (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ d n)
    (hle : ∀ m ≥ 1, a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      τ * ∑ n ∈ Finset.range m, a n * d n + τ * ∑ n ∈ Finset.range m, c n + C) :
    ∀ m ≥ 1, a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      Real.exp (τ * ∑ n ∈ Finset.range m, d n) * (τ * ∑ n ∈ Finset.range m, c n + A₀) := by
  intro m hm
  let A : ℝ := τ * ∑ n ∈ Finset.range m, c n + A₀
  have hc_sum_nonneg : 0 ≤ ∑ n ∈ Finset.range m, c n := Finset.sum_nonneg fun n _ ↦ hc n
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hτ hc_sum_nonneg) hA₀
  have hprod : ∀ n ≤ m, a n ≤ A * ∏ k ∈ Finset.range n, (1 + τ * d k) := fun n hnm ↦ by
    refine discrete_gronwall_prod (β := fun k ↦ τ * d k)
      (fun k _ ↦ mul_nonneg hτ (hd k)) fun r hrn ↦ ?_
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa [Finset.range_zero, Finset.sum_empty, add_zero, A] using
        le_add_of_nonneg_of_le (mul_nonneg hτ hc_sum_nonneg) ha0
    · have hb_nonneg : 0 ≤ τ * ∑ k ∈ Finset.range r, b (k + 1) :=
        mul_nonneg hτ (Finset.sum_nonneg fun k _ ↦ hb (k + 1))
      have hc_mono : ∑ k ∈ Finset.range r, c k ≤ ∑ k ∈ Finset.range m, c k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hrn.trans hnm))
          fun k _ _ ↦ hc k
      have hr_le := hle r hrpos
      have hmul_sum : τ * ∑ k ∈ Finset.range r, a k * d k =
          ∑ k ∈ Finset.range r, (τ * d k) * a k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [mul_le_mul_of_nonneg_left hc_mono hτ]
  have hm_le := hle m hm
  have hsum_d : τ * ∑ n ∈ Finset.range m, a n * d n ≤
      ∑ n ∈ Finset.range m, (τ * d n) * (A * ∏ k ∈ Finset.range n, (1 + τ * d k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnm : n ≤ m := (Finset.mem_range.mp hn).le
    calc τ * (a n * d n) = (τ * d n) * a n := by ring
      _ ≤ (τ * d n) * (A * ∏ k ∈ Finset.range n, (1 + τ * d k)) :=
          mul_le_mul_of_nonneg_left (hprod n hnm) (mul_nonneg hτ (hd n))
  have hprod_le : a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      A * ∏ n ∈ Finset.range m, (1 + τ * d n) := by
    have h1 : a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
        A + ∑ n ∈ Finset.range m, (τ * d n) * (A * ∏ k ∈ Finset.range n, (1 + τ * d k)) := by
      dsimp only [A]; linarith
    exact h1.trans_eq (add_sum_mul_prod_one_add_eq A (fun k ↦ τ * d k) m)
  have hexp : ∏ n ∈ Finset.range m, (1 + τ * d n) ≤ Real.exp (τ * ∑ n ∈ Finset.range m, d n) := by
    rw [Finset.mul_sum]
    exact prod_one_add_le_exp_sum fun n _ ↦ mul_nonneg hτ (hd n)
  exact (hprod_le.trans (mul_le_mul_of_nonneg_left hexp hA)).trans_eq (mul_comm A _)

/-- **Discrete Grönwall inequality with non-negative cumulative dissipation and forcing**: for
non-negative sequences $a, b, c, d : \mathbb{N} \to \mathbb{R}$ and scalars $\tau, C \ge 0$, if
$a_m + \tau \sum_{n=0}^{m-1} b_{n+1} \le \tau \sum_{n=0}^{m-1} a_n d_n +
\tau \sum_{n=0}^{m-1} c_n + C$ for all $m \ge 1$, then
$a_m + \tau \sum_{n=0}^{m-1} b_{n+1} \le
\exp\bigl(\tau \sum_{n=0}^{m-1} d_n\bigr)\bigl(\tau \sum_{n=0}^{m-1} c_n + (C + a_0)\bigr)$
for all $m \ge 1$. -/
theorem discrete_gronwall_nonneg_forcing_exp_sum {a b c d : ℕ → ℝ} {τ C : ℝ}
    (hτ : 0 ≤ τ) (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ d n)
    (hle : ∀ m ≥ 1, a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      τ * ∑ n ∈ Finset.range m, a n * d n + τ * ∑ n ∈ Finset.range m, c n + C) :
    ∀ m ≥ 1, a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      Real.exp (τ * ∑ n ∈ Finset.range m, d n) *
        (τ * ∑ n ∈ Finset.range m, c n + (C + a 0)) :=
  discrete_gronwall_nonneg_forcing_exp_sum_aux hτ (le_add_of_nonneg_right (ha 0))
    (add_nonneg hC (ha 0)) (le_add_of_nonneg_left hC) hb hc hd hle

/-- Tightened **discrete Grönwall inequality with non-negative cumulative dissipation and forcing**
under the initial bound $a_0 \le C$: for non-negative sequences $a, b, c, d : \mathbb{N} \to
\mathbb{R}$ and $\tau \ge 0$ with $a_0 \le C$, if
$a_m + \tau \sum_{n=0}^{m-1} b_{n+1} \le \tau \sum_{n=0}^{m-1} a_n d_n +
\tau \sum_{n=0}^{m-1} c_n + C$ for all $m \ge 1$, then
$a_m + \tau \sum_{n=0}^{m-1} b_{n+1} \le
\exp\bigl(\tau \sum_{n=0}^{m-1} d_n\bigr)\bigl(\tau \sum_{n=0}^{m-1} c_n + C\bigr)$
for all $m \ge 1$. -/
theorem discrete_gronwall_nonneg_forcing_exp_sum_of_le {a b c d : ℕ → ℝ} {τ C : ℝ}
    (hτ : 0 ≤ τ) (ha0 : a 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ d n)
    (hle : ∀ m ≥ 1, a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      τ * ∑ n ∈ Finset.range m, a n * d n + τ * ∑ n ∈ Finset.range m, c n + C) :
    ∀ m ≥ 1, a m + τ * ∑ n ∈ Finset.range m, b (n + 1) ≤
      Real.exp (τ * ∑ n ∈ Finset.range m, d n) * (τ * ∑ n ∈ Finset.range m, c n + C) :=
  discrete_gronwall_nonneg_forcing_exp_sum_aux hτ le_rfl ((ha 0).trans ha0) ha0 hb hc hd hle

end NonnegForcingDiscreteGronwall

