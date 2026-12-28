module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Sabach--Shtern Linear-Rate Recurrence Lemma

This module formalizes the Sabach--Shtern recurrence lemma (Sabach--Shtern 2017, Lemma 3;
Leu\c{s}tean--Pinto 2024, Lemma 2.8) establishing $O(1 / (n + J))$ linear decay for nonnegative
real sequences satisfying
\[
  s_{n+1} \le (1 - \gamma a_{n+1}) s_n + (a_n - a_{n+1}) c_n
  \qquad \text{with } a_n = \frac{N}{\gamma (n + J)},
\]
together with an equality witness and a counterexample showing that $N \ge 2$ cannot in general
be weakened to $N \ge 1$. The theorem uses $J \ge N$ as a sufficient hypothesis; these witnesses
do not establish its necessity.

## Main declarations

- `sabachShtern_le`: quantitative $O(1 / (n + J))$ upper bound
  $s_n \le \frac{J L}{\gamma (n + J)}$ for all $n \in \mathbb{N}$.
- `sabachShtern_positive_witness`: active witness with $N = 2$, $J = 2$, $\gamma = 1$, $L = 1$,
  $c_n = 1$, and $s_n = \frac{2}{n + 2}$ satisfying all hypotheses and attaining the bound
  with equality at every $n \in \mathbb{N}$.
- `sabachShtern_sharpness_n_one`: sharpness counterexample showing that for $N = 1$, $J = 2$,
  $\gamma = 1$, $L = 1$, $c_n = 1$, $s_0 = 1$, $s_1 = \frac{5}{6}$, and $s_n = 0$ ($n \ge 2$),
  the recurrence holds yet $s_1 = \frac{5}{6} > \frac{2}{3} = \frac{J L}{\gamma (1 + J)}$.

## References

* Paulo Firmino, Laurentiu Leustean, *Quantitative results on a generalized viscosity
  approximation method*, arXiv:2512.09968 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SabachShtern

/-- **Sabach--Shtern Recurrence Lemma**: let $L > 0$, $J \ge N \ge 2$, $\gamma \in (0, 1]$, and
$a_n = \frac{N}{\gamma (n + J)}$ for all $n \in \mathbb{N}$. If $(c_n)$ is bounded above by $L$,
$s_0 \le L$, and $s_{n+1} \le (1 - \gamma a_{n+1}) s_n + (a_n - a_{n+1}) c_n$ for every
$n \in \mathbb{N}$, then $s_n \le \frac{J L}{\gamma (n + J)}$ for all $n \in \mathbb{N}$. -/
theorem sabachShtern_le {s c : ℕ → ℝ} {L γ : ℝ} {J N : ℕ}
    (hL : 0 < L) (hN : 2 ≤ N) (hJN : N ≤ J) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hc : ∀ n, c n ≤ L) (hs₀ : s 0 ≤ L)
    (hrec : ∀ n, s (n + 1) ≤
      (1 - γ * ((N : ℝ) / (γ * (((n + 1 : ℕ) : ℝ) + (J : ℝ))))) * s n +
        ((N : ℝ) / (γ * ((n : ℝ) + (J : ℝ))) -
          (N : ℝ) / (γ * (((n + 1 : ℕ) : ℝ) + (J : ℝ)))) * c n)
    (n : ℕ) :
    s n ≤ (J : ℝ) * L / (γ * ((n : ℝ) + (J : ℝ))) := by
  induction n with
  | zero =>
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    rw [Nat.cast_zero, zero_add]
    calc s 0 ≤ L := hs₀
      _ = L / 1 := (div_one L).symm
      _ ≤ L / γ := div_le_div_of_nonneg_left hL.le hγ₀ hγ₁
      _ = (J : ℝ) * L / (γ * (J : ℝ)) := by field_simp
  | succ k ih =>
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hJge2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 2 ≤ J)
    have hNJ : (N : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJN
    have hkJ : (0 : ℝ) < (k : ℝ) + (J : ℝ) := by positivity
    have hk1J : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + (J : ℝ) := by positivity
    have hcoeff_nonneg :
        0 ≤ 1 - γ * ((N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ)))) := by
      have hsimp : γ * ((N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ)))) =
          (N : ℝ) / (((k + 1 : ℕ) : ℝ) + (J : ℝ)) := by
        field_simp
      rw [hsimp, sub_nonneg, div_le_one hk1J]
      push_cast
      linarith
    have hdiff_nonneg :
        0 ≤ (N : ℝ) / (γ * ((k : ℝ) + (J : ℝ))) -
          (N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ))) := by
      refine sub_nonneg.mpr (div_le_div_of_nonneg_left hNpos.le (by positivity) ?_)
      gcongr
      omega
    have hstep1 := mul_le_mul_of_nonneg_left ih hcoeff_nonneg
    have hstep2 := mul_le_mul_of_nonneg_left (hc k) hdiff_nonneg
    have hcomb :
        (1 - γ * ((N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ))))) *
            ((J : ℝ) * L / (γ * ((k : ℝ) + (J : ℝ)))) +
          ((N : ℝ) / (γ * ((k : ℝ) + (J : ℝ))) -
            (N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ)))) * L ≤
          (J : ℝ) * L / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ))) := by
      have hgap : (N : ℝ) ≤ (J : ℝ) * ((N : ℝ) - 1) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have hnum : (J : ℝ) * (((k : ℝ) + (J : ℝ) + 1) - (N : ℝ)) + (N : ℝ) ≤
          (J : ℝ) * ((k : ℝ) + (J : ℝ)) := by linarith
      have hden_pos : 0 < γ * ((k : ℝ) + (J : ℝ)) * ((k : ℝ) + (J : ℝ) + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hnum hL.le
      have hdiv : ((J : ℝ) * (((k : ℝ) + (J : ℝ) + 1) - (N : ℝ)) + (N : ℝ)) * L /
            (γ * ((k : ℝ) + (J : ℝ)) * ((k : ℝ) + (J : ℝ) + 1)) ≤
          ((J : ℝ) * ((k : ℝ) + (J : ℝ))) * L /
            (γ * ((k : ℝ) + (J : ℝ)) * ((k : ℝ) + (J : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hmul hden_pos.le
      have hlhs : (1 - γ * ((N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ))))) *
            ((J : ℝ) * L / (γ * ((k : ℝ) + (J : ℝ)))) +
          ((N : ℝ) / (γ * ((k : ℝ) + (J : ℝ))) -
            (N : ℝ) / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ)))) * L =
          ((J : ℝ) * (((k : ℝ) + (J : ℝ) + 1) - (N : ℝ)) + (N : ℝ)) * L /
            (γ * ((k : ℝ) + (J : ℝ)) * ((k : ℝ) + (J : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      have hrhs : ((J : ℝ) * ((k : ℝ) + (J : ℝ))) * L /
            (γ * ((k : ℝ) + (J : ℝ)) * ((k : ℝ) + (J : ℝ) + 1)) =
          (J : ℝ) * L / (γ * (((k + 1 : ℕ) : ℝ) + (J : ℝ))) := by
        push_cast
        field_simp
        ring
      rw [← hlhs, hrhs] at hdiv
      exact hdiv
    exact (hrec k).trans ((add_le_add hstep1 hstep2).trans hcomb)

end SabachShtern

section Witnesses

/-- Positive witness for `sabachShtern_le` with $N = 2$, $J = 2$, $\gamma = 1$, $L = 1$,
$c_n = 1$, and $s_n = \frac{2}{n + 2}$, satisfying all hypotheses and attaining the
Sabach--Shtern bound with equality at every $n \in \mathbb{N}$. -/
theorem sabachShtern_positive_witness :
    let s : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
    let c : ℕ → ℝ := fun _ ↦ 1
    (∀ n, 0 ≤ s n) ∧ s 0 ≤ 1 ∧ (∀ n, c n ≤ 1) ∧
      (∀ n, s (n + 1) ≤ (1 - 1 * ((2 : ℝ) / (1 * (((n + 1 : ℕ) : ℝ) + 2)))) * s n +
        ((2 : ℝ) / (1 * ((n : ℝ) + 2)) -
          (2 : ℝ) / (1 * (((n + 1 : ℕ) : ℝ) + 2))) * c n) ∧
      ∀ n, s n = (2 : ℝ) * 1 / (1 * ((n : ℝ) + 2)) := by
  intro s c
  refine ⟨fun n ↦ by dsimp [s]; positivity, by norm_num [s], fun _ ↦ le_rfl, fun n ↦ ?_,
    fun n ↦ by simp [s]⟩
  dsimp only [s, c]
  push_cast
  have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hrhs : (1 - 1 * (2 / (1 * ((n : ℝ) + 1 + 2)))) * (2 / ((n : ℝ) + 2)) +
      (2 / (1 * ((n : ℝ) + 2)) - 2 / (1 * ((n : ℝ) + 1 + 2))) * 1 =
      (2 * (n : ℝ) + 4) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    field_simp
    ring
  have hlhs : 2 / ((n : ℝ) + 1 + 2) = 2 / ((n : ℝ) + 3) := by ring
  rw [hlhs, hrhs, div_le_div_iff₀ h2 (mul_pos h1 h2)]
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Sharpness witness for $N \ge 2$ in `sabachShtern_le`: when $N = 1$, $J = 2$, $\gamma = 1$,
$L = 1$, $c_n = 1$, and $s_0 = 1$, $s_1 = \frac{5}{6}$, $s_n = 0$ ($n \ge 2$), the recurrence holds
at every $n \in \mathbb{N}$ yet $s_1 = \frac{5}{6} > \frac{2}{3} = \frac{J L}{\gamma(1 + J)}$. -/
theorem sabachShtern_sharpness_n_one :
    let s : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 5 / 6 else 0
    let c : ℕ → ℝ := fun _ ↦ 1
    (∀ n, 0 ≤ s n) ∧ s 0 ≤ 1 ∧ (∀ n, c n ≤ 1) ∧
      (∀ n, s (n + 1) ≤ (1 - 1 * ((1 : ℝ) / (1 * (((n + 1 : ℕ) : ℝ) + 2)))) * s n +
        ((1 : ℝ) / (1 * ((n : ℝ) + 2)) -
          (1 : ℝ) / (1 * (((n + 1 : ℕ) : ℝ) + 2))) * c n) ∧
      (2 : ℝ) * 1 / (1 * ((1 : ℝ) + 2)) < s 1 := by
  intro s c
  refine ⟨fun n ↦ ?_, by norm_num [s], fun _ ↦ le_rfl, fun n ↦ ?_, by norm_num [s]⟩
  · rcases n with _ | _ | _ <;> simp [s]; norm_num
  · rcases n with _ | _ | k
    · simp [s, c]; norm_num
    · simp [s, c]; norm_num
    · have h0 : s (k + 2) = 0 := by simp [s]
      have h1 : s (k + 3) = 0 := by simp [s]
      rw [h0, h1]
      dsimp only [c]
      have hd1 : (0 : ℝ) < 1 * (((k + 2 : ℕ) : ℝ) + 2) := by positivity
      have hdiff : 0 ≤ 1 / (1 * (((k + 2 : ℕ) : ℝ) + 2)) -
          1 / (1 * (((k + 3 : ℕ) : ℝ) + 2)) := by
        refine sub_nonneg.mpr (one_div_le_one_div_of_le hd1 ?_)
        push_cast
        linarith
      linarith

end Witnesses
