module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Averaging Theory for Discrete-Time Difference Equations
Finite- and infinite-horizon averaging theory for discrete-time Euler-scaled difference equations
$x_{k+1} = x_k + \varepsilon f(k, x_k, \varepsilon)$ on real normed spaces (Bai–Fu–Sastry 1988;
Plotnikov–Plotnikova–Yarovoi 2004):

1. **Orbits and discrete Grönwall** (`eulerOrbit`, `avgEulerOrbit`, `le_pow_of_discrete_gronwall`,
   `le_exp_of_discrete_gronwall`): trajectories, shift/telescoping formulas, and finite-horizon
   specializations of `Mathlib.Analysis.ODE.DiscreteGronwall`.
2. **Finite-horizon averaging** (`tendsto_eulerOrbit_sub_avgEulerOrbit_of_averaging`,
   `eulerOrbit_sub_avgEulerOrbit_le_mul_of_periodic`): uniform $\Psi(\varepsilon) \to 0$ closeness
   and $O(\varepsilon)$ sharpening under $p$-periodicity with zero mean discrepancy.
3. **Infinite-horizon stability and closeness** (`eulerOrbit_infinite_horizon_of_averaging`,
   `eulerOrbit_infinite_horizon_of_periodic`,
   `eulerOrbit_sub_avgEulerOrbit_infinite_horizon_of_periodic`): local exponential stability lifts
   to perturbed decay; incremental contraction yields uniform $O(\varepsilon)$ closeness.
4. **Non-vacuity and sharpness witnesses** (`alternatingLinearField`, `invSqrtStepField`): an
   alternating $2$-periodic linear scalar system and the $(k+1)^{-1/2}$ sharpness witness.

## Main declarations
- Orbits: `Dynamics.eulerOrbit`, `Dynamics.eulerOrbit_add`, `Dynamics.eulerOrbit_sub_eq_smul_sum`,
  `Dynamics.avgEulerOrbit`, `Dynamics.avgEulerOrbit_eq_iterate`, `Dynamics.avgEulerOrbit_add`,
  `Dynamics.avgEulerOrbit_sub_eq_smul_sum` (with `_def`/`_zero`/`_succ` APIs).
- Grönwall: `Dynamics.one_add_pow_le_exp_mul`, `Dynamics.one_sub_pow_le_exp_neg_mul`,
  `Dynamics.one_sub_mul_pow_le_exp_neg_mul`, `Dynamics.le_pow_of_discrete_gronwall`,
  `Dynamics.le_exp_of_discrete_gronwall`.
- Finite-horizon: `Dynamics.tendsto_eulerOrbit_shift_sub_avgEulerOrbit_of_averaging`,
  `Dynamics.tendsto_eulerOrbit_sub_avgEulerOrbit_of_averaging`,
  `Dynamics.eulerOrbit_shift_sub_avgEulerOrbit_le_mul_of_periodic`,
  `Dynamics.eulerOrbit_sub_avgEulerOrbit_le_mul_of_periodic`.
- Infinite-horizon: `Dynamics.eulerOrbit_infinite_horizon_of_averaging`,
  `Dynamics.eulerOrbit_infinite_horizon_of_periodic`,
  `Dynamics.eulerOrbit_sub_avgEulerOrbit_infinite_horizon_of_periodic`.
- Witnesses: `Dynamics.alternatingLinearField`,
  `Dynamics.eulerOrbit_alternatingLinear_infinite_horizon`,
  `Dynamics.eulerOrbit_sub_avgEulerOrbit_alternatingLinear_infinite_horizon`,
  `Dynamics.eulerOrbit_alternatingLinear_zero_one`, `Dynamics.invSqrtStepField`,
  `Dynamics.invSqrtStepField_satisfies_averaging`, `Dynamics.eulerOrbit_invSqrtStep_ge_sqrt`,
  `Dynamics.not_linear_bound_invSqrtStep`.

## References
* Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, Frank Allgöwer,
  *Event-Triggered Discrete-Time Multivariable Extremum Seeking Systems*, arXiv:2607.25223
  (2026) (source licensed under CC BY 4.0). -/

public section

open Filter Metric
open scoped Topology

namespace Dynamics

/-! ### 1. Euler Orbits and Discrete Grönwall Inequalities -/

section Orbits

/-- Discrete-time Euler orbit $x_{k+1} = x_k + \varepsilon f(k, x_k, \varepsilon)$ from `x₀`. -/
@[expose] def eulerOrbit {E : Type*} [Add E] [SMul ℝ E]
    (f : ℕ → E → ℝ → E) (ε : ℝ) (x₀ : E) (k : ℕ) : E :=
  Nat.rec x₀ (fun j x ↦ x + ε • f j x ε) k

/-- Definitional unfolding of `eulerOrbit` in terms of `Nat.rec`. -/
theorem eulerOrbit_def {E : Type*} [Add E] [SMul ℝ E] (f : ℕ → E → ℝ → E) (ε : ℝ) (x₀ : E) :
    eulerOrbit f ε x₀ = fun k ↦ Nat.rec x₀ (fun j x ↦ x + ε • f j x ε) k := rfl

/-- At time `0`, `eulerOrbit` evaluates to the initial state `x₀`. -/
@[simp, grind =]
theorem eulerOrbit_zero {E : Type*} [Add E] [SMul ℝ E] (f : ℕ → E → ℝ → E) (ε : ℝ) (x₀ : E) :
    eulerOrbit f ε x₀ 0 = x₀ := rfl

/-- One-step update law for `eulerOrbit`. -/
@[simp, grind =]
theorem eulerOrbit_succ {E : Type*} [Add E] [SMul ℝ E]
    (f : ℕ → E → ℝ → E) (ε : ℝ) (x₀ : E) (k : ℕ) :
    eulerOrbit f ε x₀ (k + 1) = eulerOrbit f ε x₀ k + ε • f k (eulerOrbit f ε x₀ k) ε := rfl

/-- Discrete-time Euler orbit $y_{k+1} = y_k + \varepsilon f_{\mathrm{av}}(y_k)$ from `x₀`. -/
@[expose] def avgEulerOrbit {E : Type*} [Add E] [SMul ℝ E]
    (fAv : E → E) (ε : ℝ) (x₀ : E) (k : ℕ) : E :=
  Nat.rec x₀ (fun _ y ↦ y + ε • fAv y) k

/-- Definitional unfolding of `avgEulerOrbit` in terms of `Nat.rec`. -/
theorem avgEulerOrbit_def {E : Type*} [Add E] [SMul ℝ E] (fAv : E → E) (ε : ℝ) (x₀ : E) :
    avgEulerOrbit fAv ε x₀ = fun k ↦ Nat.rec x₀ (fun _ y ↦ y + ε • fAv y) k := rfl

/-- At time `0`, `avgEulerOrbit` evaluates to the initial state `x₀`. -/
@[simp, grind =]
theorem avgEulerOrbit_zero {E : Type*} [Add E] [SMul ℝ E] (fAv : E → E) (ε : ℝ) (x₀ : E) :
    avgEulerOrbit fAv ε x₀ 0 = x₀ := rfl

/-- One-step update law for `avgEulerOrbit`. -/
@[simp, grind =]
theorem avgEulerOrbit_succ {E : Type*} [Add E] [SMul ℝ E]
    (fAv : E → E) (ε : ℝ) (x₀ : E) (k : ℕ) :
    avgEulerOrbit fAv ε x₀ (k + 1) =
      avgEulerOrbit fAv ε x₀ k + ε • fAv (avgEulerOrbit fAv ε x₀ k) := rfl

/-- `avgEulerOrbit fAv ε x₀ k` agrees with the `k`-th iterate of `y ↦ y + ε • fAv y`. -/
theorem avgEulerOrbit_eq_iterate {E : Type*} [Add E] [SMul ℝ E]
    (fAv : E → E) (ε : ℝ) (x₀ : E) (k : ℕ) :
    avgEulerOrbit fAv ε x₀ k = (fun y ↦ y + ε • fAv y)^[k] x₀ := by
  induction k with | zero => rfl | succ k ih =>
    rw [avgEulerOrbit_succ, ih, Function.iterate_succ_apply']

/-- Cocycle time-shift identity for `eulerOrbit`. -/
theorem eulerOrbit_add {E : Type*} [Add E] [SMul ℝ E]
    (f : ℕ → E → ℝ → E) (ε : ℝ) (x₀ : E) (s k : ℕ) :
    eulerOrbit f ε x₀ (s + k) = eulerOrbit (fun j ↦ f (s + j)) ε (eulerOrbit f ε x₀ s) k := by
  induction k with | zero => simp | succ k ih =>
    rw [← Nat.add_assoc, eulerOrbit_succ, ih, eulerOrbit_succ]

/-- Semigroup time-shift identity for `avgEulerOrbit`. -/
theorem avgEulerOrbit_add {E : Type*} [Add E] [SMul ℝ E]
    (fAv : E → E) (ε : ℝ) (x₀ : E) (s k : ℕ) :
    avgEulerOrbit fAv ε x₀ (s + k) = avgEulerOrbit fAv ε (avgEulerOrbit fAv ε x₀ s) k := by
  induction k with | zero => simp | succ k ih =>
    rw [← Nat.add_assoc, avgEulerOrbit_succ, ih, avgEulerOrbit_succ]

/-- An equilibrium of `fAv` gives a constant `avgEulerOrbit`. -/
theorem avgEulerOrbit_const_of_eq_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {fAv : E → E} {xStar : E} (hx : fAv xStar = 0) (ε : ℝ) (k : ℕ) :
    avgEulerOrbit fAv ε xStar k = xStar := by
  induction k with | zero => rfl | succ k ih => simp [ih, hx]

/-- Telescoping block-sum formula for `eulerOrbit` increments. -/
theorem eulerOrbit_sub_eq_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℕ → E → ℝ → E) (ε : ℝ) (x₀ : E) (s m : ℕ) :
    eulerOrbit f ε x₀ (s + m) - eulerOrbit f ε x₀ s =
      ε • ∑ j ∈ Finset.Ico s (s + m), f j (eulerOrbit f ε x₀ j) ε := by
  induction m with | zero => simp | succ m ih =>
    rw [← Nat.add_assoc, eulerOrbit_succ, add_sub_right_comm, ih,
      Finset.sum_Ico_succ_top (Nat.le_add_right s m), smul_add]

/-- Telescoping block-sum formula for `avgEulerOrbit` increments. -/
theorem avgEulerOrbit_sub_eq_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fAv : E → E) (ε : ℝ) (x₀ : E) (s m : ℕ) :
    avgEulerOrbit fAv ε x₀ (s + m) - avgEulerOrbit fAv ε x₀ s =
      ε • ∑ j ∈ Finset.Ico s (s + m), fAv (avgEulerOrbit fAv ε x₀ j) :=
  eulerOrbit_sub_eq_smul_sum (fun _ x _ ↦ fAv x) ε x₀ s m

end Orbits

section DiscreteGronwall

/-- Elementary exponential growth majorant `(1 + a) ^ k ≤ Real.exp (k * a)` for `0 ≤ a`. -/
theorem one_add_pow_le_exp_mul {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ Real.exp ((k : ℝ) * a) := by
  calc (1 + a) ^ k ≤ (Real.exp a) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) k
    _ = Real.exp ((k : ℝ) * a) := by rw [← Real.exp_natCast_mul]

/-- Contraction exponential majorant `(1 - a) ^ k ≤ Real.exp (-((k : ℝ) * a))` for `a ≤ 1`. -/
theorem one_sub_pow_le_exp_neg_mul {a : ℝ} (ha : a ≤ 1) (k : ℕ) :
    (1 - a) ^ k ≤ Real.exp (-((k : ℝ) * a)) := by
  calc (1 - a) ^ k ≤ (Real.exp (-a)) ^ k :=
        pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith [Real.add_one_le_exp (-a)]) k
    _ = Real.exp (-((k : ℝ) * a)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Contraction exponential majorant `(1 - c * ε) ^ k ≤ Real.exp (-c * ε * k)` for `c * ε ≤ 1`. -/
theorem one_sub_mul_pow_le_exp_neg_mul {c ε : ℝ} (hce1 : c * ε ≤ 1) (k : ℕ) :
    (1 - c * ε) ^ k ≤ Real.exp (-c * ε * (k : ℝ)) :=
  (one_sub_pow_le_exp_neg_mul hce1 k).trans_eq (by congr 1; ring)

private lemma exists_gronwall_ext {u : ℕ → ℝ} {a b c₀ : ℝ} {N : ℕ}
    (hu0 : u 0 ≤ c₀) (hstep : ∀ k < N, u (k + 1) ≤ (1 + a) * u k + b) (ha : 0 ≤ a) :
    ∃ v : ℕ → ℝ, v 0 = c₀ ∧ (∀ k ≤ N, u k ≤ v k) ∧ ∀ n ≥ 0, v (n + 1) ≤ (1 + a) * v n + b := by
  let v : ℕ → ℝ := Nat.rec c₀ (fun j cur ↦ if j < N then u (j + 1) else (1 + a) * cur + b)
  have hu : ∀ k ≤ N, u k ≤ v k := fun k hk ↦ by
    cases k with | zero => exact hu0 | succ k => simp [v, Nat.lt_of_succ_le hk]
  refine ⟨v, rfl, hu, fun n _ ↦ ?_⟩
  change (if n < N then u (n + 1) else (1 + a) * v n + b) ≤ (1 + a) * v n + b
  split_ifs with hn
  · exact (hstep n hn).trans (by gcongr; exact hu n hn.le)
  · exact le_rfl

/-- **Discrete Grönwall inequality (power form)**: if `u 0 ≤ c₀` and
`u (k + 1) ≤ (1 + a) * u k + b` for `k < N` with `0 ≤ a, b`, then
`u k ≤ (1 + a) ^ k * (c₀ + k * b)` for all `k ≤ N`. -/
theorem le_pow_of_discrete_gronwall {u : ℕ → ℝ} {a b c₀ : ℝ} {N : ℕ}
    (hu0 : u 0 ≤ c₀) (hstep : ∀ k < N, u (k + 1) ≤ (1 + a) * u k + b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ k ≤ N, u k ≤ (1 + a) ^ k * (c₀ + (k : ℝ) * b) := by
  obtain ⟨v, hv0, huv, hvstep⟩ := exists_gronwall_ext hu0 hstep ha; intro k hk
  have hprod := discrete_gronwall_prod_general (u := v) (c := fun _ ↦ 1 + a) (b := fun _ ↦ b)
    hvstep (fun _ _ ↦ by linarith) (Nat.zero_le k)
  have hsum : ∑ j ∈ Finset.Ico 0 k, b * ∏ _ ∈ Finset.Ico (j + 1) k, (1 + a) ≤
      (k : ℝ) * (b * (1 + a) ^ k) := (Finset.sum_le_sum (g := fun _ ↦ b * (1 + a) ^ k) fun j _ ↦ by
    rw [Finset.prod_const, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le k _)) hb).trans_eq
    (by simp)
  rw [hv0, Finset.prod_const, Nat.card_Ico, Nat.sub_zero] at hprod
  exact ((huv k hk).trans (hprod.trans (add_le_add le_rfl hsum))).trans_eq (by ring)

/-- **Discrete Grönwall inequality (exponential form)**: under the hypotheses of
`le_pow_of_discrete_gronwall` and `0 ≤ c₀`, `u k ≤ Real.exp (k * a) * (c₀ + k * b)` for `k ≤ N`. -/
theorem le_exp_of_discrete_gronwall {u : ℕ → ℝ} {a b c₀ : ℝ} {N : ℕ}
    (hu0 : u 0 ≤ c₀) (hstep : ∀ k < N, u (k + 1) ≤ (1 + a) * u k + b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₀ : 0 ≤ c₀) :
    ∀ k ≤ N, u k ≤ Real.exp ((k : ℝ) * a) * (c₀ + (k : ℝ) * b) := by
  obtain ⟨v, hv0, huv, hvstep⟩ := exists_gronwall_ext hu0 hstep ha; intro k hk
  have hgron := discrete_gronwall (u := v) (c := fun _ ↦ a) (b := fun _ ↦ b)
    (hv0.symm ▸ hc₀) hvstep (fun _ _ ↦ ha) (fun _ _ ↦ hb) (Nat.zero_le k)
  rw [hv0, Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.sub_zero,
    nsmul_eq_mul, nsmul_eq_mul, mul_comm] at hgron
  exact (huv k hk).trans hgron

end DiscreteGronwall

/-! ### 2. Lipschitz Inheritance, Uniform Bounds, and Block-Averaging Core -/

section BlockAveragingCore

private lemma norm_sub_three_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  calc ‖a - d‖ = ‖(a - b) + (b - c) + (c - d)‖ := by congr 1; abel
    _ ≤ ‖(a - b) + (b - c)‖ + ‖c - d‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := add_le_add (norm_add_le _ _) le_rfl

private lemma norm_add_five_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
    norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_sum_Ico_le_mul {E : Type*} [SeminormedAddCommGroup E]
    {g : ℕ → E} {s m : ℕ} {M : ℝ} (hM : ∀ j ∈ Finset.Ico s (s + m), ‖g j‖ ≤ M) :
    ‖∑ j ∈ Finset.Ico s (s + m), g j‖ ≤ (m : ℝ) * M :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum hM).trans_eq
    (by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]))

private lemma sum_Ico_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (s m : ℕ) :
    ∑ j ∈ Finset.Ico s (s + m), f j = ∑ j ∈ Finset.range m, f (s + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right s m), Finset.sum_range_succ, ih]

private lemma lipschitz_limit_closedBall {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {xStar : E} {r ε₀ l₁ l₂ : ℝ}
    (hε₀ : 0 < ε₀) (hl₂ : 0 ≤ l₂)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖)) :
    ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖f₀ k x₁ - f₀ k x₂‖ ≤ l₁ * ‖x₁ - x₂‖ := by
  intro k x₁ hx₁ x₂ hx₂
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set K : ℝ := l₂ * (2 + ‖x₁‖ + ‖x₂‖); set ε : ℝ := min ε₀ (η / (K + 1))
  have hK : 0 ≤ K := by positivity
  have hε_mem : ε ∈ Set.Ioc 0 ε₀ := ⟨lt_min hε₀ (div_pos hη (by linarith)), min_le_left _ _⟩
  have hKε : K * ε ≤ η := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
      (mul_div_cancel₀ η (by linarith)))
  have htri := norm_sub_three_le (f₀ k x₁) (f k x₁ ε) (f k x₂ ε) (f₀ k x₂)
  rw [norm_sub_rev (f₀ k x₁) (f k x₁ ε)] at htri
  have h1 := hEps k x₁ hx₁ ε hε_mem; have h2 := hEps k x₂ hx₂ ε hε_mem
  have h3 := hLip k x₁ hx₁ x₂ hx₂ ε hε_mem
  linarith [show l₂ * ε * (1 + ‖x₁‖) + l₂ * ε * (1 + ‖x₂‖) = K * ε by simp only [K]; ring]

private lemma uniform_bound_of_hAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E} {r : ℝ}
    (hAvg : ∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ closedBall xStar r,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N), (f₀ k x - fAv x)‖ ≤ δ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ k : ℕ, ∀ x ∈ closedBall xStar r, ‖f₀ k x - fAv x‖ ≤ M₀ := by
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := hAvg 1 zero_lt_one
  refine ⟨2 * (N₁ : ℝ) + 1, by positivity, fun k x hx ↦ ?_⟩
  have hsum_le (s N : ℕ) (hN : N₁ ≤ N) :
      ‖∑ j ∈ Finset.Ico s (s + N), (f₀ j x - fAv x)‖ ≤ (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le hN₁_pos hN
    have hbd := hN₁ s N hN x hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)] at hbd
    exact (inv_mul_le_iff₀ hN_pos).mp hbd |>.trans_eq (mul_one _)
  have hsplit : f₀ k x - fAv x = (∑ j ∈ Finset.Ico k (k + (N₁ + 1)), (f₀ j x - fAv x)) -
      (∑ j ∈ Finset.Ico (k + 1) ((k + 1) + N₁), (f₀ j x - fAv x)) := by
    rw [show k + (N₁ + 1) = (k + 1) + N₁ by omega,
      Finset.sum_eq_sum_Ico_succ_bot (f := fun j ↦ f₀ j x - fAv x) (by omega : k < (k + 1) + N₁),
      add_sub_cancel_right]
  calc ‖f₀ k x - fAv x‖
      ≤ ‖∑ j ∈ Finset.Ico k (k + (N₁ + 1)), (f₀ j x - fAv x)‖ +
          ‖∑ j ∈ Finset.Ico (k + 1) ((k + 1) + N₁), (f₀ j x - fAv x)‖ :=
        hsplit ▸ norm_sub_le _ _
    _ ≤ ((N₁ + 1 : ℕ) : ℝ) + (N₁ : ℝ) :=
        add_le_add (hsum_le k (N₁ + 1) (Nat.le_succ N₁)) (hsum_le (k + 1) N₁ le_rfl)
    _ = 2 * (N₁ : ℝ) + 1 := by push_cast; ring

private lemma periodic_sum_Ico_eq {E : Type*} [AddCommMonoid E]
    {g : ℕ → E} {p : ℕ} (hper : ∀ k, g (k + p) = g k) (s : ℕ) :
    ∑ k ∈ Finset.Ico s (s + p), g k = ∑ j ∈ Finset.range p, g j := by
  induction s with
  | zero => simp [Nat.Ico_zero_eq_range]
  | succ s ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have h1 := Finset.sum_eq_sum_Ico_succ_bot (f := g) (by omega : s < s + p)
      rw [show s + 1 + p = (s + p) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        hper s, add_comm _ (g s), ← h1, ih]

private lemma periodic_apply_eq_mod {E : Type*}
    {g : ℕ → E} {p : ℕ} (hper : ∀ k, g (k + p) = g k) (k : ℕ) : g k = g (k % p) := by
  have heq : ∀ q r : ℕ, g (r + q * p) = g r := fun q r ↦ by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  conv_lhs => rw [← (by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod] : k % p + (k / p) * p = k)]
  exact heq (k / p) (k % p)

private lemma uniform_bound_of_periodic {E : Type*} [NormedAddCommGroup E]
    {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E} {r l₁ lAv : ℝ} {p : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hl₁ : 0 ≤ l₁) (hlAv : 0 ≤ lAv)
    (hPer : ∀ k x, f₀ (k + p) x = f₀ k x)
    (hLip₀ : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖f₀ k x₁ - f₀ k x₂‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ k : ℕ, ∀ x ∈ closedBall xStar r, ‖f₀ k x - fAv x‖ ≤ M₀ := by
  set M₀ : ℝ := (∑ j ∈ Finset.range p, ‖f₀ j xStar - fAv xStar‖) + (l₁ + lAv) * r
  refine ⟨M₀, add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity),
    fun k x hx ↦ ?_⟩
  have hxStar : xStar ∈ closedBall xStar r := mem_closedBall_self hr.le
  have hstar : ‖f₀ k xStar - fAv xStar‖ ≤ ∑ j ∈ Finset.range p, ‖f₀ j xStar - fAv xStar‖ := by
    rw [periodic_apply_eq_mod (g := fun j ↦ f₀ j xStar) (fun j ↦ hPer j xStar) k]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (f₀ j xStar - fAv xStar))
      (Finset.mem_range.mpr (Nat.mod_lt k hp))
  have hx_dist : ‖x - xStar‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hx_dist' : ‖xStar - x‖ ≤ r := by rwa [norm_sub_rev]
  have htri := norm_sub_three_le (f₀ k x) (f₀ k xStar) (fAv xStar) (fAv x)
  have h1 := (hLip₀ k x hx xStar hxStar).trans (mul_le_mul_of_nonneg_left hx_dist hl₁)
  have h2 := (hLipAv xStar hxStar x hx).trans (mul_le_mul_of_nonneg_left hx_dist' hlAv)
  linarith

private lemma uniform_f_fAv_bounds {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r ε₀ l₂ lAv M₀ : ℝ} (hr : 0 < r) (hε₀ : 0 < ε₀) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv)
    (hM₀_nn : 0 ≤ M₀)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hM₀ : ∀ k : ℕ, ∀ x ∈ closedBall xStar r, ‖f₀ k x - fAv x‖ ≤ M₀) :
    let Mav := ‖fAv xStar‖ + lAv * r
    let Mf := l₂ * ε₀ * (1 + ‖xStar‖ + r) + M₀ + Mav
    0 ≤ Mav ∧ 0 ≤ Mf ∧ (∀ x ∈ closedBall xStar r, ‖fAv x‖ ≤ Mav) ∧
      (∀ ε ∈ Set.Ioc 0 ε₀, ∀ k, ∀ x ∈ closedBall xStar r, ‖f k x ε‖ ≤ Mf) := by
  have hMav : ∀ x ∈ closedBall xStar r, ‖fAv x‖ ≤ ‖fAv xStar‖ + lAv * r := fun x hx ↦ by
    have hdist : ‖x - xStar‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have h1 := (norm_add_le (fAv x - fAv xStar) (fAv xStar)).trans (add_le_add
      ((hLipAv x hx xStar (mem_closedBall_self hr.le)).trans (mul_le_mul_of_nonneg_left hdist hlAv))
      le_rfl)
    rw [sub_add_cancel] at h1; linarith
  refine ⟨by positivity, by positivity, hMav, fun ε hε k x hx ↦ ?_⟩
  have hdist : ‖x - xStar‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hx_norm : 1 + ‖x‖ ≤ 1 + ‖xStar‖ + r := by
    have h1 := (norm_add_le (x - xStar) xStar).trans (add_le_add hdist le_rfl)
    rw [sub_add_cancel] at h1; linarith
  have htri : ‖f k x ε‖ ≤ ‖f k x ε - f₀ k x‖ + ‖f₀ k x - fAv x‖ + ‖fAv x‖ := by
    simpa only [sub_zero] using norm_sub_three_le (f k x ε) (f₀ k x) (fAv x) 0
  have h1 : ‖f k x ε - f₀ k x‖ ≤ l₂ * ε₀ * (1 + ‖xStar‖ + r) := (hEps k x hx ε hε).trans
    ((mul_le_mul_of_nonneg_left hx_norm (mul_nonneg hl₂ hε.1.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε.2 hl₂) (by positivity)))
  linarith [hM₀ k x hx, hMav x hx]

private lemma norm_eulerOrbit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {xStar : E} {r ε Mf : ℝ}
    (hε : 0 ≤ ε) (hMf : ∀ k, ∀ x ∈ closedBall xStar r, ‖f k x ε‖ ≤ Mf)
    {x₀ : E} {s i : ℕ} (hx : ∀ j < i, eulerOrbit f ε x₀ (s + j) ∈ closedBall xStar r) :
    ‖eulerOrbit f ε x₀ (s + i) - eulerOrbit f ε x₀ s‖ ≤ (i : ℝ) * ε * Mf := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := hMf (s + i) _ (hx i (Nat.lt_succ_self i))
    have ih' := ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)
    have htri : ‖eulerOrbit f ε x₀ (s + (i + 1)) - eulerOrbit f ε x₀ s‖ ≤
        ‖eulerOrbit f ε x₀ (s + i) - eulerOrbit f ε x₀ s‖ +
          ε * ‖f (s + i) (eulerOrbit f ε x₀ (s + i)) ε‖ := by
      rw [← Nat.add_assoc, eulerOrbit_succ, add_sub_right_comm]
      simpa [norm_smul, Real.norm_of_nonneg hε] using norm_add_le
        (eulerOrbit f ε x₀ (s + i) - eulerOrbit f ε x₀ s)
        (ε • f (s + i) (eulerOrbit f ε x₀ (s + i)) ε)
    calc ‖eulerOrbit f ε x₀ (s + (i + 1)) - eulerOrbit f ε x₀ s‖
        ≤ (i : ℝ) * ε * Mf + ε * Mf :=
          htri.trans (add_le_add ih' (mul_le_mul_of_nonneg_left hstep hε))
      _ = ((i + 1 : ℕ) : ℝ) * ε * Mf := by push_cast; ring

private lemma norm_avgEulerOrbit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fAv : E → E} {xStar : E} {r ε Mav : ℝ}
    (hε : 0 ≤ ε) (hMav : ∀ x ∈ closedBall xStar r, ‖fAv x‖ ≤ Mav)
    {x₀ : E} {s i : ℕ} (hy : ∀ j < i, avgEulerOrbit fAv ε x₀ (s + j) ∈ closedBall xStar r) :
    ‖avgEulerOrbit fAv ε x₀ (s + i) - avgEulerOrbit fAv ε x₀ s‖ ≤ (i : ℝ) * ε * Mav :=
  norm_eulerOrbit_sub_le (f := fun _ x _ ↦ fAv x) hε (fun _ ↦ hMav) hy

private lemma eulerOrbit_block_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r ε₀ l₁ l₂ lAv ε δ Mf Mav : ℝ}
    (hε : ε ∈ Set.Ioc 0 ε₀) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv)
    (hMf_nn : 0 ≤ Mf) (hMav_nn : 0 ≤ Mav)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε' ∈ Set.Ioc 0 ε₀, ‖f k x ε' - f₀ k x‖ ≤ l₂ * ε' * (1 + ‖x‖))
    (hLip₀ : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖f₀ k x₁ - f₀ k x₂‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hMf : ∀ k, ∀ x ∈ closedBall xStar r, ‖f k x ε‖ ≤ Mf)
    (hMav : ∀ x ∈ closedBall xStar r, ‖fAv x‖ ≤ Mav)
    {m s : ℕ} {x₀ y₀ : E}
    (hx_mem : ∀ i ≤ m, eulerOrbit f ε x₀ (s + i) ∈ closedBall xStar r)
    (hy_mem : ∀ i ≤ m, avgEulerOrbit fAv ε y₀ (s + i) ∈ closedBall xStar r)
    (hblk : ‖∑ j ∈ Finset.Ico s (s + m),
        (f₀ j (eulerOrbit f ε x₀ s) - fAv (eulerOrbit f ε x₀ s))‖ ≤ (m : ℝ) * δ) :
    ‖eulerOrbit f ε x₀ (s + m) - avgEulerOrbit fAv ε y₀ (s + m)‖ ≤
      (1 + lAv * (m : ℝ) * ε) * ‖eulerOrbit f ε x₀ s - avgEulerOrbit fAv ε y₀ s‖ +
        (m : ℝ) * ε *
          (δ + l₂ * (1 + ‖xStar‖ + r) * ε + (l₁ * Mf + lAv * Mav) * ((m : ℝ) * ε)) := by
  set x := eulerOrbit f ε x₀; set y := avgEulerOrbit fAv ε y₀
  have hxs : x s ∈ closedBall xStar r := by simpa using hx_mem 0 (Nat.zero_le m)
  have hys : y s ∈ closedBall xStar r := by simpa using hy_mem 0 (Nat.zero_le m)
  set S₁ : E := ∑ j ∈ Finset.Ico s (s + m), (f j (x j) ε - f₀ j (x j))
  set S₂ : E := ∑ j ∈ Finset.Ico s (s + m), (f₀ j (x j) - f₀ j (x s))
  set S₃ : E := ∑ j ∈ Finset.Ico s (s + m), (f₀ j (x s) - fAv (x s))
  set S₄ : E := ∑ j ∈ Finset.Ico s (s + m), (fAv (x s) - fAv (y s))
  set S₅ : E := ∑ j ∈ Finset.Ico s (s + m), (fAv (y s) - fAv (y j))
  have hdiff : x (s + m) - y (s + m) = (x s - y s) + ε • (S₁ + S₂ + S₃ + S₄ + S₅) := by
    have hsplit : (∑ j ∈ Finset.Ico s (s + m), f j (x j) ε) -
        (∑ j ∈ Finset.Ico s (s + m), fAv (y j)) = S₁ + S₂ + S₃ + S₄ + S₅ := by
      simp only [S₁, S₂, S₃, S₄, S₅, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    calc x (s + m) - y (s + m) = (x s - y s) + ((x (s + m) - x s) - (y (s + m) - y s)) := by abel
      _ = (x s - y s) + ε • (S₁ + S₂ + S₃ + S₄ + S₅) := by
          rw [eulerOrbit_sub_eq_smul_sum, avgEulerOrbit_sub_eq_smul_sum, ← smul_sub, hsplit]
  have hx_ico (j : ℕ) (hj : j ∈ Finset.Ico s (s + m)) : x j ∈ closedBall xStar r := by
    rcases Finset.mem_Ico.mp hj with ⟨hsj, hjsm⟩
    have := hx_mem (j - s) (by omega); rwa [Nat.add_sub_cancel' hsj] at this
  have ht1 : ‖S₁‖ ≤ (m : ℝ) * (l₂ * (1 + ‖xStar‖ + r) * ε) := norm_sum_Ico_le_mul fun j hj ↦ by
    have hdist : ‖x j - xStar‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx_ico j hj
    have hbd : 1 + ‖x j‖ ≤ 1 + ‖xStar‖ + r := by
      have h1 := (norm_add_le (x j - xStar) xStar).trans (add_le_add hdist le_rfl)
      rw [sub_add_cancel] at h1; linarith
    exact (hEps j (x j) (hx_ico j hj) ε hε).trans
      ((mul_le_mul_of_nonneg_left hbd (mul_nonneg hl₂ hε.1.le)).trans_eq (by ring))
  have ht2 : ‖S₂‖ ≤ (m : ℝ) * (l₁ * ((m : ℝ) * ε * Mf)) := norm_sum_Ico_le_mul fun j hj ↦ by
    rcases Finset.mem_Ico.mp hj with ⟨hsj, hjsm⟩
    have hsub : ‖x j - x s‖ ≤ ((j - s : ℕ) : ℝ) * ε * Mf := by
      simpa [Nat.add_sub_cancel' hsj] using norm_eulerOrbit_sub_le hε.1.le hMf
        (x₀ := x₀) (s := s) (i := j - s) fun i hi ↦ hx_mem i (by omega)
    exact (hLip₀ j (x j) (hx_ico j hj) (x s) hxs).trans (mul_le_mul_of_nonneg_left
      (hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : j - s ≤ m)) hε.1.le) hMf_nn)) hl₁)
  have ht4 : ‖S₄‖ ≤ (m : ℝ) * (lAv * ‖x s - y s‖) :=
    norm_sum_Ico_le_mul fun _ _ ↦ hLipAv (x s) hxs (y s) hys
  have ht5 : ‖S₅‖ ≤ (m : ℝ) * (lAv * ((m : ℝ) * ε * Mav)) := norm_sum_Ico_le_mul fun j hj ↦ by
    rcases Finset.mem_Ico.mp hj with ⟨hsj, hjsm⟩
    have hy_j : y j ∈ closedBall xStar r := by
      have := hy_mem (j - s) (by omega); rwa [Nat.add_sub_cancel' hsj] at this
    have hsub : ‖y s - y j‖ ≤ ((j - s : ℕ) : ℝ) * ε * Mav := by
      rw [norm_sub_rev]; simpa [Nat.add_sub_cancel' hsj] using norm_avgEulerOrbit_sub_le hε.1.le
        hMav (x₀ := y₀) (s := s) (i := j - s) fun i hi ↦ hy_mem i (by omega)
    exact (hLipAv (y s) hys (y j) hy_j).trans (mul_le_mul_of_nonneg_left
      (hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : j - s ≤ m)) hε.1.le) hMav_nn)) hlAv)
  have hsum_bd : ‖S₁ + S₂ + S₃ + S₄ + S₅‖ ≤ (m : ℝ) * (l₂ * (1 + ‖xStar‖ + r) * ε) +
      (m : ℝ) * (l₁ * ((m : ℝ) * ε * Mf)) + (m : ℝ) * δ + (m : ℝ) * (lAv * ‖x s - y s‖) +
      (m : ℝ) * (lAv * ((m : ℝ) * ε * Mav)) := by
    have h5 := norm_add_five_le S₁ S₂ S₃ S₄ S₅; change ‖S₃‖ ≤ (m : ℝ) * δ at hblk; linarith
  have htri : ‖x (s + m) - y (s + m)‖ ≤ ‖x s - y s‖ + ε * ‖S₁ + S₂ + S₃ + S₄ + S₅‖ := by
    rw [hdiff]; have hna := norm_add_le (x s - y s) (ε • (S₁ + S₂ + S₃ + S₄ + S₅))
    rwa [norm_smul, Real.norm_of_nonneg hε.1.le] at hna
  calc ‖x (s + m) - y (s + m)‖
      ≤ ‖x s - y s‖ + ε * ((m : ℝ) * (l₂ * (1 + ‖xStar‖ + r) * ε) +
          (m : ℝ) * (l₁ * ((m : ℝ) * ε * Mf)) + (m : ℝ) * δ + (m : ℝ) * (lAv * ‖x s - y s‖) +
          (m : ℝ) * (lAv * ((m : ℝ) * ε * Mav))) :=
        htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_bd hε.1.le))
    _ = (1 + lAv * (m : ℝ) * ε) * ‖x s - y s‖ + (m : ℝ) * ε *
          (δ + l₂ * (1 + ‖xStar‖ + r) * ε + (l₁ * Mf + lAv * Mav) * ((m : ℝ) * ε)) := by ring

private lemma eulerOrbit_sub_avgEulerOrbit_of_block_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r r' ε₀ l₁ l₂ lAv T ε δ Mf Mav : ℝ} {m : ℕ}
    (hr'0 : 0 ≤ r') (hr' : r' < r) (hT : 0 < T)
    (hε : ε ∈ Set.Ioc 0 ε₀) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv)
    (hMf_nn : 0 ≤ Mf) (hMav_nn : 0 ≤ Mav) (hδ : 0 ≤ δ) (hm : 0 < m)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε' ∈ Set.Ioc 0 ε₀, ‖f k x ε' - f₀ k x‖ ≤ l₂ * ε' * (1 + ‖x‖))
    (hLip₀ : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖f₀ k x₁ - f₀ k x₂‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hMf : ∀ k, ∀ x ∈ closedBall xStar r, ‖f k x ε‖ ≤ Mf)
    (hMav : ∀ x ∈ closedBall xStar r, ‖fAv x‖ ≤ Mav)
    (hBlk : ∀ s : ℕ, ∀ x ∈ closedBall xStar r,
      ‖∑ j ∈ Finset.Ico s (s + m), (f₀ j x - fAv x)‖ ≤ (m : ℝ) * δ)
    (hSmall : Real.exp (lAv * T) * T *
        (δ + l₂ * (1 + ‖xStar‖ + r) * ε + (l₁ * Mf + lAv * Mav) * ((m : ℝ) * ε)) +
        (Mf + Mav) * ((m : ℝ) * ε) ≤ r - r') :
    ∀ s : ℕ, ∀ x₀ : E,
      (∀ k : ℕ, (k : ℝ) ≤ T / ε → avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar r') →
      ∀ k : ℕ, (k : ℝ) ≤ T / ε →
        eulerOrbit (fun j ↦ f (s + j)) ε x₀ k ∈ closedBall xStar r ∧
        ‖eulerOrbit (fun j ↦ f (s + j)) ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤
          Real.exp (lAv * T) * T *
            (δ + l₂ * (1 + ‖xStar‖ + r) * ε + (l₁ * Mf + lAv * Mav) * ((m : ℝ) * ε)) +
            (Mf + Mav) * ((m : ℝ) * ε) := by
  intro s x₀ hy_in
  have hr_pos : 0 < r := lt_of_le_of_lt hr'0 hr'; have hε_pos : 0 < ε := hε.1
  set fs := fun j ↦ f (s + j); set f₀s := fun j ↦ f₀ (s + j)
  set x := eulerOrbit fs ε x₀; set y := avgEulerOrbit fAv ε x₀
  set N : ℕ := ⌊T / ε⌋₊; set Q : ℕ := N / m
  set errStep : ℝ := δ + l₂ * (1 + ‖xStar‖ + r) * ε + (l₁ * Mf + lAv * Mav) * ((m : ℝ) * ε)
  set Ebd : ℝ := Real.exp (lAv * T) * T * errStep
  have herrStep_nn : 0 ≤ errStep := by dsimp only [errStep]; positivity
  have hEbd_nn : 0 ≤ Ebd := by dsimp only [Ebd]; positivity
  have hk_iff (k : ℕ) : (k : ℝ) ≤ T / ε ↔ k ≤ N := (Nat.le_floor_iff (div_pos hT hε_pos).le).symm
  have hN_mul : (N : ℝ) * ε ≤ T := (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_pos hT hε_pos).le)
  have hy_ball (k : ℕ) (hk : k ≤ N) : y k ∈ closedBall xStar r :=
    closedBall_subset_closedBall hr'.le (hy_in k ((hk_iff k).mpr hk))
  have hBlk_s : ∀ t : ℕ, ∀ z ∈ closedBall xStar r,
      ‖∑ j ∈ Finset.Ico t (t + m), (f₀s j z - fAv z)‖ ≤ (m : ℝ) * δ := fun t z hz ↦ by
    have hb := hBlk (s + t) z hz; rw [sum_Ico_eq_sum_range] at hb ⊢
    simpa [f₀s, Nat.add_assoc] using hb
  have hblock_in (q : ℕ) (hqN : q * m ≤ N) (hq_bd : ‖x (q * m) - y (q * m)‖ ≤ Ebd) :
      ∀ i ≤ m, q * m + i ≤ N → ∀ j ≤ i, x (q * m + j) ∈ closedBall xStar r := by
    intro i hi hqiN
    have hMav_nonneg : 0 ≤ Mav * ((m : ℝ) * ε) := by positivity
    have hMfMav_nonneg : 0 ≤ (Mf + Mav) * ((m : ℝ) * ε) := by positivity
    have hy0 : ‖y (q * m) - xStar‖ ≤ r' := by
      simpa [mem_closedBall, dist_eq_norm] using hy_in (q * m) ((hk_iff (q * m)).mpr hqN)
    induction i with
    | zero =>
      intro j hj; rcases Nat.le_zero.mp hj with rfl
      have htri := (norm_add_le (x (q * m) - y (q * m)) (y (q * m) - xStar)).trans
        (add_le_add hq_bd hy0)
      rw [sub_add_sub_cancel] at htri
      simpa [mem_closedBall, dist_eq_norm] using
        htri.trans (by dsimp only [Ebd, errStep] at hSmall ⊢; linarith)
    | succ i ih =>
      have ih' := ih (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hqiN)
      intro j hj; rcases Nat.le_succ_iff.mp hj with hji | rfl
      · exact ih' j hji
      · have hstep_sub := norm_eulerOrbit_sub_le hε_pos.le (fun k ↦ hMf (s + k)) (x₀ := x₀)
          (s := q * m) (i := i + 1) fun u hu ↦ ih' u (Nat.lt_succ_iff.mp hu)
        have hstep_le : ((i + 1 : ℕ) : ℝ) * ε * Mf ≤ Mf * ((m : ℝ) * ε) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hi : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ)) hε_pos.le) hMf_nn).trans_eq
            (by ring)
        have htri := norm_sub_three_le (x (q * m + (i + 1))) (x (q * m)) (y (q * m)) xStar
        simpa [mem_closedBall, dist_eq_norm] using show ‖x (q * m + (i + 1)) - xStar‖ ≤ r by
          dsimp only [Ebd, errStep] at hSmall ⊢; linarith
  have hQ_gron : ∀ K ≤ Q,
      (∀ q < K, ‖x ((q + 1) * m) - y ((q + 1) * m)‖ ≤
        (1 + lAv * (m : ℝ) * ε) * ‖x (q * m) - y (q * m)‖ + (m : ℝ) * ε * errStep) ∧
      (∀ q ≤ K, ‖x (q * m) - y (q * m)‖ ≤ Ebd) := by
    intro K hKQ; induction K with
    | zero => exact ⟨fun _ hq ↦ (Nat.not_lt_zero _ hq).elim, fun q hq ↦ by
        rcases Nat.le_zero.mp hq with rfl; simpa [x, y] using hEbd_nn⟩
    | succ K ih =>
      obtain ⟨ih_step, ih_bd⟩ := ih (Nat.le_of_succ_le hKQ)
      have hKm_le : (K + 1) * m ≤ N := (Nat.mul_le_mul_right m hKQ).trans (Nat.div_mul_le_self N m)
      have hK_le : K * m ≤ N := (Nat.mul_le_mul_right m (Nat.le_succ K)).trans hKm_le
      have hKm_eq : K * m + m = (K + 1) * m := by ring
      have hx_blk : ∀ i ≤ m, x (K * m + i) ∈ closedBall xStar r := fun i hi ↦
        hblock_in K hK_le (ih_bd K le_rfl) m le_rfl (hKm_eq ▸ hKm_le) i hi
      have hy_blk : ∀ i ≤ m, y (K * m + i) ∈ closedBall xStar r := fun i hi ↦
        hy_ball (K * m + i) (le_trans (Nat.add_le_add_left hi (K * m)) (hKm_eq ▸ hKm_le))
      have hstepK : ‖x ((K + 1) * m) - y ((K + 1) * m)‖ ≤
          (1 + lAv * (m : ℝ) * ε) * ‖x (K * m) - y (K * m)‖ + (m : ℝ) * ε * errStep := by
        simpa [Nat.succ_mul] using eulerOrbit_block_step hε hl₁ hl₂ hlAv hMf_nn hMav_nn
          (fun k ↦ hEps (s + k)) (fun k ↦ hLip₀ (s + k)) hLipAv (fun k ↦ hMf (s + k)) hMav
          hx_blk hy_blk (hBlk_s (K * m) _ (by simpa using hx_blk 0 (Nat.zero_le m)))
      have hstep_all : ∀ q < K + 1, ‖x ((q + 1) * m) - y ((q + 1) * m)‖ ≤
          (1 + lAv * (m : ℝ) * ε) * ‖x (q * m) - y (q * m)‖ + (m : ℝ) * ε * errStep :=
        fun q hq ↦ (Nat.lt_succ_iff_lt_or_eq.mp hq).elim (ih_step q) (fun h ↦ h ▸ hstepK)
      have hgron := le_exp_of_discrete_gronwall (u := fun q ↦ ‖x (q * m) - y (q * m)‖)
        (a := lAv * (m : ℝ) * ε) (b := (m : ℝ) * ε * errStep) (c₀ := 0) (N := K + 1)
        (by simp [x, y]) hstep_all (by positivity) (by positivity) le_rfl
      refine ⟨hstep_all, fun q hq ↦ ?_⟩
      have hqm_le : ((q * m : ℕ) : ℝ) * ε ≤ T := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.mul_le_mul_right m hq).trans hKm_le) hε_pos.le).trans hN_mul
      have hexp_le : Real.exp ((q : ℝ) * (lAv * (m : ℝ) * ε)) ≤ Real.exp (lAv * T) :=
        Real.exp_le_exp.mpr ((by push_cast; ring : (q : ℝ) * (lAv * (m : ℝ) * ε) =
          lAv * (((q * m : ℕ) : ℝ) * ε)) ▸ mul_le_mul_of_nonneg_left hqm_le hlAv)
      have hq_b : 0 + (q : ℝ) * ((m : ℝ) * ε * errStep) ≤ T * errStep :=
        ((by push_cast; ring : 0 + (q : ℝ) * ((m : ℝ) * ε * errStep) =
          (((q * m : ℕ) : ℝ) * ε) * errStep) ▸ mul_le_mul_of_nonneg_right hqm_le herrStep_nn)
      exact (hgron q hq).trans
        ((mul_le_mul hexp_le hq_b (by positivity) (Real.exp_nonneg _)).trans_eq (by ring))
  obtain ⟨_, hq_bd⟩ := hQ_gron Q le_rfl
  intro k hk_le_real; have hkN : k ≤ N := (hk_iff k).mp hk_le_real
  set q : ℕ := k / m; set i : ℕ := k % m
  have hqi : q * m + i = k := by dsimp only [q, i]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hi_lt : i < m := Nat.mod_lt k hm
  have hqN : q * m ≤ N := le_trans (Nat.div_mul_le_self k m) hkN
  have hxq_bd : ‖x (q * m) - y (q * m)‖ ≤ Ebd := hq_bd q (Nat.div_le_div_right hkN)
  have hqiN : q * m + i ≤ N := hqi ▸ hkN
  refine ⟨hqi ▸ hblock_in q hqN hxq_bd i hi_lt.le hqiN i le_rfl, ?_⟩
  have hx_tail : ‖x k - x (q * m)‖ ≤ (m : ℝ) * ε * Mf := hqi ▸
    (norm_eulerOrbit_sub_le hε_pos.le (fun j ↦ hMf (s + j))
      fun j hj ↦ hblock_in q hqN hxq_bd i hi_lt.le hqiN j hj.le).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hi_lt.le) hε_pos.le) hMf_nn)
  have hy_tail : ‖y (q * m) - y k‖ ≤ (m : ℝ) * ε * Mav := by
    rw [← hqi, norm_sub_rev]
    exact (norm_avgEulerOrbit_sub_le hε_pos.le hMav fun j hj ↦ hy_ball (q * m + j) (by omega)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi_lt.le) hε_pos.le) hMav_nn)
  have htri := norm_sub_three_le (x k) (x (q * m)) (y (q * m)) (y k)
  dsimp only [Ebd, errStep] at hxq_bd htri ⊢; linarith

end BlockAveragingCore

/-! ### 3. Finite-Horizon General and Periodic Discrete-Time Averaging -/

section FiniteHorizon

/-- Shift-uniform version of finite-horizon basic discrete-time averaging. -/
theorem tendsto_eulerOrbit_shift_sub_avgEulerOrbit_of_averaging
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r r' ε₀ l₁ l₂ lAv T : ℝ}
    (hr'0 : 0 ≤ r') (hr' : r' < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv) (hT : 0 < T)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hAvg : ∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ closedBall xStar r,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N), (f₀ k x - fAv x)‖ ≤ δ) :
    ∃ εT ∈ Set.Ioc 0 ε₀, ∃ Ψ : ℝ → ℝ,
      (∀ ε, 0 ≤ Ψ ε) ∧ Tendsto Ψ (𝓝[>] 0) (𝓝 0) ∧
      ∀ s : ℕ, ∀ x₀ : E, ∀ ε ∈ Set.Ioc 0 εT,
        (∀ k : ℕ, (k : ℝ) ≤ T / ε → avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar r') →
        ∀ k : ℕ, (k : ℝ) ≤ T / ε →
          eulerOrbit (fun j ↦ f (s + j)) ε x₀ k ∈ closedBall xStar r ∧
          ‖eulerOrbit (fun j ↦ f (s + j)) ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ Ψ ε := by
  classical
  have hr : 0 < r := lt_of_le_of_lt hr'0 hr'
  have hLip₀ := lipschitz_limit_closedBall hε₀ hl₂ hLip hEps
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := uniform_bound_of_hAvg hAvg
  obtain ⟨hMav_nn, hMf_nn, hMav, hMf⟩ := uniform_f_fAv_bounds hr hε₀ hl₂ hlAv hM₀_nn hEps hLipAv hM₀
  set Mav : ℝ := ‖fAv xStar‖ + lAv * r; set Mf : ℝ := l₂ * ε₀ * (1 + ‖xStar‖ + r) + M₀ + Mav
  set CT : ℝ := Real.exp (lAv * T) * T
  set A : ℝ := CT * (l₂ * (1 + ‖xStar‖ + r)); set B : ℝ := CT * (l₁ * Mf + lAv * Mav) + Mf + Mav
  have hCT_pos : 0 < CT := mul_pos (Real.exp_pos _) hT
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  set δseq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  choose mseq hmseq_pos hmseq using fun j : ℕ ↦ hAvg (δseq j) (by positivity)
  set raw : ℕ → ℝ := fun j ↦ min ε₀ ((1 / 2 : ℝ) ^ (j + 2) / (A + B * (mseq j : ℝ) + 1))
  have hraw_pos : ∀ j, 0 < raw j := fun j ↦ lt_min hε₀ (div_pos (by positivity) (by positivity))
  let εseq : ℕ → ℝ := Nat.rec (raw 0) (fun j cur ↦ min (cur / 2) (raw (j + 1)))
  have hεseq_pos : ∀ j, 0 < εseq j := fun j ↦ by
    induction j with
    | zero => exact hraw_pos 0
    | succ j ih => exact lt_min (half_pos ih) (hraw_pos _)
  have hεseq_le_raw : ∀ j, εseq j ≤ raw j := fun j ↦ by
    cases j with | zero => exact le_rfl | succ j => exact min_le_right _ _
  have hεseq_le_ε₀ : ∀ j, εseq j ≤ ε₀ := fun j ↦ (hεseq_le_raw j).trans (min_le_left _ _)
  have hεseq_antitone : Antitone εseq :=
    antitone_nat_of_succ_le fun j ↦ (min_le_left _ _).trans (half_le_self (hεseq_pos j).le)
  have hεseq_pow : ∀ j, εseq j ≤ εseq 0 * (1 / 2 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      exact (min_le_left _ _).trans
        ((div_le_div_of_nonneg_right ih (by norm_num)).trans_eq (by ring))
  have hhalf_tendsto : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hεseq_tendsto : Tendsto εseq atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hεseq_pos j).le) hεseq_pow (by simpa using hhalf_tendsto.const_mul _)
  have hexists_lt : ∀ {ε : ℝ}, 0 < ε → ∃ n : ℕ, εseq n < ε :=
    fun hε ↦ (hεseq_tendsto.eventually (gt_mem_nhds hε)).exists
  set errseq : ℕ → ℝ := fun j ↦ CT * δseq j + (1 / 2 : ℝ) ^ (j + 2)
  have herrseq_pos : ∀ j, 0 < errseq j := fun j ↦ by positivity
  have herrseq_antitone : Antitone errseq := antitone_nat_of_succ_le fun j ↦ by
    dsimp only [errseq, δseq]
    have h1 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    gcongr
  have herrseq_tendsto : Tendsto errseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
      simpa [pow_succ'] using hhalf_tendsto.const_mul (1 / 2 : ℝ)
    simpa [errseq, δseq, pow_succ'] using
      (h1.const_mul CT).add (by simpa [pow_succ'] using h1.const_mul (1 / 2 : ℝ))
  obtain ⟨J, hJ_lt⟩ := (herrseq_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hr'))).exists
  refine ⟨εseq J, ⟨hεseq_pos J, hεseq_le_ε₀ J⟩, ?_⟩
  let Ψ : ℝ → ℝ := fun (ε : ℝ) ↦ @dite ℝ (0 < ε ∧ ε ≤ εseq 0) (Classical.propDecidable _)
    (fun h ↦ errseq (@Nat.find (fun n ↦ εseq n < ε) (Classical.decPred _) (hexists_lt h.1) - 1))
    (fun _ ↦ 0)
  refine ⟨Ψ, fun ε ↦ by dsimp only [Ψ]; split <;> [exact (herrseq_pos _).le; exact le_rfl],
    tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun ε ↦
      ha.trans_le (by dsimp only [Ψ]; split <;> [exact (herrseq_pos _).le; exact le_rfl]),
      fun η hη ↦ ?_⟩, ?_⟩
  · obtain ⟨M, hM⟩ := (herrseq_tendsto.eventually (gt_mem_nhds hη)).exists
    refine eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset
      (Ioo_mem_nhds (neg_lt_zero.mpr (hεseq_pos M)) (hεseq_pos M)) fun ε hε_mem hε_gt ↦ ?_)
    have hε_le0 : ε ≤ εseq 0 := hε_mem.2.le.trans (hεseq_antitone (Nat.zero_le M))
    have hk_spec := @Nat.find_spec (fun n ↦ εseq n < ε) (Classical.decPred _) (hexists_lt hε_gt)
    have hM_lt_k : M < @Nat.find (fun n ↦ εseq n < ε) (Classical.decPred _) (hexists_lt hε_gt) := by
      by_contra hle
      exact not_lt_of_ge hε_mem.2.le ((hεseq_antitone (not_lt.mp hle)).trans_lt hk_spec)
    dsimp only [Ψ]; split
    · exact (herrseq_antitone (by omega : M ≤ _ - 1)).trans_lt hM
    · next hneg => exact (hneg ⟨hε_gt, hε_le0⟩).elim
  · intro s x₀ ε hε_mem hy_in k hk
    have hε_pos : 0 < ε := hε_mem.1; have hε_le_J : ε ≤ εseq J := hε_mem.2
    have hε_le0 : ε ≤ εseq 0 := hε_le_J.trans (hεseq_antitone (Nat.zero_le J))
    set idx := @Nat.find (fun n ↦ εseq n < ε) (Classical.decPred _) (hexists_lt hε_pos)
    have hidx_spec := @Nat.find_spec (fun n ↦ εseq n < ε) (Classical.decPred _) (hexists_lt hε_pos)
    have hJ_lt_idx : J < idx := by
      by_contra hle
      exact not_lt_of_ge hε_le_J ((hεseq_antitone (not_lt.mp hle)).trans_lt hidx_spec)
    set j : ℕ := idx - 1
    have hε_le_j : ε ≤ εseq j := not_lt.mp
      (@Nat.find_min (fun n ↦ εseq n < ε) (Classical.decPred _) (hexists_lt hε_pos) j (by omega))
    have hε_ε₀ : ε ∈ Set.Ioc 0 ε₀ := ⟨hε_pos, hε_le_J.trans (hεseq_le_ε₀ J)⟩
    have hblk_j : ∀ t : ℕ, ∀ x ∈ closedBall xStar r,
        ‖∑ i ∈ Finset.Ico t (t + mseq j), (f₀ i x - fAv x)‖ ≤ (mseq j : ℝ) * δseq j :=
      fun t x hx ↦ by
        have hm_pos : (0 : ℝ) < (mseq j : ℝ) := by exact_mod_cast hmseq_pos j
        have hbd := hmseq j t (mseq j) le_rfl x hx
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hbd
        exact (inv_mul_le_iff₀ hm_pos).mp hbd
    have hAB_le : A * ε + B * ((mseq j : ℝ) * ε) ≤ (1 / 2 : ℝ) ^ (j + 2) := by
      have hε_raw := hε_le_j.trans ((hεseq_le_raw j).trans (min_le_right _ _))
      calc A * ε + B * ((mseq j : ℝ) * ε) ≤ (A + B * (mseq j : ℝ) + 1) * ε := by nlinarith [hε_pos]
        _ ≤ (A + B * (mseq j : ℝ) + 1) *
              ((1 / 2 : ℝ) ^ (j + 2) / (A + B * (mseq j : ℝ) + 1)) := by gcongr
        _ = (1 / 2 : ℝ) ^ (j + 2) := mul_div_cancel₀ _ (by positivity)
    have htot_le : CT * (δseq j + l₂ * (1 + ‖xStar‖ + r) * ε +
        (l₁ * Mf + lAv * Mav) * ((mseq j : ℝ) * ε)) +
        (Mf + Mav) * ((mseq j : ℝ) * ε) ≤ errseq j := by
      dsimp only [errseq]; linarith [show CT * (δseq j + l₂ * (1 + ‖xStar‖ + r) * ε +
        (l₁ * Mf + lAv * Mav) * ((mseq j : ℝ) * ε)) + (Mf + Mav) * ((mseq j : ℝ) * ε) =
        CT * δseq j + (A * ε + B * ((mseq j : ℝ) * ε)) by dsimp only [A, B]; ring]
    have hcore := eulerOrbit_sub_avgEulerOrbit_of_block_bound hr'0 hr' hT hε_ε₀ hl₁ hl₂ hlAv
      hMf_nn hMav_nn (by positivity) (hmseq_pos j) hEps hLip₀ hLipAv (hMf ε hε_ε₀) hMav hblk_j
      (htot_le.trans ((herrseq_antitone (by omega : J ≤ j)).trans hJ_lt.le)) s x₀ hy_in k hk
    refine ⟨hcore.1, hcore.2.trans ?_⟩
    dsimp only [Ψ]; split
    · exact htot_le
    · next hneg => exact (hneg ⟨hε_pos, hε_le0⟩).elim

/-- **Basic Finite-Horizon Discrete-Time Averaging Theorem**: under uniform Lipschitzness,
$O(\varepsilon)$-closeness to $f_0$, Lipschitzness of $f_{\mathrm{av}}$, and uniform moving-average
convergence of $f_0$ to $f_{\mathrm{av}}$ on $\overline{B}(x^*, r)$, there exist
$\varepsilon_T \in (0, \varepsilon_0]$ and $\Psi : \mathbb{R} \to \mathbb{R}$ with
$\Psi(\varepsilon) \ge 0$ and $\Psi(\varepsilon) \to 0$ as $\varepsilon \to 0^+$ such that any
Euler orbit starting with an averaged orbit staying in $\overline{B}(x^*, r')$ on
$k \le T / \varepsilon$ remains in $\overline{B}(x^*, r)$ and within $\Psi(\varepsilon)$ of the
averaged orbit. -/
theorem tendsto_eulerOrbit_sub_avgEulerOrbit_of_averaging
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r r' ε₀ l₁ l₂ lAv T : ℝ}
    (hr'0 : 0 ≤ r') (hr' : r' < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv) (hT : 0 < T)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hAvg : ∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ closedBall xStar r,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N), (f₀ k x - fAv x)‖ ≤ δ) :
    ∃ εT ∈ Set.Ioc 0 ε₀, ∃ Ψ : ℝ → ℝ,
      (∀ ε, 0 ≤ Ψ ε) ∧ Tendsto Ψ (𝓝[>] 0) (𝓝 0) ∧
      ∀ x₀ : E, ∀ ε ∈ Set.Ioc 0 εT,
        (∀ k : ℕ, (k : ℝ) ≤ T / ε → avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar r') →
        ∀ k : ℕ, (k : ℝ) ≤ T / ε →
          eulerOrbit f ε x₀ k ∈ closedBall xStar r ∧
          ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ Ψ ε :=
  have ⟨εT, hεT, Ψ, hΨ_nn, hΨ_lim, hshift⟩ :=
    tendsto_eulerOrbit_shift_sub_avgEulerOrbit_of_averaging
      hr'0 hr' hε₀ hl₁ hl₂ hlAv hT hLip hEps hLipAv hAvg
  ⟨εT, hεT, Ψ, hΨ_nn, hΨ_lim, fun x₀ ε hε hy k hk ↦ by simpa using hshift 0 x₀ ε hε hy k hk⟩

/-- Shift-uniform version of periodic $O(\varepsilon)$ finite-horizon averaging. -/
theorem eulerOrbit_shift_sub_avgEulerOrbit_le_mul_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r r' ε₀ l₁ l₂ lAv T : ℝ} {p : ℕ}
    (hr'0 : 0 ≤ r') (hr' : r' < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv) (hT : 0 < T) (hp : 0 < p)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hPer : ∀ k x, f₀ (k + p) x = f₀ k x)
    (hMean : ∀ x ∈ closedBall xStar r, ∑ j ∈ Finset.range p, (f₀ j x - fAv x) = 0) :
    ∃ εT ∈ Set.Ioc 0 ε₀, ∃ C > 0,
      ∀ s : ℕ, ∀ x₀ : E, ∀ ε ∈ Set.Ioc 0 εT,
        (∀ k : ℕ, (k : ℝ) ≤ T / ε → avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar r') →
        ∀ k : ℕ, (k : ℝ) ≤ T / ε →
          eulerOrbit (fun j ↦ f (s + j)) ε x₀ k ∈ closedBall xStar r ∧
          ‖eulerOrbit (fun j ↦ f (s + j)) ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ C * ε := by
  have hr : 0 < r := lt_of_le_of_lt hr'0 hr'
  have hLip₀ := lipschitz_limit_closedBall hε₀ hl₂ hLip hEps
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := uniform_bound_of_periodic hp hr hl₁ hlAv hPer hLip₀ hLipAv
  obtain ⟨hMav_nn, hMf_nn, hMav, hMf⟩ := uniform_f_fAv_bounds hr hε₀ hl₂ hlAv hM₀_nn hEps hLipAv hM₀
  set Mav : ℝ := ‖fAv xStar‖ + lAv * r; set Mf : ℝ := l₂ * ε₀ * (1 + ‖xStar‖ + r) + M₀ + Mav
  set CT : ℝ := Real.exp (lAv * T) * T
  set C : ℝ := CT * (l₂ * (1 + ‖xStar‖ + r) + (l₁ * Mf + lAv * Mav) * (p : ℝ)) +
    (Mf + Mav) * (p : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  set εT : ℝ := min ε₀ ((r - r') / C)
  refine ⟨εT, ⟨lt_min hε₀ (div_pos (sub_pos.mpr hr') hC_pos), min_le_left _ _⟩, C, hC_pos,
    fun s x₀ ε hε hy_in k hk ↦ ?_⟩
  have hε_ε₀ : ε ∈ Set.Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hblk_p : ∀ t : ℕ, ∀ x ∈ closedBall xStar r,
      ‖∑ j ∈ Finset.Ico t (t + p), (f₀ j x - fAv x)‖ ≤ (p : ℝ) * 0 := fun t x hx ↦ by
    rw [periodic_sum_Ico_eq (fun j ↦ by rw [hPer j x]) t, hMean x hx, norm_zero, mul_zero]
  have hCε_le : C * ε ≤ r - r' :=
    (mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hC_pos.le).trans_eq
      (mul_div_cancel₀ (r - r') hC_pos.ne')
  have hbd_eq : CT * (0 + l₂ * (1 + ‖xStar‖ + r) * ε +
      (l₁ * Mf + lAv * Mav) * ((p : ℝ) * ε)) + (Mf + Mav) * ((p : ℝ) * ε) ≤ C * ε := by
    rw [show CT * (0 + l₂ * (1 + ‖xStar‖ + r) * ε +
        (l₁ * Mf + lAv * Mav) * ((p : ℝ) * ε)) + (Mf + Mav) * ((p : ℝ) * ε) =
        (CT * (l₂ * (1 + ‖xStar‖ + r) + (l₁ * Mf + lAv * Mav) * (p : ℝ)) +
          (Mf + Mav) * (p : ℝ)) * ε by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hε.1.le
  have hcore := eulerOrbit_sub_avgEulerOrbit_of_block_bound
    hr'0 hr' hT hε_ε₀ hl₁ hl₂ hlAv hMf_nn hMav_nn le_rfl hp
    hEps hLip₀ hLipAv (hMf ε hε_ε₀) hMav hblk_p (hbd_eq.trans hCε_le) s x₀ hy_in k hk
  exact ⟨hcore.1, hcore.2.trans hbd_eq⟩

/-- **Periodic $O(\varepsilon)$ Finite-Horizon Averaging Theorem**: replacing the general
averaging hypothesis by $p$-periodicity of $f_0$ with zero mean discrepancy over a period yields
linear $O(\varepsilon)$ trajectory closeness on any finite horizon $k \le T / \varepsilon$. -/
theorem eulerOrbit_sub_avgEulerOrbit_le_mul_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r r' ε₀ l₁ l₂ lAv T : ℝ} {p : ℕ}
    (hr'0 : 0 ≤ r') (hr' : r' < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv) (hT : 0 < T) (hp : 0 < p)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hPer : ∀ k x, f₀ (k + p) x = f₀ k x)
    (hMean : ∀ x ∈ closedBall xStar r, ∑ j ∈ Finset.range p, (f₀ j x - fAv x) = 0) :
    ∃ εT ∈ Set.Ioc 0 ε₀, ∃ C > 0,
      ∀ x₀ : E, ∀ ε ∈ Set.Ioc 0 εT,
        (∀ k : ℕ, (k : ℝ) ≤ T / ε → avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar r') →
        ∀ k : ℕ, (k : ℝ) ≤ T / ε →
          eulerOrbit f ε x₀ k ∈ closedBall xStar r ∧
          ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ C * ε :=
  have ⟨εT, hεT, C, hC, hshift⟩ := eulerOrbit_shift_sub_avgEulerOrbit_le_mul_of_periodic
    hr'0 hr' hε₀ hl₁ hl₂ hlAv hT hp hLip hEps hLipAv hPer hMean
  ⟨εT, hεT, C, hC, fun x₀ ε hε hy k hk ↦ by simpa using hshift 0 x₀ ε hε hy k hk⟩

end FiniteHorizon

/-! ### 4. Infinite-Horizon Exponential Stability Averaging Theorems -/

section InfiniteHorizon

private lemma exp_neg_half_le_quarter_of_max (M_av c_av : ℝ) (hM_av : 0 < M_av) (hc_av : 0 < c_av) :
    let T := 2 * max 1 (Real.log (4 * M_av) / c_av)
    0 < T ∧ M_av * Real.exp (-c_av * T / 2) ≤ 1 / 4 := by
  set T : ℝ := 2 * max 1 (Real.log (4 * M_av) / c_av)
  have h1 : Real.log (4 * M_av) / c_av ≤ T / 2 := by
    dsimp only [T]; linarith [le_max_right 1 (Real.log (4 * M_av) / c_av)]
  have hlog_le : Real.log (4 * M_av) ≤ c_av * T / 2 :=
    ((div_le_iff₀ hc_av).mp h1).trans_eq (by ring)
  have hexp : Real.exp (-c_av * T / 2) ≤ (4 * M_av)⁻¹ := by
    rw [← Real.exp_log (by positivity : 0 < 4 * M_av), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hexp hM_av.le).trans_eq ?_⟩
  field_simp [hM_av.ne']

private lemma floor_div_contraction {M_av c_av T ε : ℝ}
    (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hT : 0 < T) (hε_pos : 0 < ε) (hε_half : ε ≤ T / 2)
    (hT_contr : M_av * Real.exp (-c_av * T / 2) ≤ 1 / 4) :
    let K := ⌊T / ε⌋₊
    0 < K ∧ (K : ℝ) * ε ≤ T ∧ M_av * Real.exp (-c_av * ε * (K : ℝ)) ≤ 1 / 4 := by
  set K : ℕ := ⌊T / ε⌋₊
  have hK_pos : 0 < K := by
    have h2 : (2 : ℕ) ≤ K :=
      Nat.le_floor (by norm_num; exact (le_div_iff₀ hε_pos).mpr (by linarith))
    omega
  have hK_le_T : (K : ℝ) * ε ≤ T := (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_pos hT hε_pos).le)
  have hT_half_le_K : T / 2 ≤ (K : ℝ) * ε := by
    have hmul : T < ((K : ℝ) + 1) * ε := (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one (T / ε))
    linarith
  have hexp : Real.exp (-c_av * ε * (K : ℝ)) ≤ Real.exp (-c_av * T / 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -c_av * ε * (K : ℝ) = -c_av * ((K : ℝ) * ε) by ring]; nlinarith
  exact ⟨hK_pos, hK_le_T, (mul_le_mul_of_nonneg_left hexp hM_av.le).trans hT_contr⟩

private lemma avgEulerOrbit_mem_closedBall_of_expStab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {fAv : E → E} {xStar : E} {ε₀ M_av c_av δ_av ρ ε : ℝ}
    (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hρ_pos : 0 < ρ) (hρ_δ : ρ ≤ δ_av)
    (hε_ε₀ : ε ∈ Set.Ioc 0 ε₀)
    (hStab : ∀ x ∈ closedBall xStar δ_av, ∀ ε' ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε' x k - xStar‖ ≤ M_av * Real.exp (-c_av * ε' * (k : ℝ)) * ‖x - xStar‖)
    {x : E} (hx : x ∈ closedBall xStar (ρ / max M_av 1)) (j : ℕ) :
    avgEulerOrbit fAv ε x j ∈ closedBall xStar ρ := by
  set M₁ : ℝ := max M_av 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM_le_M₁ : M_av ≤ M₁ := le_max_left _ _
  have hx_dist : ‖x - xStar‖ ≤ ρ / M₁ := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hx_δ : x ∈ closedBall xStar δ_av := mem_closedBall.mpr (by
    have hle : ‖x - xStar‖ ≤ δ_av :=
      hx_dist.trans ((div_le_self hρ_pos.le (le_max_right _ _)).trans hρ_δ)
    simpa [dist_eq_norm] using hle)
  have hexp1 : Real.exp (-c_av * ε * (j : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_av.le)
      hε_ε₀.1.le) (Nat.cast_nonneg j))
  calc dist (avgEulerOrbit fAv ε x j) xStar = ‖avgEulerOrbit fAv ε x j - xStar‖ := dist_eq_norm _ _
    _ ≤ M_av * Real.exp (-c_av * ε * (j : ℝ)) * ‖x - xStar‖ := hStab x hx_δ ε hε_ε₀ j
    _ ≤ M₁ * 1 * (ρ / M₁) := by gcongr
    _ = ρ := by rw [mul_one, mul_div_cancel₀ _ hM₁_pos.ne']

private lemma macro_grid_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {fAv : E → E} {xStar : E}
    {r ε₀ M_av c_av δ_av T ε errε : ℝ} {K : ℕ}
    (hε_ε₀ : ε ∈ Set.Ioc 0 ε₀)
    (hK_le_T : (K : ℝ) * ε ≤ T) (hK_contr : M_av * Real.exp (-c_av * ε * (K : ℝ)) ≤ 1 / 4)
    (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hρ_pos : 0 < min (r / 2) δ_av)
    (hρ_δ : min (r / 2) δ_av ≤ δ_av)
    (hStab : ∀ x ∈ closedBall xStar δ_av, ∀ ε' ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε' x k - xStar‖ ≤ M_av * Real.exp (-c_av * ε' * (k : ℝ)) * ‖x - xStar‖)
    (hShift_ε : ∀ s : ℕ, ∀ x₀ : E,
      (∀ k : ℕ, (k : ℝ) ≤ T / ε →
        avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar (min (r / 2) δ_av)) →
      ∀ k : ℕ, (k : ℝ) ≤ T / ε →
        eulerOrbit (fun j ↦ f (s + j)) ε x₀ k ∈ closedBall xStar r ∧
        ‖eulerOrbit (fun j ↦ f (s + j)) ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ errε)
    (herr_nn : 0 ≤ errε) (herr_le : errε ≤ min (r / 2) δ_av / max M_av 1 / 2)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar (min (r / 2) δ_av / max M_av 1)) :
    ∀ n : ℕ, ‖eulerOrbit f ε x₀ (n * K) - xStar‖ ≤ min (r / 2) δ_av / max M_av 1 ∧
      ‖eulerOrbit f ε x₀ (n * K) - xStar‖ ≤
        (1 / 4 : ℝ) ^ n * ‖x₀ - xStar‖ + (4 / 3 : ℝ) * errε := by
  set ρ : ℝ := min (r / 2) δ_av; set r₀ : ℝ := ρ / max M_av 1
  have hr₀_δ : r₀ ≤ δ_av := (div_le_self hρ_pos.le (le_max_right _ _)).trans hρ_δ
  intro n; induction n with
  | zero =>
    have hx0 : ‖x₀ - xStar‖ ≤ r₀ := by simpa [mem_closedBall, dist_eq_norm] using hx₀
    exact ⟨by simpa using hx0, by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) herr_nn⟩
  | succ n ih =>
    obtain ⟨ih_r₀, ih_bd⟩ := ih; set xs := eulerOrbit f ε x₀ (n * K)
    have hxs_mem : xs ∈ closedBall xStar r₀ := by simpa [mem_closedBall, dist_eq_norm] using ih_r₀
    have hxs_δ : xs ∈ closedBall xStar δ_av :=
      mem_closedBall.mpr (by simpa [dist_eq_norm] using ih_r₀.trans hr₀_δ)
    have hstep_err : ‖eulerOrbit f ε x₀ ((n + 1) * K) - avgEulerOrbit fAv ε xs K‖ ≤ errε := by
      rw [Nat.succ_mul, eulerOrbit_add]
      exact (hShift_ε (n * K) xs (fun j _ ↦ avgEulerOrbit_mem_closedBall_of_expStab hM_av hc_av
        hρ_pos hρ_δ hε_ε₀ hStab hxs_mem j) K ((le_div_iff₀ hε_ε₀.1).mpr hK_le_T)).2
    have havg_K : ‖avgEulerOrbit fAv ε xs K - xStar‖ ≤ (1 / 4 : ℝ) * ‖xs - xStar‖ :=
      (hStab xs hxs_δ ε hε_ε₀ K).trans (mul_le_mul_of_nonneg_right hK_contr (norm_nonneg _))
    have hrec : ‖eulerOrbit f ε x₀ ((n + 1) * K) - xStar‖ ≤ (1 / 4 : ℝ) * ‖xs - xStar‖ + errε := by
      have htri := norm_add_le (eulerOrbit f ε x₀ ((n + 1) * K) - avgEulerOrbit fAv ε xs K)
        (avgEulerOrbit fAv ε xs K - xStar)
      rw [sub_add_sub_cancel] at htri; linarith
    refine ⟨by dsimp only [xs] at ih_r₀ hrec; linarith, ?_⟩
    calc ‖eulerOrbit f ε x₀ ((n + 1) * K) - xStar‖
        ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * ‖x₀ - xStar‖ + (4 / 3 : ℝ) * errε) + errε :=
          hrec.trans (by gcongr)
      _ = (1 / 4 : ℝ) ^ (n + 1) * ‖x₀ - xStar‖ + (4 / 3 : ℝ) * errε := by rw [pow_succ']; ring

private lemma eulerOrbit_infinite_horizon_of_shift_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {fAv : E → E} {xStar : E}
    {r ε₀ M_av c_av δ_av T : ℝ}
    (hr : 0 < r) (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hδ_av : 0 < δ_av)
    (hT : 0 < T) (hT_contr : M_av * Real.exp (-c_av * T / 2) ≤ 1 / 4)
    (hStab : ∀ x ∈ closedBall xStar δ_av, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε x k - xStar‖ ≤ M_av * Real.exp (-c_av * ε * (k : ℝ)) * ‖x - xStar‖)
    {err : ℝ → ℝ} {εT ε_err : ℝ}
    (hεT : εT ∈ Set.Ioc 0 ε₀) (hε_err : ε_err ∈ Set.Ioc 0 ε₀) (herr_nn : ∀ ε, 0 ≤ err ε)
    (herr_small : ∀ ε ∈ Set.Ioc 0 ε_err, err ε ≤ min (r / 2) δ_av / max M_av 1 / 2)
    (hShift : ∀ s : ℕ, ∀ x₀ : E, ∀ ε ∈ Set.Ioc 0 εT,
      (∀ k : ℕ, (k : ℝ) ≤ T / ε → avgEulerOrbit fAv ε x₀ k ∈ closedBall xStar (min (r / 2) δ_av)) →
      ∀ k : ℕ, (k : ℝ) ≤ T / ε →
        eulerOrbit (fun j ↦ f (s + j)) ε x₀ k ∈ closedBall xStar r ∧
        ‖eulerOrbit (fun j ↦ f (s + j)) ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ err ε) :
    ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc 0 ε₀, ∃ M' > 0, ∃ c' > 0,
      ∀ x₀ ∈ closedBall xStar r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖eulerOrbit f ε x₀ k - xStar‖ ≤
          M' * Real.exp (-c' * ε * (k : ℝ)) * ‖x₀ - xStar‖ + (1 + 4 / 3 * M_av) * err ε := by
  set ρ : ℝ := min (r / 2) δ_av
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) hδ_av; have hρ_δ : ρ ≤ δ_av := min_le_right _ _
  set r₀ : ℝ := ρ / max M_av 1; have hr₀_pos : 0 < r₀ := div_pos hρ_pos (by positivity)
  have hr₀_δ : r₀ ≤ δ_av := (div_le_self hρ_pos.le (le_max_right _ _)).trans hρ_δ
  set ε₁ : ℝ := min εT (min ε_err (T / 2))
  have hε₁_mem : ε₁ ∈ Set.Ioc 0 ε₀ :=
    ⟨lt_min hεT.1 (lt_min hε_err.1 (half_pos hT)), (min_le_left _ _).trans hεT.2⟩
  refine ⟨r₀, hr₀_pos, ε₁, hε₁_mem, 4 * M_av, by positivity, Real.log 4 / T,
    div_pos (Real.log_pos (by norm_num)) hT, fun x₀ hx₀ ε hε k ↦ ?_⟩
  have hε_T : ε ∈ Set.Ioc 0 εT := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_err_mem : ε ∈ Set.Ioc 0 ε_err :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_ε₀ : ε ∈ Set.Ioc 0 ε₀ := ⟨hε.1, hε.2.trans hε₁_mem.2⟩
  obtain ⟨hK_pos, hK_le_T, hK_contr⟩ := floor_div_contraction hM_av hc_av hT hε.1
    (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))) hT_contr
  set K : ℕ := ⌊T / ε⌋₊; set n : ℕ := k / K; set j : ℕ := k % K
  have hnj : n * K + j = k := by dsimp only [n, j]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hj_lt : j < K := Nat.mod_lt k hK_pos
  obtain ⟨hn_r₀, hn_bd⟩ := macro_grid_bound hε_ε₀ hK_le_T hK_contr hM_av hc_av hρ_pos hρ_δ hStab
    (fun s y hy k' hk' ↦ hShift s y ε hε_T hy k' hk') (herr_nn ε) (herr_small ε hε_err_mem) hx₀ n
  set xs : E := eulerOrbit f ε x₀ (n * K)
  have hxs_mem : xs ∈ closedBall xStar r₀ := by simpa [mem_closedBall, dist_eq_norm] using hn_r₀
  have hxs_δ : xs ∈ closedBall xStar δ_av :=
    mem_closedBall.mpr (by simpa [dist_eq_norm] using hn_r₀.trans hr₀_δ)
  have hdiff_j : ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε xs j‖ ≤ err ε := by
    rw [← hnj, eulerOrbit_add]
    exact (hShift (n * K) xs ε hε_T (fun i _ ↦ avgEulerOrbit_mem_closedBall_of_expStab hM_av hc_av
      hρ_pos hρ_δ hε_ε₀ hStab hxs_mem i) j ((by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (K : ℝ)).trans
        ((le_div_iff₀ hε.1).mpr hK_le_T))).2
  have hexp1 : Real.exp (-c_av * ε * (j : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_av.le)
      hε.1.le) (Nat.cast_nonneg j))
  have havg_j : ‖avgEulerOrbit fAv ε xs j - xStar‖ ≤ M_av * ‖xs - xStar‖ :=
    (hStab xs hxs_δ ε hε_ε₀ j).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hM_av.le)
        (norm_nonneg _)).trans_eq (by rw [mul_one]))
  have hpow_exp : (1 / 4 : ℝ) ^ n ≤ 4 * Real.exp (-(Real.log 4 / T) * ε * (k : ℝ)) := by
    have hk_le : ε * (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * T := by
      have hj_le_T : (j : ℝ) * ε ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) hε.1.le).trans hK_le_T
      calc ε * (k : ℝ) = (n : ℝ) * ((K : ℝ) * ε) + (j : ℝ) * ε := by rw [← hnj]; push_cast; ring
        _ ≤ (n : ℝ) * T + T := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring
    have hexp_le : (1 / 4 : ℝ) ^ (n + 1) ≤ Real.exp (-(Real.log 4 / T) * ε * (k : ℝ)) := by
      rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hdiv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hT).mpr hk_le)
        (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
      nlinarith [show -(Real.log 4 / T) * ε * (k : ℝ) = -(Real.log 4 * (ε * (k : ℝ) / T)) by ring]
    calc (1 / 4 : ℝ) ^ n = 4 * (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
      _ ≤ 4 * Real.exp (-(Real.log 4 / T) * ε * (k : ℝ)) := by gcongr
  calc ‖eulerOrbit f ε x₀ k - xStar‖
      ≤ ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε xs j‖ +
          ‖avgEulerOrbit fAv ε xs j - xStar‖ := by
        rw [← sub_add_sub_cancel (eulerOrbit f ε x₀ k) (avgEulerOrbit fAv ε xs j) xStar]
        exact norm_add_le _ _
    _ ≤ err ε + M_av * ((1 / 4 : ℝ) ^ n * ‖x₀ - xStar‖ + (4 / 3 : ℝ) * err ε) :=
        add_le_add hdiff_j (havg_j.trans (mul_le_mul_of_nonneg_left hn_bd hM_av.le))
    _ = M_av * (1 / 4 : ℝ) ^ n * ‖x₀ - xStar‖ + (1 + 4 / 3 * M_av) * err ε := by ring
    _ ≤ 4 * M_av * Real.exp (-(Real.log 4 / T) * ε * (k : ℝ)) * ‖x₀ - xStar‖ +
          (1 + 4 / 3 * M_av) * err ε := by
        calc M_av * (1 / 4 : ℝ) ^ n * ‖x₀ - xStar‖ + (1 + 4 / 3 * M_av) * err ε
            ≤ M_av * (4 * Real.exp (-(Real.log 4 / T) * ε * (k : ℝ))) * ‖x₀ - xStar‖ +
                (1 + 4 / 3 * M_av) * err ε := by gcongr
          _ = _ := by ring

/-- **Infinite-Horizon General Discrete-Time Averaging Theorem**: if the averaged Euler flow
is uniformly locally exponentially stable at $x^*$, then under the general averaging hypotheses
on $\overline{B}(x^*, r)$ there exist $r_0 > 0$, $\varepsilon_1 \in (0, \varepsilon_0]$,
$M', c' > 0$, and $\eta : \mathbb{R} \to \mathbb{R}$ with $\eta \ge 0$ and
$\eta(\varepsilon) \to 0$ as $\varepsilon \to 0^+$ such that every Euler orbit starting in
$\overline{B}(x^*, r_0)$ satisfies
$\|x_k - x^*\| \le M' e^{-c' \varepsilon k} \|x_0 - x^*\| + \eta(\varepsilon)$ for all
$k \in \mathbb{N}$. -/
theorem eulerOrbit_infinite_horizon_of_averaging
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r ε₀ l₁ l₂ lAv M_av c_av δ_av : ℝ}
    (hr : 0 < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hAvg : ∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ closedBall xStar r,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N), (f₀ k x - fAv x)‖ ≤ δ)
    (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hδ_av : 0 < δ_av)
    (hStab : ∀ x ∈ closedBall xStar δ_av, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε x k - xStar‖ ≤ M_av * Real.exp (-c_av * ε * (k : ℝ)) * ‖x - xStar‖) :
    ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc 0 ε₀, ∃ M' > 0, ∃ c' > 0, ∃ η : ℝ → ℝ,
      (∀ ε, 0 ≤ η ε) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ x₀ ∈ closedBall xStar r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖eulerOrbit f ε x₀ k - xStar‖ ≤ M' * Real.exp (-c' * ε * (k : ℝ)) * ‖x₀ - xStar‖ + η ε := by
  set ρ : ℝ := min (r / 2) δ_av
  obtain ⟨hT_pos, hT_contr⟩ := exp_neg_half_le_quarter_of_max M_av c_av hM_av hc_av
  obtain ⟨εT, hεT, Ψ, hΨ_nn, hΨ_lim, hShift⟩ :=
    tendsto_eulerOrbit_shift_sub_avgEulerOrbit_of_averaging
      (lt_min (half_pos hr) hδ_av).le ((min_le_left _ _).trans_lt (half_lt_self hr))
      hε₀ hl₁ hl₂ hlAv hT_pos hLip hEps hLipAv hAvg
  set thresh : ℝ := ρ / max M_av 1 / 2
  obtain ⟨δ_lim, hδ_lim_pos, hδ_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hΨ_lim thresh (by positivity)
  have hΨ_small : ∀ ε ∈ Set.Ioc 0 (min ε₀ (δ_lim / 2)), Ψ ε ≤ thresh := fun ε hε ↦ by
    have hbd := hδ_lim hε.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact (hε.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_lim_pos))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΨ_nn ε)] at hbd; exact hbd.le
  obtain ⟨r₀, hr₀, ε₁, hε₁, M', hM', c', hc', hmain⟩ :=
    eulerOrbit_infinite_horizon_of_shift_bound hr hM_av hc_av hδ_av hT_pos hT_contr hStab hεT
      ⟨lt_min hε₀ (half_pos hδ_lim_pos), min_le_left _ _⟩ hΨ_nn hΨ_small hShift
  exact ⟨r₀, hr₀, ε₁, hε₁, M', hM', c', hc', fun ε ↦ (1 + 4 / 3 * M_av) * Ψ ε,
    fun ε ↦ mul_nonneg (by positivity) (hΨ_nn ε),
    by simpa using hΨ_lim.const_mul (1 + 4 / 3 * M_av), hmain⟩

/-- **Infinite-Horizon Periodic $O(\varepsilon)$ Averaging Theorem**: under $p$-periodicity with
zero mean discrepancy and uniform local exponential stability of the averaged orbit at $x^*$,
every Euler orbit starting in $\overline{B}(x^*, r_0)$ satisfies
$\|x_k - x^*\| \le M' e^{-c' \varepsilon k} \|x_0 - x^*\| + C' \varepsilon$ for all
$k \in \mathbb{N}$. -/
theorem eulerOrbit_infinite_horizon_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r ε₀ l₁ l₂ lAv M_av c_av δ_av : ℝ} {p : ℕ}
    (hr : 0 < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv) (hp : 0 < p)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hPer : ∀ k x, f₀ (k + p) x = f₀ k x)
    (hMean : ∀ x ∈ closedBall xStar r, ∑ j ∈ Finset.range p, (f₀ j x - fAv x) = 0)
    (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hδ_av : 0 < δ_av)
    (hStab : ∀ x ∈ closedBall xStar δ_av, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε x k - xStar‖ ≤ M_av * Real.exp (-c_av * ε * (k : ℝ)) * ‖x - xStar‖) :
    ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc 0 ε₀, ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ x₀ ∈ closedBall xStar r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖eulerOrbit f ε x₀ k - xStar‖ ≤
          M' * Real.exp (-c' * ε * (k : ℝ)) * ‖x₀ - xStar‖ + C' * ε := by
  set ρ : ℝ := min (r / 2) δ_av
  obtain ⟨hT_pos, hT_contr⟩ := exp_neg_half_le_quarter_of_max M_av c_av hM_av hc_av
  obtain ⟨εT, hεT, C, hC, hShift⟩ :=
    eulerOrbit_shift_sub_avgEulerOrbit_le_mul_of_periodic
      (lt_min (half_pos hr) hδ_av).le ((min_le_left _ _).trans_lt (half_lt_self hr))
      hε₀ hl₁ hl₂ hlAv hT_pos hp hLip hEps hLipAv hPer hMean
  set thresh : ℝ := ρ / max M_av 1 / 2
  have herr_small : ∀ ε ∈ Set.Ioc 0 (min ε₀ (thresh / C)), C * max ε 0 ≤ thresh := fun ε hε ↦ by
    rw [max_eq_left hε.1.le]
    exact (mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hC.le).trans_eq
      (mul_div_cancel₀ thresh hC.ne')
  obtain ⟨r₀, hr₀, ε₁, hε₁, M', hM', c', hc', hmain⟩ :=
    eulerOrbit_infinite_horizon_of_shift_bound hr hM_av hc_av hδ_av hT_pos hT_contr hStab hεT
      ⟨lt_min hε₀ (div_pos (by positivity) hC), min_le_left _ _⟩
      (fun ε ↦ mul_nonneg hC.le (le_max_right _ _)) herr_small
      (fun s x₀ ε hε hy k hk ↦ by simpa [max_eq_left hε.1.le] using hShift s x₀ ε hε hy k hk)
  refine ⟨r₀, hr₀, ε₁, hε₁, M', hM', c', hc', (1 + 4 / 3 * M_av) * C, by positivity, ?_⟩
  intro x₀ hx₀ ε hε k; have hk_bd := hmain x₀ hx₀ ε hε k
  rw [max_eq_left hε.1.le] at hk_bd; simpa only [mul_assoc] using hk_bd

/-- **Infinite-Horizon Periodic Incremental Orbit-Closeness Theorem**: if in addition to the
hypotheses of `eulerOrbit_infinite_horizon_of_periodic`, the averaged Euler flow is incrementally
exponentially contracting on $\overline{B}(x^*, \delta_{\mathrm{av}})$, then the perturbed and
averaged Euler orbits starting at the same $x_0 \in \overline{B}(x^*, r_0)$ remain uniformly
$O(\varepsilon)$-close for all $k \in \mathbb{N}$. -/
theorem eulerOrbit_sub_avgEulerOrbit_infinite_horizon_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → E → ℝ → E} {f₀ : ℕ → E → E} {fAv : E → E} {xStar : E}
    {r ε₀ l₁ l₂ lAv M_av c_av δ_av : ℝ} {p : ℕ}
    (hr : 0 < r) (hε₀ : 0 < ε₀)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlAv : 0 ≤ lAv) (hp : 0 < p)
    (hLip : ∀ k, ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x₁ ε - f k x₂ ε‖ ≤ l₁ * ‖x₁ - x₂‖)
    (hEps : ∀ k, ∀ x ∈ closedBall xStar r,
      ∀ ε ∈ Set.Ioc 0 ε₀, ‖f k x ε - f₀ k x‖ ≤ l₂ * ε * (1 + ‖x‖))
    (hLipAv : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖fAv x₁ - fAv x₂‖ ≤ lAv * ‖x₁ - x₂‖)
    (hPer : ∀ k x, f₀ (k + p) x = f₀ k x)
    (hMean : ∀ x ∈ closedBall xStar r, ∑ j ∈ Finset.range p, (f₀ j x - fAv x) = 0)
    (hM_av : 0 < M_av) (hc_av : 0 < c_av) (hδ_av : 0 < δ_av)
    (hStab : ∀ x ∈ closedBall xStar δ_av, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε x k - xStar‖ ≤ M_av * Real.exp (-c_av * ε * (k : ℝ)) * ‖x - xStar‖)
    (hInc : ∀ x ∈ closedBall xStar δ_av, ∀ y ∈ closedBall xStar δ_av, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ k : ℕ,
      ‖avgEulerOrbit fAv ε x k - avgEulerOrbit fAv ε y k‖ ≤
        M_av * Real.exp (-c_av * ε * (k : ℝ)) * ‖x - y‖) :
    ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc 0 ε₀, ∃ C_inf > 0,
      ∀ x₀ ∈ closedBall xStar r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε x₀ k‖ ≤ C_inf * ε := by
  set ρ : ℝ := min (r / 2) δ_av
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) hδ_av; have hρ_δ : ρ ≤ δ_av := min_le_right _ _
  set r₀ : ℝ := ρ / max M_av 1; have hr₀_pos : 0 < r₀ := div_pos hρ_pos (by positivity)
  have hr₀_δ : r₀ ≤ δ_av := (div_le_self hρ_pos.le (le_max_right _ _)).trans hρ_δ
  obtain ⟨hT_pos, hT_contr⟩ := exp_neg_half_le_quarter_of_max M_av c_av hM_av hc_av
  set T : ℝ := 2 * max 1 (Real.log (4 * M_av) / c_av)
  obtain ⟨εT, hεT, C, hC, hShift⟩ :=
    eulerOrbit_shift_sub_avgEulerOrbit_le_mul_of_periodic
      hρ_pos.le ((min_le_left _ _).trans_lt (half_lt_self hr))
      hε₀ hl₁ hl₂ hlAv hT_pos hp hLip hEps hLipAv hPer hMean
  set ε₁ : ℝ := min εT (min (r₀ / (2 * C)) (T / 2))
  have hε₁_mem : ε₁ ∈ Set.Ioc 0 ε₀ :=
    ⟨lt_min hεT.1 (lt_min (div_pos hr₀_pos (by positivity)) (half_pos hT_pos)),
      (min_le_left _ _).trans hεT.2⟩
  refine ⟨r₀, hr₀_pos, ε₁, hε₁_mem, (1 + 4 / 3 * M_av) * C, by positivity, fun x₀ hx₀ ε hε k ↦ ?_⟩
  have hε_T : ε ∈ Set.Ioc 0 εT := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_ε₀ : ε ∈ Set.Ioc 0 ε₀ := ⟨hε.1, hε.2.trans hε₁_mem.2⟩
  have hCε_le : C * ε ≤ r₀ / 2 :=
    (mul_le_mul_of_nonneg_left (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hC.le).trans_eq (by field_simp [hC.ne'])
  obtain ⟨hK_pos, hK_le_T, hK_contr⟩ := floor_div_contraction hM_av hc_av hT_pos hε.1
    (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))) hT_contr
  set K : ℕ := ⌊T / ε⌋₊
  have hstay (x : E) (hx : x ∈ closedBall xStar r₀) (i : ℕ) :
      avgEulerOrbit fAv ε x i ∈ closedBall xStar ρ :=
    avgEulerOrbit_mem_closedBall_of_expStab hM_av hc_av hρ_pos hρ_δ hε_ε₀ hStab hx i
  have hmacro_r₀ := macro_grid_bound hε_ε₀ hK_le_T hK_contr hM_av hc_av hρ_pos hρ_δ hStab
    (fun s y hy k' hk' ↦ hShift s y ε hε_T hy k' hk') (mul_nonneg hC.le hε.1.le) hCε_le hx₀
  have hxs_mem (m : ℕ) : eulerOrbit f ε x₀ (m * K) ∈ closedBall xStar r₀ := by
    simpa [mem_closedBall, dist_eq_norm] using (hmacro_r₀ m).1
  have hxs_δ (m : ℕ) : eulerOrbit f ε x₀ (m * K) ∈ closedBall xStar δ_av :=
    mem_closedBall.mpr (by simpa [dist_eq_norm] using (hmacro_r₀ m).1.trans hr₀_δ)
  have hys_δ (m : ℕ) : avgEulerOrbit fAv ε x₀ (m * K) ∈ closedBall xStar δ_av :=
    closedBall_subset_closedBall hρ_δ (hstay x₀ hx₀ _)
  have hmacro_diff : ∀ n : ℕ,
      ‖eulerOrbit f ε x₀ (n * K) - avgEulerOrbit fAv ε x₀ (n * K)‖ ≤ (4 / 3 : ℝ) * C * ε := by
    intro n; induction n with
    | zero => simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) hC.le) hε.1.le
    | succ n ih =>
      set xs := eulerOrbit f ε x₀ (n * K); set ys := avgEulerOrbit fAv ε x₀ (n * K)
      have hstep_err : ‖eulerOrbit f ε x₀ ((n + 1) * K) - avgEulerOrbit fAv ε xs K‖ ≤ C * ε := by
        rw [Nat.succ_mul, eulerOrbit_add]
        exact (hShift (n * K) xs ε hε_T (fun j _ ↦ hstay xs (hxs_mem n) j) K
          ((le_div_iff₀ hε.1).mpr hK_le_T)).2
      have hinc_K : ‖avgEulerOrbit fAv ε xs K - avgEulerOrbit fAv ε ys K‖ ≤
          (1 / 4 : ℝ) * ‖xs - ys‖ :=
        (hInc xs (hxs_δ n) ys (hys_δ n) ε hε_ε₀ K).trans
          (mul_le_mul_of_nonneg_right hK_contr (norm_nonneg _))
      calc ‖eulerOrbit f ε x₀ ((n + 1) * K) - avgEulerOrbit fAv ε x₀ ((n + 1) * K)‖
          = ‖(eulerOrbit f ε x₀ ((n + 1) * K) - avgEulerOrbit fAv ε xs K) +
              (avgEulerOrbit fAv ε xs K - avgEulerOrbit fAv ε ys K)‖ := by
            rw [sub_add_sub_cancel, show avgEulerOrbit fAv ε ys K =
              avgEulerOrbit fAv ε x₀ ((n + 1) * K) by rw [Nat.succ_mul, avgEulerOrbit_add]]
        _ ≤ C * ε + (1 / 4 : ℝ) * ‖xs - ys‖ := (norm_add_le _ _).trans (add_le_add hstep_err hinc_K)
        _ ≤ C * ε + (1 / 4 : ℝ) * ((4 / 3 : ℝ) * C * ε) := by gcongr
        _ = (4 / 3 : ℝ) * C * ε := by ring
  set n : ℕ := k / K; set j : ℕ := k % K
  have hnj : n * K + j = k := by dsimp only [n, j]; rw [Nat.mul_comm, Nat.div_add_mod]
  set xs := eulerOrbit f ε x₀ (n * K); set ys := avgEulerOrbit fAv ε x₀ (n * K)
  have hdiff_j : ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε xs j‖ ≤ C * ε := by
    rw [← hnj, eulerOrbit_add]
    exact (hShift (n * K) xs ε hε_T (fun i _ ↦ hstay xs (hxs_mem n) i) j
      ((by exact_mod_cast (Nat.mod_lt k hK_pos).le : (j : ℝ) ≤ (K : ℝ)).trans
        ((le_div_iff₀ hε.1).mpr hK_le_T))).2
  have hexp1 : Real.exp (-c_av * ε * (j : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_av.le)
      hε.1.le) (Nat.cast_nonneg j))
  have hinc_j : ‖avgEulerOrbit fAv ε xs j - avgEulerOrbit fAv ε ys j‖ ≤ M_av * ‖xs - ys‖ :=
    (hInc xs (hxs_δ n) ys (hys_δ n) ε hε_ε₀ j).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hM_av.le)
        (norm_nonneg _)).trans_eq (by rw [mul_one]))
  calc ‖eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε x₀ k‖
      = ‖(eulerOrbit f ε x₀ k - avgEulerOrbit fAv ε xs j) +
          (avgEulerOrbit fAv ε xs j - avgEulerOrbit fAv ε ys j)‖ := by
        rw [sub_add_sub_cancel, ← avgEulerOrbit_add, hnj]
    _ ≤ C * ε + M_av * ‖xs - ys‖ := (norm_add_le _ _).trans (add_le_add hdiff_j hinc_j)
    _ ≤ C * ε + M_av * ((4 / 3 : ℝ) * C * ε) := by have := hmacro_diff n; gcongr
    _ = (1 + 4 / 3 * M_av) * C * ε := by ring

end InfiniteHorizon

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Scalar $2$-periodic linear vector field $f(k, x, \varepsilon) = -x + (-1)^k$ on
$\mathbb{R}$. -/
@[expose] def alternatingLinearField (k : ℕ) (x _ε : ℝ) : ℝ := -x + (-1 : ℝ) ^ k

@[simp, grind =]
theorem alternatingLinearField_apply (k : ℕ) (x ε : ℝ) :
    alternatingLinearField k x ε = -x + (-1 : ℝ) ^ k := rfl

private lemma avgEulerOrbit_neg_id (ε x : ℝ) (k : ℕ) :
    avgEulerOrbit (fun y : ℝ ↦ -y) ε x k = (1 - ε) ^ k * x := by
  induction k with | zero => simp | succ k ih => rw [avgEulerOrbit_succ, ih, pow_succ']; ring

private lemma avgEulerOrbit_neg_id_contraction (x : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2 : ℝ))
    (k : ℕ) :
    ‖avgEulerOrbit (fun y : ℝ ↦ -y) ε x k‖ ≤ 1 * Real.exp (-1 * ε * (k : ℝ)) * ‖x‖ := by
  rw [avgEulerOrbit_neg_id, norm_mul, one_mul,
    Real.norm_of_nonneg (pow_nonneg (by linarith [hε.2]) k)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  simpa using one_sub_mul_pow_le_exp_neg_mul (c := 1) (ε := ε) (by linarith [hε.2]) k

private lemma alternatingLinear_hypotheses :
    (∀ k, ∀ x₁ ∈ closedBall (0 : ℝ) 1, ∀ x₂ ∈ closedBall (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioc 0 (1 / 2 : ℝ),
        ‖alternatingLinearField k x₁ ε - alternatingLinearField k x₂ ε‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ k, ∀ x ∈ closedBall (0 : ℝ) 1, ∀ ε ∈ Set.Ioc 0 (1 / 2 : ℝ),
      ‖alternatingLinearField k x ε - (-x + (-1 : ℝ) ^ k)‖ ≤ 0 * ε * (1 + ‖x‖)) ∧
    (∀ x₁ ∈ closedBall (0 : ℝ) 1, ∀ x₂ ∈ closedBall (0 : ℝ) 1,
      ‖(-x₁ : ℝ) - (-x₂)‖ ≤ 1 * ‖x₁ - x₂‖) := by
  refine ⟨fun k x₁ _ x₂ _ ε _ ↦ ?_, fun k x _ ε _ ↦ by simp [alternatingLinearField],
    fun x₁ _ x₂ _ ↦ ?_⟩ <;>
  · simp only [alternatingLinearField_apply, add_sub_add_right_eq_sub, sub_neg_eq_add,
      Real.norm_eq_abs, one_mul]
    rw [show -x₁ + x₂ = -(x₁ - x₂) by ring, abs_neg]

/-- **Positive periodic witness on $\mathbb{R}$ (infinite-horizon convergence)**: for
$f(k, x, \varepsilon) = -x + (-1)^k$ and $f_{\mathrm{av}}(x) = -x$, every Euler orbit starting
sufficiently close to $0$ decays exponentially into an $O(\varepsilon)$ neighborhood of $0$. -/
theorem eulerOrbit_alternatingLinear_infinite_horizon :
    ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc 0 (1 / 2 : ℝ), ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ x₀ ∈ closedBall (0 : ℝ) r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖eulerOrbit alternatingLinearField ε x₀ k - 0‖ ≤
          M' * Real.exp (-c' * ε * (k : ℝ)) * ‖x₀ - 0‖ + C' * ε :=
  have ⟨h1, h2, h3⟩ := alternatingLinear_hypotheses
  eulerOrbit_infinite_horizon_of_periodic
    (f := alternatingLinearField) (f₀ := fun k x ↦ -x + (-1 : ℝ) ^ k) (fAv := fun x ↦ -x)
    (xStar := 0) (r := 1) (ε₀ := 1 / 2) (l₁ := 1) (l₂ := 0) (lAv := 1) (p := 2)
    (M_av := 1) (c_av := 1) (δ_av := 1)
    zero_lt_one (by norm_num) zero_le_one le_rfl zero_le_one (by norm_num) h1 h2 h3
    (fun k x ↦ by simp [pow_add]) (fun x _ ↦ by simp [Finset.sum_range_succ])
    zero_lt_one zero_lt_one zero_lt_one
    (fun x _ ε hε k ↦ by simpa only [sub_zero] using avgEulerOrbit_neg_id_contraction x hε k)

/-- **Positive periodic witness on $\mathbb{R}$ (uniform infinite-horizon $O(\varepsilon)$
orbit closeness)**: for $f(k, x, \varepsilon) = -x + (-1)^k$, the perturbed and averaged
Euler orbits stay $O(\varepsilon)$-close uniformly over all $k \in \mathbb{N}$. -/
theorem eulerOrbit_sub_avgEulerOrbit_alternatingLinear_infinite_horizon :
    ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc 0 (1 / 2 : ℝ), ∃ C_inf > 0,
      ∀ x₀ ∈ closedBall (0 : ℝ) r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖eulerOrbit alternatingLinearField ε x₀ k - avgEulerOrbit (fun x : ℝ ↦ -x) ε x₀ k‖ ≤
          C_inf * ε :=
  have ⟨h1, h2, h3⟩ := alternatingLinear_hypotheses
  eulerOrbit_sub_avgEulerOrbit_infinite_horizon_of_periodic
    (f := alternatingLinearField) (f₀ := fun k x ↦ -x + (-1 : ℝ) ^ k) (fAv := fun x ↦ -x)
    (xStar := 0) (r := 1) (ε₀ := 1 / 2) (l₁ := 1) (l₂ := 0) (lAv := 1) (p := 2)
    (M_av := 1) (c_av := 1) (δ_av := 1)
    zero_lt_one (by norm_num) zero_le_one le_rfl zero_le_one (by norm_num) h1 h2 h3
    (fun k x ↦ by simp [pow_add]) (fun x _ ↦ by simp [Finset.sum_range_succ])
    zero_lt_one zero_lt_one zero_lt_one
    (fun x _ ε hε k ↦ by simpa only [sub_zero] using avgEulerOrbit_neg_id_contraction x hε k)
    (fun x _ y _ ε hε k ↦ by
      rw [show avgEulerOrbit (fun z : ℝ ↦ -z) ε x k - avgEulerOrbit (fun z : ℝ ↦ -z) ε y k =
        avgEulerOrbit (fun z : ℝ ↦ -z) ε (x - y) k by simp only [avgEulerOrbit_neg_id]; ring]
      exact avgEulerOrbit_neg_id_contraction (x - y) hε k)

/-- At `x₀ = 0`, the first step of `alternatingLinearField` equals `ε`, confirming that the
$O(\varepsilon)$ residual term is genuinely active. -/
theorem eulerOrbit_alternatingLinear_zero_one (ε : ℝ) :
    eulerOrbit alternatingLinearField ε 0 1 = ε := by simp [alternatingLinearField]

/-- Non-periodic forcing $f(k, x, \varepsilon) = (k + 1)^{-1/2}$ on $\mathbb{R}$ with zero
limiting average and unbounded partial sums. -/
@[expose] noncomputable def invSqrtStepField (k : ℕ) (_x _ε : ℝ) : ℝ := (Real.sqrt ((k : ℝ) + 1))⁻¹

@[simp, grind =]
theorem invSqrtStepField_apply (k : ℕ) (x ε : ℝ) :
    invSqrtStepField k x ε = (Real.sqrt ((k : ℝ) + 1))⁻¹ := rfl

private lemma invSqrt_le_two_mul_diff (j : ℕ) :
    (Real.sqrt ((j : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) := by
  have hj1_pos : (0 : ℝ) < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hj_le := Real.sqrt_le_sqrt (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
  have hprod : (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) *
      (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) = 1 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1),
      Real.sq_sqrt (Nat.cast_nonneg j)]
  have hmul : 1 ≤ 2 * Real.sqrt ((j : ℝ) + 1) * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) :=
    hprod.symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hj_le))
  exact (inv_le_iff_one_le_mul₀ hj1_pos).mpr (by linarith)

private lemma two_mul_diff_le_invSqrt (j : ℕ) :
    2 * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt ((j : ℝ) + 1)) ≤ (Real.sqrt ((j : ℝ) + 1))⁻¹ := by
  have hj1_pos : (0 : ℝ) < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hj_le := Real.sqrt_le_sqrt (by linarith : (j : ℝ) + 1 ≤ (j : ℝ) + 2)
  have hprod : (Real.sqrt ((j : ℝ) + 2) + Real.sqrt ((j : ℝ) + 1)) *
      (Real.sqrt ((j : ℝ) + 2) - Real.sqrt ((j : ℝ) + 1)) = 1 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  have hmul := (mul_le_mul_of_nonneg_right (by linarith : 2 * Real.sqrt ((j : ℝ) + 1) ≤
    Real.sqrt ((j : ℝ) + 2) + Real.sqrt ((j : ℝ) + 1)) (sub_nonneg.mpr hj_le)).trans_eq hprod
  exact ((le_div_iff₀ hj1_pos).mpr (by linarith)).trans_eq (one_div _)

private lemma eulerOrbit_invSqrtStep_eq (ε : ℝ) (N : ℕ) :
    eulerOrbit invSqrtStepField ε 0 N = ε * ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  induction N with | zero => simp | succ N ih =>
    rw [eulerOrbit_succ, ih, Finset.sum_range_succ, mul_add, smul_eq_mul]; rfl

/-- **Sharpness witness verification**: `invSqrtStepField` satisfies all hypotheses of
`tendsto_eulerOrbit_sub_avgEulerOrbit_of_averaging` on `closedBall (0 : ℝ) 1` with `fAv = 0`,
`l₁ = l₂ = lAv = 0`, and `ε₀ = 1`. -/
theorem invSqrtStepField_satisfies_averaging :
    (∀ k, ∀ x₁ ∈ closedBall (0 : ℝ) 1, ∀ x₂ ∈ closedBall (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioc 0 (1 : ℝ),
        ‖invSqrtStepField k x₁ ε - invSqrtStepField k x₂ ε‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    (∀ k, ∀ x ∈ closedBall (0 : ℝ) 1, ∀ ε ∈ Set.Ioc 0 (1 : ℝ),
        ‖invSqrtStepField k x ε - (Real.sqrt ((k : ℝ) + 1))⁻¹‖ ≤ 0 * ε * (1 + ‖x‖)) ∧
    (∀ x₁ ∈ closedBall (0 : ℝ) 1, ∀ x₂ ∈ closedBall (0 : ℝ) 1,
      ‖(0 : ℝ) - 0‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    (∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ closedBall (0 : ℝ) 1,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N),
          ((Real.sqrt ((k : ℝ) + 1))⁻¹ - (0 : ℝ))‖ ≤ δ) := by
  refine ⟨fun k x₁ _ x₂ _ ε _ ↦ by simp, fun k x _ ε _ ↦ by simp, fun x₁ _ x₂ _ ↦ by simp, ?_⟩
  intro δ hδ; refine ⟨Nat.ceil (4 / δ ^ 2) + 1, Nat.succ_pos _, fun s N hN x _ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hN
  have hN_ge : 4 / δ ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hN)
  have hshift : ∑ k ∈ Finset.Ico s (s + N), (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
      ∑ j ∈ Finset.range N, (Real.sqrt ((j : ℝ) + 1))⁻¹ := by
    rw [sum_Ico_eq_sum_range]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s])
  have htele : ∑ j ∈ Finset.range N, (Real.sqrt ((j : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) :=
    calc ∑ j ∈ Finset.range N, (Real.sqrt ((j : ℝ) + 1))⁻¹
        ≤ ∑ j ∈ Finset.range N, 2 * (Real.sqrt (((j + 1 : ℕ) : ℝ)) - Real.sqrt (j : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ by push_cast; exact invSqrt_le_two_mul_diff j
      _ = 2 * Real.sqrt (N : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ ↦ Real.sqrt (j : ℝ))]; simp
  have havg_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico s (s + N), (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  simp only [sub_zero, smul_eq_mul, Real.norm_of_nonneg havg_nn]
  have hsqrtN : 2 / δ ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by positivity) hN_pos.le).mpr
    (by calc (2 / δ) ^ 2 = 4 / δ ^ 2 := by ring
      _ ≤ (N : ℝ) := hN_ge)
  calc (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico s (s + N), (Real.sqrt ((k : ℝ) + 1))⁻¹
      ≤ (N : ℝ)⁻¹ * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hshift.trans htele) (inv_nonneg.mpr hN_pos.le)
    _ = 2 / Real.sqrt (N : ℝ) := by
        have hsq := Real.mul_self_sqrt hN_pos.le; have hs := Real.sqrt_pos.mpr hN_pos
        field_simp [hN_pos.ne', hs.ne']; linarith
    _ ≤ 2 / (2 / δ) := div_le_div_of_nonneg_left zero_le_two (by positivity) hsqrtN
    _ = δ := by field_simp [hδ.ne']

/-- **Sharpness lower bound**: for all `ε ∈ Set.Ioc 0 (1 / 4)`, the Euler orbit of
`invSqrtStepField` at `0` reaches at least `√ε` by time `⌊1 / ε⌋₊`. -/
theorem eulerOrbit_invSqrtStep_ge_sqrt {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 4 : ℝ)) :
    Real.sqrt ε ≤ eulerOrbit invSqrtStepField ε 0 ⌊1 / ε⌋₊ := by
  set N : ℕ := ⌊1 / ε⌋₊
  have hε_pos : 0 < ε := hε.1; have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqrt_le_half : Real.sqrt ε ≤ 1 / 2 := (Real.sqrt_le_sqrt hε.2).trans_eq
    (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hinv_sqrt : 1 / Real.sqrt ε < Real.sqrt ((N : ℝ) + 1) := (Real.lt_sqrt (by positivity)).mpr
    (by calc (1 / Real.sqrt ε) ^ 2 = 1 / ε := by rw [div_pow, one_pow, Real.sq_sqrt hε_pos.le]
      _ < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε))
  have hsum_lower : 1 / Real.sqrt ε ≤ ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    have htele : 2 * (Real.sqrt ((N : ℝ) + 1) - 1) ≤
        ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
      calc 2 * (Real.sqrt ((N : ℝ) + 1) - 1)
            = 2 * ∑ k ∈ Finset.range N,
                (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) - Real.sqrt ((k : ℝ) + 1)) := by
              rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1))]; simp
        _ = ∑ k ∈ Finset.range N, 2 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
        _ ≤ ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ two_mul_diff_le_invSqrt k
    have h1_le : (1 : ℝ) ≤ 1 / (2 * Real.sqrt ε) := (one_le_div (by positivity)).mpr (by linarith)
    exact (calc 1 / Real.sqrt ε = 2 * (1 / Real.sqrt ε - 1 / (2 * Real.sqrt ε)) := by ring
      _ ≤ 2 * (Real.sqrt ((N : ℝ) + 1) - 1) := by gcongr).trans htele
  rw [eulerOrbit_invSqrtStep_eq]
  calc Real.sqrt ε = ε * (1 / Real.sqrt ε) := by
        have hsq := Real.mul_self_sqrt hε_pos.le; field_simp [hsqrt_pos.ne']; linarith
    _ ≤ ε * ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_lower hε_pos.le

/-- **Failure of $O(\varepsilon)$ convergence without bounded partial sums or periodicity**:
for any $C > 0$ and $\varepsilon_T > 0$, there exists $\varepsilon \in (0, \varepsilon_T]$
such that the discrepancy at time $\lfloor 1 / \varepsilon \rfloor \le 1 / \varepsilon$ exceeds
$C \varepsilon$. -/
theorem not_linear_bound_invSqrtStep :
    ¬ ∃ εT > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 εT, ∀ k : ℕ, (k : ℝ) ≤ 1 / ε →
      ‖eulerOrbit invSqrtStepField ε 0 k - avgEulerOrbit (fun _ : ℝ ↦ 0) ε 0 k‖ ≤ C * ε := by
  rintro ⟨εT, hεT, C, hC, hbd⟩
  set ε : ℝ := min εT (min (1 / 4 : ℝ) (1 / (4 * C ^ 2)))
  have hε_pos : 0 < ε := lt_min hεT (lt_min (by norm_num) (by positivity))
  have hupper := hbd ε ⟨hε_pos, min_le_left _ _⟩ ⌊1 / ε⌋₊ (Nat.floor_le (div_pos one_pos hε_pos).le)
  rw [avgEulerOrbit_const_of_eq_zero rfl ε _, sub_zero] at hupper
  have hge := eulerOrbit_invSqrtStep_ge_sqrt ⟨hε_pos, (min_le_right _ _).trans (min_le_left _ _)⟩
  rw [Real.norm_of_nonneg ((Real.sqrt_nonneg ε).trans hge)] at hupper
  have hC_sqrt : C * Real.sqrt ε ≤ 1 / 2 := by
    have hsq : Real.sqrt ε ≤ 1 / (2 * C) := (Real.sqrt_le_left (by positivity)).mpr
      (((min_le_right _ _).trans (min_le_right _ _)).trans_eq
        (show 1 / (4 * C ^ 2) = (1 / (2 * C)) ^ 2 by ring))
    exact (mul_le_mul_of_nonneg_left hsq hC.le).trans_eq (by field_simp [hC.ne'])
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqrt_lt : C * ε < Real.sqrt ε :=
    calc C * ε = (C * Real.sqrt ε) * Real.sqrt ε := by rw [mul_assoc, Real.mul_self_sqrt hε_pos.le]
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hC_sqrt hsqrt_pos.le
      _ < Real.sqrt ε := by linarith
  linarith [hge.trans hupper]

end Witnesses

end Dynamics
