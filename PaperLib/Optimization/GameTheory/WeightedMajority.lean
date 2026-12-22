module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Weights, Freund–Schapire Regret Bounds, and Matrix Game Perturbation

This module formalizes finite standard-simplex constructors (`GameTheory.mkStdSimplex`,
`GameTheory.normalizeWeights`, `GameTheory.empiricalStrategy`), the Freund–Schapire Weighted
Majority Algorithm (`GameTheory.wmaWeightSeq`, `GameTheory.wmaStrategy`, `GameTheory.wmaBeta`,
`GameTheory.wmaRegretBound`, `GameTheory.wma_cumulative_loss_le_general`,
`GameTheory.wma_cumulative_loss_le`), and entrywise monotonicity, $\ell_\infty$ perturbation
stability, and positive scaling invariance for two-player zero-sum matrix games
(`GameTheory.matrixBilinearPayoff_mono`, `GameTheory.maximinValue_matrixBilinearPayoff_mono`,
`GameTheory.maximinValue_matrixBilinearPayoff_le_add_of_entrywise_le`,
`GameTheory.abs_maximinValue_matrixBilinearPayoff_sub_le_of_entrywise_le`,
`GameTheory.matrixBilinearPayoff_smul`, `GameTheory.isSaddlePointOn_matrixBilinearPayoff_smul`,
`GameTheory.maximinValue_matrixBilinearPayoff_smul`).

All theorems are proved constructively or under standard Lean axioms.

## References

* Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, *A Unified Framework for Joint Sensor
  Placement and Scheduling for Intrusion Detection*, arXiv:2606.19695 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace GameTheory

/-! ### Finite standard-simplex constructors -/

section SimplexHelpers

/-- Construct a probability distribution in `Convexity.StdSimplex ℝ α` on a finite type `α` from a
nonnegative weight function `w : α → ℝ` summing to `1`. -/
@[expose] noncomputable def mkStdSimplex {α : Type*} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) : Convexity.StdSimplex ℝ α where
  weights := Finsupp.onFinset Finset.univ w (fun _ _ ↦ Finset.mem_univ _)
  nonneg a := hnonneg a
  total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact hsum

/-- Definitional formula for `mkStdSimplex`. -/
theorem mkStdSimplex_def {α : Type*} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) :
    (mkStdSimplex w hnonneg hsum).weights =
      Finsupp.onFinset Finset.univ w (fun _ _ ↦ Finset.mem_univ _) := rfl

/-- Coordinate evaluation of `mkStdSimplex`. -/
@[simp, grind =]
theorem weights_mkStdSimplex_apply {α : Type*} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) (a : α) :
    (mkStdSimplex w hnonneg hsum).weights a = w a := rfl

/-- Normalize a strictly positive weight vector `w : α → ℝ` on a nonempty finite type `α` into
`Convexity.StdSimplex ℝ α` via $y(a) = w(a) / \sum_{b} w(b)$. -/
@[expose] noncomputable def normalizeWeights {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hpos : ∀ a, 0 < w a) : Convexity.StdSimplex ℝ α :=
  have hsum_pos : 0 < ∑ b : α, w b := Finset.sum_pos (fun b _ ↦ hpos b) Finset.univ_nonempty
  mkStdSimplex (fun a ↦ w a / ∑ b : α, w b)
    (fun a ↦ div_nonneg (hpos a).le hsum_pos.le)
    (by rw [← Finset.sum_div, div_self hsum_pos.ne'])

/-- Definitional formula for `normalizeWeights`. -/
theorem normalizeWeights_def {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hpos : ∀ a, 0 < w a) :
    (normalizeWeights w hpos).weights =
      Finsupp.onFinset Finset.univ (fun a ↦ w a / ∑ b : α, w b)
        (fun _ _ ↦ Finset.mem_univ _) := rfl

/-- Coordinate evaluation of `normalizeWeights`. -/
@[simp, grind =]
theorem weights_normalizeWeights_apply {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hpos : ∀ a, 0 < w a) (a : α) :
    (normalizeWeights w hpos).weights a = w a / ∑ b : α, w b := rfl

/-- Empirical time average $\frac{1}{T} \sum_{t < T} z_t \in \Delta(\alpha)$ of a $T$-step
sequence of mixed strategies $z : \mathbb{N} \to \Delta(\alpha)$ for $T \ge 1$. -/
@[expose] noncomputable def empiricalStrategy {α : Type*} [Fintype α]
    (z : ℕ → Convexity.StdSimplex ℝ α) {T : ℕ} (hT : 1 ≤ T) :
    Convexity.StdSimplex ℝ α :=
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  mkStdSimplex (fun a ↦ (∑ t ∈ Finset.range T, (z t).weights a) / (T : ℝ))
    (fun a ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ (z t).weights_nonneg a) hT_pos.le)
    (by
      rw [← Finset.sum_div, Finset.sum_comm]
      have hones : ∑ t ∈ Finset.range T, ∑ a : α, (z t).weights a = (T : ℝ) := by
        simp [(z _).total_of_fintype]
      rw [hones, div_self hT_pos.ne'])

/-- Definitional formula for `empiricalStrategy`. -/
theorem empiricalStrategy_def {α : Type*} [Fintype α]
    (z : ℕ → Convexity.StdSimplex ℝ α) {T : ℕ} (hT : 1 ≤ T) :
    (empiricalStrategy z hT).weights =
      Finsupp.onFinset Finset.univ
        (fun a ↦ (∑ t ∈ Finset.range T, (z t).weights a) / (T : ℝ))
        (fun _ _ ↦ Finset.mem_univ _) := rfl

/-- Coordinate evaluation of `empiricalStrategy`. -/
@[simp, grind =]
theorem weights_empiricalStrategy_apply {α : Type*} [Fintype α]
    (z : ℕ → Convexity.StdSimplex ℝ α) {T : ℕ} (hT : 1 ≤ T) (a : α) :
    (empiricalStrategy z hT).weights a =
      (∑ t ∈ Finset.range T, (z t).weights a) / (T : ℝ) := rfl

end SimplexHelpers

/-! ### Freund–Schapire Weighted Majority Algorithm -/

section WeightedMajorityAlgorithm

/-- Tuned multiplicative penalty parameter
$\beta = (1 + \sqrt{2 \ln |J| / \tilde{L}})^{-1}$ for loss upper bound $\tilde{L}$. -/
@[expose] noncomputable def wmaBeta (J : Type*) [Fintype J] (Ltilde : ℝ) : ℝ :=
  (1 + Real.sqrt (2 * Real.log (Fintype.card J) / Ltilde))⁻¹

/-- Definitional formula for `wmaBeta`. -/
theorem wmaBeta_def (J : Type*) [Fintype J] (Ltilde : ℝ) :
    wmaBeta J Ltilde = (1 + Real.sqrt (2 * Real.log (Fintype.card J) / Ltilde))⁻¹ := rfl

/-- `wmaBeta J Ltilde` is strictly positive for any `Ltilde : ℝ`. -/
theorem wmaBeta_pos (J : Type*) [Fintype J] (Ltilde : ℝ) : 0 < wmaBeta J Ltilde := by
  rw [wmaBeta_def]
  exact inv_pos.mpr (by linarith [Real.sqrt_nonneg (2 * Real.log (Fintype.card J) / Ltilde)])

/-- Tuned Freund–Schapire cumulative regret bound $\sqrt{2 \tilde{L} \ln |J|} + \ln |J|$. -/
@[expose] noncomputable def wmaRegretBound (J : Type*) [Fintype J] (Ltilde : ℝ) : ℝ :=
  Real.sqrt (2 * Ltilde * Real.log (Fintype.card J)) + Real.log (Fintype.card J)

/-- Definitional formula for `wmaRegretBound`. -/
theorem wmaRegretBound_def (J : Type*) [Fintype J] (Ltilde : ℝ) :
    wmaRegretBound J Ltilde =
      Real.sqrt (2 * Ltilde * Real.log (Fintype.card J)) + Real.log (Fintype.card J) := rfl

/-- Unnormalized multiplicative-weight trajectory $w_0(j) = |J|^{-1}$,
$w_{t+1}(j) = w_t(j) \beta^{\ell_t(j)}$. -/
@[expose] noncomputable def wmaWeightSeq {J : Type*} [Fintype J] (β : ℝ) (ℓ : ℕ → J → ℝ) :
    ℕ → J → ℝ
  | 0 => fun _ ↦ (Fintype.card J : ℝ)⁻¹
  | t + 1 => fun j ↦ wmaWeightSeq β ℓ t j * β ^ (ℓ t j)

/-- Initial uniform weight $w_0(j) = |J|^{-1}$. -/
@[simp, grind =]
theorem wmaWeightSeq_zero {J : Type*} [Fintype J] (β : ℝ) (ℓ : ℕ → J → ℝ) (j : J) :
    wmaWeightSeq β ℓ 0 j = (Fintype.card J : ℝ)⁻¹ := rfl

/-- One-step multiplicative weight update $w_{t+1}(j) = w_t(j) \beta^{\ell_t(j)}$. -/
@[simp, grind =]
theorem wmaWeightSeq_succ {J : Type*} [Fintype J] (β : ℝ) (ℓ : ℕ → J → ℝ) (t : ℕ) (j : J) :
    wmaWeightSeq β ℓ (t + 1) j = wmaWeightSeq β ℓ t j * β ^ (ℓ t j) := rfl

/-- Closed-form cumulative-loss representation $w_T(j) = |J|^{-1} \beta^{\sum_{t < T} \ell_t(j)}$
when $\beta > 0$. -/
theorem wmaWeightSeq_eq_inv_card_mul_rpow {J : Type*} [Fintype J] {β : ℝ} (hβ : 0 < β)
    (ℓ : ℕ → J → ℝ) (T : ℕ) (j : J) :
    wmaWeightSeq β ℓ T j = (Fintype.card J : ℝ)⁻¹ * β ^ (∑ t ∈ Finset.range T, ℓ t j) := by
  induction T with
  | zero => simp
  | succ t ih => rw [wmaWeightSeq_succ, ih, Finset.sum_range_succ, Real.rpow_add hβ, mul_assoc]

/-- Strict positivity of every multiplicative weight $w_t(j)$ when $J$ is nonempty and $\beta > 0$.
-/
theorem wmaWeightSeq_pos {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (ℓ : ℕ → J → ℝ) (t : ℕ) (j : J) : 0 < wmaWeightSeq β ℓ t j := by
  rw [wmaWeightSeq_eq_inv_card_mul_rpow hβ]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (Real.rpow_pos_of_pos hβ _)

/-- At round $t = 0$, the initial weights sum to $1$. -/
theorem sum_wmaWeightSeq_zero {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (ℓ : ℕ → J → ℝ) :
    ∑ j : J, wmaWeightSeq β ℓ 0 j = 1 := by
  simp only [wmaWeightSeq_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Normalized mixed strategy $y_t(j) = w_t(j) / \sum_{j' \in J} w_t(j') \in \Delta(J)$ at
round $t$. -/
@[expose] noncomputable def wmaStrategy {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (ℓ : ℕ → J → ℝ) (t : ℕ) : Convexity.StdSimplex ℝ J :=
  normalizeWeights (wmaWeightSeq β ℓ t) (wmaWeightSeq_pos hβ ℓ t)

/-- Definitional formula for `wmaStrategy`. -/
theorem wmaStrategy_def {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (ℓ : ℕ → J → ℝ) (t : ℕ) :
    (wmaStrategy hβ ℓ t).weights =
      Finsupp.onFinset Finset.univ
        (fun j ↦ wmaWeightSeq β ℓ t j / ∑ j' : J, wmaWeightSeq β ℓ t j')
        (fun _ _ ↦ Finset.mem_univ _) := rfl

/-- Coordinate evaluation of `wmaStrategy`. -/
@[simp, grind =]
theorem weights_wmaStrategy_apply {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (ℓ : ℕ → J → ℝ) (t : ℕ) (j : J) :
    (wmaStrategy hβ ℓ t).weights j =
      wmaWeightSeq β ℓ t j / ∑ j' : J, wmaWeightSeq β ℓ t j' := rfl

private lemma rpow_le_one_sub_one_sub_mul {β u : ℝ} (hβ : 0 < β) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    β ^ u ≤ 1 - (1 - β) * u := by
  have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log β))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hβ] at h1
  rw [Real.rpow_def_of_pos hβ, mul_comm (Real.log β) u]
  linarith

private lemma one_add_mul_log_one_add_le {c : ℝ} (hc : 0 ≤ c) :
    (1 + c) * Real.log (1 + c) ≤ c * (1 + c / 2) := by
  let f : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x - Real.log (1 + x)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by have : 0 ≤ x := hx; linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ y + y ^ 2 / 2) (1 + x) x :=
      ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x :=
      ((Real.hasDerivAt_log hx1.ne').comp x hlin).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y))
        (Real.log (1 + x) + 1) x := (hlin.mul hlog).congr_deriv (by field_simp [hx1.ne'])
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (by
      rw [interior_Ici]
      intro x hx
      exact (hderiv x hx.le).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Ici]; intro x hx
      rw [(hderiv x hx.le).deriv, sub_nonneg]
      have hx1 : 0 < 1 + x := by linarith [show (0 : ℝ) < x from hx]
      linarith [Real.log_le_sub_one_of_pos hx1])
  have hf0 : f 0 ≤ f c := hmono (Set.mem_Ici.mpr le_rfl) hc hc
  have h0val : f 0 = 0 := by simp [f]
  rw [h0val] at hf0; dsimp [f] at hf0; linarith

/-- **Freund–Schapire Weighted Majority Cumulative Loss Bound**: for $[0, 1]$-valued losses $\ell$
and $\beta \in (0, 1)$,
$$\sum_{t < T} \sum_{j \in J} \ell_t(j) y_t(j) \le
  \frac{\ln(1/\beta)}{1-\beta} \sum_{t < T} \ell_t(j^\star) + \frac{\ln |J|}{1-\beta}.$$ -/
theorem wma_cumulative_loss_le_general {J : Type*} [Fintype J] [Nonempty J]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ℓ : ℕ → J → ℝ} (hℓ0 : ∀ t j, 0 ≤ ℓ t j) (hℓ1 : ∀ t j, ℓ t j ≤ 1)
    (T : ℕ) (jStar : J) :
    ∑ t ∈ Finset.range T, ∑ j : J, ℓ t j * (wmaStrategy hβ0 ℓ t).weights j ≤
      (Real.log (1 / β) / (1 - β)) * (∑ t ∈ Finset.range T, ℓ t jStar) +
        Real.log (Fintype.card J) / (1 - β) := by
  let W : ℕ → ℝ := fun t ↦ ∑ j : J, wmaWeightSeq β ℓ t j
  let Lstep : ℕ → ℝ := fun t ↦ ∑ j : J, ℓ t j * (wmaStrategy hβ0 ℓ t).weights j
  have hW_pos : ∀ t, 0 < W t :=
    fun t ↦ Finset.sum_pos (fun j _ ↦ wmaWeightSeq_pos hβ0 ℓ t j) Finset.univ_nonempty
  have hstep : ∀ t, W (t + 1) ≤ W t * Real.exp (-(1 - β) * Lstep t) := by
    intro t
    have hsum_le : W (t + 1) ≤ ∑ j : J, wmaWeightSeq β ℓ t j * (1 - (1 - β) * ℓ t j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [wmaWeightSeq_succ]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_one_sub_one_sub_mul hβ0 (hℓ0 t j) (hℓ1 t j)) (wmaWeightSeq_pos hβ0 ℓ t j).le
    have hrew : ∑ j : J, wmaWeightSeq β ℓ t j * (1 - (1 - β) * ℓ t j) =
        W t * (1 - (1 - β) * Lstep t) := by
      have hL : W t * Lstep t = ∑ j : J, wmaWeightSeq β ℓ t j * ℓ t j := by
        simp only [Lstep, weights_wmaStrategy_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hWt : (∑ b : J, wmaWeightSeq β ℓ t b) ≠ 0 := (hW_pos t).ne'
        field_simp [hWt]; dsimp [W]; ring
      calc ∑ j : J, wmaWeightSeq β ℓ t j * (1 - (1 - β) * ℓ t j)
          = (∑ j : J, wmaWeightSeq β ℓ t j) -
              (1 - β) * ∑ j : J, wmaWeightSeq β ℓ t j * ℓ t j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = W t * (1 - (1 - β) * Lstep t) := by rw [← hL]; ring
    have hexp : 1 - (1 - β) * Lstep t ≤ Real.exp (-(1 - β) * Lstep t) := by
      linarith [Real.add_one_le_exp (-(1 - β) * Lstep t)]
    exact (hsum_le.trans_eq hrew).trans (mul_le_mul_of_nonneg_left hexp (hW_pos t).le)
  have hWT : W T ≤ Real.exp (-(1 - β) * ∑ t ∈ Finset.range T, Lstep t) := by
    induction T with
    | zero =>
      simp only [W, sum_wmaWeightSeq_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
        Real.exp_zero, le_refl]
    | succ t ih =>
      calc W (t + 1) ≤ W t * Real.exp (-(1 - β) * Lstep t) := hstep t
        _ ≤ Real.exp (-(1 - β) * ∑ s ∈ Finset.range t, Lstep s) *
              Real.exp (-(1 - β) * Lstep t) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
        _ = Real.exp (-(1 - β) * ∑ s ∈ Finset.range (t + 1), Lstep s) := by
            rw [← Real.exp_add, Finset.sum_range_succ, mul_add]
  have hw_le : wmaWeightSeq β ℓ T jStar ≤ W T :=
    Finset.single_le_sum (fun j _ ↦ (wmaWeightSeq_pos hβ0 ℓ T j).le) (Finset.mem_univ jStar)
  have hchain : (Fintype.card J : ℝ)⁻¹ * β ^ (∑ t ∈ Finset.range T, ℓ t jStar) ≤
      Real.exp (-(1 - β) * ∑ t ∈ Finset.range T, Lstep t) := by
    rw [← wmaWeightSeq_eq_inv_card_mul_rpow hβ0]; exact hw_le.trans hWT
  have hcard_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs_pos : 0 < (Fintype.card J : ℝ)⁻¹ * β ^ (∑ t ∈ Finset.range T, ℓ t jStar) :=
    mul_pos (inv_pos.mpr hcard_pos) (Real.rpow_pos_of_pos hβ0 _)
  have hlog := Real.log_le_log hlhs_pos hchain
  rw [Real.log_mul (inv_ne_zero hcard_pos.ne') (Real.rpow_pos_of_pos hβ0 _).ne',
    Real.log_inv, Real.log_rpow hβ0, Real.log_exp] at hlog
  have hlog_inv : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (sub_pos.mpr hβ1), hlog_inv]
  linarith

/-- **Tuned Freund–Schapire Regret Bound**: with $\beta = \mathrm{wmaBeta}\ J\ \tilde{L}$ where
$\tilde{L} > 0$ and $\min_{j \in J} \sum_{t < T} \ell_t(j) \le \tilde{L}$, any $[0, 1]$-bounded
loss sequence $\ell$ satisfies
$\sum_{t < T} \sum_{j \in J} \ell_t(j) y_t(j) \le \min_{j \in J} \sum_{t < T} \ell_t(j) +
\mathrm{wmaRegretBound}\ J\ \tilde{L}$. -/
theorem wma_cumulative_loss_le {J : Type*} [Fintype J] [Nonempty J]
    {ℓ : ℕ → J → ℝ} (hℓ0 : ∀ t j, 0 ≤ ℓ t j) (hℓ1 : ∀ t j, ℓ t j ≤ 1)
    (T : ℕ) {Ltilde : ℝ} (hLpos : 0 < Ltilde)
    (hLtilde :
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j) ≤ Ltilde) :
    ∑ t ∈ Finset.range T, ∑ j : J,
      ℓ t j * (wmaStrategy (wmaBeta_pos J Ltilde) ℓ t).weights j ≤
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j) +
          wmaRegretBound J Ltilde := by
  have hβ0 : 0 < wmaBeta J Ltilde := wmaBeta_pos J Ltilde
  obtain ⟨jStar, _, hjStar⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j)
  have hLmin_nonneg : 0 ≤ ∑ t ∈ Finset.range T, ℓ t jStar := Finset.sum_nonneg fun t _ ↦ hℓ0 t jStar
  rw [wmaRegretBound_def]
  by_cases hcard1 : Fintype.card J ≤ 1
  · have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hcard_eq : Fintype.card J = 1 := le_antisymm hcard1 Fintype.card_pos
    have hsum_eq : ∑ t ∈ Finset.range T, ∑ j : J, ℓ t j * (wmaStrategy hβ0 ℓ t).weights j =
        ∑ t ∈ Finset.range T, ℓ t jStar := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single jStar (fun j _ hj ↦ False.elim (hj (Subsingleton.elim j jStar)))
        (fun h ↦ False.elim (h (Finset.mem_univ jStar))),
        Convexity.StdSimplex.weights_apply_eq_one, mul_one]
    rw [hsum_eq, hjStar, hcard_eq, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero,
      add_zero, add_zero]
  · push Not at hcard1
    have hlogJ_pos : 0 < Real.log (Fintype.card J) := Real.log_pos (by exact_mod_cast hcard1)
    let c : ℝ := Real.sqrt (2 * Real.log (Fintype.card J) / Ltilde)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlogJ_pos) hLpos)
    have hc_sq : c ^ 2 = 2 * Real.log (Fintype.card J) / Ltilde :=
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlogJ_pos.le) hLpos.le)
    have h1c_pos : 0 < 1 + c := by linarith
    have hβ_eq : wmaBeta J Ltilde = (1 + c)⁻¹ := rfl
    have hβ1 : wmaBeta J Ltilde < 1 := by rw [hβ_eq]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hgen := wma_cumulative_loss_le_general hβ0 hβ1 hℓ0 hℓ1 T jStar
    have h1β : 1 - wmaBeta J Ltilde = c / (1 + c) := by
      rw [hβ_eq]; field_simp [h1c_pos.ne']; ring
    have hcoeff1 : Real.log (1 / wmaBeta J Ltilde) / (1 - wmaBeta J Ltilde) ≤ 1 + c / 2 := by
      have h1div : 1 / wmaBeta J Ltilde = 1 + c := by rw [hβ_eq, one_div, inv_inv]
      rw [h1div, h1β, div_div_eq_mul_div, div_le_iff₀ hc_pos]
      linarith [one_add_mul_log_one_add_le hc_pos.le]
    have hcoeff2 : Real.log (Fintype.card J) / (1 - wmaBeta J Ltilde) =
        (c / 2) * Ltilde + Real.log (Fintype.card J) := by
      have hlog_eq : Real.log (Fintype.card J) = c ^ 2 * Ltilde / 2 := by
        rw [hc_sq]; field_simp [hLpos.ne']
      rw [h1β]
      calc Real.log (Fintype.card J) / (c / (1 + c))
          = Real.log (Fintype.card J) / c + Real.log (Fintype.card J) := by
            field_simp [hc_pos.ne', h1c_pos.ne']
        _ = (c / 2) * Ltilde + Real.log (Fintype.card J) := by
            rw [hlog_eq]; congr 1; field_simp [hc_pos.ne']
    have hcL_eq : c * Ltilde = Real.sqrt (2 * Ltilde * Real.log (Fintype.card J)) := by
      have hsq : (c * Ltilde) ^ 2 = 2 * Ltilde * Real.log (Fintype.card J) := by
        calc (c * Ltilde) ^ 2 = c ^ 2 * Ltilde ^ 2 := by ring
          _ = 2 * Ltilde * Real.log (Fintype.card J) := by rw [hc_sq]; field_simp [hLpos.ne']
      rw [← hsq, Real.sqrt_sq (mul_nonneg hc_pos.le hLpos.le)]
    have hLstar_le : ∑ t ∈ Finset.range T, ℓ t jStar ≤ Ltilde := by rwa [hjStar] at hLtilde
    rw [hjStar]
    have hmul1 := mul_le_mul_of_nonneg_right hcoeff1 hLmin_nonneg
    have hmul2 : (c / 2) * (∑ t ∈ Finset.range T, ℓ t jStar) ≤ (c / 2) * Ltilde :=
      mul_le_mul_of_nonneg_left hLstar_le (by positivity)
    rw [hcoeff2] at hgen
    linarith [hcL_eq]

end WeightedMajorityAlgorithm

/-! ### Matrix game monotonicity, $\ell_\infty$ perturbation, and positive scaling invariance -/

section MatrixGamePerturbation

/-- Entrywise monotonicity of `matrixBilinearPayoff`: if $A_{i j} \le A'_{i j}$ for all $i, j$,
then $\Phi_A(p, q) \le \Phi_{A'}(p, q)$. -/
theorem matrixBilinearPayoff_mono {M N : Type*} [Fintype M] [Fintype N]
    {A A' : M → N → ℝ} (h : ∀ i j, A i j ≤ A' i j)
    (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    matrixBilinearPayoff A p q ≤ matrixBilinearPayoff A' p q := by
  simp only [matrixBilinearPayoff_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h i j) (p.weights_nonneg i)) (q.weights_nonneg j)

/-- Entrywise monotonicity of zero-sum matrix game values: if $A_{i j} \le A'_{i j}$ for all
$i \in M$ and $j \in N$, then $v(A) \le v(A')$. -/
theorem maximinValue_matrixBilinearPayoff_mono {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] {A A' : M → N → ℝ} (h : ∀ i j, A i j ≤ A' i j) :
    maximinValue Set.univ Set.univ (matrixBilinearPayoff A) ≤
      maximinValue Set.univ Set.univ (matrixBilinearPayoff A') := by
  obtain ⟨p₁, q₁, hs₁, hval₁, _⟩ := exists_isSaddlePointOn_and_value_matrixBilinearPayoff A
  obtain ⟨p₂, q₂, hs₂, hval₂, _⟩ := exists_isSaddlePointOn_and_value_matrixBilinearPayoff A'
  calc maximinValue Set.univ Set.univ (matrixBilinearPayoff A)
      = matrixBilinearPayoff A p₁ q₁ := hval₁
    _ ≤ matrixBilinearPayoff A p₂ q₁ := hs₁ p₂ (Set.mem_univ p₂) q₁ (Set.mem_univ q₁)
    _ ≤ matrixBilinearPayoff A' p₂ q₁ := matrixBilinearPayoff_mono h p₂ q₁
    _ ≤ matrixBilinearPayoff A' p₂ q₂ := hs₂ p₂ (Set.mem_univ p₂) q₁ (Set.mem_univ q₁)
    _ = maximinValue Set.univ Set.univ (matrixBilinearPayoff A') := hval₂.symm

/-- One-sided $\ell_\infty$ shift bound for zero-sum matrix game values: if
$A_{i j} \le A'_{i j} + c$ for all $i \in M$ and $j \in N$, then $v(A) \le v(A') + c$. -/
theorem maximinValue_matrixBilinearPayoff_le_add_of_entrywise_le {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    {A A' : M → N → ℝ} {c : ℝ} (h : ∀ i j, A i j ≤ A' i j + c) :
    maximinValue Set.univ Set.univ (matrixBilinearPayoff A) ≤
      maximinValue Set.univ Set.univ (matrixBilinearPayoff A') + c := by
  obtain ⟨p₁, q₁, hs₁, hval₁, _⟩ := exists_isSaddlePointOn_and_value_matrixBilinearPayoff A
  obtain ⟨p₂, q₂, hs₂, hval₂, _⟩ := exists_isSaddlePointOn_and_value_matrixBilinearPayoff A'
  have hshift : ∀ (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N),
      matrixBilinearPayoff (fun i j ↦ A' i j + c) p q = matrixBilinearPayoff A' p q + c := by
    intro p q
    simp only [matrixBilinearPayoff_apply, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    calc ∑ i : M, ∑ j : N, p.weights i * c * q.weights j
        = ∑ i : M, (p.weights i * c) * (∑ j : N, q.weights j) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
      _ = c := by
          simp_rw [q.total_of_fintype, mul_one, ← Finset.sum_mul, p.total_of_fintype, one_mul]
  calc maximinValue Set.univ Set.univ (matrixBilinearPayoff A)
      = matrixBilinearPayoff A p₁ q₁ := hval₁
    _ ≤ matrixBilinearPayoff A p₂ q₁ := hs₁ p₂ (Set.mem_univ p₂) q₁ (Set.mem_univ q₁)
    _ ≤ matrixBilinearPayoff (fun i j ↦ A' i j + c) p₂ q₁ := matrixBilinearPayoff_mono h p₂ q₁
    _ = matrixBilinearPayoff A' p₂ q₁ + c := hshift p₂ q₁
    _ ≤ matrixBilinearPayoff A' p₂ q₂ + c :=
          add_le_add_left (hs₂ p₂ (Set.mem_univ p₂) q₁ (Set.mem_univ q₁)) c
    _ = maximinValue Set.univ Set.univ (matrixBilinearPayoff A') + c := by rw [hval₂]

/-- Two-sided $\ell_\infty$ stability bound for zero-sum matrix game values: if
$|A_{i j} - A'_{i j}| \le c$ for all $i \in M$ and $j \in N$, then $|v(A) - v(A')| \le c$. -/
theorem abs_maximinValue_matrixBilinearPayoff_sub_le_of_entrywise_le {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    {A A' : M → N → ℝ} {c : ℝ} (h : ∀ i j, |A i j - A' i j| ≤ c) :
    |maximinValue Set.univ Set.univ (matrixBilinearPayoff A) -
      maximinValue Set.univ Set.univ (matrixBilinearPayoff A')| ≤ c := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [maximinValue_matrixBilinearPayoff_le_add_of_entrywise_le (A := A) (A' := A') (c := c)
      (fun i j ↦ by linarith [(abs_sub_le_iff.mp (h i j)).1])]
  · linarith [maximinValue_matrixBilinearPayoff_le_add_of_entrywise_le (A := A') (A' := A) (c := c)
      (fun i j ↦ by linarith [(abs_sub_le_iff.mp (h i j)).2])]

/-- Scalar homogeneity of `matrixBilinearPayoff`:
$\Phi_{c \cdot A}(p, q) = c \cdot \Phi_A(p, q)$. -/
theorem matrixBilinearPayoff_smul {M N : Type*} [Fintype M] [Fintype N]
    (c : ℝ) (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    matrixBilinearPayoff (fun i j ↦ c * A i j) p q = c * matrixBilinearPayoff A p q := by
  simp only [matrixBilinearPayoff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive scalar invariance of mixed saddle points: for $c > 0$, $(p, q)$ is a saddle point
of $c \cdot A$ if and only if $(p, q)$ is a saddle point of $A$. -/
theorem isSaddlePointOn_matrixBilinearPayoff_smul {M N : Type*} [Fintype M] [Fintype N]
    {c : ℝ} (hc : 0 < c) (A : M → N → ℝ)
    (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff (fun i j ↦ c * A i j)) p q ↔
      IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff A) p q := by
  constructor
  · intro hs p' hp' q' hq'
    have h1 := hs p' hp' q' hq'
    rw [matrixBilinearPayoff_smul, matrixBilinearPayoff_smul] at h1
    exact le_of_mul_le_mul_left h1 hc
  · intro hs p' hp' q' hq'
    rw [matrixBilinearPayoff_smul, matrixBilinearPayoff_smul]
    exact mul_le_mul_of_nonneg_left (hs p' hp' q' hq') hc.le

/-- Positive homogeneity of zero-sum matrix game values: for $c > 0$,
$v(c \cdot A) = c \cdot v(A)$. -/
theorem maximinValue_matrixBilinearPayoff_smul {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] {c : ℝ} (hc : 0 < c) (A : M → N → ℝ) :
    maximinValue Set.univ Set.univ (matrixBilinearPayoff (fun i j ↦ c * A i j)) =
      c * maximinValue Set.univ Set.univ (matrixBilinearPayoff A) := by
  obtain ⟨p, q, hs, hval, _⟩ := exists_isSaddlePointOn_and_value_matrixBilinearPayoff A
  have hs' : IsSaddlePointOn Set.univ Set.univ
      (matrixBilinearPayoff (fun i j ↦ c * A i j)) p q :=
    (isSaddlePointOn_matrixBilinearPayoff_smul hc A p q).mpr hs
  rw [(maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn hs').1,
    matrixBilinearPayoff_smul, hval]

end MatrixGamePerturbation

end GameTheory
