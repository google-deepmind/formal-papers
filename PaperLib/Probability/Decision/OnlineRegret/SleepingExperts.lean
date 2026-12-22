module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale-Free Online Linear Optimization and Sleeping Experts

This module develops online linear optimization (OLO) on finite-dimensional real vector spaces,
scale-free Follow-The-Regularized-Leader (SOLO FTRL) on the nonnegative orthant with squared
Euclidean regularization, the black-box sleeping experts to OLO reduction, and the resulting
scale-free sleeping experts algorithm.

## Main declarations

- `ProbabilityTheory.oloCumLoss`, `ProbabilityTheory.oloRegret`,
  `ProbabilityTheory.oloMaxRegret`: cumulative OLO loss, competitor regret, and worst-case regret
  on a domain `V : Set (Fin d → ℝ)`.
- `ProbabilityTheory.soloFtrlIterate`, `ProbabilityTheory.soloScaledIterate`,
  `ProbabilityTheory.soloScaledIterate_regret_le`, `ProbabilityTheory.soloFtrl_regret_le`:
  scale-free SOLO FTRL iterates on the nonnegative orthant, the $c$-scaled iterate with its
  $(\|v\|_2^2 / (2 c) + 6 c) M \sqrt{T}$ regret bound, and the $(\|v\|_2^2 + 6.25) M \sqrt{T}$
  regret bound for $c = 1$.
- `ProbabilityTheory.sleepingExpertsRegret`: sleeping experts regret over active expert sets.
- `ProbabilityTheory.oloToSleepingExpertsWeights`,
  `ProbabilityTheory.oloToSleepingExpertsSurrogateLoss`,
  `ProbabilityTheory.sleepingExpertsRegret_oloToSleepingExperts_eq`: black-box sleeping experts to
  OLO reduction and exact regret identity.
- `ProbabilityTheory.soloSleepingExpertsWeights`,
  `ProbabilityTheory.sleepingExpertsRegret_soloSleepingExperts_le`: scale-free sleeping experts
  algorithm and its $15 M \sqrt{d T}$ regret bound.

## References

* Georgy Noarov, Riccardo Fogliato, Martin Bertran, Aaron Roth, *Stronger Neyman Regret
  Guarantees for Adaptive Experimental Design*, arXiv:2502.17427 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Online Linear Optimization and SOLO FTRL -/

section OnlineLinearOptimization

variable {d : ℕ}

/-- Cumulative linear loss $\sum_{t = 0}^{T - 1} \langle \ell_t, w_t \rangle$ incurred by an OLO
iterate sequence $w : \mathbb{N} \to \mathbb{R}^d$ on loss vectors
$\ell : \mathbb{N} \to \mathbb{R}^d$ over horizon $T \in \mathbb{N}$. -/
def oloCumLoss (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ i : Fin d, ℓ t i * w t i

/-- Definitional unfolding of `ProbabilityTheory.oloCumLoss`. -/
lemma oloCumLoss_def (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) :
    oloCumLoss ℓ w T = ∑ t ∈ Finset.range T, ∑ i : Fin d, ℓ t i * w t i := by
  rfl

@[simp]
lemma oloCumLoss_zero (ℓ w : ℕ → Fin d → ℝ) : oloCumLoss ℓ w 0 = 0 := by
  simp [oloCumLoss]

@[simp]
lemma oloCumLoss_succ (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) :
    oloCumLoss ℓ w (T + 1) = oloCumLoss ℓ w T + ∑ i : Fin d, ℓ T i * w T i := by
  simp [oloCumLoss, Finset.sum_range_succ]

/-- Regret $\sum_{t = 0}^{T - 1} \langle \ell_t, w_t - v \rangle$ of an OLO iterate sequence $w$
against a fixed comparator $v \in \mathbb{R}^d$ over horizon $T \in \mathbb{N}$. -/
def oloRegret (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) (v : Fin d → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ i : Fin d, ℓ t i * (w t i - v i)

/-- Definitional unfolding of `ProbabilityTheory.oloRegret`. -/
lemma oloRegret_def (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) (v : Fin d → ℝ) :
    oloRegret ℓ w T v = ∑ t ∈ Finset.range T, ∑ i : Fin d, ℓ t i * (w t i - v i) := by
  rfl

@[simp]
lemma oloRegret_zero (ℓ w : ℕ → Fin d → ℝ) (v : Fin d → ℝ) : oloRegret ℓ w 0 v = 0 := by
  simp [oloRegret]

lemma oloRegret_eq_sub (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) (v : Fin d → ℝ) :
    oloRegret ℓ w T v = oloCumLoss ℓ w T - oloCumLoss ℓ (fun _ ↦ v) T := by
  simp only [oloRegret, oloCumLoss, ← Finset.sum_sub_distrib, mul_sub]

/-- Worst-case OLO regret $\sup_{v \in V} \mathrm{oloRegret}(\ell, w, T, v)$ over a comparator
domain $V \subseteq \mathbb{R}^d$. -/
noncomputable def oloMaxRegret (V : Set (Fin d → ℝ)) (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) : ℝ :=
  sSup ((fun v ↦ oloRegret ℓ w T v) '' V)

/-- Definitional unfolding of `ProbabilityTheory.oloMaxRegret`. -/
lemma oloMaxRegret_def (V : Set (Fin d → ℝ)) (ℓ w : ℕ → Fin d → ℝ) (T : ℕ) :
    oloMaxRegret V ℓ w T = sSup ((fun v ↦ oloRegret ℓ w T v) '' V) := by
  rfl

/-- Scale-free SOLO FTRL iterate $w_t \in \mathbb{R}^d_{\geq 0}$ at round $t \in \mathbb{N}$ on the
nonnegative orthant with squared Euclidean regularizer, defined coordinatewise by
$w_{t, i} = \max\{0, -L_{t, i} / \sqrt{q_t}\}$ where $L_t = \sum_{s < t} \ell_s$ and
$q_t = \sum_{s < t} \|\ell_s\|_2^2$ (with $0 / 0 = 0$). -/
noncomputable def soloFtrlIterate (ℓ : ℕ → Fin d → ℝ) (t : ℕ) (i : Fin d) : ℝ :=
  let q := ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2
  let L := ∑ s ∈ Finset.range t, ℓ s i
  if q = 0 then 0 else max 0 (-L / Real.sqrt q)

/-- Definitional unfolding of `ProbabilityTheory.soloFtrlIterate`. -/
lemma soloFtrlIterate_def (ℓ : ℕ → Fin d → ℝ) (t : ℕ) (i : Fin d) :
    soloFtrlIterate ℓ t i =
      let q := ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2
      let L := ∑ s ∈ Finset.range t, ℓ s i
      if q = 0 then 0 else max 0 (-L / Real.sqrt q) := by
  rfl

@[simp]
lemma soloFtrlIterate_zero (ℓ : ℕ → Fin d → ℝ) (i : Fin d) :
    soloFtrlIterate ℓ 0 i = 0 := by
  simp [soloFtrlIterate]

lemma soloFtrlIterate_nonneg (ℓ : ℕ → Fin d → ℝ) (t : ℕ) (i : Fin d) :
    0 ≤ soloFtrlIterate ℓ t i := by
  simp only [soloFtrlIterate]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

private noncomputable def soloCumNormSq (ℓ : ℕ → Fin d → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2

private lemma soloCumNormSq_nonneg (ℓ : ℕ → Fin d → ℝ) (t : ℕ) :
    0 ≤ soloCumNormSq ℓ t := by
  unfold soloCumNormSq
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

private lemma soloCumNormSq_succ (ℓ : ℕ → Fin d → ℝ) (t : ℕ) :
    soloCumNormSq ℓ (t + 1) = soloCumNormSq ℓ t + ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 := by
  simp [soloCumNormSq, Finset.sum_range_succ]

private lemma sq_norm_toLp_eq_sum (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma solo_coord_zero_of_cumNormSq_eq_zero {ℓ : ℕ → Fin d → ℝ} {t : ℕ}
    (hq : soloCumNormSq ℓ t = 0) {s : ℕ} (hs : s < t) (i : Fin d) :
    ℓ s i = 0 := by
  have hs0 : ‖WithLp.toLp 2 (ℓ s)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hq s (Finset.mem_range.mpr hs)
  rw [sq_norm_toLp_eq_sum] at hs0
  have hi0 : (ℓ s i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hs0 i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi0

/-- Scaled SOLO FTRL iterate $c \cdot w_t$ with scale parameter $c \in \mathbb{R}$, where $w_t$ is
`ProbabilityTheory.soloFtrlIterate`. -/
@[expose]
noncomputable def soloScaledIterate (c : ℝ) (ℓ : ℕ → Fin d → ℝ) (t : ℕ) (i : Fin d) :
    ℝ :=
  c * soloFtrlIterate ℓ t i

private noncomputable def soloPotential (c : ℝ) (ℓ : ℕ → Fin d → ℝ) (t : ℕ)
    (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((∑ s ∈ Finset.range t, ℓ s i) * u i +
    (Real.sqrt (soloCumNormSq ℓ t) / (2 * c)) * u i ^ 2)

private lemma soloPotential_eq_neg_half_sq {c : ℝ} (hc : 0 < c) (ℓ : ℕ → Fin d → ℝ) (t : ℕ) :
    soloPotential c ℓ t (soloScaledIterate c ℓ t) =
      if soloCumNormSq ℓ t = 0 then 0
      else -c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2) /
        (2 * Real.sqrt (soloCumNormSq ℓ t)) := by
  unfold soloPotential
  by_cases hq : soloCumNormSq ℓ t = 0
  · have hq_sum : ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2 = 0 := hq
    simp [soloScaledIterate, soloFtrlIterate, soloCumNormSq, hq_sum]
  · simp only [hq, ↓reduceIte]
    have hq_sum_ne : ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2 ≠ 0 := hq
    have hq_pos : 0 < soloCumNormSq ℓ t := lt_of_le_of_ne (soloCumNormSq_nonneg ℓ t) (Ne.symm hq)
    have hsqrt_pos : 0 < Real.sqrt (soloCumNormSq ℓ t) := Real.sqrt_pos.mpr hq_pos
    have hsqrt_ne : Real.sqrt (soloCumNormSq ℓ t) ≠ 0 := ne_of_gt hsqrt_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hterm : ∀ i : Fin d,
        (∑ s ∈ Finset.range t, ℓ s i) * soloScaledIterate c ℓ t i +
          Real.sqrt (soloCumNormSq ℓ t) / (2 * c) * soloScaledIterate c ℓ t i ^ 2 =
        -c * (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2 /
          (2 * Real.sqrt (soloCumNormSq ℓ t)) := by
      intro i
      set L := ∑ s ∈ Finset.range t, ℓ s i
      have hw : soloScaledIterate c ℓ t i = c * max 0 (-L / Real.sqrt (soloCumNormSq ℓ t)) := by
        simp [soloScaledIterate, soloFtrlIterate, soloCumNormSq, hq_sum_ne, L]
      rw [hw]
      rcases le_total 0 (-L) with hL | hL
      · have hdiv : 0 ≤ -L / Real.sqrt (soloCumNormSq ℓ t) := div_nonneg hL (le_of_lt hsqrt_pos)
        rw [max_eq_right hdiv, max_eq_right hL]
        field_simp [hsqrt_ne, hc_ne]
        ring
      · have hdiv : -L / Real.sqrt (soloCumNormSq ℓ t) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hL (le_of_lt hsqrt_pos)
        rw [max_eq_left hdiv, max_eq_left hL]
        ring
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]

private lemma solo_one_dim_strong_min {a r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    (r / 2) * (u - max 0 (-a / r)) ^ 2 ≤
      (a * u + (r / 2) * u ^ 2) -
        (a * max 0 (-a / r) + (r / 2) * (max 0 (-a / r)) ^ 2) := by
  rcases le_total 0 (-a) with ha | ha
  · have hdiv : 0 ≤ -a / r := div_nonneg ha (le_of_lt hr)
    rw [max_eq_right hdiv]
    have hident : (a * u + r / 2 * u ^ 2) - (a * (-a / r) + r / 2 * (-a / r) ^ 2) =
        r / 2 * (u - -a / r) ^ 2 := by
      field_simp [ne_of_gt hr]
      ring
    linarith
  · have hdiv : -a / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha (le_of_lt hr)
    rw [max_eq_left hdiv]
    have ha0 : 0 ≤ a := by linarith
    have hau : 0 ≤ a * u := mul_nonneg ha0 hu
    nlinarith

private lemma soloPotential_sub_min_ge {c : ℝ} (hc : 0 < c) (ℓ : ℕ → Fin d → ℝ) (t : ℕ)
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (Real.sqrt (soloCumNormSq ℓ t) / (2 * c)) *
        ‖WithLp.toLp 2 (u - soloScaledIterate c ℓ t)‖ ^ 2 ≤
      soloPotential c ℓ t u - soloPotential c ℓ t (soloScaledIterate c ℓ t) := by
  by_cases hq : soloCumNormSq ℓ t = 0
  · have hL : ∀ i, ∑ s ∈ Finset.range t, ℓ s i = 0 := fun i ↦
      Finset.sum_eq_zero fun s hs ↦
        solo_coord_zero_of_cumNormSq_eq_zero hq (Finset.mem_range.mp hs) i
    simp [soloPotential, hq, hL]
  · have hq_pos : 0 < soloCumNormSq ℓ t := lt_of_le_of_ne (soloCumNormSq_nonneg ℓ t) (Ne.symm hq)
    have hr : 0 < Real.sqrt (soloCumNormSq ℓ t) / c := div_pos (Real.sqrt_pos.mpr hq_pos) hc
    have hq_sum_ne : ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2 ≠ 0 := hq
    rw [sq_norm_toLp_eq_sum, Finset.mul_sum]
    unfold soloPotential
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set a := ∑ s ∈ Finset.range t, ℓ s i
    set r := Real.sqrt (soloCumNormSq ℓ t) / c
    have hw : soloScaledIterate c ℓ t i = max 0 (-a / r) := by
      simp only [soloScaledIterate, soloFtrlIterate, hq_sum_ne, ↓reduceIte]
      have hdiv_eq : -a / r = c * (-a / Real.sqrt (soloCumNormSq ℓ t)) := by
        simp only [r, soloCumNormSq]
        field_simp [ne_of_gt hc, ne_of_gt (Real.sqrt_pos.mpr hq_pos)]
      change c * max 0 (-a / Real.sqrt (soloCumNormSq ℓ t)) = max 0 (-a / r)
      rw [hdiv_eq]
      rcases le_total 0 (-a / Real.sqrt (soloCumNormSq ℓ t)) with hdiv | hdiv
      · have hdiv' : 0 ≤ c * (-a / Real.sqrt (soloCumNormSq ℓ t)) := mul_nonneg (le_of_lt hc) hdiv
        rw [max_eq_right hdiv, max_eq_right hdiv']
      · have hdiv' : c * (-a / Real.sqrt (soloCumNormSq ℓ t)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hdiv
        rw [max_eq_left hdiv, max_eq_left hdiv', mul_zero]
    have hhalf : r / 2 = Real.sqrt (soloCumNormSq ℓ t) / (2 * c) := by
      simp [r, div_div, mul_comm]
    simpa [hw, hhalf] using solo_one_dim_strong_min hr (hu i)

private lemma sq_sum_range_le_mul_sum_sq (f : ℕ → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t, f s) ^ 2 ≤ (t : ℝ) * ∑ s ∈ Finset.range t, f s ^ 2 := by
  induction t with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      set S := ∑ s ∈ Finset.range n, f s
      set Q := ∑ s ∈ Finset.range n, f s ^ 2
      have hsum_sq : 0 ≤ ∑ s ∈ Finset.range n, (f s - f n) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ s ∈ Finset.range n, (f s - f n) ^ 2 =
          Q - 2 * S * f n + (n : ℝ) * f n ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, S, Q]
      have hid : ((n : ℝ) + 1) * (Q + f n ^ 2) - (S + f n) ^ 2 =
          ((n : ℝ) * Q - S ^ 2) + (Q - 2 * S * f n + (n : ℝ) * f n ^ 2) := by
        ring
      linarith

private lemma soloFtrlIterate_norm_sq_le (ℓ : ℕ → Fin d → ℝ) (t : ℕ) :
    ‖WithLp.toLp 2 (soloFtrlIterate ℓ t)‖ ^ 2 ≤ (t : ℝ) := by
  by_cases hq : soloCumNormSq ℓ t = 0
  · rw [sq_norm_toLp_eq_sum]
    simp only [soloFtrlIterate, show ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2 = 0 from hq,
      ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Nat.cast_nonneg]
  · have hq_pos : 0 < soloCumNormSq ℓ t := lt_of_le_of_ne (soloCumNormSq_nonneg ℓ t) (Ne.symm hq)
    have hq_sum_ne : ∑ s ∈ Finset.range t, ‖WithLp.toLp 2 (ℓ s)‖ ^ 2 ≠ 0 := hq
    rw [sq_norm_toLp_eq_sum]
    have hcoord : ∀ i : Fin d,
        soloFtrlIterate ℓ t i ^ 2 ≤ (∑ s ∈ Finset.range t, ℓ s i) ^ 2 / soloCumNormSq ℓ t := by
      intro i
      set L := ∑ s ∈ Finset.range t, ℓ s i
      have hw : soloFtrlIterate ℓ t i = max 0 (-L / Real.sqrt (soloCumNormSq ℓ t)) := by
        simp [soloFtrlIterate, hq_sum_ne, L, soloCumNormSq]
      rw [hw]
      rcases le_total 0 (-L / Real.sqrt (soloCumNormSq ℓ t)) with hdiv | hdiv
      · rw [max_eq_right hdiv, div_pow, Real.sq_sqrt (le_of_lt hq_pos)]
        ring_nf
        exact le_rfl
      · rw [max_eq_left hdiv]
        simpa using div_nonneg (sq_nonneg L) (le_of_lt hq_pos)
    calc
      ∑ i : Fin d, soloFtrlIterate ℓ t i ^ 2
        ≤ ∑ i : Fin d, (∑ s ∈ Finset.range t, ℓ s i) ^ 2 / soloCumNormSq ℓ t :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin d, (∑ s ∈ Finset.range t, ℓ s i) ^ 2) / soloCumNormSq ℓ t := by
          rw [← Finset.sum_div]
      _ ≤ ((t : ℝ) * soloCumNormSq ℓ t) / soloCumNormSq ℓ t := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hq_pos)
          calc
            ∑ i : Fin d, (∑ s ∈ Finset.range t, ℓ s i) ^ 2
              ≤ ∑ i : Fin d, (t : ℝ) * ∑ s ∈ Finset.range t, ℓ s i ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ sq_sum_range_le_mul_sum_sq (fun s ↦ ℓ s i) t
            _ = (t : ℝ) * ∑ s ∈ Finset.range t, ∑ i : Fin d, ℓ s i ^ 2 := by
                rw [← Finset.mul_sum, Finset.sum_comm]
            _ = (t : ℝ) * soloCumNormSq ℓ t := by
                simp only [soloCumNormSq, sq_norm_toLp_eq_sum]
      _ = (t : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hq_pos)

private lemma solo_doubling_geom_sum {q : ℕ → ℝ} {T : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hq_step : ∀ t < T, 4 * q t < q (t + 1) → q (t + 1) ≤ 4 * M ^ 2)
    (hq_half : ∀ s t, s < t → t < T → 4 * q s < q (s + 1) → 4 * q t < q (t + 1) →
      4 * q (s + 1) ≤ q (t + 1)) :
    ∑ t ∈ Finset.range T,
        (if 4 * q t < q (t + 1) then Real.sqrt (q (t + 1)) else 0) ≤
      4 * M := by
  induction T generalizing M with
  | zero => simp [hM]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases hn : 4 * q n < q (n + 1)
      · have hstep_n : q (n + 1) ≤ 4 * M ^ 2 := hq_step n (Nat.lt_succ_self n) hn
        have h_prev : ∀ s < n, 4 * q s < q (s + 1) →
            q (s + 1) ≤ 4 * (M / 2) ^ 2 := by
          intro s hs hds
          have h2 := hq_half s n hs (Nat.lt_succ_self n) hds hn
          linarith [show 4 * (M / 2) ^ 2 = M ^ 2 by ring]
        have h_prev_half : ∀ s t, s < t → t < n → 4 * q s < q (s + 1) →
            4 * q t < q (t + 1) → 4 * q (s + 1) ≤ q (t + 1) :=
          fun s t hst htn hds hdt ↦
            hq_half s t hst (Nat.lt_trans htn (Nat.lt_succ_self n)) hds hdt
        have ih_val := ih (div_nonneg hM (by norm_num)) h_prev h_prev_half
        have hqn_sqrt : Real.sqrt (q (n + 1)) ≤ 2 * M := by
          calc
            Real.sqrt (q (n + 1)) ≤ Real.sqrt (4 * M ^ 2) := Real.sqrt_le_sqrt hstep_n
            _ = 2 * M := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num), Real.sqrt_sq hM]
        simp only [hn, ↓reduceIte]
        linarith
      · simp only [hn, ↓reduceIte, add_zero]
        exact ih hM
          (fun s hs hds ↦ hq_step s (Nat.lt_trans hs (Nat.lt_succ_self n)) hds)
          (fun s t hst htn hds hdt ↦
            hq_half s t hst (Nat.lt_trans htn (Nat.lt_succ_self n)) hds hdt)

/-- Scale-free OLO regret bound for the scaled SOLO FTRL iterate
`ProbabilityTheory.soloScaledIterate` with scale parameter $c > 0$: for any loss sequence
$\ell : \mathbb{N} \to \mathbb{R}^d$ with $\|\ell_t\|_2 \leq M$ for $t < T$ and any comparator
$v \in \mathbb{R}^d_{\geq 0}$,
$$
  \mathrm{oloRegret}(\ell, c \cdot w, T, v) \leq
    \bigl(\|v\|_2^2 / (2 c) + 2 c + 4 c\bigr) M \sqrt{T}.
$$ -/
theorem soloScaledIterate_regret_le {c : ℝ} (hc : 0 < c) {ℓ : ℕ → Fin d → ℝ} {T : ℕ}
    {M : ℝ} (hM : 0 ≤ M) (hℓ : ∀ t < T, ‖WithLp.toLp 2 (ℓ t)‖ ≤ M)
    {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    oloRegret ℓ (soloScaledIterate c ℓ) T v ≤
      (‖WithLp.toLp 2 v‖ ^ 2 / (2 * c) + 2 * c + 4 * c) * M * Real.sqrt T := by
  by_cases hT : T = 0
  · subst hT
    simp
  set q := soloCumNormSq ℓ
  have hq_nn : ∀ t, 0 ≤ q t := soloCumNormSq_nonneg ℓ
  have hq_mono : Monotone q := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ sq_nonneg _
  have h_tele : oloRegret ℓ (soloScaledIterate c ℓ) T v ≤
      (Real.sqrt (q T) / (2 * c)) * ‖WithLp.toLp 2 v‖ ^ 2 +
        ∑ t ∈ Finset.range T,
          ((∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) +
            soloPotential c ℓ t (soloScaledIterate c ℓ t) -
            soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1))) := by
    have hstep_id : ∀ t : ℕ,
        (∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) ≤
          ((∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) +
            soloPotential c ℓ t (soloScaledIterate c ℓ t) -
            soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1))) +
          (soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) -
            soloPotential c ℓ t (soloScaledIterate c ℓ t)) := by
      intro t
      ring_nf
      exact le_rfl
    have hsum_tele :
        ∑ t ∈ Finset.range T,
            (soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) -
              soloPotential c ℓ t (soloScaledIterate c ℓ t)) =
          soloPotential c ℓ T (soloScaledIterate c ℓ T) -
            soloPotential c ℓ 0 (soloScaledIterate c ℓ 0) :=
      Finset.sum_range_sub (fun t ↦ soloPotential c ℓ t (soloScaledIterate c ℓ t)) T
    have hpot0 : soloPotential c ℓ 0 (soloScaledIterate c ℓ 0) = 0 := by
      simp [soloPotential, soloCumNormSq]
    have hpotT : soloPotential c ℓ T (soloScaledIterate c ℓ T) ≤
        soloPotential c ℓ T v := by
      have hge := soloPotential_sub_min_ge hc ℓ T hv
      have hnn : 0 ≤ (Real.sqrt (q T) / (2 * c)) *
          ‖WithLp.toLp 2 (v - soloScaledIterate c ℓ T)‖ ^ 2 := by positivity
      linarith
    have hpotT_eq : soloPotential c ℓ T v =
        oloCumLoss ℓ (fun _ ↦ v) T + (Real.sqrt (q T) / (2 * c)) * ‖WithLp.toLp 2 v‖ ^ 2 := by
      unfold soloPotential oloCumLoss
      rw [sq_norm_toLp_eq_sum, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    have hsum_add :
        ∑ t ∈ Finset.range T, (∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) ≤
          ∑ t ∈ Finset.range T,
            (((∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) +
              soloPotential c ℓ t (soloScaledIterate c ℓ t) -
              soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1))) +
            (soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) -
              soloPotential c ℓ t (soloScaledIterate c ℓ t))) :=
      Finset.sum_le_sum fun t _ ↦ hstep_id t
    rw [Finset.sum_add_distrib, hsum_tele] at hsum_add
    rw [oloRegret_eq_sub, oloCumLoss_def]
    linarith
  have h_per_step : ∀ t < T,
      (∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) +
        soloPotential c ℓ t (soloScaledIterate c ℓ t) -
        soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) ≤
      2 * c * (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) +
        (if 4 * q t < q (t + 1) then c * Real.sqrt (q (t + 1)) * Real.sqrt T else 0) := by
    intro t ht
    have hq_succ : q (t + 1) = q t + ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 := soloCumNormSq_succ ℓ t
    have hq_le : q t ≤ q (t + 1) := by linarith [sq_nonneg ‖WithLp.toLp 2 (ℓ t)‖]
    have hs_le : Real.sqrt (q t) ≤ Real.sqrt (q (t + 1)) := Real.sqrt_le_sqrt hq_le
    by_cases hdouble : 4 * q t < q (t + 1)
    · simp only [hdouble, ↓reduceIte]
      have h_lin : ∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i ≤
          c * Real.sqrt (q (t + 1)) * Real.sqrt T := by
        have hcs : ∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i ≤
            ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 (soloScaledIterate c ℓ t)‖ := by
          simpa [PiLp.inner_apply, mul_comm] using
            real_inner_le_norm (WithLp.toLp 2 (ℓ t)) (WithLp.toLp 2 (soloScaledIterate c ℓ t))
        have hℓ_le : ‖WithLp.toLp 2 (ℓ t)‖ ≤ Real.sqrt (q (t + 1)) :=
          Real.le_sqrt_of_sq_le (by linarith [hq_nn t])
        have hw_le : ‖WithLp.toLp 2 (soloScaledIterate c ℓ t)‖ ≤ c * Real.sqrt T := by
          have hsum_w : ‖WithLp.toLp 2 (soloScaledIterate c ℓ t)‖ ^ 2 ≤ c ^ 2 * (T : ℝ) := by
            rw [sq_norm_toLp_eq_sum]
            calc
              ∑ i : Fin d, soloScaledIterate c ℓ t i ^ 2
                = c ^ 2 * ∑ i : Fin d, soloFtrlIterate ℓ t i ^ 2 := by
                    simp only [soloScaledIterate, mul_pow, ← Finset.mul_sum]
              _ = c ^ 2 * ‖WithLp.toLp 2 (soloFtrlIterate ℓ t)‖ ^ 2 := by
                    rw [sq_norm_toLp_eq_sum]
              _ ≤ c ^ 2 * (t : ℝ) :=
                    mul_le_mul_of_nonneg_left (soloFtrlIterate_norm_sq_le ℓ t) (sq_nonneg c)
              _ ≤ c ^ 2 * (T : ℝ) :=
                    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_lt ht)) (sq_nonneg c)
          have hsqrt : Real.sqrt (c ^ 2 * (T : ℝ)) = c * Real.sqrt T := by
            rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
          exact hsqrt ▸ Real.le_sqrt_of_sq_le hsum_w
        calc
          ∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i
            ≤ ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 (soloScaledIterate c ℓ t)‖ := hcs
          _ ≤ Real.sqrt (q (t + 1)) * (c * Real.sqrt T) :=
              mul_le_mul hℓ_le hw_le (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = c * Real.sqrt (q (t + 1)) * Real.sqrt T := by ring
      have hq1_pos : 0 < q (t + 1) := by linarith [hq_nn t]
      have hq1_ne : q (t + 1) ≠ 0 := ne_of_gt hq1_pos
      have h_pot : soloPotential c ℓ t (soloScaledIterate c ℓ t) -
          soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) ≤
          2 * c * (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) := by
        rw [soloPotential_eq_neg_half_sq hc, soloPotential_eq_neg_half_sq hc]
        simp only [show soloCumNormSq ℓ (t + 1) = q (t + 1) from rfl, hq1_ne, ↓reduceIte]
        have h_pos_bound : ∀ i : Fin d,
            (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2 ≤
              2 * (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2 + 2 * (ℓ t i) ^ 2 := by
          intro i
          rw [Finset.sum_range_succ]
          set a := -(∑ s ∈ Finset.range t, ℓ s i)
          set b := -ℓ t i
          have hneg_eq : -(∑ s ∈ Finset.range t, ℓ s i + ℓ t i) = a + b := by
            simp only [a, b]; ring
          rw [hneg_eq]
          have hmax : max 0 (a + b) ≤ max 0 a + |b| := by
            rcases le_total 0 (a + b) with hab | hab
            · rw [max_eq_right hab]
              linarith [le_max_right 0 a, le_abs_self b]
            · rw [max_eq_left hab]
              positivity
          have hsq : (max 0 (a + b)) ^ 2 ≤ (max 0 a + |b|) ^ 2 :=
            pow_le_pow_left₀ (le_max_left 0 _) hmax 2
          have hsq2 : (max 0 a + |b|) ^ 2 ≤ 2 * (max 0 a) ^ 2 + 2 * b ^ 2 := by
            have : |b| ^ 2 = b ^ 2 := sq_abs b
            nlinarith [sq_nonneg (max 0 a - |b|)]
          simpa [b, neg_sq] using hsq.trans hsq2
        have hsum_pos :
            ∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2 ≤
              2 * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2) +
                2 * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 := by
          rw [sq_norm_toLp_eq_sum]
          calc
            ∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2
              ≤ ∑ i : Fin d, (2 * (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2 +
                  2 * (ℓ t i) ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ h_pos_bound i
            _ = 2 * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2) +
                  2 * ∑ i : Fin d, ℓ t i ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hdiv_sq : q (t + 1) / Real.sqrt (q (t + 1)) = Real.sqrt (q (t + 1)) := by
          rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hq1_pos)), ← sq]
          exact (Real.sq_sqrt (le_of_lt hq1_pos)).symm
        by_cases hq0 : q t = 0
        · simp only [show soloCumNormSq ℓ t = q t from rfl, hq0, ↓reduceIte]
          have hL0 : ∀ i, ∑ s ∈ Finset.range t, ℓ s i = 0 := fun i ↦
            Finset.sum_eq_zero fun s hs ↦
              solo_coord_zero_of_cumNormSq_eq_zero hq0 (Finset.mem_range.mp hs) i
          have hsum_simp : ∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2 ≤
              2 * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 := by
            simpa [hL0] using hsum_pos
          have hq1_eq : ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 = q (t + 1) := by linarith
          rw [Real.sqrt_zero, sub_zero, zero_sub]
          have hnum : c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2) ≤
              c * (2 * q (t + 1)) :=
            mul_le_mul_of_nonneg_left (hq1_eq ▸ hsum_simp) (le_of_lt hc)
          calc
            -(-c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2) /
                (2 * Real.sqrt (q (t + 1))))
              = (c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2)) /
                  (2 * Real.sqrt (q (t + 1))) := by ring
            _ ≤ (c * (2 * q (t + 1))) / (2 * Real.sqrt (q (t + 1))) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = c * (q (t + 1) / Real.sqrt (q (t + 1))) := by ring
            _ = c * Real.sqrt (q (t + 1)) := by rw [hdiv_sq]
            _ ≤ 2 * c * Real.sqrt (q (t + 1)) := by
                have := Real.sqrt_nonneg (q (t + 1))
                nlinarith
        · simp only [show soloCumNormSq ℓ t = q t from rfl, hq0, ↓reduceIte]
          have hq0_pos : 0 < q t := lt_of_le_of_ne (hq_nn t) (Ne.symm hq0)
          have h2s : 2 * Real.sqrt (q t) ≤ Real.sqrt (q (t + 1)) := by
            have h4 : Real.sqrt (4 * q t) = 2 * Real.sqrt (q t) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
            linarith [Real.sqrt_le_sqrt (le_of_lt hdouble)]
          set S₀ := ∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range t, ℓ s i))) ^ 2
          have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hcancel : (c * (2 * S₀)) / (2 * Real.sqrt (q (t + 1))) ≤
              (c * S₀) / (2 * Real.sqrt (q t)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : c * (2 * S₀) * (2 * Real.sqrt (q t)) =
                2 * c * S₀ * (2 * Real.sqrt (q t)) := by ring
            have h2 : c * S₀ * (2 * Real.sqrt (q (t + 1))) =
                2 * c * S₀ * Real.sqrt (q (t + 1)) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left h2s (by positivity)
          have hnum : c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2) ≤
              c * (2 * S₀) + c * (2 * q (t + 1)) := by
            have : ∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2 ≤
                2 * S₀ + 2 * q (t + 1) := by linarith
            nlinarith [le_of_lt hc]
          have hsplit_rhs :
              (c * (2 * S₀) + c * (2 * q (t + 1))) / (2 * Real.sqrt (q (t + 1))) =
                (c * (2 * S₀)) / (2 * Real.sqrt (q (t + 1))) +
                  c * (q (t + 1) / Real.sqrt (q (t + 1))) := by
            ring
          calc
            -c * S₀ / (2 * Real.sqrt (q t)) -
                -c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2) /
                  (2 * Real.sqrt (q (t + 1)))
              = -(c * S₀) / (2 * Real.sqrt (q t)) +
                  (c * (∑ i : Fin d, (max 0 (-(∑ s ∈ Finset.range (t + 1), ℓ s i))) ^ 2)) /
                    (2 * Real.sqrt (q (t + 1))) := by ring
            _ ≤ -(c * S₀) / (2 * Real.sqrt (q t)) +
                  (c * (2 * S₀) + c * (2 * q (t + 1))) / (2 * Real.sqrt (q (t + 1))) := by
                have := div_le_div_of_nonneg_right hnum
                  (show 0 ≤ 2 * Real.sqrt (q (t + 1)) by positivity)
                linarith
            _ = (-(c * S₀) / (2 * Real.sqrt (q t)) + (c * (2 * S₀)) / (2 * Real.sqrt (q (t + 1)))) +
                  c * (q (t + 1) / Real.sqrt (q (t + 1))) := by
                rw [hsplit_rhs]
                ring
            _ ≤ 0 + c * Real.sqrt (q (t + 1)) := by
                have hneg_div : -(c * S₀) / (2 * Real.sqrt (q t)) =
                    -((c * S₀) / (2 * Real.sqrt (q t))) := neg_div _ _
                rw [hdiv_sq, hneg_div]
                linarith
            _ ≤ 2 * c * (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) := by nlinarith [le_of_lt hc]
      linarith
    · simp only [hdouble, ↓reduceIte, add_zero]
      push Not at hdouble
      by_cases hq0 : q t = 0
      · have hq1_zero : q (t + 1) = 0 := by linarith [hq_nn (t + 1)]
        have hℓt : ∀ i, ℓ t i = 0 := fun i ↦
          solo_coord_zero_of_cumNormSq_eq_zero hq1_zero (Nat.lt_succ_self t) i
        have hL0 : ∀ i, ∑ s ∈ Finset.range t, ℓ s i = 0 := fun i ↦
          Finset.sum_eq_zero fun s hs ↦
            solo_coord_zero_of_cumNormSq_eq_zero hq0 (Finset.mem_range.mp hs) i
        have hL1 : ∀ i, ∑ s ∈ Finset.range (t + 1), ℓ s i = 0 := fun i ↦
          Finset.sum_eq_zero fun s hs ↦
            solo_coord_zero_of_cumNormSq_eq_zero hq1_zero (Finset.mem_range.mp hs) i
        have hzero_lin : ∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hℓt i]
        have hzero_pot0 : soloPotential c ℓ t (soloScaledIterate c ℓ t) = 0 := by
          simp [soloPotential, hL0, show soloCumNormSq ℓ t = q t from rfl, hq0]
        have hzero_pot1 : soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) = 0 := by
          simp [soloPotential, hL1, show soloCumNormSq ℓ (t + 1) = q (t + 1) from rfl, hq1_zero]
        rw [hzero_lin, hzero_pot0, hzero_pot1, hq0, hq1_zero]
        simp
      · have hq0_pos : 0 < q t := lt_of_le_of_ne (hq_nn t) (Ne.symm hq0)
        have hs0_pos : 0 < Real.sqrt (q t) := Real.sqrt_pos.mpr hq0_pos
        set Δ := soloScaledIterate c ℓ t - soloScaledIterate c ℓ (t + 1)
        have h_strong := soloPotential_sub_min_ge hc ℓ t (u := soloScaledIterate c ℓ (t + 1))
          fun i ↦ mul_nonneg (le_of_lt hc) (soloFtrlIterate_nonneg ℓ (t + 1) i)
        have h_pot_diff : soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1)) =
            soloPotential c ℓ t (soloScaledIterate c ℓ (t + 1)) +
              (∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ (t + 1) i) +
              ((Real.sqrt (q (t + 1)) - Real.sqrt (q t)) / (2 * c)) *
                ‖WithLp.toLp 2 (soloScaledIterate c ℓ (t + 1))‖ ^ 2 := by
          unfold soloPotential
          rw [sq_norm_toLp_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_range_succ]
          ring
        have h_reg_nonneg : 0 ≤ ((Real.sqrt (q (t + 1)) - Real.sqrt (q t)) / (2 * c)) *
            ‖WithLp.toLp 2 (soloScaledIterate c ℓ (t + 1))‖ ^ 2 := by
          have : 0 ≤ Real.sqrt (q (t + 1)) - Real.sqrt (q t) := sub_nonneg.mpr hs_le
          positivity
        have h_cs : ∑ i : Fin d, ℓ t i * Δ i ≤
            ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 Δ‖ := by
          simpa [PiLp.inner_apply, mul_comm] using
            real_inner_le_norm (WithLp.toLp 2 (ℓ t)) (WithLp.toLp 2 Δ)
        have h_quad : ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 Δ‖ -
            (Real.sqrt (q t) / (2 * c)) * ‖WithLp.toLp 2 Δ‖ ^ 2 ≤
            (c * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2) / (2 * Real.sqrt (q t)) := by
          have hr_pos : 0 < Real.sqrt (q t) / c := div_pos hs0_pos hc
          have hsq : 0 ≤ (Real.sqrt (Real.sqrt (q t) / c) * ‖WithLp.toLp 2 Δ‖ -
              ‖WithLp.toLp 2 (ℓ t)‖ / Real.sqrt (Real.sqrt (q t) / c)) ^ 2 := sq_nonneg _
          have hexp : (Real.sqrt (Real.sqrt (q t) / c) * ‖WithLp.toLp 2 Δ‖ -
              ‖WithLp.toLp 2 (ℓ t)‖ / Real.sqrt (Real.sqrt (q t) / c)) ^ 2 =
              (Real.sqrt (q t) / c) * ‖WithLp.toLp 2 Δ‖ ^ 2 -
                2 * ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 Δ‖ +
                ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 / (Real.sqrt (q t) / c) := by
            have hsr : Real.sqrt (Real.sqrt (q t) / c) ^ 2 = Real.sqrt (q t) / c :=
              Real.sq_sqrt (le_of_lt hr_pos)
            have hsr_ne : Real.sqrt (Real.sqrt (q t) / c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
            calc
              (Real.sqrt (Real.sqrt (q t) / c) * ‖WithLp.toLp 2 Δ‖ -
                  ‖WithLp.toLp 2 (ℓ t)‖ / Real.sqrt (Real.sqrt (q t) / c)) ^ 2
                = Real.sqrt (Real.sqrt (q t) / c) ^ 2 * ‖WithLp.toLp 2 Δ‖ ^ 2 -
                    2 * ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 Δ‖ *
                      (Real.sqrt (Real.sqrt (q t) / c) / Real.sqrt (Real.sqrt (q t) / c)) +
                    ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 / Real.sqrt (Real.sqrt (q t) / c) ^ 2 := by ring
              _ = (Real.sqrt (q t) / c) * ‖WithLp.toLp 2 Δ‖ ^ 2 -
                    2 * ‖WithLp.toLp 2 (ℓ t)‖ * ‖WithLp.toLp 2 Δ‖ +
                    ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 / (Real.sqrt (q t) / c) := by
                  rw [hsr, div_self hsr_ne, mul_one]
          have hdiv_eq : ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 / (Real.sqrt (q t) / c) =
              (c * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2) / Real.sqrt (q t) := by
            rw [div_div_eq_mul_div, mul_comm]
          have hhalf1 : (Real.sqrt (q t) / (2 * c)) * ‖WithLp.toLp 2 Δ‖ ^ 2 =
              ((Real.sqrt (q t) / c) * ‖WithLp.toLp 2 Δ‖ ^ 2) / 2 := by ring
          have hhalf2 : (c * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2) / (2 * Real.sqrt (q t)) =
              ((c * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2) / Real.sqrt (q t)) / 2 := by ring
          linarith
        have h_norm_sq : ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 =
            (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) *
              (Real.sqrt (q (t + 1)) + Real.sqrt (q t)) := by
          have hdiff : ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 = q (t + 1) - q t := by linarith
          have hsq1 : Real.sqrt (q (t + 1)) ^ 2 = q (t + 1) :=
            Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hq0_pos hq_le))
          have hsq0 : Real.sqrt (q t) ^ 2 = q t := Real.sq_sqrt (le_of_lt hq0_pos)
          linarith [show (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) *
            (Real.sqrt (q (t + 1)) + Real.sqrt (q t)) =
            Real.sqrt (q (t + 1)) ^ 2 - Real.sqrt (q t) ^ 2 by ring]
        have hs1_le : Real.sqrt (q (t + 1)) ≤ 2 * Real.sqrt (q t) := by
          have : Real.sqrt (4 * q t) = 2 * Real.sqrt (q t) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          linarith [Real.sqrt_le_sqrt (show q (t + 1) ≤ 4 * q t by linarith)]
        have h_ratio : (c * ‖WithLp.toLp 2 (ℓ t)‖ ^ 2) / (2 * Real.sqrt (q t)) ≤
            2 * c * (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) := by
          rw [h_norm_sq, div_le_iff₀ (by positivity)]
          have hs_diff : 0 ≤ Real.sqrt (q (t + 1)) - Real.sqrt (q t) := sub_nonneg.mpr hs_le
          have hprod_le : (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) *
              (Real.sqrt (q (t + 1)) + Real.sqrt (q t)) ≤
              (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) * (4 * Real.sqrt (q t)) :=
            mul_le_mul_of_nonneg_left (by linarith) hs_diff
          have hmul_c := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hc)
          linarith [show c * ((Real.sqrt (q (t + 1)) - Real.sqrt (q t)) * (4 * Real.sqrt (q t))) =
            2 * c * (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) * (2 * Real.sqrt (q t)) by ring]
        have h_Δ_sum : ∑ i : Fin d, ℓ t i * Δ i =
            (∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) -
              (∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ (t + 1) i) := by
          simp only [Δ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        have hnorm_symm :
            ‖WithLp.toLp 2 (soloScaledIterate c ℓ (t + 1) - soloScaledIterate c ℓ t)‖ =
              ‖WithLp.toLp 2 Δ‖ := by
          have : WithLp.toLp 2 (soloScaledIterate c ℓ (t + 1) - soloScaledIterate c ℓ t) =
              -WithLp.toLp 2 Δ := by
            ext i
            simp [Δ]
          rw [this, norm_neg]
        rw [hnorm_symm] at h_strong
        linarith
  have h_sum_steps :
      ∑ t ∈ Finset.range T,
          ((∑ i : Fin d, ℓ t i * soloScaledIterate c ℓ t i) +
            soloPotential c ℓ t (soloScaledIterate c ℓ t) -
            soloPotential c ℓ (t + 1) (soloScaledIterate c ℓ (t + 1))) ≤
        2 * c * Real.sqrt (q T) + 4 * c * M * Real.sqrt T := by
    have h_sum_le := Finset.sum_le_sum fun t ht ↦ h_per_step t (Finset.mem_range.mp ht)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h_sum_le
    have h_tele_q : ∑ t ∈ Finset.range T, (Real.sqrt (q (t + 1)) - Real.sqrt (q t)) =
        Real.sqrt (q T) := by
      rw [Finset.sum_range_sub (fun t ↦ Real.sqrt (q t)) T]
      simp [q, soloCumNormSq]
    have h_dbl : ∑ t ∈ Finset.range T,
        (if 4 * q t < q (t + 1) then c * Real.sqrt (q (t + 1)) * Real.sqrt T else 0) ≤
        4 * c * M * Real.sqrt T := by
      have hfactor : ∀ t : ℕ,
          (if 4 * q t < q (t + 1) then c * Real.sqrt (q (t + 1)) * Real.sqrt T else 0) =
            (c * Real.sqrt T) * (if 4 * q t < q (t + 1) then Real.sqrt (q (t + 1)) else 0) := by
        intro t
        split_ifs <;> ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hgeom := solo_doubling_geom_sum (q := q) hM
        (fun t ht hdt ↦ by
          have hq_succ : q (t + 1) = q t + ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 := soloCumNormSq_succ ℓ t
          have hℓ_sq : ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hℓ t ht) 2
          linarith [hq_nn t])
        (fun s t hst _ _ hdt ↦ by
          have hs1_le_t : q (s + 1) ≤ q t := hq_mono (Nat.succ_le_of_lt hst)
          linarith)
      calc
        (c * Real.sqrt T) *
            ∑ t ∈ Finset.range T, (if 4 * q t < q (t + 1) then Real.sqrt (q (t + 1)) else 0)
          ≤ (c * Real.sqrt T) * (4 * M) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 4 * c * M * Real.sqrt T := by ring
    rw [h_tele_q] at h_sum_le
    linarith
  have hqT_le : Real.sqrt (q T) ≤ M * Real.sqrt T := by
    have hsum_q : q T ≤ (T : ℝ) * M ^ 2 := by
      calc
        q T = ∑ t ∈ Finset.range T, ‖WithLp.toLp 2 (ℓ t)‖ ^ 2 := rfl
        _ ≤ ∑ _ ∈ Finset.range T, M ^ 2 :=
            Finset.sum_le_sum fun t ht ↦
              pow_le_pow_left₀ (norm_nonneg _) (hℓ t (Finset.mem_range.mp ht)) 2
        _ = (T : ℝ) * M ^ 2 := by simp
    calc
      Real.sqrt (q T) ≤ Real.sqrt ((T : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum_q
      _ = M * Real.sqrt T := by
          rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hM, mul_comm]
  calc
    oloRegret ℓ (soloScaledIterate c ℓ) T v
      ≤ (Real.sqrt (q T) / (2 * c)) * ‖WithLp.toLp 2 v‖ ^ 2 +
          (2 * c * Real.sqrt (q T) + 4 * c * M * Real.sqrt T) := by linarith
    _ ≤ ((M * Real.sqrt T) / (2 * c)) * ‖WithLp.toLp 2 v‖ ^ 2 +
          (2 * c * (M * Real.sqrt T) + 4 * c * M * Real.sqrt T) := by
        have h1 : (Real.sqrt (q T) / (2 * c)) * ‖WithLp.toLp 2 v‖ ^ 2 ≤
            ((M * Real.sqrt T) / (2 * c)) * ‖WithLp.toLp 2 v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact div_le_div_of_nonneg_right hqT_le (by positivity)
        nlinarith [le_of_lt hc]
    _ = (‖WithLp.toLp 2 v‖ ^ 2 / (2 * c) + 2 * c + 4 * c) * M * Real.sqrt T := by ring

/-- Scale-free OLO regret bound for SOLO FTRL (`ProbabilityTheory.soloFtrlIterate`) on the
nonnegative orthant $V = \mathbb{R}^d_{\geq 0}$: for any loss sequence
$\ell : \mathbb{N} \to \mathbb{R}^d$ with $\|\ell_t\|_2 \leq M$ for $t < T$ and any comparator
$v \in \mathbb{R}^d_{\geq 0}$,
$$
  \mathrm{oloRegret}(\ell, w, T, v) \leq (\|v\|_2^2 + 6.25) M \sqrt{T}.
$$ -/
theorem soloFtrl_regret_le {ℓ : ℕ → Fin d → ℝ} {T : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hℓ : ∀ t < T, ‖WithLp.toLp 2 (ℓ t)‖ ≤ M) {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    oloRegret ℓ (soloFtrlIterate ℓ) T v ≤
      (‖WithLp.toLp 2 v‖ ^ 2 + 6.25) * M * Real.sqrt T := by
  have h1 := soloScaledIterate_regret_le zero_lt_one hM hℓ hv
  have heq : soloScaledIterate 1 ℓ = soloFtrlIterate ℓ := by
    ext t i
    simp [soloScaledIterate]
  rw [heq] at h1
  have hcoeff : ‖WithLp.toLp 2 v‖ ^ 2 / (2 * 1) + 2 * 1 + 4 * 1 ≤
      ‖WithLp.toLp 2 v‖ ^ 2 + 6.25 := by
    linarith [sq_nonneg ‖WithLp.toLp 2 v‖]
  calc
    oloRegret ℓ (soloFtrlIterate ℓ) T v
      ≤ (‖WithLp.toLp 2 v‖ ^ 2 / (2 * 1) + 2 * 1 + 4 * 1) * M * Real.sqrt T := h1
    _ ≤ (‖WithLp.toLp 2 v‖ ^ 2 + 6.25) * M * Real.sqrt T := by
        have : 0 ≤ M * Real.sqrt T := mul_nonneg hM (Real.sqrt_nonneg T)
        nlinarith

private lemma soloHalfIterate_regret_le {ℓ : ℕ → Fin d → ℝ} {T : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hℓ : ∀ t < T, ‖WithLp.toLp 2 (ℓ t)‖ ≤ M) {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    oloRegret ℓ (soloScaledIterate (1 / 2) ℓ) T v ≤
      (‖WithLp.toLp 2 v‖ ^ 2 + 6.25) * M * Real.sqrt T := by
  have h := soloScaledIterate_regret_le (by norm_num : (0 : ℝ) < 1 / 2) hM hℓ hv
  have hcoeff : ‖WithLp.toLp 2 v‖ ^ 2 / (2 * (1 / 2)) + 2 * (1 / 2) + 4 * (1 / 2) ≤
      ‖WithLp.toLp 2 v‖ ^ 2 + 6.25 := by
    linarith
  calc
    oloRegret ℓ (soloScaledIterate (1 / 2) ℓ) T v
      ≤ (‖WithLp.toLp 2 v‖ ^ 2 / (2 * (1 / 2)) + 2 * (1 / 2) + 4 * (1 / 2)) * M * Real.sqrt T := h
    _ ≤ (‖WithLp.toLp 2 v‖ ^ 2 + 6.25) * M * Real.sqrt T := by
        have : 0 ≤ M * Real.sqrt T := mul_nonneg hM (Real.sqrt_nonneg T)
        nlinarith

end OnlineLinearOptimization

/-! ### Sleeping Experts and Black-Box Reduction to OLO -/

section SleepingExperts

variable {d : ℕ}

/-- Sleeping experts regret
$$
  \mathrm{RegSE}_T(v, a, \ell) = \max_{i \in \{0, \dots, d-1\}}
    \sum_{t = 0}^{T - 1} \mathbf{1}_{a_{t, i}} \bigl(\langle \ell_t, v_t \rangle - \ell_{t, i}\bigr)
$$
over active indicator schedules $a : \mathbb{N} \to \mathrm{Fin}\, d \to \mathrm{Bool}$, loss
vectors $\ell : \mathbb{N} \to \mathrm{Fin}\, d \to \mathbb{R}$, and active probability
distributions $v : \mathbb{N} \to \mathrm{Fin}\, d \to \mathbb{R}$ over horizon
$T \in \mathbb{N}$. -/
noncomputable def sleepingExpertsRegret (a : ℕ → Fin d → Bool) (ℓ v : ℕ → Fin d → ℝ)
    (T : ℕ) : ℝ :=
  sSup (Set.range fun i : Fin d ↦
    ∑ t ∈ Finset.range T,
      if a t i then ((∑ j : Fin d, ℓ t j * v t j) - ℓ t i) else 0)

/-- Definitional unfolding of `ProbabilityTheory.sleepingExpertsRegret`. -/
lemma sleepingExpertsRegret_def (a : ℕ → Fin d → Bool) (ℓ v : ℕ → Fin d → ℝ) (T : ℕ) :
    sleepingExpertsRegret a ℓ v T =
      sSup (Set.range fun i : Fin d ↦
        ∑ t ∈ Finset.range T,
          if a t i then ((∑ j : Fin d, ℓ t j * v t j) - ℓ t i) else 0) := by
  rfl

@[simp]
lemma sleepingExpertsRegret_zero (a : ℕ → Fin d → Bool) (ℓ v : ℕ → Fin d → ℝ) :
    sleepingExpertsRegret a ℓ v 0 = 0 := by
  by_cases hd : Nonempty (Fin d)
  · simp [sleepingExpertsRegret]
  · have hemp : (Set.range fun _ : Fin d ↦ (0 : ℝ)) = ∅ :=
      Set.range_eq_empty_iff.mpr ⟨fun x ↦ hd ⟨x⟩⟩
    simp [sleepingExpertsRegret, hemp]

lemma sleepingExpertsRegret_le_iff [NeZero d] {a : ℕ → Fin d → Bool} {ℓ v : ℕ → Fin d → ℝ}
    {T : ℕ} {B : ℝ} :
    sleepingExpertsRegret a ℓ v T ≤ B ↔
      ∀ i : Fin d,
        (∑ t ∈ Finset.range T,
          if a t i then ((∑ j : Fin d, ℓ t j * v t j) - ℓ t i) else 0) ≤ B := by
  rw [sleepingExpertsRegret_def,
    csSup_le_iff (Set.Finite.bddAbove (Set.finite_range _)) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- Normalized active expert distribution produced by the sleeping experts to OLO reduction from
active indicator vector $a \in \{\mathrm{false}, \mathrm{true}\}^d$ and unnormalized weights
$w \in \mathbb{R}^d_{\geq 0}$: sets $v_i = a_i w_i / \sum_j a_j w_j$ when $\sum_j a_j w_j > 0$,
and falls back to the uniform distribution over active experts when $\sum_j a_j w_j = 0$ (or $0$ if
no expert is active). -/
noncomputable def oloToSleepingExpertsWeights (a : Fin d → Bool) (w : Fin d → ℝ) (i : Fin d) :
    ℝ :=
  let denom := ∑ j : Fin d, if a j then w j else 0
  let activeCount := (Finset.univ.filter fun j : Fin d ↦ a j = true).card
  if ¬ a i then 0
  else if denom ≠ 0 then w i / denom
  else (activeCount : ℝ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.oloToSleepingExpertsWeights`. -/
lemma oloToSleepingExpertsWeights_def (a : Fin d → Bool) (w : Fin d → ℝ) (i : Fin d) :
    oloToSleepingExpertsWeights a w i =
      let denom := ∑ j : Fin d, if a j then w j else 0
      let activeCount := (Finset.univ.filter fun j : Fin d ↦ a j = true).card
      if ¬ a i then 0
      else if denom ≠ 0 then w i / denom
      else (activeCount : ℝ)⁻¹ := by
  rfl

lemma oloToSleepingExpertsWeights_eq_zero_of_not_active {a : Fin d → Bool} (w : Fin d → ℝ)
    {i : Fin d} (hi : a i = false) :
    oloToSleepingExpertsWeights a w i = 0 := by
  simp [oloToSleepingExpertsWeights, hi]

lemma oloToSleepingExpertsWeights_nonneg {a : Fin d → Bool} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin d) :
    0 ≤ oloToSleepingExpertsWeights a w i := by
  simp only [oloToSleepingExpertsWeights]
  by_cases hai : a i = true
  · simp only [hai, not_true_eq_false, ↓reduceIte]
    by_cases hd : (∑ j : Fin d, if a j then w j else 0) = 0
    · simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte]
      refine div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ ?_)
      split_ifs
      · exact hw j
      · exact le_rfl
  · simp [hai]

lemma sum_oloToSleepingExpertsWeights_eq_one {a : Fin d → Bool} (w : Fin d → ℝ)
    (ha : ∃ i, a i = true) :
    ∑ i : Fin d, oloToSleepingExpertsWeights a w i = 1 := by
  set denom := ∑ j : Fin d, if a j then w j else 0
  by_cases hdenom : denom = 0
  · simp only [oloToSleepingExpertsWeights,
      show (∑ j : Fin d, if a j then w j else 0) = denom from rfl, hdenom, ne_eq,
      not_true_eq_false, ↓reduceIte]
    have hsum_filter :
        ∑ i : Fin d, (if ¬ a i = true then (0 : ℝ) else
          ((Finset.univ.filter fun j : Fin d ↦ a j = true).card : ℝ)⁻¹) =
        ∑ _ ∈ Finset.univ.filter (fun j : Fin d ↦ a j = true),
          ((Finset.univ.filter fun j : Fin d ↦ a j = true).card : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : a i = true <;> simp [hi]
    rw [hsum_filter, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨i₀, hi₀⟩ := ha
    have hcard_pos : 0 < (Finset.univ.filter fun j : Fin d ↦ a j = true).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos))
  · have hterm : ∀ i : Fin d,
        oloToSleepingExpertsWeights a w i = (if a i then w i else 0) / denom := by
      intro i
      simp only [oloToSleepingExpertsWeights,
        show (∑ j : Fin d, if a j then w j else 0) = denom from rfl, hdenom, ne_eq,
        not_false_eq_true, ↓reduceIte]
      by_cases hi : a i = true <;> simp [hi]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hdenom

lemma sum_oloToSleepingExpertsWeights_le_one {a : Fin d → Bool} (w : Fin d → ℝ) :
    ∑ i : Fin d, oloToSleepingExpertsWeights a w i ≤ 1 := by
  by_cases ha : ∃ i, a i = true
  · exact le_of_eq (sum_oloToSleepingExpertsWeights_eq_one w ha)
  · push Not at ha
    have hzero : ∀ i, oloToSleepingExpertsWeights a w i = 0 := fun i ↦
      oloToSleepingExpertsWeights_eq_zero_of_not_active w
        (Bool.eq_false_iff.mpr (ha i))
    simp [hzero]

lemma oloToSleepingExpertsWeights_smul {a : Fin d → Bool} {w : Fin d → ℝ}
    {c : ℝ} (hc : 0 < c) :
    oloToSleepingExpertsWeights a (fun i ↦ c * w i) = oloToSleepingExpertsWeights a w := by
  ext i
  simp only [oloToSleepingExpertsWeights]
  have hdenom : (∑ j : Fin d, if a j then c * w j else 0) =
      c * ∑ j : Fin d, if a j then w j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hdenom]
  by_cases hai : a i = true
  · simp only [hai, not_true_eq_false, ↓reduceIte, ne_eq, mul_eq_zero, ne_of_gt hc, false_or]
    by_cases hd : (∑ j : Fin d, if a j = true then w j else 0) = 0
    · simp [hd]
    · simp only [hd, not_false_eq_true, ↓reduceIte]
      exact mul_div_mul_left _ _ (ne_of_gt hc)
  · simp [hai]

/-- Surrogate OLO loss $\widetilde{\ell}_i = \mathbf{1}_{a_i} (\ell_i - \langle \ell, v \rangle)$
constructed by the sleeping experts to OLO reduction. -/
def oloToSleepingExpertsSurrogateLoss (a : Fin d → Bool) (ℓ v : Fin d → ℝ) (i : Fin d) : ℝ :=
  if a i then ℓ i - ∑ j : Fin d, ℓ j * v j else 0

/-- Definitional unfolding of `ProbabilityTheory.oloToSleepingExpertsSurrogateLoss`. -/
lemma oloToSleepingExpertsSurrogateLoss_def (a : Fin d → Bool) (ℓ v : Fin d → ℝ) (i : Fin d) :
    oloToSleepingExpertsSurrogateLoss a ℓ v i =
      if a i then ℓ i - ∑ j : Fin d, ℓ j * v j else 0 := by
  rfl

lemma abs_oloToSleepingExpertsSurrogateLoss_le {a : Fin d → Bool} {ℓ v : Fin d → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i : Fin d, v i ≤ 1) (i : Fin d) :
    |oloToSleepingExpertsSurrogateLoss a ℓ v i| ≤ 2 * ‖ℓ‖ := by
  simp only [oloToSleepingExpertsSurrogateLoss]
  split_ifs with hi
  · have hi_le : |ℓ i| ≤ ‖ℓ‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm ℓ i
    have hdot_le : |∑ j : Fin d, ℓ j * v j| ≤ ‖ℓ‖ := by
      calc
        |∑ j : Fin d, ℓ j * v j|
          ≤ ∑ j : Fin d, |ℓ j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |ℓ j| * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hv_nn j)]
        _ ≤ ∑ j : Fin d, ‖ℓ‖ * v j := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hv_nn j)
            simpa [Real.norm_eq_abs] using norm_le_pi_norm ℓ j
        _ = ‖ℓ‖ * ∑ j : Fin d, v j := by rw [← Finset.mul_sum]
        _ ≤ ‖ℓ‖ * 1 := mul_le_mul_of_nonneg_left hv_sum (norm_nonneg ℓ)
        _ = ‖ℓ‖ := mul_one _
    calc
      |ℓ i - ∑ j : Fin d, ℓ j * v j|
        ≤ |ℓ i| + |∑ j : Fin d, ℓ j * v j| := abs_sub _ _
      _ ≤ ‖ℓ‖ + ‖ℓ‖ := add_le_add hi_le hdot_le
      _ = 2 * ‖ℓ‖ := by ring
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg ℓ)

private lemma surrogateLoss_dot_weights_eq_zero {a : Fin d → Bool} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ℓ : Fin d → ℝ) :
    ∑ j : Fin d,
      oloToSleepingExpertsSurrogateLoss a ℓ (oloToSleepingExpertsWeights a w) j * w j = 0 := by
  set denom := ∑ j : Fin d, if a j then w j else 0
  set v := oloToSleepingExpertsWeights a w
  by_cases hdenom : denom = 0
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [oloToSleepingExpertsSurrogateLoss]
    split_ifs with hj
    · have hwj : w j = 0 := by
        have hterm0 : (if a j then w j else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
            split_ifs
            · exact hw k
            · exact le_rfl).mp hdenom j (Finset.mem_univ j)
        simpa [hj] using hterm0
      simp [hwj]
    · simp
  · have ha : ∃ i, a i = true := by
      by_contra hno
      push Not at hno
      apply hdenom
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Bool.eq_false_iff.mpr (hno j)]
    have hsum_v : ∑ j : Fin d, v j = 1 := sum_oloToSleepingExpertsWeights_eq_one w ha
    have hv_eq : ∀ j : Fin d, (if a j then w j else 0) = denom * v j := by
      intro j
      simp only [v, oloToSleepingExpertsWeights,
        show (∑ k : Fin d, if a k then w k else 0) = denom from rfl, hdenom, ne_eq,
        not_false_eq_true, ↓reduceIte]
      by_cases hj : a j = true
      · simp [hj, mul_div_cancel₀ _ hdenom]
      · simp [hj]
    calc
      ∑ j : Fin d, oloToSleepingExpertsSurrogateLoss a ℓ v j * w j
        = ∑ j : Fin d, (if a j then w j else 0) * (ℓ j - ∑ k : Fin d, ℓ k * v k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [oloToSleepingExpertsSurrogateLoss]
            split_ifs <;> ring
      _ = ∑ j : Fin d, (denom * v j) * (ℓ j - ∑ k : Fin d, ℓ k * v k) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hv_eq j]
      _ = denom * ((∑ j : Fin d, ℓ j * v j) -
            (∑ k : Fin d, ℓ k * v k) * (∑ j : Fin d, v j)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hsum_v]; ring

/-- Exact identity between sleeping experts regret of the black-box OLO-to-SE reduction and the
worst-case OLO regret on the surrogate losses $\widetilde{\ell}_t$ against the standard basis
vectors $e_i \in \mathbb{R}^d$ for any nonnegative OLO iterate sequence $w$. -/
theorem sleepingExpertsRegret_oloToSleepingExperts_eq
    (a : ℕ → Fin d → Bool) (ℓ w : ℕ → Fin d → ℝ) (hw : ∀ t i, 0 ≤ w t i) (T : ℕ) :
    let v : ℕ → Fin d → ℝ := fun t ↦ oloToSleepingExpertsWeights (a t) (w t)
    let ℓTilde : ℕ → Fin d → ℝ := fun t ↦ oloToSleepingExpertsSurrogateLoss (a t) (ℓ t) (v t)
    sleepingExpertsRegret a ℓ v T =
      sSup (Set.range fun i : Fin d ↦ oloRegret ℓTilde w T (Pi.single i (1 : ℝ))) := by
  intro v ℓTilde
  rw [sleepingExpertsRegret_def]
  congr 1
  ext _
  simp only [Set.mem_range]
  have hcoord : ∀ i : Fin d,
      (∑ t ∈ Finset.range T,
        if a t i then ((∑ j : Fin d, ℓ t j * v t j) - ℓ t i) else 0) =
      oloRegret ℓTilde w T (Pi.single i (1 : ℝ)) := by
    intro i
    rw [oloRegret_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have horth : ∑ j : Fin d, ℓTilde t j * w t j = 0 :=
      surrogateLoss_dot_weights_eq_zero (hw t) (ℓ t)
    have hbasis : ∑ j : Fin d, ℓTilde t j * ((Pi.single i (1 : ℝ) : Fin d → ℝ) j) =
        ℓTilde t i := by
      simp [Pi.single_apply]
    have hsplit : ∑ j : Fin d, ℓTilde t j * (w t j - (Pi.single i (1 : ℝ) : Fin d → ℝ) j) =
        (∑ j : Fin d, ℓTilde t j * w t j) -
          (∑ j : Fin d, ℓTilde t j * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, horth, hbasis, zero_sub]
    simp only [ℓTilde, oloToSleepingExpertsSurrogateLoss]
    split_ifs <;> ring
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (hcoord i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, hcoord i⟩

private noncomputable def soloSleepingExpertsHistory (a : ℕ → Fin d → Bool)
    (ℓ : ℕ → Fin d → ℝ) : (t : ℕ) → Fin t → Fin d → ℝ
  | 0 => Fin.elim0
  | t + 1 =>
      let prev := soloSleepingExpertsHistory a ℓ t
      let ℓTilde : ℕ → Fin d → ℝ := fun s ↦
        if hs : s < t then
          oloToSleepingExpertsSurrogateLoss (a s) (ℓ s) (prev ⟨s, hs⟩)
        else 0
      Fin.snoc prev (oloToSleepingExpertsWeights (a t) (soloFtrlIterate ℓTilde t))

/-- Scale-free sleeping experts weights $\mathcal{A}_{\mathrm{SOLO\,SE}}$ obtained by feeding the
surrogate losses $\widetilde{\ell}_t$ recursively into SOLO FTRL
(`ProbabilityTheory.soloFtrlIterate`). -/
noncomputable def soloSleepingExpertsWeights (a : ℕ → Fin d → Bool) (ℓ : ℕ → Fin d → ℝ)
    (t : ℕ) : Fin d → ℝ :=
  soloSleepingExpertsHistory a ℓ (t + 1) (Fin.last t)

private noncomputable def soloSurrogateSeq (a : ℕ → Fin d → Bool) (ℓ : ℕ → Fin d → ℝ) (t : ℕ) :
    Fin d → ℝ :=
  oloToSleepingExpertsSurrogateLoss (a t) (ℓ t) (soloSleepingExpertsWeights a ℓ t)

private lemma soloSleepingExpertsHistory_castSucc (a : ℕ → Fin d → Bool)
    (ℓ : ℕ → Fin d → ℝ) (t : ℕ) (k : Fin t) :
    soloSleepingExpertsHistory a ℓ (t + 1) k.castSucc =
      soloSleepingExpertsHistory a ℓ t k := by
  simp [soloSleepingExpertsHistory]

private lemma soloSleepingExpertsHistory_eq_weights (a : ℕ → Fin d → Bool)
    (ℓ : ℕ → Fin d → ℝ) (t : ℕ) (k : Fin t) :
    soloSleepingExpertsHistory a ℓ t k = soloSleepingExpertsWeights a ℓ k.val := by
  induction t with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      refine Fin.lastCases ?_ ?_ k
      · rfl
      · intro j
        rw [soloSleepingExpertsHistory_castSucc]
        exact ih j

private lemma soloSleepingExpertsWeights_eq_reduction (a : ℕ → Fin d → Bool)
    (ℓ : ℕ → Fin d → ℝ) (t : ℕ) :
    soloSleepingExpertsWeights a ℓ t =
      oloToSleepingExpertsWeights (a t) (soloFtrlIterate (soloSurrogateSeq a ℓ) t) := by
  simp only [soloSleepingExpertsWeights, soloSleepingExpertsHistory, Fin.snoc_last]
  congr 1
  ext i
  simp only [soloFtrlIterate, soloSurrogateSeq]
  have hsumL :
      (∑ x ∈ Finset.range t,
        (if hs : x < t then
          oloToSleepingExpertsSurrogateLoss (a x) (ℓ x)
            (soloSleepingExpertsHistory a ℓ t ⟨x, hs⟩)
        else 0) i) =
      ∑ s ∈ Finset.range t,
        oloToSleepingExpertsSurrogateLoss (a s) (ℓ s) (soloSleepingExpertsWeights a ℓ s) i := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hslt : s < t := Finset.mem_range.mp hs
    simp [hslt, soloSleepingExpertsHistory_eq_weights]
  have hsumQ :
      (∑ x ∈ Finset.range t,
        ‖WithLp.toLp 2 (if hs : x < t then
          oloToSleepingExpertsSurrogateLoss (a x) (ℓ x)
            (soloSleepingExpertsHistory a ℓ t ⟨x, hs⟩)
        else 0)‖ ^ 2) =
      ∑ s ∈ Finset.range t,
        ‖WithLp.toLp 2 (oloToSleepingExpertsSurrogateLoss (a s) (ℓ s)
          (soloSleepingExpertsWeights a ℓ s))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hslt : s < t := Finset.mem_range.mp hs
    simp [hslt, soloSleepingExpertsHistory_eq_weights]
  rw [hsumL, hsumQ]
  rfl

lemma soloSleepingExpertsWeights_nonneg (a : ℕ → Fin d → Bool) (ℓ : ℕ → Fin d → ℝ)
    (t : ℕ) (i : Fin d) :
    0 ≤ soloSleepingExpertsWeights a ℓ t i := by
  rw [soloSleepingExpertsWeights_eq_reduction]
  exact oloToSleepingExpertsWeights_nonneg (soloFtrlIterate_nonneg _ t) i

lemma sum_soloSleepingExpertsWeights_eq_one (a : ℕ → Fin d → Bool) (ℓ : ℕ → Fin d → ℝ)
    (t : ℕ) (ha : ∃ i, a t i = true) :
    ∑ i : Fin d, soloSleepingExpertsWeights a ℓ t i = 1 := by
  rw [soloSleepingExpertsWeights_eq_reduction]
  exact sum_oloToSleepingExpertsWeights_eq_one _ ha

lemma soloSleepingExpertsWeights_eq_zero_of_not_active (a : ℕ → Fin d → Bool)
    (ℓ : ℕ → Fin d → ℝ) {t : ℕ} {i : Fin d} (hi : a t i = false) :
    soloSleepingExpertsWeights a ℓ t i = 0 := by
  rw [soloSleepingExpertsWeights_eq_reduction]
  exact oloToSleepingExpertsWeights_eq_zero_of_not_active _ hi

/-- Scale-free sleeping experts regret bound for $\mathcal{A}_{\mathrm{SOLO\,SE}}$
(`ProbabilityTheory.soloSleepingExpertsWeights`): for any active indicator sequence $a$ and any
loss sequence $\ell$ with $\|\ell_t\|_\infty \leq M$ for $t < T$,
$$
  \mathrm{RegSE}_T(\mathcal{A}_{\mathrm{SOLO\,SE}}) \leq 15 M \sqrt{d T}.
$$ -/
theorem sleepingExpertsRegret_soloSleepingExperts_le [NeZero d]
    (a : ℕ → Fin d → Bool) {ℓ : ℕ → Fin d → ℝ} {T : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hℓ : ∀ t < T, ‖ℓ t‖ ≤ M) :
    sleepingExpertsRegret a ℓ (soloSleepingExpertsWeights a ℓ) T ≤
      15 * M * Real.sqrt ((d : ℝ) * T) := by
  set ℓTilde := soloSurrogateSeq a ℓ
  set wHalf := soloScaledIterate (1 / 2) ℓTilde
  have hwHalf_nonneg : ∀ t i, 0 ≤ wHalf t i := fun t i ↦
    mul_nonneg (by norm_num) (soloFtrlIterate_nonneg ℓTilde t i)
  have hv_eq : soloSleepingExpertsWeights a ℓ =
      fun t ↦ oloToSleepingExpertsWeights (a t) (wHalf t) := by
    ext t i
    rw [soloSleepingExpertsWeights_eq_reduction]
    have hsmul : wHalf t = fun j ↦ (1 / 2 : ℝ) * soloFtrlIterate ℓTilde t j := rfl
    rw [hsmul, oloToSleepingExpertsWeights_smul (by norm_num : (0 : ℝ) < 1 / 2)]
  have hℓTilde_eq : ℓTilde =
      fun t ↦ oloToSleepingExpertsSurrogateLoss (a t) (ℓ t)
        (oloToSleepingExpertsWeights (a t) (wHalf t)) := by
    ext t i
    simp only [ℓTilde, soloSurrogateSeq, hv_eq]
  rw [hv_eq, sleepingExpertsRegret_oloToSleepingExperts_eq a ℓ wHalf hwHalf_nonneg T]
  rw [csSup_le_iff (Finite.bddAbove_range _) (Set.range_nonempty _)]
  rintro _ ⟨i, rfl⟩
  rw [← hℓTilde_eq]
  have hℓTilde_l2 : ∀ t < T, ‖WithLp.toLp 2 (ℓTilde t)‖ ≤ 2 * M * Real.sqrt d := by
    intro t ht
    have hcoord : ∀ j : Fin d, ℓTilde t j ^ 2 ≤ (2 * M) ^ 2 := by
      intro j
      have habs : |ℓTilde t j| ≤ 2 * M := by
        have h1 : |ℓTilde t j| ≤ 2 * ‖ℓ t‖ :=
          abs_oloToSleepingExpertsSurrogateLoss_le
            (a := a t) (ℓ := ℓ t) (v := soloSleepingExpertsWeights a ℓ t)
            (soloSleepingExpertsWeights_nonneg a ℓ t)
            (by
              rw [soloSleepingExpertsWeights_eq_reduction]
              exact sum_oloToSleepingExpertsWeights_le_one _) j
        linarith [hℓ t ht]
      have hsq : |ℓTilde t j| ^ 2 ≤ (2 * M) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    have hsum_le : ∑ j : Fin d, ℓTilde t j ^ 2 ≤ (d : ℝ) * (2 * M) ^ 2 := by
      calc
        ∑ j : Fin d, ℓTilde t j ^ 2 ≤ ∑ _ ∈ (Finset.univ : Finset (Fin d)), (2 * M) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = (d : ℝ) * (2 * M) ^ 2 := by simp
    have hnorm_sq : ‖WithLp.toLp 2 (ℓTilde t)‖ ^ 2 ≤ (d : ℝ) * (2 * M) ^ 2 := by
      rwa [sq_norm_toLp_eq_sum]
    calc
      ‖WithLp.toLp 2 (ℓTilde t)‖ ≤ Real.sqrt ((d : ℝ) * (2 * M) ^ 2) :=
        Real.le_sqrt_of_sq_le hnorm_sq
      _ = 2 * M * Real.sqrt d := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), mul_comm]
  have hei_nonneg : ∀ j : Fin d, 0 ≤ (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
    intro j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have hei_norm_sq : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ^ 2 = 1 := by
    rw [sq_norm_toLp_eq_sum]
    simp [Pi.single_apply]
  have hsolo := soloHalfIterate_regret_le (by positivity : 0 ≤ 2 * M * Real.sqrt d)
    hℓTilde_l2 hei_nonneg
  rw [hei_norm_sq] at hsolo
  calc
    oloRegret ℓTilde wHalf T (Pi.single i (1 : ℝ))
      ≤ (1 + 6.25) * (2 * M * Real.sqrt d) * Real.sqrt T := hsolo
    _ = 14.5 * M * (Real.sqrt d * Real.sqrt T) := by ring
    _ = 14.5 * M * Real.sqrt ((d : ℝ) * T) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    _ ≤ 15 * M * Real.sqrt ((d : ℝ) * T) := by
        have : 0 ≤ M * Real.sqrt ((d : ℝ) * T) := mul_nonneg hM (Real.sqrt_nonneg _)
        nlinarith

end SleepingExperts

end ProbabilityTheory
