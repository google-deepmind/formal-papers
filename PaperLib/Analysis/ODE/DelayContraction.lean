module

public import PaperLib.Analysis.ODE.Halanay

/-!
# Mazenc–Malisoff Delay Contraction Inequalities in Continuous and Discrete Time

This module establishes continuous-time and discrete-time functional delay contraction inequalities
of Mazenc–Malisoff type in Lean with standard axioms, together with calculus for discrete integer
delay windows, shifted-horizon and unperturbed specializations, asymptotic ultimate-boundedness and
decay-to-zero corollaries, and concrete equality and sharpness witnesses.

Given a scalar history functional $V(t)$ satisfying a delayed contraction estimate
$$V(t) \le \rho \sup_{s \in [-r, 0]} V(t + s) + D$$
for $t \ge 0$ with delay $r > 0$, contraction factor $\rho \in [0, 1)$, and disturbance $D \ge 0$
(or its integer-time counterpart $V(k) \le \rho \max_{j \in [k - r, k] \cap \mathbb{Z}} V(j) + D$
for $k \in \mathbb{N}$ and integer lag $r \ge 1$), an epoch-by-epoch bootstrap over intervals of
length $r$ applied to the nonnegative envelope $\max(V, 0)$ yields global exponential decay of the
initial history bound $M_0 \ge 0$ at rate $\log \rho / r < 0$ up to both the sharp steady-state
disturbance gain $D / (1 - \rho)$ and the classical two-stage Mazenc–Malisoff gain
$D / (1 - \rho)^2$, without requiring differentiability or nonnegativity of $V$.

## Main declarations

* `namespace PaperLib.ODE` (delay window suprema & calculus):
  `PaperLib.ODE.discreteWindowSup`, `PaperLib.ODE.discreteWindowSup_def`,
  `PaperLib.ODE.discreteWindowSup_zero_delay`, `PaperLib.ODE.discreteWindowSup_const`,
  `PaperLib.ODE.discreteWindowSup_le_iff`, `PaperLib.ODE.discreteWindowSup_le`,
  `PaperLib.ODE.le_discreteWindowSup`, `PaperLib.ODE.self_le_discreteWindowSup`,
  `PaperLib.ODE.exists_eq_discreteWindowSup`, `PaperLib.ODE.discreteWindowSup_nonneg`,
  `PaperLib.ODE.discreteWindowSup_mono`, `PaperLib.ODE.discreteWindowSup_mono_right`,
  `PaperLib.ODE.discreteWindowSup_comp_add_left`, `PaperLib.ODE.delayWindowSup_shift`.
* `namespace PaperLib.ODE` (epoch bootstrap & geometric comparison):
  `PaperLib.ODE.delayContraction_max_bootstrap`, `PaperLib.ODE.delayContraction_div_le_div_sq`,
  `PaperLib.ODE.delayContraction_pow_succ_le_exp`.
* `namespace PaperLib.ODE` (continuous-time Mazenc–Malisoff inequalities):
  `PaperLib.ODE.delayContraction_zero`, `PaperLib.ODE.delayContraction_sharp_Icc`,
  `PaperLib.ODE.delayContraction_Icc`, `PaperLib.ODE.delayContraction_sharp_Ici`,
  `PaperLib.ODE.delayContraction_Ici`, `PaperLib.ODE.delayContraction_nonneg_Ici`,
  `PaperLib.ODE.delayContraction_Ici_shift`, `PaperLib.ODE.delayContraction_unperturbed_Ici`,
  `PaperLib.ODE.delayContraction_eventually_le`, `PaperLib.ODE.delayContraction_tendsto_zero`.
* `namespace PaperLib.ODE` (discrete-time Mazenc–Malisoff inequalities):
  `PaperLib.ODE.discreteDelayContraction_zero`,
  `PaperLib.ODE.discreteDelayContraction_sharp_Icc`,
  `PaperLib.ODE.discreteDelayContraction_Icc`, `PaperLib.ODE.discreteDelayContraction_sharp`,
  `PaperLib.ODE.discreteDelayContraction`, `PaperLib.ODE.discreteDelayContraction_nonneg`,
  `PaperLib.ODE.discreteDelayContraction_shift`,
  `PaperLib.ODE.discreteDelayContraction_unperturbed`,
  `PaperLib.ODE.discreteDelayContraction_eventually_le`,
  `PaperLib.ODE.discreteDelayContraction_tendsto_zero`.
* `namespace PaperLib.ODE` (hypothesis sharpness counterexamples):
  `PaperLib.ODE.delayContraction_critical_counterexample`,
  `PaperLib.ODE.discreteDelayContraction_critical_counterexample`,
  `PaperLib.ODE.delayContraction_neg_init_counterexample` (plus private equality and
  steady-state tightness witnesses).

## References

* Kang-Kang Zhang, Emilia Fridman, Pengfei Wang, *Fixed-time stabilization of systems with
  nilpotent matrices in the presence of large unknown delays*, arXiv:2607.24595 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set ODE
open scoped Topology

namespace PaperLib.ODE

/-! ### Part 1: Discrete Delay Window Supremum and Window Calculus -/

section DiscreteWindowSup

/-- The discrete delay window maximum $\max_{j \in [k - r, k] \cap \mathbb{Z}} V(j)$ of an
integer-indexed sequence `V : ℤ → ℝ` over a finite lag horizon `r : ℕ`. Because `k - r ≤ k` for
every `r : ℕ`, the integer interval `Finset.Icc (k - (r : ℤ)) k` is nonempty and requires no
boundedness or regularity guard. -/
noncomputable def discreteWindowSup (V : ℤ → ℝ) (r : ℕ) (k : ℤ) : ℝ :=
  Finset.sup' (Finset.Icc (k - (r : ℤ)) k)
    (⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ : (Finset.Icc (k - (r : ℤ)) k).Nonempty) V

/-- Definitional expansion of `PaperLib.ODE.discreteWindowSup`. -/
theorem discreteWindowSup_def (V : ℤ → ℝ) (r : ℕ) (k : ℤ) :
    discreteWindowSup V r k =
      Finset.sup' (Finset.Icc (k - (r : ℤ)) k)
        (⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ : (Finset.Icc (k - (r : ℤ)) k).Nonempty) V := by
  rfl

/-- At zero integer lag `r = 0`, `discreteWindowSup` reduces to point evaluation `V k`. -/
@[simp, grind =]
theorem discreteWindowSup_zero_delay (V : ℤ → ℝ) (k : ℤ) :
    discreteWindowSup V 0 k = V k := by
  simp [discreteWindowSup_def]

/-- Order characterization of `discreteWindowSup`: it is bounded above by `C` if and only if
`V j ≤ C` for all `j ∈ Finset.Icc (k - (r : ℤ)) k`. -/
theorem discreteWindowSup_le_iff {V : ℤ → ℝ} {r : ℕ} {k : ℤ} {C : ℝ} :
    discreteWindowSup V r k ≤ C ↔ ∀ j ∈ Finset.Icc (k - (r : ℤ)) k, V j ≤ C := by
  exact Finset.sup'_le_iff _ _

/-- Upper bound criterion for `discreteWindowSup`. -/
theorem discreteWindowSup_le {V : ℤ → ℝ} {r : ℕ} {k : ℤ} {C : ℝ}
    (h : ∀ j ∈ Finset.Icc (k - (r : ℤ)) k, V j ≤ C) :
    discreteWindowSup V r k ≤ C :=
  discreteWindowSup_le_iff.mpr h

/-- Pointwise domination by `discreteWindowSup` on `Finset.Icc (k - (r : ℤ)) k`. -/
theorem le_discreteWindowSup {V : ℤ → ℝ} {r : ℕ} {k j : ℤ}
    (hj : j ∈ Finset.Icc (k - (r : ℤ)) k) :
    V j ≤ discreteWindowSup V r k := by
  exact Finset.le_sup' V hj

/-- Present-step bound `V k ≤ discreteWindowSup V r k`. -/
theorem self_le_discreteWindowSup (V : ℤ → ℝ) (r : ℕ) (k : ℤ) :
    V k ≤ discreteWindowSup V r k :=
  le_discreteWindowSup (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- On any discrete lag window, the maximum of a constant sequence is that constant. -/
@[simp]
theorem discreteWindowSup_const (c : ℝ) (r : ℕ) (k : ℤ) :
    discreteWindowSup (fun _ ↦ c) r k = c :=
  le_antisymm (discreteWindowSup_le fun _ _ ↦ le_rfl) (self_le_discreteWindowSup (fun _ ↦ c) r k)

/-- Every discrete delay window attains its maximum at some integer index in `[k - r, k]`. -/
theorem exists_eq_discreteWindowSup (V : ℤ → ℝ) (r : ℕ) (k : ℤ) :
    ∃ j ∈ Finset.Icc (k - (r : ℤ)) k, V j = discreteWindowSup V r k := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc (k - (r : ℤ)) k)
    ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ V
  exact ⟨j, hj, heq.symm⟩

/-- Nonnegativity of `discreteWindowSup` from a single nonnegative value in the window. -/
theorem discreteWindowSup_nonneg {V : ℤ → ℝ} {r : ℕ} {k : ℤ}
    (h : ∃ j ∈ Finset.Icc (k - (r : ℤ)) k, 0 ≤ V j) :
    0 ≤ discreteWindowSup V r k := by
  obtain ⟨j, hj, h0⟩ := h
  exact h0.trans (le_discreteWindowSup hj)

/-- Pointwise monotonicity of `discreteWindowSup` in the sequence argument. -/
theorem discreteWindowSup_mono {V W : ℤ → ℝ} {r : ℕ} {k : ℤ}
    (hVW : ∀ j ∈ Finset.Icc (k - (r : ℤ)) k, V j ≤ W j) :
    discreteWindowSup V r k ≤ discreteWindowSup W r k :=
  discreteWindowSup_le fun j hj ↦ (hVW j hj).trans (le_discreteWindowSup hj)

/-- Enlarging the integer lag `r₁ ≤ r₂` monotonically increases `discreteWindowSup`. -/
theorem discreteWindowSup_mono_right {V : ℤ → ℝ} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : ℤ) :
    discreteWindowSup V r₁ k ≤ discreteWindowSup V r₂ k :=
  discreteWindowSup_le fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    exact le_discreteWindowSup (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)

/-- Translation covariance of `discreteWindowSup`: shifting the sequence by `k₀` evaluates the
window maximum at `k₀ + k`. -/
theorem discreteWindowSup_comp_add_left (V : ℤ → ℝ) (r : ℕ) (k₀ k : ℤ) :
    discreteWindowSup (fun j ↦ V (k₀ + j)) r k = discreteWindowSup V r (k₀ + k) := by
  apply le_antisymm
  · refine discreteWindowSup_le fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    exact le_discreteWindowSup (j := k₀ + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · refine discreteWindowSup_le fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hmem : j - k₀ ∈ Finset.Icc (k - (r : ℤ)) k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle := le_discreteWindowSup (V := fun i ↦ V (k₀ + i)) hmem
    simpa only [add_sub_cancel] using hle

end DiscreteWindowSup

/-! ### Part 2: Epoch-Level Contraction Bootstrap and Geometric-Exponential Helpers -/

section Bootstrap

/-- **Epoch-level max-contraction bootstrap**: if `0 ≤ ρ < 1`, `0 ≤ K`, `A ≤ K + D / (1 - ρ)`,
and `B ≤ ρ * max A B + D`, then `B ≤ ρ * K + D / (1 - ρ)`. -/
theorem delayContraction_max_bootstrap {A B K ρ D : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hK : 0 ≤ K)
    (hA : A ≤ K + D / (1 - ρ)) (hB : B ≤ ρ * max A B + D) :
    B ≤ ρ * K + D / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  rcases le_or_gt B A with hBA | hAB
  · have hmax : max A B = A := max_eq_left hBA
    rw [hmax] at hB
    have hmul : ρ * A ≤ ρ * (K + D / (1 - ρ)) := mul_le_mul_of_nonneg_left hA hρ₀
    have hid : ρ * (K + D / (1 - ρ)) + D = ρ * K + D / (1 - ρ) := by
      field_simp [h1mρ.ne']; ring
    linarith
  · have hmax : max A B = B := max_eq_right hAB.le
    rw [hmax] at hB
    have hB_div : B ≤ D / (1 - ρ) := (le_div_iff₀ h1mρ).mpr (by linarith)
    have hρK : 0 ≤ ρ * K := mul_nonneg hρ₀ hK
    linarith

/-- Comparison between the sharp steady-state disturbance gain `D / (1 - ρ)` and the classical
two-stage Mazenc–Malisoff disturbance gain `D / (1 - ρ) ^ 2` for `0 ≤ ρ < 1` and `0 ≤ D`. -/
theorem delayContraction_div_le_div_sq {ρ D : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) :
    D / (1 - ρ) ≤ D / (1 - ρ) ^ 2 := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hsq_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1mρ
  have hsq_le : (1 - ρ) ^ 2 ≤ 1 - ρ := by nlinarith
  exact div_le_div_of_nonneg_left hD hsq_pos hsq_le

/-- Geometric-to-exponential conversion across delay epochs: when `0 < ρ < 1` and
`t / r ≤ k + 1`, one has `ρ ^ (k + 1) ≤ Real.exp (Real.log ρ / r * t)`. -/
theorem delayContraction_pow_succ_le_exp {r ρ t : ℝ} {k : ℕ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (htk : t / r ≤ ((k + 1 : ℕ) : ℝ)) :
    ρ ^ (k + 1) ≤ Real.exp (Real.log ρ / r * t) := by
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hpow : ρ ^ (k + 1) = Real.exp (((k + 1 : ℕ) : ℝ) * Real.log ρ) := by
    rw [← Real.exp_log hρ₀, ← Real.exp_natCast_mul]
    rw [Real.log_exp]
  rw [hpow]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonpos_right htk hlog_neg.le
  linarith [show t / r * Real.log ρ = Real.log ρ / r * t by ring]

private lemma tendsto_mul_exp_log_div_atTop {r ρ : ℝ} (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (M₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ M₀ * Real.exp (Real.log ρ / r * t)) atTop (𝓝 0) := by
  have hc_neg : Real.log ρ / r < 0 := div_neg_of_neg_of_pos (Real.log_neg hρ₀ hρ₁) hr
  have hpos : 0 < -(Real.log ρ / r) := neg_pos.mpr hc_neg
  have hlin : Tendsto (fun t : ℝ ↦ Real.log ρ / r * t) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hpos tendsto_id)).congr ?_
    intro t; dsimp only [Function.comp_def, id]; ring
  simpa only [mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

end Bootstrap

/-! ### Part 3: Continuous-Time Mazenc–Malisoff Delay Contraction Inequality -/

section ContinuousDelayContraction

private lemma delayWindowSup_le_on_Icc {V : ℝ → ℝ} {r t C : ℝ} (hr : 0 ≤ r)
    (h : ∀ u ∈ Set.Icc (t - r) t, V u ≤ C) : delayWindowSup V r t ≤ C :=
  delayWindowSup_le hr fun s hs ↦ h (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Translation covariance of `delayWindowSup`: shifting the function by `t₀` evaluates the
continuous delay window supremum at `t₀ + t`. -/
theorem delayWindowSup_shift (V : ℝ → ℝ) (r t₀ t : ℝ) :
    delayWindowSup (fun u ↦ V (t₀ + u)) r t = delayWindowSup V r (t₀ + t) := by
  rw [delayWindowSup_def, delayWindowSup_def]
  congr 1; ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa only [add_assoc] using hy⟩,
    fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa only [add_assoc] using hy⟩⟩

/-- **Zero-contraction continuous-time bound (`ρ = 0`)**: if `V t ≤ 0 * delayWindowSup V r t + D`
for all `t ≥ 0`, then `V t ≤ D` for all `t ≥ 0`. -/
theorem delayContraction_zero {V : ℝ → ℝ} {r D : ℝ}
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ 0 * delayWindowSup V r t + D) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ D := by
  intro t ht
  simpa using hineq t ht

/-- **Finite-horizon continuous-time Mazenc–Malisoff inequality (sharp steady-state gain)**: if
`0 < r`, `0 < ρ < 1`, `0 ≤ D`, `0 ≤ M₀`, `V` is continuous on `Set.Icc (-r) T`, `V s ≤ M₀` on
`Set.Icc (-r) 0`, and `V t ≤ ρ * delayWindowSup V r t + D` on `Set.Icc 0 T`, then
`V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ)` for all `t ∈ Set.Icc 0 T` (vacuously true
when `T < 0`). -/
theorem delayContraction_sharp_Icc
    {V : ℝ → ℝ} {T r ρ D M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Icc (-r) T))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t ∈ Set.Icc 0 T, V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ t ∈ Set.Icc 0 T, V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  let W : ℝ → ℝ := fun s ↦ max (V s) 0
  have hW_cont : ContinuousOn W (Set.Icc (-r) T) := ContinuousOn.sup hcont continuousOn_const
  have hW_nonneg : ∀ s, 0 ≤ W s := fun s ↦ le_max_right (V s) 0
  have hW_init : ∀ s ∈ Set.Icc (-r) 0, W s ≤ M₀ := fun s hs ↦ max_le (hinit s hs) hM₀
  have hW_ineq : ∀ t ∈ Set.Icc 0 T, W t ≤ ρ * delayWindowSup W r t + D := by
    intro t ht
    have hsub : Set.Icc (t - r) t ⊆ Set.Icc (-r) T :=
      fun u hu ↦ ⟨by linarith [ht.1, hu.1], hu.2.trans ht.2⟩
    have hW_loc : ContinuousOn W (Set.Icc (t - r) t) := hW_cont.mono hsub
    have hsup_mono : delayWindowSup V r t ≤ delayWindowSup W r t :=
      delayWindowSup_mono hr.le hW_loc fun s _ ↦ le_max_left _ _
    have hVt : V t ≤ ρ * delayWindowSup W r t + D :=
      (hineq t ht).trans (by linarith [mul_le_mul_of_nonneg_left hsup_mono hρ₀.le])
    have h0_sup : 0 ≤ delayWindowSup W r t :=
      (hW_nonneg t).trans (self_le_delayWindowSup hr.le hW_loc)
    exact max_le hVt (by positivity)
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc ((k : ℝ) * r) (min T (((k + 1 : ℕ) : ℝ) * r))
  let S : ℕ → ℝ := fun k ↦ sSup (W '' I k)
  have hI_sub : ∀ k : ℕ, (k : ℝ) * r ≤ T → I k ⊆ Set.Icc (-r) T := by
    intro k _ u hu
    have hk0 : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg k) hr.le
    exact ⟨by linarith [hu.1, hr], hu.2.trans (min_le_left _ _)⟩
  have hI_ne : ∀ k : ℕ, (k : ℝ) * r ≤ T → (I k).Nonempty := by
    intro k hkT
    refine nonempty_Icc.mpr (le_min hkT ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hr.le
  have hle_S : ∀ k : ℕ, (k : ℝ) * r ≤ T → ∀ u ∈ I k, W u ≤ S k := by
    intro k hkT u hu
    exact le_csSup (isCompact_Icc.bddAbove_image (hW_cont.mono (hI_sub k hkT))) ⟨u, hu, rfl⟩
  have hS_le_iff : ∀ k : ℕ, (k : ℝ) * r ≤ T → ∀ C : ℝ, (∀ u ∈ I k, W u ≤ C) → S k ≤ C := by
    intro k hkT C hC
    exact csSup_le ((hI_ne k hkT).image W) (forall_mem_image.mpr hC)
  have hS_bound : ∀ k : ℕ, (k : ℝ) * r ≤ T → S k ≤ ρ ^ (k + 1) * M₀ + D / (1 - ρ) := by
    intro k
    induction k with
    | zero =>
      intro hkT
      have hmax_bound : S 0 ≤ ρ * max M₀ (S 0) + D := by
        refine hS_le_iff 0 hkT _ fun t ht ↦ ?_
        have ht_Icc : t ∈ Set.Icc 0 T := by
          exact ⟨by simpa using ht.1, ht.2.trans (min_le_left _ _)⟩
        have hwin : delayWindowSup W r t ≤ max M₀ (S 0) := by
          refine delayWindowSup_le_on_Icc hr.le fun u hu ↦ ?_
          rcases le_or_gt u 0 with hu0 | hu0
          · have ht0 : 0 ≤ t := ht_Icc.1
            exact (hW_init u ⟨by linarith [hu.1], hu0⟩).trans (le_max_left _ _)
          · have huI : u ∈ I 0 := ⟨by simpa using hu0.le, hu.2.trans ht.2⟩
            exact (hle_S 0 hkT u huI).trans (le_max_right _ _)
        exact (hW_ineq t ht_Icc).trans (by linarith [mul_le_mul_of_nonneg_left hwin hρ₀.le])
      have h1mρ : 0 ≤ D / (1 - ρ) := div_nonneg hD (sub_pos.mpr hρ₁).le
      simpa only [zero_add, pow_one] using
        delayContraction_max_bootstrap hρ₀.le hρ₁ hM₀ (by linarith) hmax_bound
    | succ k ih =>
      intro hk1T
      have hk_lt : (k : ℝ) * r < ((k + 1 : ℕ) : ℝ) * r :=
        mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hr
      have hkT : (k : ℝ) * r ≤ T := hk_lt.le.trans hk1T
      have hmin_eq : min T (((k + 1 : ℕ) : ℝ) * r) = ((k + 1 : ℕ) : ℝ) * r :=
        min_eq_right hk1T
      have hSk := ih hkT
      have hmax_bound : S (k + 1) ≤ ρ * max (S k) (S (k + 1)) + D := by
        refine hS_le_iff (k + 1) hk1T _ fun t ht ↦ ?_
        have hk1_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * r :=
          mul_nonneg (Nat.cast_nonneg _) hr.le
        have ht_Icc : t ∈ Set.Icc 0 T := ⟨hk1_nonneg.trans ht.1, ht.2.trans (min_le_left _ _)⟩
        have hwin : delayWindowSup W r t ≤ max (S k) (S (k + 1)) := by
          refine delayWindowSup_le_on_Icc hr.le fun u hu ↦ ?_
          rcases le_or_gt u (((k + 1 : ℕ) : ℝ) * r) with huk | huk
          · have hcast : ((k + 1 : ℕ) : ℝ) * r - r = (k : ℝ) * r := by push_cast; ring
            have huI : u ∈ I k := ⟨by linarith [ht.1, hu.1, hcast], by rwa [hmin_eq]⟩
            exact (hle_S k hkT u huI).trans (le_max_left _ _)
          · have huI : u ∈ I (k + 1) := ⟨huk.le, hu.2.trans ht.2⟩
            exact (hle_S (k + 1) hk1T u huI).trans (le_max_right _ _)
        exact (hW_ineq t ht_Icc).trans (by linarith [mul_le_mul_of_nonneg_left hwin hρ₀.le])
      have hpow_nonneg : 0 ≤ ρ ^ (k + 1) * M₀ := mul_nonneg (pow_nonneg hρ₀.le _) hM₀
      have hstep :=
        delayContraction_max_bootstrap hρ₀.le hρ₁ hpow_nonneg hSk hmax_bound
      simpa only [pow_succ', mul_assoc] using hstep
  let k₀ : ℕ := Nat.floor (t₀ / r)
  have ht₀_div_nonneg : 0 ≤ t₀ / r := div_nonneg ht₀.1 hr.le
  have hk₀_le : (k₀ : ℝ) * r ≤ t₀ := (le_div_iff₀ hr).mp (Nat.floor_le ht₀_div_nonneg)
  have ht₀_lt : t₀ / r < ((k₀ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t₀ / r)
  have ht₀_le_succ : t₀ ≤ ((k₀ + 1 : ℕ) : ℝ) * r := ((div_lt_iff₀ hr).mp ht₀_lt).le
  have hk₀T : (k₀ : ℝ) * r ≤ T := hk₀_le.trans ht₀.2
  have ht₀_mem : t₀ ∈ I k₀ := ⟨hk₀_le, le_min ht₀.2 ht₀_le_succ⟩
  have hVt₀_le_Sk₀ : V t₀ ≤ S k₀ := (le_max_left (V t₀) 0).trans (hle_S k₀ hk₀T t₀ ht₀_mem)
  have hpow_exp : ρ ^ (k₀ + 1) * M₀ ≤ M₀ * Real.exp (Real.log ρ / r * t₀) := by
    have hexp := delayContraction_pow_succ_le_exp hρ₀ hρ₁ ht₀_lt.le
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hexp hM₀
  linarith [hS_bound k₀ hk₀T]

/-- **Finite-horizon continuous-time Mazenc–Malisoff inequality** on `Set.Icc (-r) T` with the
classical disturbance gain `D / (1 - ρ) ^ 2`. -/
theorem delayContraction_Icc
    {V : ℝ → ℝ} {T r ρ D M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Icc (-r) T))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t ∈ Set.Icc 0 T, V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ t ∈ Set.Icc 0 T, V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) ^ 2 := by
  intro t ht
  have hsharp := delayContraction_sharp_Icc hr hρ₀ hρ₁ hD hM₀ hcont hinit hineq t ht
  have hgain := delayContraction_div_le_div_sq hρ₀.le hρ₁ hD
  linarith

/-- **Global continuous-time Mazenc–Malisoff inequality (sharp steady-state gain)**: if `0 < r`,
`0 < ρ < 1`, `0 ≤ D`, `0 ≤ M₀`, `V` is continuous on `Set.Ici (-r)`, `V s ≤ M₀` on `Set.Icc (-r) 0`,
and `V t ≤ ρ * delayWindowSup V r t + D` for all `t ≥ 0`, then
`V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ)` for all `t ≥ 0`. -/
theorem delayContraction_sharp_Ici
    {V : ℝ → ℝ} {r ρ D M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) :=
  fun t ht ↦ delayContraction_sharp_Icc hr hρ₀ hρ₁ hD hM₀
    (hcont.mono Icc_subset_Ici_self) hinit (fun s hs ↦ hineq s hs.1) t (right_mem_Icc.mpr ht)

/-- **Global continuous-time Mazenc–Malisoff delay contraction inequality**: if `0 < r`,
`0 < ρ < 1`, `0 ≤ D`, `0 ≤ M₀`, `V` is continuous on `Set.Ici (-r)`, `V s ≤ M₀` on `Set.Icc (-r) 0`,
and `V t ≤ ρ * delayWindowSup V r t + D` for all `t ≥ 0`, then
`V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) ^ 2` for all `t ≥ 0`. -/
theorem delayContraction_Ici
    {V : ℝ → ℝ} {r ρ D M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) ^ 2 := by
  intro t ht
  have hsharp := delayContraction_sharp_Ici hr hρ₀ hρ₁ hD hM₀ hcont hinit hineq t ht
  have hgain := delayContraction_div_le_div_sq hρ₀.le hρ₁ hD
  linarith

/-- **Combined continuous-time Mazenc–Malisoff inequality for `0 ≤ ρ < 1`**: yields `V t ≤ D` when
`ρ = 0` and `V t ≤ M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) ^ 2` when `0 < ρ < 1`. -/
theorem delayContraction_nonneg_Ici
    {V : ℝ → ℝ} {r ρ D M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ t : ℝ, 0 ≤ t →
      V t ≤ if ρ = 0 then D else M₀ * Real.exp (Real.log ρ / r * t) + D / (1 - ρ) ^ 2 := by
  intro t ht
  rcases hρ₀.eq_or_lt with rfl | hρ_pos
  · simp only [ ↓reduceIte]
    exact delayContraction_zero hineq t ht
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne']
    exact delayContraction_Ici hr hρ_pos hρ₁ hD hM₀ hcont hinit hineq t ht

/-- **Shifted initial-time continuous Mazenc–Malisoff inequality** on `Set.Ici (t₀ - r)`. -/
theorem delayContraction_Ici_shift
    {V : ℝ → ℝ} {t₀ r ρ D M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Ici (t₀ - r)))
    (hinit : ∀ s ∈ Set.Icc (t₀ - r) t₀, V s ≤ M₀)
    (hineq : ∀ t : ℝ, t₀ ≤ t → V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ t : ℝ, t₀ ≤ t →
      V t ≤ M₀ * Real.exp (Real.log ρ / r * (t - t₀)) + D / (1 - ρ) ^ 2 := by
  intro t ht
  let V₀ : ℝ → ℝ := fun u ↦ V (t₀ + u)
  have hcont₀ : ContinuousOn V₀ (Set.Ici (-r)) := by
    refine hcont.comp ((continuous_const.add continuous_id).continuousOn) fun u hu ↦ ?_
    simp only [Set.mem_Ici] at hu ⊢; linarith
  have hinit₀ : ∀ s ∈ Set.Icc (-r) 0, V₀ s ≤ M₀ :=
    fun s hs ↦ hinit (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hineq₀ : ∀ u : ℝ, 0 ≤ u → V₀ u ≤ ρ * delayWindowSup V₀ r u + D := by
    intro u hu
    rw [delayWindowSup_shift]
    exact hineq (t₀ + u) (by linarith)
  have hbound := delayContraction_Ici hr hρ₀ hρ₁ hD hM₀ hcont₀ hinit₀ hineq₀ (t - t₀)
    (sub_nonneg.mpr ht)
  simpa only [V₀, add_sub_cancel] using hbound

/-- **Unperturbed continuous-time delay contraction (`D = 0`)**: yields pure exponential decay
`V t ≤ M₀ * Real.exp (Real.log ρ / r * t)` for all `t ≥ 0`. -/
theorem delayContraction_unperturbed_Ici
    {V : ℝ → ℝ} {r ρ M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ ρ * delayWindowSup V r t) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ M₀ * Real.exp (Real.log ρ / r * t) := by
  intro t ht
  have h := delayContraction_sharp_Ici hr hρ₀ hρ₁ le_rfl hM₀ hcont hinit
    (fun s hs ↦ by simpa only [add_zero] using hineq s hs) t ht
  simpa only [zero_div, add_zero] using h

/-- **Asymptotic ultimate boundedness in continuous time**: for every `ε > 0`, `V t` eventually
enters `(-∞, D / (1 - ρ) + ε]` (and hence `(-∞, D / (1 - ρ) ^ 2 + ε]`) as `t → +∞`. -/
theorem delayContraction_eventually_le
    {V : ℝ → ℝ} {r ρ D M₀ ε : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hε : 0 < ε)
    (hcont : ContinuousOn V (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ ρ * delayWindowSup V r t + D) :
    ∀ᶠ t : ℝ in atTop, V t ≤ D / (1 - ρ) + ε := by
  have htend := tendsto_mul_exp_log_div_atTop hr hρ₀ hρ₁ M₀
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hε)] with t ht hlt
  have hsharp := delayContraction_sharp_Ici hr hρ₀ hρ₁ hD hM₀ hcont hinit hineq t ht
  linarith

/-- **Asymptotic convergence to zero in unperturbed continuous delay contraction**: if `0 ≤ V t`
for `t ≥ 0` and `V t ≤ ρ * delayWindowSup V r t` with `0 < r`, `0 < ρ < 1`, then `V t → 0` as
`t → +∞`. -/
theorem delayContraction_tendsto_zero
    {V : ℝ → ℝ} {r ρ M₀ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn V (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, V s ≤ M₀)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ V t)
    (hineq : ∀ t : ℝ, 0 ≤ t → V t ≤ ρ * delayWindowSup V r t) :
    Tendsto V atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_log_div_atTop hr hρ₀ hρ₁ M₀) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hnonneg t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      using delayContraction_unperturbed_Ici hr hρ₀ hρ₁ hM₀ hcont hinit hineq t ht

end ContinuousDelayContraction

/-! ### Part 4: Discrete-Time Mazenc–Malisoff Delay Contraction Inequality -/

section DiscreteDelayContraction

/-- **Zero-contraction discrete-time bound (`ρ = 0`)**: if
`V (k : ℤ) ≤ 0 * discreteWindowSup V r (k : ℤ) + D` for all `k : ℕ`, then `V (k : ℤ) ≤ D` for all
`k : ℕ`. -/
theorem discreteDelayContraction_zero {V : ℤ → ℝ} {r : ℕ} {D : ℝ}
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ 0 * discreteWindowSup V r (k : ℤ) + D) :
    ∀ k : ℕ, V (k : ℤ) ≤ D := by
  intro k
  simpa using hineq k

/-- **Finite-horizon discrete-time Mazenc–Malisoff inequality (sharp steady-state gain)**: if
`1 ≤ r`, `0 < ρ < 1`, `0 ≤ D`, `0 ≤ M₀`, `V j ≤ M₀` for `j ∈ Finset.Icc (-(r : ℤ)) 0`, and
`V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D` for all `k ≤ N`, then
`V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ)` for all `k ≤ N`. -/
theorem discreteDelayContraction_sharp_Icc
    {V : ℤ → ℝ} {r N : ℕ} {ρ D M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, k ≤ N → V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D) :
    ∀ k : ℕ, k ≤ N →
      V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) := by
  intro k₀ hk₀N
  let W : ℤ → ℝ := fun j ↦ max (V j) 0
  have hW_nonneg : ∀ j, 0 ≤ W j := fun j ↦ le_max_right (V j) 0
  have hW_init : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, W j ≤ M₀ := fun j hj ↦ max_le (hinit j hj) hM₀
  have hW_ineq : ∀ k : ℕ, k ≤ N → W (k : ℤ) ≤ ρ * discreteWindowSup W r (k : ℤ) + D := by
    intro k hkN
    have hmono : discreteWindowSup V r (k : ℤ) ≤ discreteWindowSup W r (k : ℤ) :=
      discreteWindowSup_mono fun j _ ↦ le_max_left _ _
    have hVk : V (k : ℤ) ≤ ρ * discreteWindowSup W r (k : ℤ) + D :=
      (hineq k hkN).trans (by linarith [mul_le_mul_of_nonneg_left hmono hρ₀.le])
    have h0_sup : 0 ≤ discreteWindowSup W r (k : ℤ) :=
      (hW_nonneg (k : ℤ)).trans (self_le_discreteWindowSup W r (k : ℤ))
    exact max_le hVk (by positivity)
  let J : ℕ → Finset ℤ := fun m ↦
    Finset.Icc ((m * r : ℕ) : ℤ) ((min N ((m + 1) * r) : ℕ) : ℤ)
  have hJ_ne : ∀ m : ℕ, m * r ≤ N → (J m).Nonempty := by
    intro m hmN
    have hle : m * r ≤ min N ((m + 1) * r) :=
      le_min hmN (Nat.mul_le_mul_right r (Nat.le_succ m))
    exact ⟨((m * r : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hle⟩⟩
  have hB_bound : ∀ m : ℕ, (hm : m * r ≤ N) →
      Finset.sup' (J m) (hJ_ne m hm) W ≤ ρ ^ (m + 1) * M₀ + D / (1 - ρ) := by
    intro m
    induction m with
    | zero =>
      intro hmN
      set B₀ : ℝ := Finset.sup' (J 0) (hJ_ne 0 hmN) W
      have hmax_bound : B₀ ≤ ρ * max M₀ B₀ + D := by
        refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        have hi_nonneg : 0 ≤ i := by simpa using hi'.1
        let n : ℕ := i.toNat
        have hn_eq : (n : ℤ) = i := Int.toNat_of_nonneg hi_nonneg
        have hn_le_min : n ≤ min N r := by
          have : (n : ℤ) ≤ ((min N r : ℕ) : ℤ) := by simpa [hn_eq] using hi'.2
          exact_mod_cast this
        have hn_le_N : n ≤ N := hn_le_min.trans (Nat.min_le_left N r)
        have hn_le_r : n ≤ r := hn_le_min.trans (Nat.min_le_right N r)
        have hwin : discreteWindowSup W r (n : ℤ) ≤ max M₀ B₀ := by
          refine discreteWindowSup_le fun j hj ↦ ?_
          have hj' := Finset.mem_Icc.mp hj
          rcases le_or_gt j 0 with hj0 | hj0
          · have hmem : j ∈ Finset.Icc (-(r : ℤ)) 0 := Finset.mem_Icc.mpr ⟨by omega, hj0⟩
            exact (hW_init j hmem).trans (le_max_left _ _)
          · have hmem : j ∈ J 0 := by
              simp only [J, zero_mul, Nat.cast_zero, zero_add, one_mul, Finset.mem_Icc]
              exact ⟨by omega, by omega⟩
            exact (Finset.le_sup' W hmem).trans (le_max_right _ _)
        rw [← hn_eq]
        exact (hW_ineq n hn_le_N).trans (by linarith [mul_le_mul_of_nonneg_left hwin hρ₀.le])
      have h1mρ : 0 ≤ D / (1 - ρ) := div_nonneg hD (sub_pos.mpr hρ₁).le
      simpa only [zero_add, pow_one] using
        delayContraction_max_bootstrap hρ₀.le hρ₁ hM₀ (by linarith) hmax_bound
    | succ m ih =>
      intro hm1N
      have hm_lt : m * r < (m + 1) * r := by
        rw [add_one_mul]; omega
      have hmN : m * r ≤ N := hm_lt.le.trans hm1N
      have hmin_eq : min N ((m + 1) * r) = (m + 1) * r := min_eq_right hm1N
      set Bm : ℝ := Finset.sup' (J m) (hJ_ne m hmN) W
      set Bm1 : ℝ := Finset.sup' (J (m + 1)) (hJ_ne (m + 1) hm1N) W
      have hBm : Bm ≤ ρ ^ (m + 1) * M₀ + D / (1 - ρ) := ih hmN
      have hmax_bound : Bm1 ≤ ρ * max Bm Bm1 + D := by
        refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        have hi_nonneg : 0 ≤ i := le_trans (Nat.cast_nonneg _) hi'.1
        let n : ℕ := i.toNat
        have hn_eq : (n : ℤ) = i := Int.toNat_of_nonneg hi_nonneg
        have hn_ge : (m + 1) * r ≤ n := by
          have : (((m + 1) * r : ℕ) : ℤ) ≤ (n : ℤ) := by simpa only [hn_eq] using hi'.1
          exact_mod_cast this
        have hn_le_min : n ≤ min N ((m + 2) * r) := by
          have : (n : ℤ) ≤ ((min N ((m + 2) * r) : ℕ) : ℤ) := by simpa only [hn_eq] using hi'.2
          exact_mod_cast this
        have hn_le_N : n ≤ N := hn_le_min.trans (Nat.min_le_left _ _)
        have hstep_r : (m + 1) * r = m * r + r := add_one_mul m r
        have hwin : discreteWindowSup W r (n : ℤ) ≤ max Bm Bm1 := by
          refine discreteWindowSup_le fun j hj ↦ ?_
          have hj' := Finset.mem_Icc.mp hj
          rcases le_or_gt j (((m + 1) * r : ℕ) : ℤ) with hjm | hjm
          · have hmem : j ∈ J m := by
              simp only [J, hmin_eq, Finset.mem_Icc]
              exact ⟨by omega, hjm⟩
            exact (Finset.le_sup' W hmem).trans (le_max_left _ _)
          · have hmem : j ∈ J (m + 1) := by
              simp only [J, Finset.mem_Icc]
              exact ⟨by omega, hj'.2.trans (by exact_mod_cast hn_le_min)⟩
            exact (Finset.le_sup' W hmem).trans (le_max_right _ _)
        rw [← hn_eq]
        exact (hW_ineq n hn_le_N).trans (by linarith [mul_le_mul_of_nonneg_left hwin hρ₀.le])
      have hpow_nonneg : 0 ≤ ρ ^ (m + 1) * M₀ := mul_nonneg (pow_nonneg hρ₀.le _) hM₀
      have hstep :=
        delayContraction_max_bootstrap hρ₀.le hρ₁ hpow_nonneg hBm hmax_bound
      simpa only [pow_succ', mul_assoc] using hstep
  let m₀ : ℕ := k₀ / r
  have hr_pos : 0 < r := by omega
  have hdiv_mod : m₀ * r + k₀ % r = k₀ := by
    simpa only [mul_comm] using Nat.div_add_mod k₀ r
  have hmod_lt : k₀ % r < r := Nat.mod_lt k₀ hr_pos
  have hm₀_le : m₀ * r ≤ k₀ := by omega
  have hk₀_lt_succ : k₀ < (m₀ + 1) * r := by rw [add_one_mul]; omega
  have hm₀N : m₀ * r ≤ N := hm₀_le.trans hk₀N
  have hk₀_mem : (k₀ : ℤ) ∈ J m₀ := by
    simp only [J, Finset.mem_Icc]
    exact ⟨by exact_mod_cast hm₀_le, by exact_mod_cast le_min hk₀N hk₀_lt_succ.le⟩
  have hVk₀_le : V (k₀ : ℤ) ≤ Finset.sup' (J m₀) (hJ_ne m₀ hm₀N) W :=
    (le_max_left (V (k₀ : ℤ)) 0).trans (Finset.le_sup' W hk₀_mem)
  have hr_real_pos : 0 < (r : ℝ) := by exact_mod_cast hr_pos
  have hk₀_div_le : (k₀ : ℝ) / (r : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hr_real_pos]
    exact_mod_cast hk₀_lt_succ.le
  have hpow_exp :
      ρ ^ (m₀ + 1) * M₀ ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k₀ : ℝ)) := by
    have hexp := delayContraction_pow_succ_le_exp hρ₀ hρ₁ hk₀_div_le
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hexp hM₀
  linarith [hB_bound m₀ hm₀N]

/-- **Finite-horizon discrete-time Mazenc–Malisoff inequality** on `{0, …, N}` with the classical
disturbance gain `D / (1 - ρ) ^ 2`. -/
theorem discreteDelayContraction_Icc
    {V : ℤ → ℝ} {r N : ℕ} {ρ D M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, k ≤ N → V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D) :
    ∀ k : ℕ, k ≤ N →
      V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) ^ 2 := by
  intro k hkN
  have hsharp := discreteDelayContraction_sharp_Icc hr hρ₀ hρ₁ hD hM₀ hinit hineq k hkN
  have hgain := delayContraction_div_le_div_sq hρ₀.le hρ₁ hD
  linarith

/-- **Global discrete-time Mazenc–Malisoff inequality (sharp steady-state gain)**: if `1 ≤ r`,
`0 < ρ < 1`, `0 ≤ D`, `0 ≤ M₀`, `V j ≤ M₀` on `Finset.Icc (-(r : ℤ)) 0`, and
`V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D` for all `k : ℕ`, then
`V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ)` for all `k : ℕ`. -/
theorem discreteDelayContraction_sharp
    {V : ℤ → ℝ} {r : ℕ} {ρ D M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D) :
    ∀ k : ℕ, V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) :=
  fun k ↦ discreteDelayContraction_sharp_Icc hr hρ₀ hρ₁ hD hM₀ hinit (fun j _ ↦ hineq j) k le_rfl

/-- **Global discrete-time Mazenc–Malisoff delay contraction inequality**: if `1 ≤ r`,
`0 < ρ < 1`, `0 ≤ D`, `0 ≤ M₀`, `V j ≤ M₀` on `Finset.Icc (-(r : ℤ)) 0`, and
`V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D` for all `k : ℕ`, then
`V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) ^ 2` for all `k : ℕ`. -/
theorem discreteDelayContraction
    {V : ℤ → ℝ} {r : ℕ} {ρ D M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D) :
    ∀ k : ℕ, V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) ^ 2 := by
  intro k
  have hsharp := discreteDelayContraction_sharp hr hρ₀ hρ₁ hD hM₀ hinit hineq k
  have hgain := delayContraction_div_le_div_sq hρ₀.le hρ₁ hD
  linarith

/-- **Combined discrete-time Mazenc–Malisoff inequality for `0 ≤ ρ < 1`**: yields `V (k : ℤ) ≤ D`
when `ρ = 0` and `V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) ^ 2`
when `0 < ρ < 1`. -/
theorem discreteDelayContraction_nonneg
    {V : ℤ → ℝ} {r : ℕ} {ρ D M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D) :
    ∀ k : ℕ,
      V (k : ℤ) ≤
        if ρ = 0 then D
        else M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) + D / (1 - ρ) ^ 2 := by
  intro k
  rcases hρ₀.eq_or_lt with rfl | hρ_pos
  · simp only [↓reduceIte]
    exact discreteDelayContraction_zero hineq k
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne']
    exact discreteDelayContraction hr hρ_pos hρ₁ hD hM₀ hinit hineq k

/-- **Shifted initial-step discrete Mazenc–Malisoff inequality** starting at `k₀ : ℤ`. -/
theorem discreteDelayContraction_shift
    {V : ℤ → ℝ} {r : ℕ} {k₀ : ℤ} {ρ D M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (k₀ - (r : ℤ)) k₀, V j ≤ M₀)
    (hineq : ∀ k : ℤ, k₀ ≤ k → V k ≤ ρ * discreteWindowSup V r k + D) :
    ∀ k : ℤ, k₀ ≤ k →
      V k ≤
        M₀ * Real.exp (Real.log ρ / (r : ℝ) * ((k - k₀ : ℤ) : ℝ)) + D / (1 - ρ) ^ 2 := by
  intro k hk
  let V₀ : ℤ → ℝ := fun j ↦ V (k₀ + j)
  have hinit₀ : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V₀ j ≤ M₀ := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact hinit (k₀ + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hineq₀ : ∀ n : ℕ, V₀ (n : ℤ) ≤ ρ * discreteWindowSup V₀ r (n : ℤ) + D := by
    intro n
    rw [discreteWindowSup_comp_add_left]
    exact hineq (k₀ + (n : ℤ)) (by omega)
  let n₀ : ℕ := (k - k₀).toNat
  have hn₀ : (n₀ : ℤ) = k - k₀ := Int.toNat_of_nonneg (by omega)
  have hbound := discreteDelayContraction hr hρ₀ hρ₁ hD hM₀ hinit₀ hineq₀ n₀
  have hk_eq : k₀ + (n₀ : ℤ) = k := by omega
  have hcast : (n₀ : ℝ) = ((k - k₀ : ℤ) : ℝ) := by exact_mod_cast hn₀
  simpa only [V₀, hk_eq, hcast] using hbound

/-- **Unperturbed discrete-time delay contraction (`D = 0`)**: yields pure exponential decay
`V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ))` for all `k : ℕ`. -/
theorem discreteDelayContraction_unperturbed
    {V : ℤ → ℝ} {r : ℕ} {ρ M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ)) :
    ∀ k : ℕ, V (k : ℤ) ≤ M₀ * Real.exp (Real.log ρ / (r : ℝ) * (k : ℝ)) := by
  intro k
  have h := discreteDelayContraction_sharp hr hρ₀ hρ₁ le_rfl hM₀ hinit
    (fun j ↦ by simpa only [add_zero] using hineq j) k
  simpa only [zero_div, add_zero] using h

/-- **Asymptotic ultimate boundedness in discrete time**: for every `ε > 0`, `V (k : ℤ)` eventually
satisfies `V (k : ℤ) ≤ D / (1 - ρ) + ε` as `k → ∞`. -/
theorem discreteDelayContraction_eventually_le
    {V : ℤ → ℝ} {r : ℕ} {ρ D M₀ ε : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hε : 0 < ε)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ) + D) :
    ∀ᶠ k : ℕ in atTop, V (k : ℤ) ≤ D / (1 - ρ) + ε := by
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have htend := (tendsto_mul_exp_log_div_atTop hr_pos hρ₀ hρ₁ M₀).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with k hlt
  have hsharp := discreteDelayContraction_sharp hr hρ₀ hρ₁ hD hM₀ hinit hineq k
  dsimp only [Function.comp_def] at hlt
  linarith

/-- **Asymptotic convergence to zero in unperturbed discrete delay contraction**: if
`0 ≤ V (k : ℤ)` for all `k : ℕ` and `V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ)` with `1 ≤ r`
and `0 < ρ < 1`, then `V (k : ℤ) → 0` as `k → ∞`. -/
theorem discreteDelayContraction_tendsto_zero
    {V : ℤ → ℝ} {r : ℕ} {ρ M₀ : ℝ}
    (hr : 1 ≤ r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ j ∈ Finset.Icc (-(r : ℤ)) 0, V j ≤ M₀)
    (hnonneg : ∀ k : ℕ, 0 ≤ V (k : ℤ))
    (hineq : ∀ k : ℕ, V (k : ℤ) ≤ ρ * discreteWindowSup V r (k : ℤ)) :
    Tendsto (fun k : ℕ ↦ V (k : ℤ)) atTop (𝓝 0) := by
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_mul_exp_log_div_atTop hr_pos hρ₀ hρ₁ M₀).comp tendsto_natCast_atTop_atTop)
    hnonneg fun k ↦ ?_
  exact discreteDelayContraction_unperturbed hr hρ₀ hρ₁ hM₀ hinit hineq k

end DiscreteDelayContraction

/-! ### Part 5: Active Positive Witnesses and Hypothesis Sharpness Counterexamples -/

section Witnesses

/-- **Continuous-time active equality witness**: for `r = 1`, `ρ = 1 / 2`, `D = 1`, `M₀ = 4`, and
`V(t) = exp(-log 2 * t) + 2`, all hypotheses of `PaperLib.ODE.delayContraction_Ici` hold with exact
equality `V t = (1 / 2) * delayWindowSup V 1 t + 1` for every `t : ℝ`, and `V` obeys the global
exponential contraction bound on `[0, ∞)`. -/
private theorem delayContraction_positive_witness :
    let V : ℝ → ℝ := fun t ↦ Real.exp (-Real.log 2 * t) + 2
    ContinuousOn V (Set.Ici (-1)) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 0, V s ≤ 4) ∧
      (∀ t : ℝ, delayWindowSup V 1 t = 2 * Real.exp (-Real.log 2 * t) + 2) ∧
      (∀ t : ℝ, V t = (1 / 2) * delayWindowSup V 1 t + 1) ∧
      (∀ t : ℝ, 0 ≤ t → V t ≤ 4 * Real.exp (Real.log (1 / 2) / 1 * t) + 1 / (1 - 1 / 2) ^ 2) := by
  intro V
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont_all : Continuous V :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  have hinit : ∀ s ∈ Set.Icc (-1 : ℝ) 0, V s ≤ 4 := by
    intro s hs
    have hexp_le : Real.exp (-Real.log 2 * s) ≤ 2 := by
      conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
    dsimp [V]; linarith
  have hsup : ∀ t : ℝ, delayWindowSup V 1 t = 2 * Real.exp (-Real.log 2 * t) + 2 := by
    intro t
    have hvt_m1 : V (t + -1) = 2 * Real.exp (-Real.log 2 * t) + 2 := by
      dsimp [V]
      have hsplit : -Real.log 2 * (t + -1) = Real.log 2 + -Real.log 2 * t := by ring
      rw [hsplit, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply le_antisymm
    · refine delayWindowSup_le zero_le_one fun s hs ↦ ?_
      have hexp : Real.exp (-Real.log 2 * (t + s)) ≤ Real.exp (-Real.log 2 * (t + -1)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1])
      have hle : V (t + s) ≤ V (t + -1) := by dsimp [V]; linarith
      exact hle.trans_eq hvt_m1
    · have hle := le_delayWindowSup (v := V) (r := 1) (t := t) hcont_all.continuousOn
        (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0))
      exact hvt_m1.symm.trans_le hle
  have heq : ∀ t : ℝ, V t = (1 / 2) * delayWindowSup V 1 t + 1 := by
    intro t; rw [hsup t]; dsimp [V]; ring
  refine ⟨hcont_all.continuousOn, hinit, hsup, heq, ?_⟩
  exact delayContraction_Ici zero_lt_one (by norm_num) (by norm_num) zero_le_one (by norm_num)
    hcont_all.continuousOn hinit (fun t _ ↦ (heq t).le)

/-- **Discrete-time active equality witness**: for `r = 1`, `ρ = 1 / 2`, `D = 1`, `M₀ = 4`, and
`V(j) = (1 / 2) ^ j + 2`, all hypotheses of `PaperLib.ODE.discreteDelayContraction` hold with exact
equality `V k = (1 / 2) * discreteWindowSup V 1 k + 1` for every `k : ℤ`, and `V` obeys the
discrete exponential contraction bound on `ℕ`. -/
private theorem discreteDelayContraction_positive_witness :
    let V : ℤ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j + 2
    (∀ j ∈ Finset.Icc (-1 : ℤ) 0, V j ≤ 4) ∧
      (∀ k : ℤ, discreteWindowSup V 1 k = 2 * (1 / 2 : ℝ) ^ k + 2) ∧
      (∀ k : ℤ, V k = (1 / 2) * discreteWindowSup V 1 k + 1) ∧
      (∀ k : ℕ,
        V (k : ℤ) ≤
          4 * Real.exp (Real.log (1 / 2) / (1 : ℝ) * (k : ℝ)) + 1 / (1 - 1 / 2) ^ 2) := by
  intro V
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hinit : ∀ j ∈ Finset.Icc (-1 : ℤ) 0, V j ≤ 4 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hcases : j = -1 ∨ j = 0 := by omega
    rcases hcases with rfl | rfl <;> norm_num [V]
  have hsup : ∀ k : ℤ, discreteWindowSup V 1 k = 2 * (1 / 2 : ℝ) ^ k + 2 := by
    intro k
    have hstep : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by
      have hk : k = k - 1 + 1 := by ring
      conv_lhs => rw [hk]
      rw [zpow_add₀ hne (k - 1) 1, zpow_one]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (k - 1) := zpow_nonneg (by norm_num) (k - 1)
    have hvk_m1 : V (k - 1) = 2 * (1 / 2 : ℝ) ^ k + 2 := by
      dsimp [V]; rw [hstep]; ring
    apply le_antisymm
    · refine discreteWindowSup_le fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      have hcases : j = k - 1 ∨ j = k := by omega
      rcases hcases with rfl | rfl
      · exact hvk_m1.le
      · dsimp [V]; linarith
    · have hmem : k - 1 ∈ Finset.Icc (k - ((1 : ℕ) : ℤ)) k :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact hvk_m1.symm.trans_le (le_discreteWindowSup hmem)
  have heq : ∀ k : ℤ, V k = (1 / 2) * discreteWindowSup V 1 k + 1 := by
    intro k; rw [hsup k]; dsimp [V]; ring
  refine ⟨hinit, hsup, heq, ?_⟩
  simpa only [Nat.cast_one] using
    discreteDelayContraction (r := 1) le_rfl (by norm_num) (by norm_num) zero_le_one (by norm_num)
      hinit (fun k ↦ (heq (k : ℤ)).le)

/-- **Optimality of the steady-state offset `D / (1 - ρ)`**: for any `0 < r`, `0 < ρ < 1`, and
`0 ≤ D`, the constant trajectory `V(t) = D / (1 - ρ)` with `M₀ = D / (1 - ρ)` satisfies exact
equality `V t = ρ * delayWindowSup V r t + D`, and no asymptotic offset `C < D / (1 - ρ)` can hold
on `[0, ∞)`. -/
private theorem delayContraction_steady_state_tight_witness {r ρ D : ℝ}
    (hr : 0 < r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hD : 0 ≤ D) :
    let c : ℝ := D / (1 - ρ)
    let V : ℝ → ℝ := fun _ ↦ c
    0 ≤ c ∧ ContinuousOn V (Set.Ici (-r)) ∧
      (∀ s ∈ Set.Icc (-r) 0, V s ≤ c) ∧
      (∀ t : ℝ, V t = ρ * delayWindowSup V r t + D) ∧
      (∀ C : ℝ, C < c → ¬ ∀ t : ℝ, 0 ≤ t → V t ≤ c * Real.exp (Real.log ρ / r * t) + C) := by
  intro c V
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hc_nonneg : 0 ≤ c := div_nonneg hD h1mρ.le
  refine ⟨hc_nonneg, continuousOn_const, fun _ _ ↦ le_rfl, fun t ↦ ?_, fun C hC hbound ↦ ?_⟩
  · rw [delayWindowSup_const c hr.le t]
    dsimp [V, c]; field_simp [h1mρ.ne']; ring
  · have hε : 0 < c - C := sub_pos.mpr hC
    have htend := tendsto_mul_exp_log_div_atTop hr hρ₀ hρ₁ c
    obtain ⟨t, ht0, hlt⟩ :=
      (eventually_ge_atTop (0 : ℝ)).and (htend.eventually (gt_mem_nhds hε)) |>.exists
    have hbt := hbound t ht0
    dsimp [V] at hbt; linarith

/-- **Continuous-time sharpness counterexample at `ρ = 1`**: with `r = 1`, `ρ = 1`, `D = 1`, and
`M₀ = 1`, the unbounded linear trajectory `V(t) = 1 + t` satisfies all standing continuity, initial,
and delay inequality hypotheses `V t ≤ 1 * delayWindowSup V 1 t + 1` on `[0, ∞)`, yet diverges to
`+∞` and violates every exponential-plus-constant bound `K * exp(-γ * t) + B` (`0 ≤ γ`). -/
theorem delayContraction_critical_counterexample :
    let V : ℝ → ℝ := fun t ↦ 1 + t
    ContinuousOn V (Set.Ici (-1)) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 0, V s ≤ 1) ∧
      (∀ t : ℝ, 0 ≤ t → V t ≤ 1 * delayWindowSup V 1 t + 1) ∧
      Tendsto V atTop atTop ∧
      (∀ K B γ : ℝ, 0 ≤ γ → ¬ ∀ t : ℝ, 0 ≤ t → V t ≤ K * Real.exp (-γ * t) + B) := by
  intro V
  have hcont : Continuous V := continuous_const.add continuous_id
  refine ⟨hcont.continuousOn, fun s hs ↦ by dsimp [V]; linarith [hs.2], fun t _ ↦ ?_,
    tendsto_atTop_add_const_left atTop 1 tendsto_id, fun K B γ hγ hbound ↦ ?_⟩
  · have hself := self_le_delayWindowSup (v := V) (r := 1) (t := t) zero_le_one
      hcont.continuousOn
    linarith
  · let t : ℝ := max 0 (max K 0 + B)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hexp_le : Real.exp (-γ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hK_le : K * Real.exp (-γ * t) ≤ max K 0 := by
      have h1 : K ≤ max K 0 := le_max_left K 0
      have h2 : K * Real.exp (-γ * t) ≤ max K 0 * Real.exp (-γ * t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have h3 : max K 0 * Real.exp (-γ * t) ≤ max K 0 * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (le_max_right K 0)
      linarith
    have hbt := hbound t ht0
    have ht_ge : max K 0 + B ≤ t := le_max_right _ _
    dsimp [V] at hbt; linarith

/-- **Discrete-time sharpness counterexample at `ρ = 1`**: with `r = 1`, `ρ = 1`, `D = 1`, and
`M₀ = 1`, the unbounded linear sequence `V(j) = 1 + j` satisfies `V j ≤ 1` on `Finset.Icc (-1) 0`
and `V (k : ℤ) ≤ 1 * discreteWindowSup V 1 (k : ℤ) + 1` for all `k : ℕ`, yet violates every
exponential-plus-constant bound `K * exp(-γ * k) + B` (`0 ≤ γ`). -/
theorem discreteDelayContraction_critical_counterexample :
    let V : ℤ → ℝ := fun j ↦ 1 + (j : ℝ)
    (∀ j ∈ Finset.Icc (-1 : ℤ) 0, V j ≤ 1) ∧
      (∀ k : ℕ, V (k : ℤ) ≤ 1 * discreteWindowSup V 1 (k : ℤ) + 1) ∧
      (∀ K B γ : ℝ, 0 ≤ γ → ¬ ∀ k : ℕ, V (k : ℤ) ≤ K * Real.exp (-γ * (k : ℝ)) + B) := by
  intro V
  refine ⟨fun j hj ↦ ?_, fun k ↦ ?_, fun K B γ hγ hbound ↦ ?_⟩
  · have hj' := Finset.mem_Icc.mp hj
    have hj0 : (j : ℝ) ≤ 0 := by exact_mod_cast hj'.2
    dsimp [V]; linarith
  · linarith [self_le_discreteWindowSup V 1 (k : ℤ)]
  · let M : ℝ := max 0 (max K 0 + B)
    let k : ℕ := Nat.ceil M
    have hk_ge_M : M ≤ (k : ℝ) := Nat.le_ceil M
    have hexp_le : Real.exp (-γ * (k : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k))
    have hK_le : K * Real.exp (-γ * (k : ℝ)) ≤ max K 0 := by
      have h2 : K * Real.exp (-γ * (k : ℝ)) ≤ max K 0 * Real.exp (-γ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos _).le
      have h3 : max K 0 * Real.exp (-γ * (k : ℝ)) ≤ max K 0 * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (le_max_right K 0)
      linarith
    have hbk := hbound k
    have hM_ge : max K 0 + B ≤ M := le_max_right _ _
    have hk_cast : ((k : ℤ) : ℝ) = (k : ℝ) := Int.cast_natCast k
    dsimp [V] at hbk; rw [hk_cast] at hbk; linarith

/-- **Sharpness witness for the initial-bound nonnegativity guard `0 ≤ M₀`**: for `r = 1`,
`ρ = 1 / 2`, `D = 0`, and `M₀ = -1 < 0`, the negative trajectory `V(t) = -exp(-t)` is continuous on
`Set.Ici (-1)`, satisfies `V s ≤ -1` on `[-1, 0]` and `V t ≤ (1 / 2) * delayWindowSup V 1 t + 0`
for all `t : ℝ`, yet violates `V 1 ≤ (-1) * exp(log (1 / 2) / 1 * 1) + 0 / (1 - 1 / 2) ^ 2`. -/
theorem delayContraction_neg_init_counterexample :
    let V : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    ContinuousOn V (Set.Ici (-1)) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 0, V s ≤ -1) ∧
      (∀ t : ℝ, V t ≤ (1 / 2) * delayWindowSup V 1 t + 0) ∧
      (-1 : ℝ) * Real.exp (Real.log (1 / 2) / 1 * 1) + 0 / (1 - 1 / 2) ^ 2 < V 1 := by
  intro V
  have hcont : Continuous V := (Real.continuous_exp.comp continuous_neg).neg
  have hsup : ∀ t : ℝ, delayWindowSup V 1 t = V t := fun t ↦ le_antisymm
    (delayWindowSup_le zero_le_one fun s hs ↦ by
      dsimp [V]; linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : -t ≤ -(t + s))])
    (self_le_delayWindowSup zero_le_one hcont.continuousOn)
  refine ⟨hcont.continuousOn, fun s hs ↦ ?_, fun t ↦ ?_, ?_⟩
  · dsimp [V]; linarith [Real.one_le_exp (by linarith [hs.2] : 0 ≤ -s)]
  · rw [hsup t, add_zero]
    dsimp [V]; linarith [Real.exp_pos (-t)]
  · have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp_one_gt : (2 : ℝ) < Real.exp 1 := by
      have hsplit : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [hsplit]; nlinarith
    have hexp_neg_one_lt : Real.exp (-1) < 1 / 2 := by
      have hprod := mul_lt_mul_of_pos_right hexp_one_gt (Real.exp_pos (-1))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
      linarith
    have hrhs :
        (-1 : ℝ) * Real.exp (Real.log (1 / 2) / 1 * 1) + 0 / (1 - 1 / 2) ^ 2 = -1 / 2 := by
      rw [div_one, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    rw [hrhs]; dsimp [V]; linarith

end Witnesses

end PaperLib.ODE
