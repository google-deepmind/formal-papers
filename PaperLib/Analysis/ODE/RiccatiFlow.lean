module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete-to-Continuous Riccati ODEs and Second-Order Euler Approximation

This module develops a second-order Taylor error bound for general one-step ODE discretizations
and applies it to the discrete Riccati curvature recursion
$\Psi_\tau(c) = \frac{c + \frac{\tau}{2}\mu}{1 + \tau(c + \frac{\tau}{2}\mu)}$ and its
continuous-time Riccati differential equation limits across negative, positive, and balanced
regimes.

## Main declarations

- **General one-step ODE convergence**:
  - `ODE.second_deriv_mvt_bound`: second-order mean-value remainder estimate
    $|f(x + \tau) - f(x) - \tau f'(x)| \le M\tau^2$.
  - `ODE.discrete_ode_approx`: $O(1/N)$ convergence and positivity preservation for non-expansive
    one-step discretizations of twice-differentiable scalar ODEs.
- **Discrete Riccati recursion**:
  - `ODE.riccatiWStep`, `ODE.riccatiWIter`: single-step Riccati update and $N$-step iteration,
    with non-expansiveness (`ODE.riccatiWStep_nonexpansive`).
- **Continuous Riccati solutions and convergence**:
  - `ODE.riccatiWTanHorizon`, `ODE.riccatiWTanSol`, `ODE.hasDerivAt_riccatiWTanSol`,
    `ODE.eventually_riccatiWIter_tan_pos`, `ODE.tendsto_riccatiWIter_tan`: tangent solution,
    finite blowup horizon, Riccati ODE, and $O(1/N)$ discrete-to-continuous convergence for
    $\mu = -2b^2 < 0$.
  - `ODE.riccatiWHypSol`, `ODE.hasDerivAt_riccatiWHypSol`,
    `ODE.eventually_riccatiWIter_hyp_pos`, `ODE.tendsto_riccatiWIter_hyp`: global hyperbolic
    solution, Riccati ODE, and $O(1/N)$ discrete-to-continuous convergence for $\mu = 2b^2 > 0$.
  - `ODE.riccatiWZeroSol`, `ODE.hasDerivAt_riccatiWZeroSol`,
    `ODE.eventually_riccatiWIter_zero_pos`, `ODE.tendsto_riccatiWIter_zero`: global rational
    solution and $O(1/N)$ convergence in the balanced regime $\mu = 0$.

## References

* Francesca Romana Crucinio, Sahani Pathiraja, *Preservation of Log-Concavity and Convergence of
  Wasserstein-Fisher-Rao Gradient Flows*, arXiv:2609.18118 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Topology Set Real

namespace ODE

/-! ### Elementary calculus, compactness, and discrete-to-continuous ODE approximation -/

/-- Second-order mean-value remainder bound $|f(x + \tau) - f(x) - \tau f'(x)| \le M\tau^2$
for a twice-differentiable scalar function on $[a, b]$ with $|f''| \le M$. -/
theorem second_deriv_mvt_bound {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (_hM : 0 ≤ M) (hbound : ∀ x ∈ Icc a b, |f'' x| ≤ M)
    {x τ : ℝ} (hx : x ∈ Icc a b) (hτ : 0 ≤ τ) (hxτ : x + τ ∈ Icc a b) :
    |f (x + τ) - f x - τ * f' x| ≤ M * τ ^ 2 := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · have h_sub1 : Icc x (x + τ) ⊆ Icc a b := Icc_subset_Icc hx.1 hxτ.2
    have hcont1 : ContinuousOn f (Icc x (x + τ)) := fun z hz ↦
      (hf z (h_sub1 hz)).continuousAt.continuousWithinAt
    have hderiv1 : ∀ z ∈ Ioo x (x + τ), HasDerivAt f (f' z) z := fun z hz ↦
      hf z (h_sub1 (Ioo_subset_Icc_self hz))
    obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont1 hderiv1
    have hξ_mem : ξ ∈ Icc a b := h_sub1 (Ioo_subset_Icc_self hξ)
    have h_sub2 : Icc x ξ ⊆ Icc a b := Icc_subset_Icc hx.1 hξ_mem.2
    have hcont2 : ContinuousOn f' (Icc x ξ) := fun z hz ↦
      (hf' z (h_sub2 hz)).continuousAt.continuousWithinAt
    have hderiv2 : ∀ z ∈ Ioo x ξ, HasDerivAt f' (f'' z) z := fun z hz ↦
      hf' z (h_sub2 (Ioo_subset_Icc_self hz))
    obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.1 hcont2 hderiv2
    have hη_mem : η ∈ Icc a b := h_sub2 (Ioo_subset_Icc_self hη)
    have hτ_ne : (x + τ) - x ≠ 0 := by linarith
    have hξ_ne : ξ - x ≠ 0 := by linarith [hξ.1]
    have h1 : f (x + τ) - f x = τ * f' ξ := by rw [hslope1]; field_simp; ring
    have h2 : f' ξ - f' x = (ξ - x) * f'' η := by rw [hslope2]; field_simp
    have hid : f (x + τ) - f x - τ * f' x = τ * ((ξ - x) * f'' η) := by
      linear_combination h1 + τ * h2
    rw [hid, abs_mul, abs_mul, abs_of_pos hτ_pos, abs_of_pos (sub_pos.mpr hξ.1)]
    calc
      τ * ((ξ - x) * |f'' η|) ≤ τ * (τ * M) := by
        gcongr
        · linarith [hξ.2]
        · exact hbound η hη_mem
      _ = M * τ ^ 2 := by ring

private theorem compact_pos_bounds {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_pos : ∀ s ∈ Icc 0 T, 0 < f s) :
    ∃ cmin > 0, ∃ cmax : ℝ, ∀ s ∈ Icc 0 T, cmin ≤ f s ∧ f s ≤ cmax := by
  have hne : (Icc 0 T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨smin, hsmin_mem, hsmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont
  obtain ⟨smax, _, hsmax⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont
  exact ⟨f smin, hf_pos smin hsmin_mem, f smax, fun s hs ↦ ⟨hsmin hs, hsmax hs⟩⟩

/-- $O(1/N)$ discrete-to-continuous approximation and positive invariance for non-expansive
one-step discretizations of a twice-differentiable scalar ODE $y'(s) = F(y(s))$ on $[0, T]$. -/
theorem discrete_ode_approx {step : ℝ → ℝ → ℝ} {y y' y'' : ℝ → ℝ}
    {c₀ T τ₀ cmin B My Mstep : ℝ}
    (hT : 0 < T) (hτ₀ : 0 < τ₀) (hcmin : 0 < cmin) (hMy : 0 ≤ My) (hMstep : 0 ≤ Mstep)
    (hy0 : y 0 = c₀)
    (hy_deriv : ∀ s ∈ Icc 0 T, HasDerivAt y (y' s) s)
    (hy'_deriv : ∀ s ∈ Icc 0 T, HasDerivAt y' (y'' s) s)
    (hy''_bound : ∀ s ∈ Icc 0 T, |y'' s| ≤ My)
    (hc_bounds : ∀ s ∈ Icc 0 T, cmin ≤ y s ∧ y s ≤ B)
    (hnonexp : ∀ {τ u v : ℝ}, 0 ≤ τ → τ < τ₀ → cmin / 2 ≤ u → cmin / 2 ≤ v →
      |step τ u - step τ v| ≤ |u - v|)
    (hloc_step : ∀ {s τ : ℝ}, s ∈ Icc 0 T → 0 ≤ τ → τ < τ₀ →
      |step τ (y s) - (y s + τ * y' s)| ≤ Mstep * τ ^ 2) :
    (∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      cmin / 2 ≤ Nat.rec c₀ (fun _ prev ↦ step (T / (N : ℝ)) prev) k) ∧
    Tendsto (fun N : ℕ ↦ Nat.rec c₀ (fun _ prev ↦ step (T / (N : ℝ)) prev) N)
      atTop (𝓝 (y T)) := by
  set C : ℝ := My + Mstep + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (T / τ₀) (2 * C * T ^ 2 / cmin))
  have hN_bound : ∀ N : ℕ, N₀ ≤ N →
      ∀ k ≤ N, |Nat.rec c₀ (fun _ prev ↦ step (T / (N : ℝ)) prev) k - y (k * (T / (N : ℝ)))| ≤
        k * C * (T / (N : ℝ)) ^ 2 ∧
      cmin / 2 ≤ Nat.rec c₀ (fun _ prev ↦ step (T / (N : ℝ)) prev) k := by
    intro N hN
    have hN_real : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hN_gt1 : T / τ₀ < (N : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ hN_real)
    have hN_gt2 : 2 * C * T ^ 2 / cmin < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ hN_real)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN_gt1
    set τ : ℝ := T / (N : ℝ)
    have hτ_pos : 0 < τ := div_pos hT hN_pos
    have hτ_lt : τ < τ₀ := by
      rw [div_lt_iff₀ hN_pos]
      have h := (div_lt_iff₀ hτ₀).mp hN_gt1
      linarith
    have herr_small : (N : ℝ) * C * τ ^ 2 < cmin / 2 := by
      have h_eq : (N : ℝ) * C * τ ^ 2 = C * T ^ 2 / (N : ℝ) := by dsimp [τ]; field_simp
      rw [h_eq, div_lt_iff₀ hN_pos]
      have hlt : 2 * C * T ^ 2 < (N : ℝ) * cmin := (div_lt_iff₀ hcmin).mp hN_gt2
      linarith
    have hmem : ∀ j ≤ N, (j : ℝ) * τ ∈ Icc 0 T := fun j hj ↦ by
      have hj_real : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
      refine ⟨by positivity, ?_⟩
      calc
        (j : ℝ) * τ ≤ (N : ℝ) * τ := by gcongr
        _ = T := by dsimp [τ]; field_simp
    intro k
    induction k with
    | zero =>
      intro _
      have hy0_ge := (hc_bounds 0 ⟨le_rfl, hT.le⟩).1
      simp only [Nat.cast_zero, zero_mul, hy0]
      change |c₀ - c₀| ≤ 0 ∧ cmin / 2 ≤ c₀
      rw [sub_self, abs_zero]
      exact ⟨le_rfl, by linarith⟩
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨ihk, hiter_ge⟩ := ih hk_le
      have hks_mem := hmem k hk_le
      have hk1s_mem' := hmem (k + 1) hk
      have h_eq1 : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
      have hk1s_mem : (k : ℝ) * τ + τ ∈ Icc 0 T := h_eq1 ▸ hk1s_mem'
      have hy_ge : cmin / 2 ≤ y ((k : ℝ) * τ) := by linarith [(hc_bounds _ hks_mem).1]
      have hnonexp_k := hnonexp hτ_pos.le hτ_lt hiter_ge hy_ge
      have hloc1 := hloc_step hks_mem hτ_pos.le hτ_lt
      have hloc2 := second_deriv_mvt_bound hy_deriv hy'_deriv hMy hy''_bound
        hks_mem hτ_pos.le hk1s_mem
      have hloc : |step τ (y ((k : ℝ) * τ)) - y ((k : ℝ) * τ + τ)| ≤ C * τ ^ 2 := by
        have h_tri : |step τ (y ((k : ℝ) * τ)) - y ((k : ℝ) * τ + τ)| ≤
            |step τ (y ((k : ℝ) * τ)) - (y ((k : ℝ) * τ) + τ * y' ((k : ℝ) * τ))| +
            |y ((k : ℝ) * τ + τ) - y ((k : ℝ) * τ) - τ * y' ((k : ℝ) * τ)| := by
          rw [← abs_neg (y ((k : ℝ) * τ + τ) - y ((k : ℝ) * τ) - τ * y' ((k : ℝ) * τ))]
          have hid : step τ (y ((k : ℝ) * τ)) - y ((k : ℝ) * τ + τ) =
              (step τ (y ((k : ℝ) * τ)) - (y ((k : ℝ) * τ) + τ * y' ((k : ℝ) * τ))) +
                -(y ((k : ℝ) * τ + τ) - y ((k : ℝ) * τ) - τ * y' ((k : ℝ) * τ)) := by ring
          rw [hid]
          exact abs_add_le _ _
        have hC_ge : Mstep + My ≤ C := by dsimp [C]; linarith
        calc
          |step τ (y ((k : ℝ) * τ)) - y ((k : ℝ) * τ + τ)|
              ≤ Mstep * τ ^ 2 + My * τ ^ 2 := h_tri.trans (add_le_add hloc1 hloc2)
          _ = (Mstep + My) * τ ^ 2 := by ring
          _ ≤ C * τ ^ 2 := by gcongr
      have h_eq2 : ((k + 1 : ℕ) : ℝ) * C * τ ^ 2 = (k : ℝ) * C * τ ^ 2 + C * τ ^ 2 := by
        push_cast; ring
      have herr1 : |Nat.rec c₀ (fun _ prev ↦ step τ prev) (k + 1) -
          y (((k + 1 : ℕ) : ℝ) * τ)| ≤ ((k + 1 : ℕ) : ℝ) * C * τ ^ 2 := by
        change |step τ (Nat.rec c₀ (fun _ prev ↦ step τ prev) k) -
          y (((k + 1 : ℕ) : ℝ) * τ)| ≤ _
        rw [h_eq1, h_eq2]
        calc
          |step τ (Nat.rec c₀ (fun _ prev ↦ step τ prev) k) - y ((k : ℝ) * τ + τ)|
              ≤ |step τ (Nat.rec c₀ (fun _ prev ↦ step τ prev) k) - step τ (y ((k : ℝ) * τ))| +
                |step τ (y ((k : ℝ) * τ)) - y ((k : ℝ) * τ + τ)| := abs_sub_le _ _ _
          _ ≤ |Nat.rec c₀ (fun _ prev ↦ step τ prev) k - y ((k : ℝ) * τ)| + C * τ ^ 2 :=
                add_le_add hnonexp_k hloc
          _ ≤ (k : ℝ) * C * τ ^ 2 + C * τ ^ 2 := add_le_add ihk le_rfl
      refine ⟨herr1, ?_⟩
      have hk1_real : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have hek1_lt : |Nat.rec c₀ (fun _ prev ↦ step τ prev) (k + 1) -
          y (((k + 1 : ℕ) : ℝ) * τ)| < cmin / 2 := by
        calc
          |Nat.rec c₀ (fun _ prev ↦ step τ prev) (k + 1) -
              y (((k + 1 : ℕ) : ℝ) * τ)|
              ≤ ((k + 1 : ℕ) : ℝ) * C * τ ^ 2 := herr1
          _ ≤ (N : ℝ) * C * τ ^ 2 := by gcongr
          _ < cmin / 2 := herr_small
      have hsub := le_abs_self (y (((k + 1 : ℕ) : ℝ) * τ) -
        Nat.rec c₀ (fun _ prev ↦ step τ prev) (k + 1))
      rw [abs_sub_comm] at hsub
      linarith [(hc_bounds _ hk1s_mem').1]
  refine ⟨eventually_atTop.mpr ⟨N₀, fun N hN k hk ↦ (hN_bound N hN k hk).2⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C * T ^ 2 / ε)
  refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hN_gt1 : T / τ₀ < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN0))
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN_gt1
  have h_errN := (hN_bound N hN0 N le_rfl).1
  have h_yN : y ((N : ℝ) * (T / (N : ℝ))) = y T := by
    have h_eq : (N : ℝ) * (T / (N : ℝ)) = T := by field_simp
    rw [h_eq]
  rw [Real.dist_eq, ← h_yN]
  calc
    |Nat.rec c₀ (fun _ prev ↦ step (T / (N : ℝ)) prev) N - y ((N : ℝ) * (T / (N : ℝ)))|
        ≤ (N : ℝ) * C * (T / (N : ℝ)) ^ 2 := h_errN
    _ = C * T ^ 2 / (N : ℝ) := by field_simp
    _ < ε := by
      rw [div_lt_iff₀ hN_pos]
      have hlt : C * T ^ 2 / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1)
      have h := (div_lt_iff₀ hε).mp hlt
      linarith

/-! ### Discrete Riccati recursion -/

/-- Single step of the discrete Riccati curvature recursion:
$\Psi_\tau(c) = \frac{c + \frac{\tau}{2}\mu}{1 + \tau(c + \frac{\tau}{2}\mu)}$. -/
@[expose] def riccatiWStep (τ μ c : ℝ) : ℝ :=
  (c + (τ / 2) * μ) / (1 + τ * (c + (τ / 2) * μ))

/-- Definitional unfolding lemma for `riccatiWStep`. -/
theorem riccatiWStep_def (τ μ c : ℝ) :
    riccatiWStep τ μ c = (c + (τ / 2) * μ) / (1 + τ * (c + (τ / 2) * μ)) :=
  rfl

/-- Evaluating `riccatiWStep` at zero step size returns `c`. -/
@[simp]
theorem riccatiWStep_zero_left (μ c : ℝ) : riccatiWStep 0 μ c = c := by
  simp [riccatiWStep]

/-- Non-expansiveness of `riccatiWStep` on the nonnegative shifted half-line: if $\tau \ge 0$,
$u + \frac{\tau}{2}\mu \ge 0$, and $v + \frac{\tau}{2}\mu \ge 0$, then
$|\Psi_\tau(u) - \Psi_\tau(v)| \le |u - v|$. -/
theorem riccatiWStep_nonexpansive {τ μ u v : ℝ} (hτ : 0 ≤ τ)
    (hu : 0 ≤ u + (τ / 2) * μ) (hv : 0 ≤ v + (τ / 2) * μ) :
    |riccatiWStep τ μ u - riccatiWStep τ μ v| ≤ |u - v| := by
  set a := u + (τ / 2) * μ
  set b := v + (τ / 2) * μ
  have ha : 1 ≤ 1 + τ * a := by nlinarith
  have hb : 1 ≤ 1 + τ * b := by nlinarith
  have ha_pos : 0 < 1 + τ * a := by linarith
  have hb_pos : 0 < 1 + τ * b := by linarith
  have hdiff : riccatiWStep τ μ u - riccatiWStep τ μ v =
      (u - v) / ((1 + τ * a) * (1 + τ * b)) := by
    rw [riccatiWStep, riccatiWStep]
    change a / (1 + τ * a) - b / (1 + τ * b) = (u - v) / ((1 + τ * a) * (1 + τ * b))
    have hab_sub : a - b = u - v := by dsimp [a, b]; ring
    rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne', div_eq_div_iff (mul_ne_zero ha_pos.ne' hb_pos.ne')
      (mul_ne_zero ha_pos.ne' hb_pos.ne')]
    linear_combination (1 + τ * a) * (1 + τ * b) * hab_sub
  rw [hdiff, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
  have hprod : 1 ≤ (1 + τ * a) * (1 + τ * b) := by nlinarith
  exact div_le_self (abs_nonneg _) hprod

/-- Discrete Riccati curvature iteration $c_k^{(\tau)} = \Psi_\tau^k(c_0)$. -/
@[expose] def riccatiWIter (τ μ c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | n + 1 => riccatiWStep τ μ (riccatiWIter τ μ c₀ n)

/-- Base case of `riccatiWIter` at index `0`. -/
@[simp, grind =]
theorem riccatiWIter_zero (τ μ c₀ : ℝ) : riccatiWIter τ μ c₀ 0 = c₀ :=
  rfl

/-- Recursive step of `riccatiWIter` at index `n + 1`. -/
@[simp, grind =]
theorem riccatiWIter_succ (τ μ c₀ : ℝ) (n : ℕ) :
    riccatiWIter τ μ c₀ (n + 1) = riccatiWStep τ μ (riccatiWIter τ μ c₀ n) :=
  rfl

/-- Iterating `riccatiWIter` at zero step size is constant. -/
@[simp]
theorem riccatiWIter_zero_left (μ c₀ : ℝ) (n : ℕ) : riccatiWIter 0 μ c₀ n = c₀ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

private theorem riccatiWIter_eq_rec (τ μ c₀ : ℝ) (k : ℕ) :
    riccatiWIter τ μ c₀ k = Nat.rec c₀ (fun _ prev ↦ riccatiWStep τ μ prev) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

private theorem riccatiWStep_local_error {τ μ y B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hy_shift : 0 ≤ y + (τ / 2) * μ) (hyB : |y| ≤ B) :
    |riccatiWStep τ μ y - (y + τ * (μ / 2 - y ^ 2))| ≤
      (|μ| / 2 * B + (B + |μ| / 2) * (|μ| / 2 + B ^ 2)) * τ ^ 2 := by
  have hden : 1 ≤ 1 + τ * (y + (τ / 2) * μ) := by nlinarith
  have hden_pos : 0 < 1 + τ * (y + (τ / 2) * μ) := by linarith
  have hid : riccatiWStep τ μ y - (y + τ * (μ / 2 - y ^ 2)) =
      -(τ ^ 2 * (μ / 2 * y + (y + τ / 2 * μ) * (μ / 2 - y ^ 2))) /
        (1 + τ * (y + (τ / 2) * μ)) := by
    rw [riccatiWStep, div_sub', div_eq_div_iff hden_pos.ne' hden_pos.ne']
    · ring
    · exact hden_pos.ne'
  rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos hden_pos, abs_of_nonneg (sq_nonneg τ),
    mul_comm (τ ^ 2)]
  refine (div_le_self (by positivity) hden).trans ?_
  gcongr
  have h1 : |μ / 2 * y| ≤ |μ| / 2 * B := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hyB (by positivity)
  have htau2 : |τ / 2| = τ / 2 := abs_of_nonneg (by positivity)
  have hy2 : |y ^ 2| = |y| ^ 2 := abs_pow y 2
  have h2 : |y + τ / 2 * μ| ≤ B + |μ| / 2 := by
    calc
      |y + τ / 2 * μ| ≤ |y| + |τ / 2 * μ| := abs_add_le _ _
      _ = |y| + (τ / 2) * |μ| := by rw [abs_mul, htau2]
      _ ≤ B + (1 / 2) * |μ| := by gcongr
      _ = B + |μ| / 2 := by ring
  have h3 : |μ / 2 - y ^ 2| ≤ |μ| / 2 + B ^ 2 := by
    calc
      |μ / 2 - y ^ 2| ≤ |μ / 2| + |y ^ 2| := abs_sub _ _
      _ = |μ| / 2 + |y| ^ 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hy2]
      _ ≤ |μ| / 2 + B ^ 2 := by gcongr
  calc
    |μ / 2 * y + (y + τ / 2 * μ) * (μ / 2 - y ^ 2)|
        ≤ |μ / 2 * y| + |(y + τ / 2 * μ) * (μ / 2 - y ^ 2)| := abs_add_le _ _
    _ = |μ / 2 * y| + |y + τ / 2 * μ| * |μ / 2 - y ^ 2| := by rw [abs_mul (y + τ / 2 * μ)]
    _ ≤ |μ| / 2 * B + (B + |μ| / 2) * (|μ| / 2 + B ^ 2) :=
      add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _)
        (add_nonneg ((abs_nonneg y).trans hyB) (div_nonneg (abs_nonneg _) zero_le_two)))

private theorem riccatiWIter_approx_of_ode {sol : ℝ → ℝ} {μ c₀ t : ℝ}
    (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) (hsol_zero : sol 0 = c₀)
    (hsol_pos : ∀ s ∈ Icc 0 t, 0 < sol s)
    (hsol_deriv : ∀ s ∈ Icc 0 t, HasDerivAt sol (-2 * (sol s) ^ 2 + μ) s) :
    (∀ᶠ N : ℕ in atTop, ∀ k ≤ N, 0 < riccatiWIter (2 * t / (N : ℝ)) μ c₀ k) ∧
      Tendsto (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) μ c₀ N) atTop (𝓝 (sol t)) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [mul_zero, zero_div, riccatiWIter_zero_left, hsol_zero]
    exact ⟨Eventually.of_forall fun _ _ _ ↦ hc₀, tendsto_const_nhds⟩
  · set y : ℝ → ℝ := fun s ↦ sol (s / 2)
    set y' : ℝ → ℝ := fun s ↦ μ / 2 - (y s) ^ 2
    set y'' : ℝ → ℝ := fun s ↦ -2 * y s * y' s
    have hy_deriv : ∀ s ∈ Icc 0 (2 * t), HasDerivAt y (y' s) s := by
      intro s hs
      have hs2 : s / 2 ∈ Icc 0 t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const 2
      refine ((hsol_deriv (s / 2) hs2).comp s h1).congr_deriv ?_
      dsimp [y', y]; ring
    have hy_cont : ContinuousOn y (Icc 0 (2 * t)) := fun s hs ↦
      (hy_deriv s hs).continuousAt.continuousWithinAt
    have hy_pos : ∀ s ∈ Icc 0 (2 * t), 0 < y s := fun s hs ↦
      hsol_pos (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨cmin, hcmin_pos, B, hc_bounds⟩ :=
      compact_pos_bounds (by linarith) hy_cont hy_pos
    have hB_pos : 0 < B :=
      lt_of_lt_of_le hcmin_pos ((hc_bounds 0 ⟨le_rfl, by linarith⟩).1.trans
        (hc_bounds 0 ⟨le_rfl, by linarith⟩).2)
    have hyB : ∀ s ∈ Icc 0 (2 * t), |y s| ≤ B := fun s hs ↦ by
      rw [abs_of_pos (hy_pos s hs)]
      exact (hc_bounds s hs).2
    have hy'_deriv : ∀ s ∈ Icc 0 (2 * t), HasDerivAt y' (y'' s) s := by
      intro s hs
      have hd := ((hy_deriv s hs).pow 2).const_sub (μ / 2)
      convert hd using 1
      simp only [y'', y']; ring
    set My : ℝ := 2 * B * (|μ| / 2 + B ^ 2)
    have hMy_nonneg : 0 ≤ My := by positivity
    have hys2_abs : ∀ s : ℝ, |(y s) ^ 2| = |y s| ^ 2 := fun s ↦ abs_pow (y s) 2
    have hy''_bound : ∀ s ∈ Icc 0 (2 * t), |y'' s| ≤ My := by
      intro s hs
      have hB1 : |y s| ≤ B := hyB s hs
      have hB2 : |y' s| ≤ |μ| / 2 + B ^ 2 := by
        calc
          |μ / 2 - (y s) ^ 2| ≤ |μ / 2| + |(y s) ^ 2| := abs_sub _ _
          _ = |μ| / 2 + |y s| ^ 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hys2_abs]
          _ ≤ |μ| / 2 + B ^ 2 := by gcongr
      calc
        |-2 * y s * y' s| = 2 * |y s| * |y' s| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * B * (|μ| / 2 + B ^ 2) := by gcongr
    set Mstep : ℝ := |μ| / 2 * B + (B + |μ| / 2) * (|μ| / 2 + B ^ 2)
    have hMstep_nonneg : 0 ≤ Mstep := by positivity
    set τ₀ : ℝ := min 1 (cmin / (|μ| + 1))
    have hτ₀_pos : 0 < τ₀ := by positivity
    have hτ_shift : ∀ {τ x : ℝ}, 0 ≤ τ → τ < τ₀ → cmin / 2 ≤ x → 0 ≤ x + (τ / 2) * μ := by
      intro τ x hτ0 hτ_lt hx
      have hτ_le : τ ≤ cmin / (|μ| + 1) := le_trans hτ_lt.le (min_le_right _ _)
      have h1 := neg_abs_le ((τ / 2) * μ)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ / 2)] at h1
      have h2 : (τ / 2) * |μ| ≤ cmin / 2 := by
        calc
          (τ / 2) * |μ| ≤ (cmin / (|μ| + 1) / 2) * |μ| := by gcongr
          _ = (cmin / 2) * (|μ| / (|μ| + 1)) := by ring
          _ ≤ (cmin / 2) * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith [abs_nonneg μ]
          _ = cmin / 2 := mul_one _
      linarith
    have hnonexp : ∀ {τ u v : ℝ}, 0 ≤ τ → τ < τ₀ → cmin / 2 ≤ u → cmin / 2 ≤ v →
        |riccatiWStep τ μ u - riccatiWStep τ μ v| ≤ |u - v| :=
      fun hτ0 hτ_lt hu hv ↦
        riccatiWStep_nonexpansive hτ0 (hτ_shift hτ0 hτ_lt hu) (hτ_shift hτ0 hτ_lt hv)
    have hloc_step : ∀ {s τ : ℝ}, s ∈ Icc 0 (2 * t) → 0 ≤ τ → τ < τ₀ →
        |riccatiWStep τ μ (y s) - (y s + τ * y' s)| ≤ Mstep * τ ^ 2 := by
      intro s τ hs hτ0 hτ_lt
      have hτ1 : τ ≤ 1 := le_trans hτ_lt.le (min_le_left _ _)
      have hys_ge : cmin / 2 ≤ y s := by linarith [(hc_bounds s hs).1]
      exact riccatiWStep_local_error hτ0 hτ1 (hτ_shift hτ0 hτ_lt hys_ge) (hyB s hs)
    have hy0 : y 0 = c₀ := by simp [y, hsol_zero]
    obtain ⟨h_ev, h_lim⟩ := discrete_ode_approx (by linarith : 0 < 2 * t) hτ₀_pos hcmin_pos
      hMy_nonneg hMstep_nonneg hy0 hy_deriv hy'_deriv hy''_bound hc_bounds hnonexp hloc_step
    refine ⟨h_ev.mono fun N hN k hk ↦ ?_, ?_⟩
    · rw [riccatiWIter_eq_rec]
      exact lt_of_lt_of_le (by positivity) (hN k hk)
    · have h_lim' : Tendsto (fun N : ℕ ↦ Nat.rec c₀ (fun _ prev ↦
          riccatiWStep (2 * t / (N : ℝ)) μ prev) N) atTop (𝓝 (sol t)) := by
        convert h_lim using 2
        simp [y]
      refine (Filter.tendsto_congr fun N ↦ ?_).mp h_lim'
      exact (riccatiWIter_eq_rec (2 * t / (N : ℝ)) μ c₀ N).symm

/-! ### Continuous Riccati solutions (negative, positive, and balanced regimes) -/

/-- Critical blowup horizon $t^* = \frac{1}{2b}\arctan(c_0 / b)$ for the Riccati flow in the
negative-shift regime $\mu = -2b^2 < 0$. -/
@[expose] def riccatiWTanHorizon (b c₀ : ℝ) : ℝ :=
  (1 / (2 * b)) * Real.arctan (c₀ / b)

/-- Definitional unfolding lemma for `riccatiWTanHorizon`. -/
theorem riccatiWTanHorizon_def (b c₀ : ℝ) :
    riccatiWTanHorizon b c₀ = (1 / (2 * b)) * Real.arctan (c₀ / b) :=
  rfl

/-- Positivity of `riccatiWTanHorizon` when $b > 0$ and $c_0 > 0$. -/
theorem riccatiWTanHorizon_pos {b c₀ : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀) :
    0 < riccatiWTanHorizon b c₀ := by
  rw [riccatiWTanHorizon]
  exact mul_pos (by positivity) (Real.arctan_pos.mpr (div_pos hc₀ hb))

/-- Continuous Riccati solution $c_t^{\mathrm{tan}} = b \tan(\arctan(c_0 / b) - 2bt)$ for
$\mu = -2b^2 < 0$. -/
@[expose] def riccatiWTanSol (b c₀ t : ℝ) : ℝ :=
  b * Real.tan (Real.arctan (c₀ / b) - 2 * b * t)

/-- Definitional unfolding lemma for `riccatiWTanSol`. -/
theorem riccatiWTanSol_def (b c₀ t : ℝ) :
    riccatiWTanSol b c₀ t = b * Real.tan (Real.arctan (c₀ / b) - 2 * b * t) :=
  rfl

/-- Initial condition of `riccatiWTanSol` at $t = 0$. -/
@[simp, grind =]
theorem riccatiWTanSol_zero {b : ℝ} (hb : b ≠ 0) (c₀ : ℝ) :
    riccatiWTanSol b c₀ 0 = c₀ := by
  rw [riccatiWTanSol, mul_zero, sub_zero, Real.tan_arctan, mul_div_cancel₀ _ hb]

private theorem riccatiWTanSol_angle_mem_Ioo {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht0 : 0 ≤ t) (ht : t < riccatiWTanHorizon b c₀) :
    Real.arctan (c₀ / b) - 2 * b * t ∈ Ioo (0 : ℝ) (π / 2) := by
  rw [riccatiWTanHorizon] at ht
  have h1 : 2 * b * t < Real.arctan (c₀ / b) := by
    have := (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * b)).mpr ht
    have h_eq : (1 / (2 * b)) * Real.arctan (c₀ / b) * (2 * b) = Real.arctan (c₀ / b) := by
      field_simp
    linarith
  have h2 : Real.arctan (c₀ / b) < π / 2 := Real.arctan_lt_pi_div_two (c₀ / b)
  have h3 : 0 ≤ 2 * b * t := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `riccatiWTanSol` prior to the blowup horizon $t^*$. -/
theorem riccatiWTanSol_pos {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht0 : 0 ≤ t) (ht : t < riccatiWTanHorizon b c₀) :
    0 < riccatiWTanSol b c₀ t := by
  rw [riccatiWTanSol]
  have hang := riccatiWTanSol_angle_mem_Ioo hb hc₀ ht0 ht
  exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two hang.1 hang.2)

/-- Riccati differential equation $\frac{d}{dt} c_t^{\mathrm{tan}} =
-2(c_t^{\mathrm{tan}})^2 - 2b^2$ for `riccatiWTanSol` on $[0, t^*)$. -/
theorem hasDerivAt_riccatiWTanSol {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht0 : 0 ≤ t) (ht : t < riccatiWTanHorizon b c₀) :
    HasDerivAt (riccatiWTanSol b c₀) (-2 * (riccatiWTanSol b c₀ t) ^ 2 - 2 * b ^ 2) t := by
  have hang := riccatiWTanSol_angle_mem_Ioo hb hc₀ ht0 ht
  have h_mem : Real.arctan (c₀ / b) - 2 * b * t ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hang.1, Real.pi_pos], hang.2⟩
  have hcos : Real.cos (Real.arctan (c₀ / b) - 2 * b * t) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo h_mem).ne'
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.arctan (c₀ / b) - 2 * b * s) (-2 * b) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * b)).const_sub (Real.arctan (c₀ / b))
  have htan := (Real.hasDerivAt_tan hcos).comp t hθ
  have hmul := htan.const_mul b
  refine (hmul.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp [riccatiWTanSol]
  rw [Real.tan_eq_sin_div_cos]
  set θ := Real.arctan (c₀ / b) - 2 * b * t
  field_simp
  rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  ring

/-- Eventual strict positivity of all intermediate discrete Riccati iterates
$c_0^{(\tau_N)}, \dots, c_N^{(\tau_N)}$ in the negative-shift regime $\mu = -2b^2 < 0$. -/
theorem eventually_riccatiWIter_tan_pos {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht0 : 0 ≤ t) (ht : t < riccatiWTanHorizon b c₀) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, 0 < riccatiWIter (2 * t / (N : ℝ)) (-2 * b ^ 2) c₀ k :=
  (riccatiWIter_approx_of_ode hc₀ ht0 (riccatiWTanSol_zero hb.ne' c₀)
    (fun _ hs ↦ riccatiWTanSol_pos hb hc₀ hs.1 (hs.2.trans_lt ht))
    (fun s hs ↦ by
      convert hasDerivAt_riccatiWTanSol hb hc₀ hs.1 (hs.2.trans_lt ht) using 1
      ring)).1

/-- Convergence of the $N$-step discrete Riccati iterate with step size $\tau_N = 2t/N$
to `riccatiWTanSol b c₀ t` prior to the blowup horizon. -/
theorem tendsto_riccatiWIter_tan {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht0 : 0 ≤ t) (ht : t < riccatiWTanHorizon b c₀) :
    Tendsto (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) (-2 * b ^ 2) c₀ N)
      atTop (𝓝 (riccatiWTanSol b c₀ t)) :=
  (riccatiWIter_approx_of_ode hc₀ ht0 (riccatiWTanSol_zero hb.ne' c₀)
    (fun _ hs ↦ riccatiWTanSol_pos hb hc₀ hs.1 (hs.2.trans_lt ht))
    (fun s hs ↦ by
      convert hasDerivAt_riccatiWTanSol hb hc₀ hs.1 (hs.2.trans_lt ht) using 1
      ring)).2

/-- Continuous Riccati solution
$c_t^{\mathrm{hyp}} = b \cdot \frac{(b + c_0) - e^{-4bt}(b - c_0)}{(b + c_0) + e^{-4bt}(b - c_0)}$
in the positive-shift regime $\mu = 2b^2 > 0$. -/
@[expose] def riccatiWHypSol (b c₀ t : ℝ) : ℝ :=
  b * (((b + c₀) - Real.exp (-4 * b * t) * (b - c₀)) /
    ((b + c₀) + Real.exp (-4 * b * t) * (b - c₀)))

/-- Definitional unfolding lemma for `riccatiWHypSol`. -/
theorem riccatiWHypSol_def (b c₀ t : ℝ) :
    riccatiWHypSol b c₀ t =
      b * (((b + c₀) - Real.exp (-4 * b * t) * (b - c₀)) /
        ((b + c₀) + Real.exp (-4 * b * t) * (b - c₀))) :=
  rfl

/-- Initial condition of `riccatiWHypSol` at $t = 0$, valid for all $c_0$ including $b = c_0$. -/
@[simp, grind =]
theorem riccatiWHypSol_zero {b : ℝ} (hb : b ≠ 0) (c₀ : ℝ) :
    riccatiWHypSol b c₀ 0 = c₀ := by
  rw [riccatiWHypSol]
  simp only [mul_zero, Real.exp_zero, one_mul]
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hnum : b + c₀ - (b - c₀) = 2 * c₀ := by ring
  have hden : b + c₀ + (b - c₀) = 2 * b := by ring
  rw [hnum, hden]
  field_simp

private theorem riccatiWHypSol_num_den_pos {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht0 : 0 ≤ t) :
    0 < (b + c₀) - Real.exp (-4 * b * t) * (b - c₀) ∧
      0 < (b + c₀) + Real.exp (-4 * b * t) * (b - c₀) := by
  have hexp_pos : 0 < Real.exp (-4 * b * t) := Real.exp_pos _
  have hexp_le : Real.exp (-4 * b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases le_total c₀ b with hcb | hbc
  · have h1 : Real.exp (-4 * b * t) * (b - c₀) ≤ 1 * (b - c₀) :=
      mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hcb)
    have h2 : 0 ≤ Real.exp (-4 * b * t) * (b - c₀) :=
      mul_nonneg hexp_pos.le (sub_nonneg.mpr hcb)
    exact ⟨by linarith, by linarith⟩
  · have h1 : 1 * (b - c₀) ≤ Real.exp (-4 * b * t) * (b - c₀) :=
      mul_le_mul_of_nonpos_right hexp_le (sub_nonpos.mpr hbc)
    have h2 : Real.exp (-4 * b * t) * (b - c₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (sub_nonpos.mpr hbc)
    exact ⟨by linarith, by linarith⟩

/-- Global strict positivity of `riccatiWHypSol` for all $t \ge 0$. -/
theorem riccatiWHypSol_pos {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    0 < riccatiWHypSol b c₀ t := by
  rw [riccatiWHypSol]
  obtain ⟨hnum, hden⟩ := riccatiWHypSol_num_den_pos hb hc₀ ht0
  exact mul_pos hb (div_pos hnum hden)

/-- Riccati differential equation $\frac{d}{dt} c_t^{\mathrm{hyp}} =
-2(c_t^{\mathrm{hyp}})^2 + 2b^2$ for `riccatiWHypSol` on $[0, \infty)$. -/
theorem hasDerivAt_riccatiWHypSol {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    HasDerivAt (riccatiWHypSol b c₀) (-2 * (riccatiWHypSol b c₀ t) ^ 2 + 2 * b ^ 2) t := by
  obtain ⟨_, hden⟩ := riccatiWHypSol_num_den_pos hb hc₀ ht0
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * b * s))
      (Real.exp (-4 * b * t) * (-4 * b)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-4 * b)).exp
  have hnum : HasDerivAt (fun s : ℝ ↦ (b + c₀) - Real.exp (-4 * b * s) * (b - c₀))
      (-(Real.exp (-4 * b * t) * (-4 * b) * (b - c₀))) t :=
    (hexp.mul_const (b - c₀)).const_sub (b + c₀)
  have hden_d : HasDerivAt (fun s : ℝ ↦ (b + c₀) + Real.exp (-4 * b * s) * (b - c₀))
      (Real.exp (-4 * b * t) * (-4 * b) * (b - c₀)) t :=
    (hexp.mul_const (b - c₀)).const_add (b + c₀)
  have hdiv := (hnum.div hden_d hden.ne').const_mul b
  refine (hdiv.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp [riccatiWHypSol]
  set E := Real.exp (-4 * b * t)
  have hden_ne : (b + c₀) + E * (b - c₀) ≠ 0 := hden.ne'
  field_simp
  ring

/-- Eventual strict positivity of all intermediate discrete Riccati iterates
$c_0^{(\tau_N)}, \dots, c_N^{(\tau_N)}$ in the positive-shift regime $\mu = 2b^2 > 0$. -/
theorem eventually_riccatiWIter_hyp_pos {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, 0 < riccatiWIter (2 * t / (N : ℝ)) (2 * b ^ 2) c₀ k :=
  (riccatiWIter_approx_of_ode hc₀ ht0 (riccatiWHypSol_zero hb.ne' c₀)
    (fun _ hs ↦ riccatiWHypSol_pos hb hc₀ hs.1)
    (fun _ hs ↦ hasDerivAt_riccatiWHypSol hb hc₀ hs.1)).1

/-- Convergence of the $N$-step discrete Riccati iterate with step size $\tau_N = 2t/N$
to `riccatiWHypSol b c₀ t` for all $t \ge 0$. -/
theorem tendsto_riccatiWIter_hyp {b c₀ t : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) (2 * b ^ 2) c₀ N)
      atTop (𝓝 (riccatiWHypSol b c₀ t)) :=
  (riccatiWIter_approx_of_ode hc₀ ht0 (riccatiWHypSol_zero hb.ne' c₀)
    (fun _ hs ↦ riccatiWHypSol_pos hb hc₀ hs.1)
    (fun _ hs ↦ hasDerivAt_riccatiWHypSol hb hc₀ hs.1)).2

/-- Continuous Riccati solution $c_t^{0} = \frac{c_0}{1 + 2 c_0 t}$ in the balanced regime
$\mu = 0$. -/
@[expose] def riccatiWZeroSol (c₀ t : ℝ) : ℝ :=
  c₀ / (1 + 2 * c₀ * t)

/-- Definitional unfolding lemma for `riccatiWZeroSol`. -/
theorem riccatiWZeroSol_def (c₀ t : ℝ) :
    riccatiWZeroSol c₀ t = c₀ / (1 + 2 * c₀ * t) :=
  rfl

/-- Initial condition of `riccatiWZeroSol` at $t = 0$. -/
@[simp, grind =]
theorem riccatiWZeroSol_zero (c₀ : ℝ) : riccatiWZeroSol c₀ 0 = c₀ := by
  simp [riccatiWZeroSol]

/-- Global strict positivity of `riccatiWZeroSol` for $c_0 > 0$ and $t \ge 0$. -/
theorem riccatiWZeroSol_pos {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    0 < riccatiWZeroSol c₀ t := by
  rw [riccatiWZeroSol]
  exact div_pos hc₀ (by nlinarith)

/-- Riccati differential equation $\frac{d}{dt} c_t^{0} = -2(c_t^{0})^2$ for `riccatiWZeroSol`
on $[0, \infty)$. -/
theorem hasDerivAt_riccatiWZeroSol {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    HasDerivAt (riccatiWZeroSol c₀) (-2 * (riccatiWZeroSol c₀ t) ^ 2 + 0) t := by
  have hden : 0 < 1 + 2 * c₀ * t := by nlinarith
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * c₀ * s) (2 * c₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * c₀)).const_add 1
  have hd := (hd1.inv hden.ne').const_mul c₀
  convert hd using 1
  · ext s; simp [riccatiWZeroSol, div_eq_mul_inv]
  · rw [riccatiWZeroSol]
    have hne : 1 + 2 * c₀ * t ≠ 0 := hden.ne'
    field_simp
    ring

/-- Eventual strict positivity of all intermediate discrete Riccati iterates
$c_0^{(\tau_N)}, \dots, c_N^{(\tau_N)}$ in the balanced regime $\mu = 0$. -/
theorem eventually_riccatiWIter_zero_pos {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, 0 < riccatiWIter (2 * t / (N : ℝ)) 0 c₀ k :=
  (riccatiWIter_approx_of_ode hc₀ ht0 (riccatiWZeroSol_zero c₀)
    (fun _ hs ↦ riccatiWZeroSol_pos hc₀ hs.1)
    (fun _ hs ↦ hasDerivAt_riccatiWZeroSol hc₀ hs.1)).1

/-- Convergence of the $N$-step discrete Riccati iterate with step size $\tau_N = 2t/N$
to `riccatiWZeroSol c₀ t` in the balanced regime $\mu = 0$. -/
theorem tendsto_riccatiWIter_zero {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht0 : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) 0 c₀ N)
      atTop (𝓝 (riccatiWZeroSol c₀ t)) :=
  (riccatiWIter_approx_of_ode hc₀ ht0 (riccatiWZeroSol_zero c₀)
    (fun _ hs ↦ riccatiWZeroSol_pos hc₀ hs.1)
    (fun _ hs ↦ hasDerivAt_riccatiWZeroSol hc₀ hs.1)).2

end ODE

end

end
