module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asynchronous Tabular Temporal-Difference Iterates and Pathwise Bounds

This module defines the asynchronous aggregated tabular TD(0) update operator and trajectory
iterates and establishes their adaptedness, uniform $\ell_\infty$ stability, one-step increment
bounds, and Bellman fixed-point bounds:

1. **Asynchronous aggregated TD(0) recursion**:
   - `ProbabilityTheory.tdStep`, `ProbabilityTheory.tdIterates`: single-step asynchronous
     aggregated TD(0) operator and trajectory iterates, with definitional and evaluation `@[simp]`
     lemmas.
2. **Pathwise adaptedness and stability**:
   - `ProbabilityTheory.measurable_tdIterates`: $\mathcal{F}_k$-adaptedness of $Q_k(\omega)(y)$
     along any discrete finite-state adapted process.
   - `ProbabilityTheory.abs_tdIterates_le`: uniform boundedness in $[-M_r/(1 - \gamma), M_r/(1 -
     \gamma)]$ when $\eta_k \in [0, 1]$ and $|Q_0| \le M_r / (1 - \gamma)$.
   - `ProbabilityTheory.abs_tdIterates_succ_sub_le`: one-step Lipschitz increment bound $\eta_k
     \cdot 2 M_r / (1 - \gamma)$.
   - `ProbabilityTheory.abs_bellman_fixed_point_le`: uniform $\ell_\infty$ bound $M_r / (1 -
     \gamma)$ for any Bellman evaluation fixed point.
3. **Domain-authentic two-state witness**:
   - `ProbabilityTheory.exists_nontrivial_tdIterates_bound_witness`: concrete `Fin 2` TD(0)
     trajectory separating the first two coordinates while satisfying all pathwise bounds.

## Main declarations

* `ProbabilityTheory.tdStep`, `ProbabilityTheory.tdStep_def`, `ProbabilityTheory.tdStep_apply`
* `ProbabilityTheory.tdIterates`, `ProbabilityTheory.tdIterates_zero`,
  `ProbabilityTheory.tdIterates_succ`
* `ProbabilityTheory.measurable_tdIterates`, `ProbabilityTheory.abs_tdIterates_le`,
  `ProbabilityTheory.abs_tdIterates_succ_sub_le`, `ProbabilityTheory.abs_bellman_fixed_point_le`
* `ProbabilityTheory.exists_nontrivial_tdIterates_bound_witness`

## References

* Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei, *Scalable Primal-Dual
  Actor-Critic Method for Safe Multi-Agent RL with General Utilities*, arXiv:2305.17568 (2023)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measurable_of_discrete {X α : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace α] (f : X → α) : Measurable f :=
  fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _

/-- Single-step asynchronous tabular TD(0) update operator with feature/state aggregation
`φ : X → Y`, immediate reward `r : X → ℝ`, discount factor `γ`, and step-size `η`. -/
def tdStep {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ η : ℝ)
    (Q : Y → ℝ) (x x' : X) : Y → ℝ :=
  fun y ↦ if y = φ x then Q y + η * (r x + γ * Q (φ x') - Q y) else Q y

/-- Definitional unfolding of `ProbabilityTheory.tdStep`. -/
lemma tdStep_def {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ η : ℝ)
    (Q : Y → ℝ) (x x' : X) :
    tdStep φ r γ η Q x x' =
      fun y ↦ if y = φ x then Q y + η * (r x + γ * Q (φ x') - Q y) else Q y := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.tdStep`. -/
@[simp, grind =]
lemma tdStep_apply {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ η : ℝ)
    (Q : Y → ℝ) (x x' : X) (y : Y) :
    tdStep φ r γ η Q x x' y =
      if y = φ x then Q y + η * (r x + γ * Q (φ x') - Q y) else Q y := by rfl

/-- Asynchronous aggregated TD(0) value iterates along a deterministic state trajectory
`z : ℕ → X` starting from `Q₀ : Y → ℝ` with step-size schedule `η : ℕ → ℝ`. -/
def tdIterates {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ : ℝ)
    (η : ℕ → ℝ) (Q₀ : Y → ℝ) (z : ℕ → X) : ℕ → Y → ℝ
  | 0 => Q₀
  | k + 1 => tdStep φ r γ (η k) (tdIterates φ r γ η Q₀ z k) (z k) (z (k + 1))

/-- Initial TD(0) iterate at step `0`. -/
@[simp, grind =]
lemma tdIterates_zero {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ : ℝ)
    (η : ℕ → ℝ) (Q₀ : Y → ℝ) (z : ℕ → X) :
    tdIterates φ r γ η Q₀ z 0 = Q₀ := by rfl

/-- One-step recursion for `ProbabilityTheory.tdIterates`. -/
@[simp, grind =]
lemma tdIterates_succ {X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ : ℝ)
    (η : ℕ → ℝ) (Q₀ : Y → ℝ) (z : ℕ → X) (k : ℕ) :
    tdIterates φ r γ η Q₀ z (k + 1) =
      tdStep φ r γ (η k) (tdIterates φ r γ η Q₀ z k) (z k) (z (k + 1)) := by rfl

/-- If `Z : ℕ → Ω → X` is adapted to `ℱ`, then the `k`-th TD(0) iterate at every aggregated
state `y : Y` is `ℱ k`-measurable. -/
theorem measurable_tdIterates {Ω X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite Y] [DecidableEq Y]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (φ : X → Y) (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (Q₀ : Y → ℝ) (k : ℕ) (y : Y) :
    Measurable[ℱ k] fun ω ↦ tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k y := by
  cases nonempty_fintype Y
  induction k generalizing y with
  | zero => exact measurable_const
  | succ k ih =>
    have hZk : Measurable[ℱ (k + 1)] (Z k) := (hZ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hZk1 : Measurable[ℱ (k + 1)] (Z (k + 1)) := hZ (k + 1)
    have hQ_y : ∀ y' : Y, Measurable[ℱ (k + 1)]
        (fun ω ↦ tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k y') :=
      fun y' ↦ (ih y').mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hQ_next : Measurable[ℱ (k + 1)]
        (fun ω ↦ tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k (φ (Z (k + 1) ω))) := by
      have heq : (fun ω ↦ tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k (φ (Z (k + 1) ω))) =
          fun ω ↦ ∑ y' : Y, (if φ (Z (k + 1) ω) = y' then (1 : ℝ) else 0) *
            tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k y' := by
        ext ω
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun y' _ ↦ ?_
      have hind : Measurable[ℱ (k + 1)]
          (fun ω ↦ if φ (Z (k + 1) ω) = y' then (1 : ℝ) else 0) :=
        (measurable_of_discrete (fun x : X ↦ if φ x = y' then (1 : ℝ) else 0)).comp hZk1
      exact hind.mul (hQ_y y')
    have hr_meas : Measurable[ℱ (k + 1)] (fun ω ↦ r (Z k ω)) :=
      (measurable_of_discrete r).comp hZk
    have hset : MeasurableSet[ℱ (k + 1)] {ω | y = φ (Z k ω)} :=
      hZk (DiscreteMeasurableSpace.forall_measurableSet {x : X | y = φ x})
    have hupd : Measurable[ℱ (k + 1)] (fun ω ↦
        tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k y +
          η k * (r (Z k ω) + γ * tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k (φ (Z (k + 1) ω)) -
            tdIterates φ r γ η Q₀ (fun n ↦ Z n ω) k y)) :=
      (hQ_y y).add (measurable_const.mul ((hr_meas.add (measurable_const.mul hQ_next)).sub
        (hQ_y y)))
    simpa only [tdIterates_succ, tdStep_apply] using Measurable.ite hset hupd (hQ_y y)

/-- Uniform deterministic bound on TD(0) iterates: if `|r x| ≤ M_r`, `|Q₀ y| ≤ M_r / (1 - γ)`,
and `η k ∈ [0, 1]` for all `k`, then every iterate stays bounded in `[-M_r / (1 - γ),
M_r / (1 - γ)]`. -/
theorem abs_tdIterates_le {X Y : Type*} [DecidableEq Y] {φ : X → Y} {r : X → ℝ} {γ M_r : ℝ}
    {η : ℕ → ℝ} {Q₀ : Y → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r)
    (hr : ∀ x, |r x| ≤ M_r) (hQ₀ : ∀ y, |Q₀ y| ≤ M_r / (1 - γ))
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (z : ℕ → X) (k : ℕ) (y : Y) :
    |tdIterates φ r γ η Q₀ z k y| ≤ M_r / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hMr_nonneg : 0 ≤ M_r / (1 - γ) := div_nonneg hMr0 h1γ.le
  induction k generalizing y with
  | zero => exact hQ₀ y
  | succ k ih =>
    simp only [tdIterates_succ, tdStep_apply]
    split_ifs with hy
    · obtain ⟨hη0, hη1⟩ := hη k
      have hconv : tdIterates φ r γ η Q₀ z k y +
          η k * (r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1))) -
            tdIterates φ r γ η Q₀ z k y) =
          (1 - η k) * tdIterates φ r γ η Q₀ z k y +
            η k * (r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))) := by ring
      rw [hconv]
      have hbell : |r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| ≤
          M_r / (1 - γ) := by
        calc
          |r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| ≤
              |r (z k)| + |γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| := abs_add_le _ _
          _ = |r (z k)| + γ * |tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| := by
            rw [abs_mul, abs_of_nonneg hγ0]
          _ ≤ M_r + γ * (M_r / (1 - γ)) :=
            add_le_add (hr (z k)) (mul_le_mul_of_nonneg_left (ih _) hγ0)
          _ = M_r / (1 - γ) := by field_simp [h1γ.ne']; ring
      calc
        |(1 - η k) * tdIterates φ r γ η Q₀ z k y +
            η k * (r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1))))| ≤
            |(1 - η k) * tdIterates φ r γ η Q₀ z k y| +
              |η k * (r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1))))| :=
          abs_add_le _ _
        _ = (1 - η k) * |tdIterates φ r γ η Q₀ z k y| +
              η k * |r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hη1), abs_of_nonneg hη0]
        _ ≤ (1 - η k) * (M_r / (1 - γ)) + η k * (M_r / (1 - γ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih y) (sub_nonneg.mpr hη1))
            (mul_le_mul_of_nonneg_left hbell hη0)
        _ = M_r / (1 - γ) := by
          have := hMr_nonneg
          ring
    · exact ih y

/-- Deterministic one-step increment bound for TD(0) iterates: each coordinate changes by at most
`η k * (2 * M_r / (1 - γ))` in a single step. -/
theorem abs_tdIterates_succ_sub_le {X Y : Type*} [DecidableEq Y] {φ : X → Y} {r : X → ℝ}
    {γ M_r : ℝ} {η : ℕ → ℝ} {Q₀ : Y → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r)
    (hr : ∀ x, |r x| ≤ M_r) (hQ₀ : ∀ y, |Q₀ y| ≤ M_r / (1 - γ))
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (z : ℕ → X) (k : ℕ) (y : Y) :
    |tdIterates φ r γ η Q₀ z (k + 1) y - tdIterates φ r γ η Q₀ z k y| ≤
      η k * (2 * M_r / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨hη0, _⟩ := hη k
  simp only [tdIterates_succ, tdStep_apply]
  split_ifs with hy
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hη0]
    refine mul_le_mul_of_nonneg_left ?_ hη0
    have hQk := abs_tdIterates_le (φ := φ) hγ0 hγ1 hMr0 hr hQ₀ hη z k y
    have hQk' := abs_tdIterates_le (φ := φ) hγ0 hγ1 hMr0 hr hQ₀ hη z k (φ (z (k + 1)))
    calc
      |r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1))) -
          tdIterates φ r γ η Q₀ z k y| ≤
          |r (z k) + γ * tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| +
            |tdIterates φ r γ η Q₀ z k y| := abs_sub _ _
      _ ≤ |r (z k)| + γ * |tdIterates φ r γ η Q₀ z k (φ (z (k + 1)))| +
            |tdIterates φ r γ η Q₀ z k y| := by
        gcongr
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hγ0])
      _ ≤ M_r + γ * (M_r / (1 - γ)) + M_r / (1 - γ) := by
        gcongr
        exact hr (z k)
      _ = 2 * M_r / (1 - γ) := by field_simp [h1γ.ne']; ring
  · rw [sub_self, abs_zero]
    exact mul_nonneg hη0 (div_nonneg (mul_nonneg (by norm_num) hMr0) h1γ.le)

/-- Any solution `Qstar : X → ℝ` of the discounted Bellman evaluation equation on a finite state
space satisfies `|Qstar x| ≤ M_r / (1 - γ)`. -/
theorem abs_bellman_fixed_point_le {X : Type*} [Fintype X] {K : X → PMF X} {r Qstar : X → ℝ}
    {γ M_r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x, |r x| ≤ M_r)
    (hQstar : ∀ x, Qstar x = r x + γ * ∑ x', (K x x').toReal * Qstar x') (x : X) :
    |Qstar x| ≤ M_r / (1 - γ) := by
  have hne : Nonempty X := ⟨x⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z ↦ |Qstar z|)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hM0 : 0 ≤ M := (abs_nonneg (Qstar x)).trans
    (Finset.le_sup' (fun z ↦ |Qstar z|) (Finset.mem_univ x))
  have hstep : ∀ z : X, |Qstar z| ≤ M_r + γ * M := fun z ↦ by
    rw [hQstar z]
    calc
      |r z + γ * ∑ x', (K z x').toReal * Qstar x'| ≤
          |r z| + |γ * ∑ x', (K z x').toReal * Qstar x'| := abs_add_le _ _
      _ = |r z| + γ * |∑ x', (K z x').toReal * Qstar x'| := by
        rw [abs_mul, abs_of_nonneg hγ0]
      _ ≤ M_r + γ * ∑ x', |(K z x').toReal * Qstar x'| :=
        add_le_add (hr z) (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ0)
      _ = M_r + γ * ∑ x', (K z x').toReal * |Qstar x'| := by
        congr 2
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ M_r + γ * M := by
        gcongr
        exact PMF.sum_toReal_mul_le (K z) Finset.univ hM0 fun x' _ ↦
          Finset.le_sup' (fun w ↦ |Qstar w|) (Finset.mem_univ x')
  have hM_le : M ≤ M_r + γ * M := Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦ hstep z
  have hM_div : M ≤ M_r / (1 - γ) := by
    rw [le_div_iff₀ h1γ]
    linarith
  exact (Finset.le_sup' (fun z ↦ |Qstar z|) (Finset.mem_univ x)).trans hM_div

/-- Non-degenerate two-state deterministic TD(0) witness on `Fin 2`: non-constant rewards and an
alternating trajectory separate the first TD(0) coordinates while satisfying both uniform and
increment bounds. -/
theorem exists_nontrivial_tdIterates_bound_witness :
    ∃ (r : Fin 2 → ℝ) (η : ℕ → ℝ) (z : ℕ → Fin 2),
      r 0 ≠ r 1 ∧
      tdIterates id r (1 / 2) η 0 z 1 0 ≠ tdIterates id r (1 / 2) η 0 z 1 1 ∧
      (∀ k y, |tdIterates id r (1 / 2) η 0 z k y| ≤ 2) ∧
      (∀ k y, |tdIterates id r (1 / 2) η 0 z (k + 1) y -
        tdIterates id r (1 / 2) η 0 z k y| ≤ η k * 4) := by
  let r : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else -1 / 2
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let z : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
  have hr_bdd : ∀ x : Fin 2, |r x| ≤ 1 := fun x ↦ by fin_cases x <;> norm_num [r]
  have hη_bdd : ∀ k : ℕ, 0 ≤ η k ∧ η k ≤ 1 := fun k ↦ by
    dsimp [η]
    have hden : 0 < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨div_nonneg zero_le_one hden.le,
      (div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  refine ⟨r, η, z, by norm_num [r], ?_, ?_, ?_⟩
  · have h0 : tdIterates id r (1 / 2) η 0 z 1 0 = 1 / 2 := by
      simp [tdIterates, tdStep, r, η, z]
    have h1 : tdIterates id r (1 / 2) η 0 z 1 1 = 0 := by simp [tdIterates, tdStep, z]
    rw [h0, h1]; norm_num
  · intro k y
    simpa only [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] using
      abs_tdIterates_le (φ := id) (γ := 1 / 2) (M_r := 1) (by norm_num) (by norm_num) zero_le_one
        hr_bdd (fun _ ↦ by norm_num) hη_bdd z k y
  · intro k y
    simpa only [show 2 * (1 : ℝ) / (1 - 1 / 2) = 4 by norm_num] using
      abs_tdIterates_succ_sub_le (φ := id) (γ := 1 / 2) (M_r := 1) (by norm_num) (by norm_num)
        zero_le_one hr_bdd (fun _ ↦ by norm_num) hη_bdd z k y

end ProbabilityTheory

end
end
